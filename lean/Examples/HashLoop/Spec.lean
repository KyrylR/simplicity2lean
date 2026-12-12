import Examples.HashLoop.Skel
import Examples.HashLoop.Live
import Examples.HashLoop.Policy
import Examples.Schnorr

open Simplicity Simplicity2Lean Examples.Schnorr CoreJet

namespace Examples.HashLoop

/-! ### Counter layout

`for_while::<f>` over a `u8` counter is eight `for_while_0` layers, each
running the layer below twice with the next counter bit `0` then `1`.
Between layers, `adapt` splits the lowest context word into two halves.
A context is a left-nested stack of words. `ctxU ns y` lays out the
counter prefix `y` with the lowest word size first in `ns`. -/

/-- The low `2^n` bits of `y` as an erased Simplicity word. -/
def W (n y : Nat) : UVal := toU_word n (BitVec.ofNat (2 ^ n) y)

def ctxU : List Nat → Nat → UVal
  | [], _ => .unit
  | n :: ns, y => .pair (ctxU ns (y / 2 ^ 2 ^ n)) (W n y)

theorem W_succ (n y : Nat) : W (n + 1) y = .pair (W n (y / 2 ^ 2 ^ n)) (W n y) := by
  have e : 2 ^ 2 ^ (n + 1) = 2 ^ 2 ^ n * 2 ^ 2 ^ n := by
    rw [Nat.pow_succ, Nat.pow_mul, Nat.pow_two]
  unfold W
  rw [toU_word_succ]
  congr 2 <;> apply BitVec.eq_of_toNat_eq <;>
    simp only [BitVec.extractLsb'_toNat, BitVec.toNat_ofNat, Nat.shiftRight_eq_div_pow, e]
  · rw [Nat.mod_mul_right_div_self, Nat.mod_mod]
  · rw [Nat.pow_zero, Nat.div_one, Nat.mod_mul_right_mod]

theorem W_zero (y : Nat) : W 0 y = if y % 2 = 1 then .inr .unit else .inl .unit := by
  simp only [W, toU_word, BitVec.getLsbD_ofNat, Nat.testBit_zero]
  by_cases h : y % 2 = 1 <;> simp [h]

theorem ctxU_lo (ns : List Nat) (y : Nat) :
    ctxU (0 :: ns) (2 * y) = .pair (ctxU ns y) (.inl .unit) := by
  simp [ctxU, W_zero]

theorem ctxU_hi (ns : List Nat) (y : Nat) :
    ctxU (0 :: ns) (2 * y + 1) = .pair (ctxU ns y) (.inr .unit) := by
  simp only [ctxU, W_zero]
  rw [show (2 * y + 1) / 2 ^ 2 ^ 0 = y by simp; omega, if_pos (by omega)]

theorem ctxU_split (n : Nat) (ns : List Nat) (y : Nat) :
    ctxU ((n + 1) :: ns) y =
      .pair (ctxU ns (y / 2 ^ 2 ^ n / 2 ^ 2 ^ n)) (.pair (W n (y / 2 ^ 2 ^ n)) (W n y)) := by
  rw [ctxU, W_succ, Nat.div_div_eq_div_mul, ← Nat.pow_add, ← Nat.two_mul, ← Nat.pow_succ']

/-! ### Streamed bytes -/

/-- The `2^k` consecutive bytes run by a layer with counter prefix `y`. -/
def block (k y : Nat) : List (BitVec 8) :=
  (List.range (2 ^ k)).map fun i => BitVec.ofNat 8 (y * 2 ^ k + i)

theorem block_length (k y : Nat) : (block k y).length = 2 ^ k := by
  simp [block]

theorem block_zero (y : Nat) : block 0 y = [BitVec.ofNat 8 y] := by
  simp [block]

theorem block_succ (k y : Nat) : block (k + 1) y = block k (2 * y) ++ block k (2 * y + 1) := by
  unfold block
  rw [Nat.pow_succ, Nat.mul_two, List.range_add, List.map_append, List.map_map]
  congr 1 <;> apply List.map_congr_left <;> intro i _ <;>
    refine (congrArg (BitVec.ofNat 8) ?_ : _) <;>
    simp only [Nat.mul_add, Nat.add_mul, Nat.two_mul, Nat.one_mul] <;> omega

/-- A layer's result: the finalized digest after the last byte, else the context. -/
def out (m y : Nat) (s : Ctx8State) : UVal :=
  if y + 1 = 2 ^ m then .inl (toU (ofHash256 (ctx8Finalize s))) else .inr (toU (ctx8Encode s))

theorem out_lo (m y : Nat) (s : Ctx8State) : out (m + 1) (2 * y) s = .inr (toU (ctx8Encode s)) := by
  rw [out, if_neg]
  rw [Nat.pow_succ]
  omega

theorem out_hi (m y : Nat) (s : Ctx8State) : out (m + 1) (2 * y + 1) s = out m y s := by
  unfold out
  rw [Nat.pow_succ]
  congr 1
  apply propext
  omega

theorem ctx8Add_bytes {s t : Ctx8State} {xs : List (BitVec 8)} (h : ctx8Add s xs = some t) :
    t.bytes = s.bytes + xs.length := by
  unfold ctx8Add at h
  split at h
  · cases h; exact Ctx8State.fold_bytes s xs
  · contradiction

theorem ctx8Init_valid : ctx8Init.Valid := ⟨rfl, by decide⟩

/-! ### Partial correctness over the skeleton -/

section Wp

variable {J : Ty → Ty → Type}

/-- SimplicityHL's `for_while_0 f`:
`(OH ▵ (IH ▵ false); f) ▵ IH; case (injl OH) (OH ▵ (IH ▵ true); f)`. -/
def fw0S (g : Skel J) : Skel J :=
  .comp (.pair (.comp (.pair (.take .iden) (.pair (.drop .iden) (.injl .unit))) g) (.drop .iden))
    (.case (.injl (.take .iden))
      (.comp (.pair (.take .iden) (.pair (.drop .iden) (.injr .unit))) g))

/-- `adapt f := OH ▵ (IOOH ▵ (IOIH ▵ IIH)); f`. -/
def adaptS (g : Skel J) : Skel J :=
  .comp (.pair (.take .iden) (.pair (.drop (.take (.take .iden)))
    (.pair (.drop (.take (.drop .iden))) (.drop (.drop .iden))))) g

end Wp

section Peel

variable {J : Ty → Ty → Type} {Env : Type} {js : JetSem J Env} {env : Env} {Q : UVal → Prop}

/-! First-order views of `wp`, so goals land on named DAG nodes without unfolding them. -/

theorem wp_iden {x : UVal} (h : Q x) : wp js env .iden Q x := h
theorem wp_unit {x : UVal} (h : Q .unit) : wp js env .unit Q x := h
theorem wp_comp {s t : Skel J} {x : UVal} (h : wp js env s (wp js env t Q) x) :
    wp js env (.comp s t) Q x := h
theorem wp_pair {s t : Skel J} {x : UVal}
    (h : wp js env s (fun a => wp js env t (fun b => Q (.pair a b)) x) x) :
    wp js env (.pair s t) Q x := h
theorem wp_take {t : Skel J} {a b : UVal} (h : wp js env t Q a) :
    wp js env (.take t) Q (.pair a b) := h

end Peel

/-- Every successful run of layer `g` streams `block k y` into the context. -/
def WpLayer (k m : Nat) (g : Skel ElementsJet) (ns : List Nat) : Prop :=
  ∀ (env : ElementsEnv) (y : Nat), y < 2 ^ m →
    ∀ (s : Ctx8State) (Q : UVal → Prop), s.Valid →
    (∀ s', ctx8Add s (block k y) = some s' → Q (out m y s')) →
    wp ElementsJet.jetSem env g Q (.pair (toU (ctx8Encode s)) (ctxU ns y))

theorem wp_adapt {k m n : Nat} {g : Skel ElementsJet} {ns : List Nat}
    (h : WpLayer k m g ((n + 1) :: ns)) : WpLayer k m (adaptS g) (n :: n :: ns) := by
  intro env y hy s Q hs hQ
  have := h env y hy s Q hs hQ
  rw [ctxU_split] at this
  exact this

theorem wp_fw0 {k m : Nat} {g : Skel ElementsJet} {ns : List Nat}
    (h : WpLayer k (m + 1) g (0 :: ns)) : WpLayer (k + 1) m (fw0S g) ns := by
  intro env y hy s Q hs hQ
  have hy' : 2 * y + 1 < 2 ^ (m + 1) := by rw [Nat.pow_succ]; omega
  have first := h env (2 * y) (by omega) s
    (fun r => wp ElementsJet.jetSem env (.case (.injl (.take .iden))
      (.comp (.pair (.take .iden) (.pair (.drop .iden) (.injr .unit))) g)) Q (.pair r (ctxU ns y)))
    hs ?_
  · rw [ctxU_lo] at first
    exact first
  intro s₁ h₁
  rw [out_lo]
  have second := h env (2 * y + 1) hy' s₁ Q (ctx8Add_valid hs h₁) ?_
  · rw [ctxU_hi] at second
    exact second
  intro s₂ h₂
  rw [out_hi]
  exact hQ s₂ (by rw [block_succ, ctx8Add_append, h₁]; exact h₂)

private theorem read_byte {x : (Ty.word 3).Sem} {y : Nat} (h : toU x = W 3 y) :
    x = (Ty.wordEquiv 3).invFun (BitVec.ofNat 8 y) := by
  rw [W, ← toU_word_eq] at h
  exact toU_inj h

private theorem all_ones {y : Nat} (hy : y < 2 ^ 8) :
    (BitVec.ofNat 8 y == ~~~0#8) = decide (y + 1 = 2 ^ 8) := by
  by_cases h : y + 1 = 2 ^ 8
  · obtain rfl : y = 255 := by omega
    rfl
  · rw [decide_eq_false h]
    apply beq_eq_false_iff_ne.mpr
    intro e
    have := congrArg BitVec.toNat e
    simp only [BitVec.toNat_ofNat, BitVec.toNat_not] at this
    omega

/-- The loop body `hash_counter_8` streams one byte and exits on `0xff`. -/
theorem wp_body : WpLayer 0 8 n171 [3] := by
  intro env y hy s Q hs hQ
  -- sha_256_ctx_8_add_1(ctx, byte)
  rintro ⟨a, w⟩ c h hc
  obtain ⟨ha, hw⟩ := UVal.pair.inj h
  cases toU_inj ha
  cases read_byte hw
  change Option.map ctx8Encode ((ctx8Decode (ctx8Encode s)).bind
    fun s => ctx8Add s (Ctx8.wordBytes 0 _)) = some c at hc
  rw [ctx8Decode_encode s hs, Option.bind_some] at hc
  obtain ⟨s', h', rfl⟩ := Option.map_eq_some_iff.mp hc
  have h₀ : ctx8Add s (block 0 y) = some s' := by
    rw [block_zero, ← (Ty.wordEquiv 3).right_inv (BitVec.ofNat 8 y)]
    exact h'
  have hs' := ctx8Add_valid hs h₀
  -- all_8(byte)
  intro b d hb hd
  cases read_byte hb
  have hd' : some (ofBit (decide (y + 1 = 2 ^ 8))) = some d := by
    rw [← all_ones hy, ← (Ty.wordEquiv 3).right_inv (BitVec.ofNat 8 y)]
    exact hd
  cases Option.some.inj hd'
  have post := hQ s' h₀
  unfold out at post
  by_cases last : y + 1 = 2 ^ 8
  · rw [if_pos last] at post
    rw [decide_eq_true last]
    -- sha_256_ctx_8_finalize(new_ctx)
    intro e f he hf
    cases toU_inj he
    change Option.map _ (ctx8Decode (ctx8Encode s')) = some f at hf
    rw [ctx8Decode_encode s' hs'] at hf
    cases Option.some.inj hf
    exact post
  · rw [if_neg last] at post
    rw [decide_eq_false last]
    exact post

/-- All eight doublings, linear in the shared DAG: `for_while` streams
`allBytes` and returns the finalized digest. -/
theorem wp_loop : WpLayer 8 0 n259 [] :=
  wp_fw0 <| wp_fw0 <| wp_adapt <| wp_fw0 <| wp_fw0 <| wp_adapt <| wp_adapt <| wp_fw0 <| wp_fw0 <|
    wp_adapt <| wp_fw0 <| wp_fw0 <| wp_adapt <| wp_adapt <| wp_adapt wp_body

theorem block_all : block 8 0 = allBytes := by
  simp [block, allBytes]

theorem finalize_all {s : Ctx8State} (h : ctx8Add ctx8Init (block 8 0) = some s) :
    ctx8Finalize s = SHA256.hashBytes allBytes := by
  have fin := ctx8Finalize_hashBytes allBytes (by
    rw [allBytes, List.length_map, List.length_range]; decide)
  rw [block_all] at h
  rw [h, Option.map_some] at fin
  exact Option.some.inj fin

private def expectedWord : BitVec (2 ^ 8) :=
  0x40aff2e9d2d8922e47afd4648e6967497158785fbd1da870e7110266bf944880

theorem toHash256_ofHash256 (h : Hash256) : toHash256 (ofHash256 h) = h := by
  simp only [toHash256, ofHash256, Bijection.right_inv, Hash256.ofBitVec_toBitVec]

theorem toHash256_expectedWord :
    toHash256 ((Ty.wordEquiv 8).invFun expectedWord) = expectedHash := by
  simp only [toHash256, Bijection.right_inv]
  rfl

/-- `assert!(eq_256(expected, unwrap_left(out)))` pins the digest. -/
private theorem wp_tail (env : ElementsEnv) (H : Hash256) (x : UVal) {P : Prop}
    (next : expectedHash = H → P) :
    wp ElementsJet.jetSem env n286 (fun _ => P) (.pair (.inl (toU (ofHash256 H))) x) := by
  rintro ⟨e, h⟩ b hx hb
  obtain ⟨he, hh⟩ := UVal.pair.inj hx
  rw [← toU_word_eq] at he
  cases toU_inj he
  cases toU_inj hh
  cases Option.some.inj hb
  intro c d hc hd
  cases toU_inj hc
  change CoreJet.eval .verify (ofBit (decide (toHash256 ((Ty.wordEquiv 8).invFun expectedWord) =
    toHash256 (ofHash256 H)))) = some d at hd
  rw [toHash256_ofHash256, toHash256_expectedWord] at hd
  by_cases e : expectedHash = H
  · exact next e
  · rw [decide_eq_false e] at hd
    cases hd

theorem certified : ElementsCertified cmr skel Policy := by
  apply elements_certified_of_wp skel_cmr
  intro env _ _
  -- let ctx: Ctx8 = sha_256_ctx_8_init();
  refine wp_comp (wp_pair (wp_comp (wp_unit ?_)))
  intro _ c _ hc
  cases Option.some.inj hc
  -- for_while::<hash_counter_8>(ctx, ())
  refine wp_iden (wp_comp (wp_pair (wp_comp (wp_pair (wp_take (wp_iden (wp_unit ?_)))))))
  refine wp_loop env 0 (by decide) ctx8Init _ ctx8Init_valid ?_
  intro s h
  rw [out, if_pos rfl, finalize_all h]
  exact wp_tail env _ _ Eq.symm

theorem sound (env : ElementsEnv) (t : Term ElementsJet .unit .unit)
    (wf : env.WF) (hs : env.scriptCmr = cmr) (h : Merkle.cmr ElementsJet.jetRoot t = cmr)
    (he : Simplicity.eval ElementsJet.jetSem env t () = some ()) :
    Policy env ∨ Collision ElementsJet.jetRoot skel t :=
  elements_certified_sound certified env t wf hs h he

/-! ### Liveness: the typed program evaluates

`prog` is rebuilt from the same two combinators, so the evaluation
lemmas also follow the shared DAG one layer at a time. -/

section Terms

variable {J : Ty → Ty → Type}

def fw0T {A B C : Ty} (g : Term J (.prod A (.prod C (.word 0))) (.sum B A)) :
    Term J (.prod A C) (.sum B A) :=
  .comp (.pair (.comp (.pair (.take .iden) (.pair (.drop .iden) (.injl .unit))) g) (.drop .iden))
    (.case (.injl (.take .iden))
      (.comp (.pair (.take .iden) (.pair (.drop .iden) (.injr .unit))) g))

def adaptT {A B C : Ty} {n : Nat} (g : Term J (.prod A (.prod C (.word (n + 1)))) B) :
    Term J (.prod A (.prod (.prod C (.word n)) (.word n))) B :=
  .comp (.pair (.take .iden) (.pair (.drop (.take (.take .iden)))
    (.pair (.drop (.take (.drop .iden))) (.drop (.drop .iden))))) g

end Terms

def bodyT : Term ElementsJet (.prod ctx8Ty (.prod .unit (.word 3))) (.sum (.word 8) ctx8Ty) :=
  .comp (.pair (.comp (.pair (.take .iden) (.drop (.drop .iden)))
      (.jet (.core (.sha256Ctx8Add .b1)))) .iden)
    (.comp (.pair (.comp (.drop (.drop (.drop .iden))) (.jet (.core (.scalar (.all .w8))))) .iden)
      (.case (.injr (.drop (.take .iden)))
        (.injl (.comp (.drop (.take .iden)) (.jet (.core .sha256Ctx8Finalize))))))

def loopT : Term ElementsJet (.prod ctx8Ty .unit) (.sum (.word 8) ctx8Ty) :=
  fw0T <| fw0T <| adaptT <| fw0T <| fw0T <| adaptT <| adaptT <| fw0T <| fw0T <|
    adaptT <| fw0T <| fw0T <| adaptT <| adaptT <| adaptT bodyT

def tailT : Term ElementsJet (.prod (.sum (.word 8) ctx8Ty) (.prod ctx8Ty .unit)) .unit :=
  .comp (.pair (.comp .unit (.word 8 expectedWord)) .iden)
    (.comp (.pair (.comp (.comp (.pair (.take .iden) (.comp (.drop (.take .iden))
        (.comp (.pair .iden .unit) (.case (.take .iden) (.fail .zero .zero)))))
      (.jet (.core .eq256))) (.jet (.core .verify))) .unit) (.drop .iden))

def progR : Term ElementsJet .unit .unit :=
  .comp (.pair (.comp .unit (.jet (.core .sha256Ctx8Init))) .iden)
    (.comp (.pair (.comp (.pair (.take .iden) .unit) loopT) .iden) tailT)

theorem prog_eq : prog ⟨⟩ = progR := rfl

/-- Every run of layer `t` from a reachable context succeeds and streams `block k y`. -/
def EvalLayer {A B C : Ty} (k m : Nat) (t : Term ElementsJet (.prod A C) (.sum B A))
    (ns : List Nat) : Prop :=
  ∀ (env : ElementsEnv) (y : Nat), y < 2 ^ m → ∀ (s : Ctx8State), s.Valid →
    s.bytes + 2 ^ k < 2 ^ 61 → ∀ (a : A.Sem) (c : C.Sem), toU a = toU (ctx8Encode s) →
    toU c = ctxU ns y → ∃ s', ctx8Add s (block k y) = some s' ∧
      ∃ r, Simplicity.eval ElementsJet.jetSem env t (a, c) = some r ∧ toU r = out m y s'

theorem ev_adapt {A B C : Ty} {k m n : Nat} {ns : List Nat}
    {g : Term ElementsJet (.prod A (.prod C (.word (n + 1)))) (.sum B A)}
    (h : EvalLayer k m g ((n + 1) :: ns)) : EvalLayer k m (adaptT g) (n :: n :: ns) := by
  rintro env y hy s hs hb a ⟨⟨c, hi⟩, lo⟩ ha hc
  obtain ⟨hc, hlo⟩ := UVal.pair.inj hc
  obtain ⟨hc, hhi⟩ := UVal.pair.inj hc
  refine h env y hy s hs hb a (c, (hi, lo)) ha ?_
  rw [ctxU_split]
  show UVal.pair (toU c) (.pair (toU hi) (toU lo)) = _
  rw [hc, hhi, hlo]

theorem eval_fw0 {A B C : Ty} {g : Term ElementsJet (.prod A (.prod C (.word 0))) (.sum B A)}
    {env : ElementsEnv} {a a₁ : A.Sem} {c : C.Sem}
    (h : Simplicity.eval ElementsJet.jetSem env g (a, (c, .inl ())) = some (.inr a₁)) :
    Simplicity.eval ElementsJet.jetSem env (fw0T g) (a, c) =
      Simplicity.eval ElementsJet.jetSem env g (a₁, (c, .inr ())) := by
  simp only [fw0T, Simplicity.eval, Option.bind_some]
  erw [h]
  rfl

theorem ev_fw0 {A B C : Ty} {k m : Nat} {ns : List Nat}
    {g : Term ElementsJet (.prod A (.prod C (.word 0))) (.sum B A)}
    (h : EvalLayer k (m + 1) g (0 :: ns)) : EvalLayer (k + 1) m (fw0T g) ns := by
  intro env y hy s hs hb a c ha hc
  have hk : 2 ^ (k + 1) = 2 ^ k * 2 := Nat.pow_succ 2 k
  have hm : 2 ^ (m + 1) = 2 ^ m * 2 := Nat.pow_succ 2 m
  obtain ⟨s₁, h₁, r₁, e₁, o₁⟩ :=
    h env (2 * y) (by omega) s hs (by omega) a (c, .inl ()) ha
    (by rw [ctxU_lo]; exact congrArg (UVal.pair · _) hc)
  rw [out_lo] at o₁
  rcases r₁ with _ | a₁
  · cases o₁
  have hb₁ : s₁.bytes + 2 ^ k < 2 ^ 61 := by rw [ctx8Add_bytes h₁, block_length]; omega
  obtain ⟨s₂, h₂, r₂, e₂, o₂⟩ :=
    h env (2 * y + 1) (by omega) s₁ (ctx8Add_valid hs h₁) hb₁
    a₁ (c, .inr ()) (UVal.inr.inj o₁) (by rw [ctxU_hi]; exact congrArg (UVal.pair · _) hc)
  refine ⟨s₂, by rw [block_succ, ctx8Add_append, h₁]; exact h₂, r₂, ?_,
    by rw [o₂, out_hi]⟩
  rw [eval_fw0 e₁]
  exact e₂

theorem sem_add (env : ElementsEnv) {s s' : Ctx8State} {y : Nat} (hs : s.Valid)
    (h : ctx8Add s [BitVec.ofNat 8 y] = some s') :
    ElementsJet.jetSem.sem (.core (.sha256Ctx8Add .b1)) env
      (ctx8Encode s, (Ty.wordEquiv 3).invFun (BitVec.ofNat 8 y)) = some (ctx8Encode s') := by
  change Option.map ctx8Encode ((ctx8Decode (ctx8Encode s)).bind
    fun s => ctx8Add s (Ctx8.wordBytes 0 _)) = _
  rw [ctx8Decode_encode s hs, Option.bind_some]
  rw [show Ctx8.wordBytes 0 ((Ty.wordEquiv 3).invFun (BitVec.ofNat 8 y)) = [BitVec.ofNat 8 y] from
    congrArg (fun b => [b]) ((Ty.wordEquiv 3).right_inv _), h]
  rfl

theorem sem_all (env : ElementsEnv) {y : Nat} (hy : y < 2 ^ 8) :
    ElementsJet.jetSem.sem (.core (.scalar (.all .w8))) env
      ((Ty.wordEquiv 3).invFun (BitVec.ofNat 8 y)) = some (ofBit (decide (y + 1 = 2 ^ 8))) := by
  rw [← all_ones hy]
  exact congrArg (fun v => some (ofBit (v == ~~~0#8))) ((Ty.wordEquiv 3).right_inv _)

theorem sem_fin (env : ElementsEnv) {s : Ctx8State} (hs : s.Valid) :
    ElementsJet.jetSem.sem (.core .sha256Ctx8Finalize) env (ctx8Encode s) =
      some (ofHash256 (ctx8Finalize s)) := by
  change Option.map _ (ctx8Decode (ctx8Encode s)) = _
  rw [ctx8Decode_encode s hs]
  rfl

theorem ev_body : EvalLayer 0 8 bodyT [3] := by
  rintro env y hy s hs hb a ⟨⟨⟩, w⟩ ha hc
  cases toU_inj ha
  cases read_byte (UVal.pair.inj hc).2
  have h₁ : ctx8Add s [BitVec.ofNat 8 y] = some ([BitVec.ofNat 8 y].foldl Ctx8State.push s) := by
    rw [ctx8Add, if_pos (by simpa using hb)]
  refine ⟨_, by rw [block_zero]; exact h₁, ?_⟩
  simp only [bodyT, Simplicity.eval, Option.bind_some]
  erw [sem_add env hs h₁]
  simp only [Option.bind_some]
  erw [sem_all env hy]
  simp only [Option.bind_some]
  have hs' := ctx8Add_valid hs h₁
  by_cases last : y + 1 = 2 ^ 8
  · rw [decide_eq_true last]
    simp only [ofBit, Simplicity.eval, Option.bind_some]
    erw [sem_fin env hs']
    exact ⟨_, rfl, by rw [out, if_pos last]; rfl⟩
  · rw [decide_eq_false last]
    simp only [ofBit, Simplicity.eval, Option.bind_some]
    exact ⟨_, rfl, by rw [out, if_neg last]; rfl⟩

theorem ev_loop : EvalLayer 8 0 loopT [] :=
  ev_fw0 <| ev_fw0 <| ev_adapt <| ev_fw0 <| ev_fw0 <| ev_adapt <| ev_adapt <| ev_fw0 <| ev_fw0 <|
    ev_adapt <| ev_fw0 <| ev_fw0 <| ev_adapt <| ev_adapt <| ev_adapt ev_body


theorem ev_tail (env : ElementsEnv) (x : (Ty.prod ctx8Ty .unit).Sem) :
    Simplicity.eval ElementsJet.jetSem env tailT (.inl (ofHash256 expectedHash), x) = some () := by
  simp only [tailT, Simplicity.eval, Option.bind_some]
  erw [show ElementsJet.jetSem.sem (.core .eq256) env
      ((Ty.wordEquiv 8).invFun expectedWord, ofHash256 expectedHash) = some (ofBit true) by
    change some (ofBit (decide (toHash256 _ = toHash256 _))) = _
    rw [toHash256_ofHash256, toHash256_expectedWord, decide_eq_true rfl]]
  rfl

/-- The only computation left to the kernel: SHA-256 of the 256 counter bytes. -/
theorem hash_all : SHA256.hashBytes allBytes = expectedHash := by decide +kernel

/-- `progR`'s outer plumbing, with the loop and tail abstract so the kernel never runs them. -/
theorem eval_shape {J : Ty → Ty → Type} {Env : Type} {js : JetSem J Env} {env : Env} {S X : Ty}
    {init : Term J .unit S} {loop : Term J (.prod S .unit) X}
    {tail : Term J (.prod X (.prod S .unit)) .unit}
    {s : S.Sem} {x : X.Sem} (hi : Simplicity.eval js env init () = some s)
    (hl : Simplicity.eval js env loop (s, ()) = some x)
    (ht : Simplicity.eval js env tail (x, (s, ())) = some ()) :
    Simplicity.eval js env (.comp (.pair (.comp .unit init) .iden)
      (.comp (.pair (.comp (.pair (.take .iden) .unit) loop) .iden) tail)) () = some () := by
  simp only [Simplicity.eval, Option.bind_some, hi, hl, ht]

theorem eval_prog (env : ElementsEnv) :
    Simplicity.eval ElementsJet.jetSem env (prog ⟨⟩) () = some () := by
  obtain ⟨s, h, r, e, o⟩ := ev_loop env 0 (by decide) ctx8Init ctx8Init_valid (by decide)
    (ctx8Encode ctx8Init) () rfl rfl
  rw [out, if_pos rfl, finalize_all h, hash_all] at o
  rcases r with v | v
  · rw [toU_inj (UVal.inl.inj o)] at e
    rw [prog_eq]
    exact eval_shape (s := ctx8Encode ctx8Init) rfl e (ev_tail env _)
  · cases o

theorem live : ElementsLive cmr skel prog :=
  ⟨testEnv cmr, ⟨⟩, testEnv_wf cmr, rfl, prog_agree ⟨⟩, eval_prog _⟩

end Examples.HashLoop
