import Examples.HashLoop.Live
import Examples.HashLoop.Policy
import Examples.Schnorr

open Simplicity Simplicity2Lean Examples.Schnorr CoreJet

namespace Examples.HashLoop

/-! ### Counter layout and streamed bytes

`for_while::<f>` over a `u8` counter is eight `for_while_0` layers, each
running the layer below twice with the next counter bit `0` then `1`.
Between layers, `adapt` splits the lowest context word into two halves. -/

/-- The low `2^n` bits of `y` as an erased Simplicity word. -/
def W (n y : Nat) : UVal := toU_word n (BitVec.ofNat (2 ^ n) y)

def ctxU : List Nat → Nat → UVal
  | [], _ => .unit
  | n :: ns, y => .pair (ctxU ns (y / 2 ^ 2 ^ n)) (W n y)

theorem W_succ (n y : Nat) : W (n + 1) y = .pair (W n (y / 2 ^ 2 ^ n)) (W n y) := by
  have e : 2 ^ 2 ^ (n + 1) = 2 ^ 2 ^ n * 2 ^ 2 ^ n := by rw [Nat.pow_succ, Nat.pow_mul, Nat.pow_two]
  rw [W, toU_word_succ]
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

/-- The `2^k` consecutive bytes run by a layer with counter prefix `y`. -/
def block (k y : Nat) : List (BitVec 8) :=
  (List.range (2 ^ k)).map fun i => BitVec.ofNat 8 (y * 2 ^ k + i)

theorem block_length (k y : Nat) : (block k y).length = 2 ^ k := by simp [block]

theorem block_zero (y : Nat) : block 0 y = [BitVec.ofNat 8 y] := by simp [block]

theorem block_succ (k y : Nat) : block (k + 1) y = block k (2 * y) ++ block k (2 * y + 1) := by
  unfold block
  rw [Nat.pow_succ, Nat.mul_two, List.range_add, List.map_append, List.map_map]
  congr 1 <;> apply List.map_congr_left <;> intro i _ <;>
    exact congrArg (BitVec.ofNat 8) (by simp only [Nat.mul_add, Nat.add_mul, Nat.two_mul, Nat.one_mul]; try omega)

/-- A layer's result: the finalized digest after the last byte, else the context. -/
def out (m y : Nat) (s : Ctx8State) : UVal :=
  if y + 1 = 2 ^ m then .inl (toU (ofHash256 (ctx8Finalize s))) else .inr (toU (ctx8Encode s))

theorem out_lo (m y : Nat) (s : Ctx8State) : out (m + 1) (2 * y) s = .inr (toU (ctx8Encode s)) := by
  rw [out, if_neg (by rw [Nat.pow_succ]; omega)]

theorem out_hi (m y : Nat) (s : Ctx8State) : out (m + 1) (2 * y + 1) s = out m y s := by
  unfold out; rw [Nat.pow_succ]; congr 1; exact propext (by omega)

theorem ctx8Add_bytes {s t : Ctx8State} {xs : List (BitVec 8)} (h : ctx8Add s xs = some t) :
    t.bytes = s.bytes + xs.length := by
  unfold ctx8Add at h; split at h
  · cases h; exact Ctx8State.fold_bytes s xs
  · contradiction

theorem ctx8Init_valid : ctx8Init.Valid := ⟨rfl, by decide⟩

/-! ### Shared jet semantics for `wp` and `eval` -/

private theorem read_byte {x : (Ty.word 3).Sem} {y : Nat} (h : toU x = W 3 y) :
    x = (Ty.wordEquiv 3).invFun (BitVec.ofNat 8 y) :=
  toU_inj (by rwa [W, ← toU_word_eq] at h)

private theorem all_ones {y : Nat} (hy : y < 2 ^ 8) :
    (BitVec.ofNat 8 y == ~~~0#8) = decide (y + 1 = 2 ^ 8) := by
  apply Bool.eq_iff_iff.mpr
  simp only [beq_iff_eq, decide_eq_true_eq, ← BitVec.toNat_inj, BitVec.toNat_ofNat,
    BitVec.toNat_not, Nat.mod_eq_of_lt hy]
  omega

private theorem sem_add_map (env : ElementsEnv) {s : Ctx8State} (y : Nat) (hs : s.Valid) :
    ElementsJet.jetSem.sem (.core (.sha256Ctx8Add .b1)) env
      (ctx8Encode s, (Ty.wordEquiv 3).invFun (BitVec.ofNat 8 y)) =
      (ctx8Add s (block 0 y)).map ctx8Encode := by
  change Option.map ctx8Encode ((ctx8Decode (ctx8Encode s)).bind
    fun s => ctx8Add s (Ctx8.wordBytes 0 _)) = _
  rw [ctx8Decode_encode s hs, Option.bind_some, block_zero]
  exact congrArg (fun b => (ctx8Add s [b]).map ctx8Encode) ((Ty.wordEquiv 3).right_inv _)

theorem sem_add (env : ElementsEnv) {s s' : Ctx8State} {y : Nat} (hs : s.Valid)
    (h : ctx8Add s [BitVec.ofNat 8 y] = some s') :
    ElementsJet.jetSem.sem (.core (.sha256Ctx8Add .b1)) env
      (ctx8Encode s, (Ty.wordEquiv 3).invFun (BitVec.ofNat 8 y)) = some (ctx8Encode s') := by
  rw [sem_add_map env y hs, block_zero, h]; rfl

theorem sem_all (env : ElementsEnv) {y : Nat} (hy : y < 2 ^ 8) :
    ElementsJet.jetSem.sem (.core (.scalar (.all .w8))) env
      ((Ty.wordEquiv 3).invFun (BitVec.ofNat 8 y)) = some (ofBit (decide (y + 1 = 2 ^ 8))) := by
  rw [← all_ones hy]
  exact congrArg (fun v => some (ofBit (v == ~~~0#8))) ((Ty.wordEquiv 3).right_inv _)

theorem sem_fin (env : ElementsEnv) {s : Ctx8State} (hs : s.Valid) :
    ElementsJet.jetSem.sem (.core .sha256Ctx8Finalize) env (ctx8Encode s) =
      some (ofHash256 (ctx8Finalize s)) := by
  change Option.map _ (ctx8Decode (ctx8Encode s)) = _
  rw [ctx8Decode_encode s hs]; rfl

/-! ### Partial correctness over the skeleton -/

/-- SimplicityHL's `for_while_0 f`:
`(OH ▵ (IH ▵ false); f) ▵ IH; case (injl OH) (OH ▵ (IH ▵ true); f)`. -/
def fw0S {J : Ty → Ty → Type} (g : Skel J) : Skel J :=
  .comp (.pair (.comp (.pair (.take .iden) (.pair (.drop .iden) (.injl .unit))) g) (.drop .iden))
    (.case (.injl (.take .iden))
      (.comp (.pair (.take .iden) (.pair (.drop .iden) (.injr .unit))) g))

/-- `adapt f := OH ▵ (IOOH ▵ (IOIH ▵ IIH)); f`. -/
def adaptS {J : Ty → Ty → Type} (g : Skel J) : Skel J :=
  .comp (.pair (.take .iden) (.pair (.drop (.take (.take .iden)))
    (.pair (.drop (.take (.drop .iden))) (.drop (.drop .iden))))) g

/-- Every successful run of layer `g` streams `block k y` into the context and,
on the final iteration, records the `sha256Ctx8Finalize` call in the trace. -/
def WpLayer (k m : Nat) (g : Skel ElementsJet) (ns : List Nat) : Prop :=
  ∀ (env : ElementsEnv) (y : Nat), y < 2 ^ m →
    ∀ (s : Ctx8State) (Q : UVal → ElementsTrace → Prop) (tr : ElementsTrace), s.Valid →
    (∀ s' tr', ctx8Add s (block k y) = some s' →
      (y + 1 = 2 ^ m →
        ⟨.core .sha256Ctx8Finalize, ctx8Encode s', ofHash256 (ctx8Finalize s')⟩ ∈ tr') →
      Q (out m y s') tr') →
    wp ElementsJet.jetSem env g Q (.pair (toU (ctx8Encode s)) (ctxU ns y)) tr

theorem wp_adapt {k m n : Nat} {g : Skel ElementsJet} {ns : List Nat}
    (h : WpLayer k m g ((n + 1) :: ns)) : WpLayer k m (adaptS g) (n :: n :: ns) := by
  intro env y hy s Q tr hs hQ
  have := h env y hy s Q tr hs hQ
  rwa [ctxU_split] at this

theorem wp_fw0 {k m : Nat} {g : Skel ElementsJet} {ns : List Nat}
    (h : WpLayer k (m + 1) g (0 :: ns)) : WpLayer (k + 1) m (fw0S g) ns := by
  intro env y hy s Q tr hs hQ
  have hy' : 2 * y + 1 < 2 ^ (m + 1) := by rw [Nat.pow_succ]; omega
  have first := h env (2 * y) (by omega) s
    (fun r => wp ElementsJet.jetSem env (.case (.injl (.take .iden))
      (.comp (.pair (.take .iden) (.pair (.drop .iden) (.injr .unit))) g)) Q (.pair r (ctxU ns y)))
    tr hs fun s₁ tr₁ h₁ _ => by
      rw [out_lo]
      have second := h env (2 * y + 1) hy' s₁ Q tr₁ (ctx8Add_valid hs h₁) fun s₂ tr₂ h₂ hf => by
        rw [out_hi]
        exact hQ s₂ tr₂ (by rw [block_succ, ctx8Add_append, h₁]; exact h₂)
          (fun last => hf (by rw [Nat.pow_succ]; omega))
      rwa [ctxU_hi] at second
  rwa [ctxU_lo] at first

/-- The loop body `hash_counter_8` streams one byte and exits on `0xff`. -/
theorem wp_body : WpLayer 0 8 n171 [3] := by
  intro env y hy s Q tr hs hQ
  rintro ⟨a, w⟩ c h hc
  obtain ⟨ha, hw⟩ := UVal.pair.inj h
  cases toU_inj ha; cases read_byte hw
  erw [sem_add_map env y hs] at hc
  obtain ⟨s', h₀, rfl⟩ := Option.map_eq_some_iff.mp hc
  intro b d hb hd
  cases read_byte hb
  erw [sem_all env hy] at hd
  cases Option.some.inj hd
  by_cases last : y + 1 = 2 ^ 8
  · rw [decide_eq_true last]
    intro e f he hf
    cases toU_inj he
    erw [sem_fin env (ctx8Add_valid hs h₀)] at hf
    cases Option.some.inj hf
    exact (congrArg (fun u => Q u _) (by rw [out, if_pos last])).mp
      (hQ s' _ h₀ fun _ => List.mem_cons_self)
  · rw [decide_eq_false last]
    exact (congrArg (fun u => Q u _) (by rw [out, if_neg last])).mp
      (hQ s' _ h₀ fun h => absurd h last)

/-- All eight doublings, linear in the shared DAG: `for_while` streams
`allBytes` and returns the finalized digest. -/
theorem wp_loop : WpLayer 8 0 n259 [] :=
  wp_fw0 <| wp_fw0 <| wp_adapt <| wp_fw0 <| wp_fw0 <| wp_adapt <| wp_adapt <| wp_fw0 <| wp_fw0 <|
    wp_adapt <| wp_fw0 <| wp_fw0 <| wp_adapt <| wp_adapt <| wp_adapt wp_body

theorem block_all : block 8 0 = allBytes := by simp [block, allBytes]

theorem finalize_all {s : Ctx8State} (h : ctx8Add ctx8Init (block 8 0) = some s) :
    ctx8Finalize s = SHA256.hashBytes allBytes := by
  have fin := ctx8Finalize_hashBytes allBytes (by
    rw [allBytes, List.length_map, List.length_range]; decide)
  rw [block_all] at h; rw [h, Option.map_some] at fin
  exact Option.some.inj fin

private def expectedWord : BitVec (2 ^ 8) :=
  0x40aff2e9d2d8922e47afd4648e6967497158785fbd1da870e7110266bf944880

private theorem ofHash256_expected : ofHash256 expectedHash = (Ty.wordEquiv 8).invFun expectedWord :=
  congrArg (Ty.wordEquiv 8).invFun (Hash256.toBitVec_ofBitVec expectedWord)

/-- `assert!(eq_256(expected, unwrap_left(out)))` pins the digest. -/
private theorem wp_tail (env : ElementsEnv) (H : Hash256) (x : UVal) (tr : ElementsTrace)
    {P : ElementsTrace → Prop} (next : ∀ tr', tr ⊆ tr' → expectedHash = H → P tr') :
    wp ElementsJet.jetSem env n286 (fun _ => P) (.pair (.inl (toU (ofHash256 H))) x) tr := by
  change wp ElementsJet.jetSem env (.comp (.jet (.core .eq256)) (.jet (.core .verify)))
    (fun _ => P) (.pair (toU_word 8 expectedWord) (toU (ofHash256 H))) tr
  rw [← toU_word_eq, ← ofHash256_expected]
  exact wp_eq256 env expectedHash H tr next

/-- Peel the outer skeleton without unfolding the loop or tail sub-DAGs. -/
private theorem wp_outer {env : ElementsEnv} {init loop tail : Skel ElementsJet}
    {Q : UVal → ElementsTrace → Prop} {tr : ElementsTrace}
    (h : wp ElementsJet.jetSem env init (fun s =>
      wp ElementsJet.jetSem env loop (fun r =>
        wp ElementsJet.jetSem env tail Q (.pair r (.pair s .unit))) (.pair s .unit)) .unit tr) :
    wp ElementsJet.jetSem env (.comp (.pair (.comp .unit init) .iden)
      (.comp (.pair (.comp (.pair (.take .iden) .unit) loop) .iden) tail)) Q .unit tr := h

theorem certified : ElementsCertified cmr skel Policy := by
  apply elements_certified_of_wp skel_cmr
  intro env _ _
  refine wp_outer ?_
  intro _ _ _ hc
  cases Option.some.inj hc
  refine wp_loop env 0 (by decide) ctx8Init _ _ ctx8Init_valid fun s tr h hf => ?_
  have hfin := hf rfl
  rw [out, if_pos rfl]
  rw [finalize_all h] at hfin ⊢
  exact wp_tail env _ _ tr fun _ sub heq => ⟨heq.symm, _, heq ▸ sub hfin⟩

theorem sound (env : ElementsEnv) (t : Term ElementsJet .unit .unit)
    (wf : env.WF) (hs : env.scriptCmr = cmr) (h : Merkle.cmr ElementsJet.jetRoot t = cmr)
    (he : Simplicity.eval ElementsJet.jetSem env t () = some ()) :
    Policy env (evalTrace ElementsJet.jetSem env t () []) ∨ Collision ElementsJet.jetRoot skel t :=
  elements_certified_sound certified env t wf hs h he

/-! ### Liveness: the typed program evaluates

`prog` is rebuilt from the same two combinators, so the evaluation
lemmas also follow the shared DAG one layer at a time. -/

def fw0T {J : Ty → Ty → Type} {A B C : Ty} (g : Term J (.prod A (.prod C (.word 0))) (.sum B A)) :
    Term J (.prod A C) (.sum B A) :=
  .comp (.pair (.comp (.pair (.take .iden) (.pair (.drop .iden) (.injl .unit))) g) (.drop .iden))
    (.case (.injl (.take .iden))
      (.comp (.pair (.take .iden) (.pair (.drop .iden) (.injr .unit))) g))

def adaptT {J : Ty → Ty → Type} {A B C : Ty} {n : Nat}
    (g : Term J (.prod A (.prod C (.word (n + 1)))) B) :
    Term J (.prod A (.prod (.prod C (.word n)) (.word n))) B :=
  .comp (.pair (.take .iden) (.pair (.drop (.take (.take .iden)))
    (.pair (.drop (.take (.drop .iden))) (.drop (.drop .iden))))) g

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
  rw [ctxU_split]; show UVal.pair (toU c) (.pair (toU hi) (toU lo)) = _; rw [hc, hhi, hlo]

theorem eval_fw0 {A B C : Ty} {g : Term ElementsJet (.prod A (.prod C (.word 0))) (.sum B A)}
    {env : ElementsEnv} {a a₁ : A.Sem} {c : C.Sem}
    (h : Simplicity.eval ElementsJet.jetSem env g (a, (c, .inl ())) = some (.inr a₁)) :
    Simplicity.eval ElementsJet.jetSem env (fw0T g) (a, c) =
      Simplicity.eval ElementsJet.jetSem env g (a₁, (c, .inr ())) := by
  simp only [fw0T, Simplicity.eval, Option.bind_some]; erw [h]; rfl

theorem ev_fw0 {A B C : Ty} {k m : Nat} {ns : List Nat}
    {g : Term ElementsJet (.prod A (.prod C (.word 0))) (.sum B A)}
    (h : EvalLayer k (m + 1) g (0 :: ns)) : EvalLayer (k + 1) m (fw0T g) ns := by
  intro env y hy s hs hb a c ha hc
  have hk : 2 ^ (k + 1) = 2 ^ k * 2 := Nat.pow_succ 2 k
  have hm : 2 ^ (m + 1) = 2 ^ m * 2 := Nat.pow_succ 2 m
  obtain ⟨s₁, h₁, _ | a₁, e₁, o₁⟩ :=
    h env (2 * y) (by omega) s hs (by omega) a (c, .inl ()) ha
    (by rw [ctxU_lo]; exact congrArg (UVal.pair · _) hc)
  · rw [out_lo] at o₁; cases o₁
  rw [out_lo] at o₁
  have hb₁ : s₁.bytes + 2 ^ k < 2 ^ 61 := by rw [ctx8Add_bytes h₁, block_length]; omega
  obtain ⟨s₂, h₂, r₂, e₂, o₂⟩ :=
    h env (2 * y + 1) (by omega) s₁ (ctx8Add_valid hs h₁) hb₁
    a₁ (c, .inr ()) (UVal.inr.inj o₁) (by rw [ctxU_hi]; exact congrArg (UVal.pair · _) hc)
  exact ⟨s₂, by rw [block_succ, ctx8Add_append, h₁]; exact h₂, r₂,
    (eval_fw0 e₁).trans e₂, o₂.trans (out_hi _ _ _)⟩

theorem ev_body : EvalLayer 0 8 bodyT [3] := by
  rintro env y hy s hs hb a ⟨⟨⟩, w⟩ ha hc
  cases toU_inj ha; cases read_byte (UVal.pair.inj hc).2
  have h₁ : ctx8Add s [BitVec.ofNat 8 y] = some ([BitVec.ofNat 8 y].foldl Ctx8State.push s) := by
    rw [ctx8Add, if_pos (by simpa using hb)]
  refine ⟨_, by rw [block_zero]; exact h₁, ?_⟩
  simp only [bodyT, Simplicity.eval, Option.bind_some]
  erw [sem_add env hs h₁]; simp only [Option.bind_some]
  erw [sem_all env hy]; simp only [Option.bind_some]
  by_cases last : y + 1 = 2 ^ 8
  · rw [decide_eq_true last]; simp only [ofBit, Simplicity.eval, Option.bind_some]
    erw [sem_fin env (ctx8Add_valid hs h₁)]
    exact ⟨_, rfl, by rw [out, if_pos last]; rfl⟩
  · rw [decide_eq_false last]; simp only [ofBit, Simplicity.eval, Option.bind_some]
    exact ⟨_, rfl, by rw [out, if_neg last]; rfl⟩

theorem ev_loop : EvalLayer 8 0 loopT [] :=
  ev_fw0 <| ev_fw0 <| ev_adapt <| ev_fw0 <| ev_fw0 <| ev_adapt <| ev_adapt <| ev_fw0 <| ev_fw0 <|
    ev_adapt <| ev_fw0 <| ev_fw0 <| ev_adapt <| ev_adapt <| ev_adapt ev_body

theorem ev_tail (env : ElementsEnv) (x : (Ty.prod ctx8Ty .unit).Sem) :
    Simplicity.eval ElementsJet.jetSem env tailT (.inl (ofHash256 expectedHash), x) = some () := by
  simp only [tailT, Simplicity.eval, Option.bind_some]
  erw [show ElementsJet.jetSem.sem (.core .eq256) env
      ((Ty.wordEquiv 8).invFun expectedWord, ofHash256 expectedHash) = some (ofBit true) by
    rw [← ofHash256_expected]
    change some (ofBit (decide (toHash256 (ofHash256 expectedHash) = toHash256 (ofHash256 expectedHash)))) = _
    rw [decide_eq_true rfl]]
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
  have hr : r = .inl (ofHash256 expectedHash) := toU_inj o
  rw [hr] at e
  rw [prog_eq]
  exact eval_shape (s := ctx8Encode ctx8Init) rfl e (ev_tail env _)

theorem live : ElementsLive cmr skel prog :=
  ⟨testEnv cmr, ⟨⟩, testEnv_wf cmr, rfl, prog_agree ⟨⟩, eval_prog _⟩

end Examples.HashLoop
