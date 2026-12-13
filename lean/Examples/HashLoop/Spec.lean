import Examples.Common
import Examples.HashLoop.Live
import Examples.HashLoop.Policy

open Simplicity Simplicity2Lean Examples.Common CoreJet

namespace Examples.HashLoop

/-! ### Deterministic `for_while` specification

`HashLoop` has no witnesses or hidden branches, so a single typed evaluation
proof over `forWhile 3 bodyT` establishes both `live` and (via `wp_of_eval`)
`certified`. -/

/-- The `2^k` consecutive counter bytes streamed by a layer with prefix `y`. -/
private def block (k y : Nat) : List (BitVec 8) :=
  (List.range (2 ^ k)).map fun i => BitVec.ofNat 8 (y * 2 ^ k + i)

private theorem block_length (k y : Nat) : (block k y).length = 2 ^ k := by simp [block]

private theorem block_zero (y : Nat) : block 0 y = [BitVec.ofNat 8 y] := by simp [block]

private theorem block_succ (k y : Nat) :
    block (k + 1) y = block k (2 * y) ++ block k (2 * y + 1) := by
  unfold block
  rw [Nat.pow_succ, Nat.mul_two, List.range_add, List.map_append, List.map_map]
  congr 1 <;> apply List.map_congr_left <;> intro i _ <;>
    exact congrArg (BitVec.ofNat 8) (by simp only [Nat.mul_add, Nat.add_mul, Nat.two_mul, Nat.one_mul]; try omega)

private theorem block_all : block 8 0 = allBytes := by simp [block, allBytes]

/-- The low `2^n` bits of `y` encoded as a Simplicity word. -/
private def wordEnc (n y : Nat) : (Ty.word n).Sem :=
  (Ty.wordEquiv n).invFun (BitVec.ofNat (2 ^ n) y)

private theorem wordEnc_zero_even (y : Nat) : wordEnc 0 (2 * y) = .inl () := by
  have hb : (BitVec.ofNat (2 ^ 0) (2 * y)).getLsbD 0 = false := by
    rw [BitVec.getLsbD_ofNat]; simp [Nat.testBit_zero]
  simp only [wordEnc, Ty.wordEquiv, hb]

private theorem wordEnc_zero_odd (y : Nat) : wordEnc 0 (2 * y + 1) = .inr () := by
  have hb : (BitVec.ofNat (2 ^ 0) (2 * y + 1)).getLsbD 0 = true := by
    rw [BitVec.getLsbD_ofNat]; simp [Nat.testBit_zero]
  simp only [wordEnc, Ty.wordEquiv, hb]

private theorem wordEnc_succ (n y : Nat) :
    wordEnc (n + 1) y = (wordEnc n (y / 2 ^ 2 ^ n), wordEnc n y) := by
  have e : 2 ^ 2 ^ (n + 1) = 2 ^ 2 ^ n * 2 ^ 2 ^ n := by rw [Nat.pow_succ, Nat.pow_mul, Nat.pow_two]
  apply Prod.ext <;> apply congrArg (Ty.wordEquiv n).invFun <;> apply BitVec.eq_of_toNat_eq <;>
    simp only [BitVec.extractLsb'_toNat, BitVec.toNat_ofNat, Nat.shiftRight_eq_div_pow, e]
  · rw [Nat.mod_mul_right_div_self, Nat.mod_mod]
  · rw [Nat.pow_zero, Nat.div_one, Nat.mod_mul_right_mod]

/-- A layer's result: the finalized digest after the last byte, else the context. -/
private def outT (m y : Nat) (s : Ctx8State) : (Ty.sum (.word 8) ctx8Ty).Sem :=
  if y + 1 = 2 ^ m then .inl (ofHash256 (ctx8Finalize s)) else .inr (ctx8Encode s)

private theorem outT_lo (m y : Nat) (s : Ctx8State) :
    outT (m + 1) (2 * y) s = .inr (ctx8Encode s) := by
  rw [outT, if_neg (by rw [Nat.pow_succ]; omega)]

private theorem outT_hi (m y : Nat) (s : Ctx8State) : outT (m + 1) (2 * y + 1) s = outT m y s := by
  unfold outT; rw [Nat.pow_succ]; congr 1; exact propext (by omega)

private theorem ctx8Add_bytes {s t : Ctx8State} {xs : List (BitVec 8)} (h : ctx8Add s xs = some t) :
    t.bytes = s.bytes + xs.length := by
  unfold ctx8Add at h; split at h
  · cases h; exact Ctx8State.fold_bytes s xs
  · contradiction

private theorem finalize_all {s : Ctx8State} (h : ctx8Add ctx8Init (block 8 0) = some s) :
    ctx8Finalize s = SHA256.hashBytes allBytes := by
  have fin := ctx8Finalize_hashBytes allBytes (by
    rw [allBytes, List.length_map, List.length_range]; decide)
  rw [block_all] at h; rw [h, Option.map_some] at fin
  exact Option.some.inj fin

/-! ### Typed `for_while` combinators -/

private def fw0T {A B C : Ty} (g : Term ElementsJet (.prod A (.prod C (.word 0))) (.sum B A)) :
    Term ElementsJet (.prod A C) (.sum B A) :=
  .comp (.pair (.comp (.pair (.take .iden) (.pair (.drop .iden) (.injl .unit))) g) (.drop .iden))
    (.case (.injl (.take .iden))
      (.comp (.pair (.take .iden) (.pair (.drop .iden) (.injr .unit))) g))

private def adaptT {A B C : Ty} {n : Nat}
    (g : Term ElementsJet (.prod A (.prod C (.word (n + 1)))) B) :
    Term ElementsJet (.prod A (.prod (.prod C (.word n)) (.word n))) B :=
  .comp (.pair (.take .iden) (.pair (.drop (.take (.take .iden)))
    (.pair (.drop (.take (.drop .iden))) (.drop (.drop .iden))))) g

private def forWhile {A B : Ty} :
    (d : Nat) → {C : Ty} → Term ElementsJet (.prod A (.prod C (.word d))) (.sum B A) →
    Term ElementsJet (.prod A C) (.sum B A)
  | 0, _, g => fw0T g
  | d + 1, _, g => forWhile d (forWhile d (adaptT g))

private def bodyT :
    Term ElementsJet (.prod ctx8Ty (.prod .unit (.word 3))) (.sum (.word 8) ctx8Ty) :=
  .comp (.pair (.comp (.pair (.take .iden) (.drop (.drop .iden)))
      (.jet (.core (.sha256Ctx8Add .b1)))) .iden)
    (.comp (.pair (.comp (.drop (.drop (.drop .iden))) (.jet (.core (.scalar (.all .w8))))) .iden)
      (.case (.injr (.drop (.take .iden)))
        (.injl (.comp (.drop (.take .iden)) (.jet (.core .sha256Ctx8Finalize))))))

private def expectedWord : BitVec (2 ^ 8) :=
  0x40aff2e9d2d8922e47afd4648e6967497158785fbd1da870e7110266bf944880

private def tailT : Term ElementsJet (.prod (.sum (.word 8) ctx8Ty) (.prod ctx8Ty .unit)) .unit :=
  .comp (.pair (.comp .unit (.word 8 expectedWord)) .iden)
    (.comp (.pair (.comp (.comp (.pair (.take .iden) (.comp (.drop (.take .iden))
        (.comp (.pair .iden .unit) (.case (.take .iden) (.fail .zero .zero)))))
      (.jet (.core .eq256))) (.jet (.core .verify))) .unit) (.drop .iden))

private def progR : Term ElementsJet .unit .unit :=
  .comp (.pair (.comp .unit (.jet (.core .sha256Ctx8Init))) .iden)
    (.comp (.pair (.comp (.pair (.take .iden) .unit) (forWhile 3 bodyT)) .iden) tailT)

private theorem prog_eq : prog ⟨⟩ = progR := rfl

/-! ### Evaluation and trace induction -/

private def EvalLayer {C : Ty} (k m : Nat) (enc : Nat → C.Sem)
    (t : Term ElementsJet (.prod ctx8Ty C) (.sum (.word 8) ctx8Ty)) : Prop :=
  ∀ (env : ElementsEnv) (y : Nat), y < 2 ^ m →
    ∀ (s : Ctx8State) (tr : ElementsTrace), s.Valid → s.bytes + 2 ^ k < 2 ^ 61 →
    ∃ s', ctx8Add s (block k y) = some s' ∧
      Simplicity.eval ElementsJet.jetSem env t (ctx8Encode s, enc y) = some (outT m y s') ∧
      (y + 1 = 2 ^ m →
        ⟨.core .sha256Ctx8Finalize, ctx8Encode s', ofHash256 (ctx8Finalize s')⟩ ∈
          evalTrace ElementsJet.jetSem env t (ctx8Encode s, enc y) tr)

private theorem ev_adapt {C : Ty} {k m n : Nat} {enc : Nat → C.Sem}
    {g : Term ElementsJet (.prod ctx8Ty (.prod C (.word (n + 1)))) (.sum (.word 8) ctx8Ty)}
    (h : EvalLayer k m (fun y => (enc (y / 2 ^ 2 ^ (n + 1)), wordEnc (n + 1) y)) g) :
    EvalLayer k m
      (fun y => ((enc (y / 2 ^ 2 ^ n / 2 ^ 2 ^ n), wordEnc n (y / 2 ^ 2 ^ n)), wordEnc n y))
      (adaptT g) := by
  intro env y hy s tr hs hb
  have hd : y / 2 ^ 2 ^ n / 2 ^ 2 ^ n = y / 2 ^ 2 ^ (n + 1) := by
    rw [Nat.div_div_eq_div_mul, ← Nat.pow_add, ← Nat.two_mul, ← Nat.pow_succ']
  obtain ⟨s', hadd, hev, hfin⟩ := h env y hy s tr hs hb
  refine ⟨s', hadd, ?_, ?_⟩
  · change Simplicity.eval ElementsJet.jetSem env g
      (ctx8Encode s, enc (y / 2 ^ 2 ^ n / 2 ^ 2 ^ n), wordEnc n (y / 2 ^ 2 ^ n), wordEnc n y) = _
    rwa [← wordEnc_succ, hd]
  · change y + 1 = 2 ^ m → _ ∈ evalTrace ElementsJet.jetSem env g
      (ctx8Encode s, enc (y / 2 ^ 2 ^ n / 2 ^ 2 ^ n), wordEnc n (y / 2 ^ 2 ^ n), wordEnc n y) tr
    rwa [← wordEnc_succ, hd]

private theorem ev_fw0 {C : Ty} {k m : Nat} {enc : Nat → C.Sem}
    {g : Term ElementsJet (.prod ctx8Ty (.prod C (.word 0))) (.sum (.word 8) ctx8Ty)}
    (h : EvalLayer k (m + 1) (fun y => (enc (y / 2), wordEnc 0 y)) g) :
    EvalLayer (k + 1) m enc (fw0T g) := by
  intro env y hy s tr hs hb
  have hk : 2 ^ (k + 1) = 2 ^ k * 2 := Nat.pow_succ 2 k
  have hm : 2 ^ (m + 1) = 2 ^ m * 2 := Nat.pow_succ 2 m
  obtain ⟨s₁, h₁, e₁, _⟩ := h env (2 * y) (by omega) s tr hs (by omega)
  dsimp only at e₁
  rw [outT_lo, show 2 * y / 2 = y by omega, wordEnc_zero_even] at e₁
  have hb₁ : s₁.bytes + 2 ^ k < 2 ^ 61 := by rw [ctx8Add_bytes h₁, block_length]; omega
  let tr₁ := evalTrace ElementsJet.jetSem env g (ctx8Encode s, (enc y, .inl ())) tr
  obtain ⟨s₂, h₂, e₂, f₂⟩ := h env (2 * y + 1) (by omega) s₁ tr₁ (ctx8Add_valid hs h₁) hb₁
  dsimp only at e₂ f₂
  rw [outT_hi] at e₂
  rw [show (2 * y + 1) / 2 = y by omega, wordEnc_zero_odd] at e₂ f₂
  refine ⟨s₂, by rw [block_succ, ctx8Add_append, h₁]; exact h₂, ?_, ?_⟩
  · simp only [fw0T, Simplicity.eval, Option.bind_some]; erw [e₁]; exact e₂
  · intro last
    simp only [fw0T, evalTrace, Simplicity.eval, Option.bind_some]
    erw [e₁]
    exact f₂ (by omega)

private theorem ev_forWhile : ∀ {d : Nat} {C : Ty} {k m : Nat} {enc : Nat → C.Sem}
    {g : Term ElementsJet (.prod ctx8Ty (.prod C (.word d))) (.sum (.word 8) ctx8Ty)},
    EvalLayer k (m + 2 ^ d) (fun y => (enc (y / 2 ^ 2 ^ d), wordEnc d y)) g →
    EvalLayer (k + 2 ^ d) m enc (forWhile d g)
  | 0, _, _, _, _, _, h => ev_fw0 h
  | d + 1, C, k, m, enc, _, h => by
    have hm : m + 2 ^ (d + 1) = (m + 2 ^ d) + 2 ^ d := by rw [Nat.pow_succ, Nat.mul_two, Nat.add_assoc]
    have h₁ := ev_forWhile (d := d) (C := .prod C (.word d))
      (enc := fun y => (enc (y / 2 ^ 2 ^ d), wordEnc d y)) (ev_adapt (hm ▸ h))
    have h₂ := ev_forWhile (d := d) (C := C) (enc := enc) h₁
    rwa [Nat.add_assoc, ← Nat.mul_two, ← Nat.pow_succ] at h₂

private theorem ev_body : EvalLayer 0 8 (fun y => ((), wordEnc 3 y)) bodyT := by
  intro env y hy s tr hs hb
  let s' := [BitVec.ofNat 8 y].foldl Ctx8State.push s
  have h₁ : ctx8Add s [BitVec.ofNat 8 y] = some s' := by
    rw [ctx8Add, if_pos (by simpa using hb)]
  have hadd : ElementsJet.jetSem.sem (.core (.sha256Ctx8Add .b1)) env
      (ctx8Encode s, wordEnc 3 y) = some (ctx8Encode s') := by
    change Option.map ctx8Encode ((ctx8Decode (ctx8Encode s)).bind
      fun s => ctx8Add s (Ctx8.wordBytes 0 _)) = _
    rw [ctx8Decode_encode s hs, Option.bind_some]
    change Option.map ctx8Encode (ctx8Add s [(Ty.wordEquiv 3).toFun (wordEnc 3 y)]) = _
    rw [wordEnc, (Ty.wordEquiv 3).right_inv, h₁]; rfl
  have hall : ElementsJet.jetSem.sem (.core (.scalar (.all .w8))) env (wordEnc 3 y) =
      some (ofBit (decide (y + 1 = 2 ^ 8))) := by
    have hone : (BitVec.ofNat 8 y == ~~~0#8) = decide (y + 1 = 2 ^ 8) := by
      apply Bool.eq_iff_iff.mpr
      simp only [beq_iff_eq, decide_eq_true_eq, ← BitVec.toNat_inj, BitVec.toNat_ofNat,
        BitVec.toNat_not, Nat.mod_eq_of_lt hy]
      omega
    rw [← hone]
    exact congrArg (fun v => some (ofBit (v == ~~~0#8))) ((Ty.wordEquiv 3).right_inv _)
  have hfin : ElementsJet.jetSem.sem (.core .sha256Ctx8Finalize) env (ctx8Encode s') =
      some (ofHash256 (ctx8Finalize s')) := by
    change Option.map _ (ctx8Decode (ctx8Encode s')) = _
    rw [ctx8Decode_encode s' (ctx8Add_valid hs h₁)]; rfl
  refine ⟨s', by rw [block_zero]; exact h₁, ?_, ?_⟩
  · simp only [bodyT, Simplicity.eval, Option.bind_some]
    erw [hadd]; simp only [Option.bind_some]
    erw [hall]; simp only [Option.bind_some]
    by_cases last : y + 1 = 2 ^ 8
    · rw [decide_eq_true last, outT, if_pos last]
      simp only [ofBit, Simplicity.eval, Option.bind_some]
      erw [hfin]; rfl
    · rw [decide_eq_false last, outT, if_neg last]; rfl
  · intro last
    simp only [bodyT, evalTrace, Simplicity.eval, Option.bind_some]
    erw [hadd]; simp only [Option.bind_some]
    erw [hall]; simp only [Option.bind_some, decide_eq_true last, ofBit, Simplicity.eval, evalTrace]
    erw [hfin]; exact List.mem_cons_self

private theorem ev_tail (env : ElementsEnv) (x : (Ty.prod ctx8Ty .unit).Sem) :
    Simplicity.eval ElementsJet.jetSem env tailT (.inl (ofHash256 expectedHash), x) = some () := by
  have heq : ofHash256 expectedHash = (Ty.wordEquiv 8).invFun expectedWord :=
    congrArg (Ty.wordEquiv 8).invFun (Hash256.toBitVec_ofBitVec expectedWord)
  simp only [tailT, Simplicity.eval, Option.bind_some]
  erw [show ElementsJet.jetSem.sem (.core .eq256) env
      ((Ty.wordEquiv 8).invFun expectedWord, ofHash256 expectedHash) = some (ofBit true) by
    rw [← heq]
    change some (ofBit (decide (toHash256 (ofHash256 expectedHash) = toHash256 (ofHash256 expectedHash)))) = _
    rw [decide_eq_true rfl]]
  rfl

/-- The only computation left to the kernel: SHA-256 of the 256 counter bytes. -/
theorem hash_all : SHA256.hashBytes allBytes = expectedHash := by decide +kernel

/-- Peel `progR`'s outer plumbing with `loop` and `tail` abstract so the kernel never unfolds them. -/
private theorem eval_shape {S X : Ty} {env : ElementsEnv}
    {init : Term ElementsJet .unit S} {loop : Term ElementsJet (.prod S .unit) X}
    {tail : Term ElementsJet (.prod X (.prod S .unit)) .unit}
    {s : S.Sem} {x : X.Sem} (hi : Simplicity.eval ElementsJet.jetSem env init () = some s)
    (hl : Simplicity.eval ElementsJet.jetSem env loop (s, ()) = some x)
    (ht : Simplicity.eval ElementsJet.jetSem env tail (x, (s, ())) = some ()) :
    let prog := Term.comp (.pair (.comp .unit init) .iden)
      (.comp (.pair (.comp (.pair (.take .iden) .unit) loop) .iden) tail)
    Simplicity.eval ElementsJet.jetSem env prog () = some () ∧
    evalTrace ElementsJet.jetSem env loop (s, ()) (evalTrace ElementsJet.jetSem env init () []) ⊆
      evalTrace ElementsJet.jetSem env prog () [] := by
  simp only [Simplicity.eval, evalTrace, Option.bind_some, hi, hl, ht]
  exact ⟨trivial, evalTrace_subset⟩

private theorem eval_prog (env : ElementsEnv) :
    Simplicity.eval ElementsJet.jetSem env (prog ⟨⟩) () = some () ∧
    Policy env (evalTrace ElementsJet.jetSem env (prog ⟨⟩) () []) := by
  have hloop : EvalLayer 8 0 (fun _ => ()) (forWhile 3 bodyT) :=
    ev_forWhile (d := 3) (C := .unit) (k := 0) (m := 0) (enc := fun _ => ()) ev_body
  let tr₀ := evalTrace ElementsJet.jetSem env (.jet (.core .sha256Ctx8Init)) () []
  obtain ⟨s, hadd, hev, hfin⟩ := hloop env 0 (by decide) ctx8Init tr₀ ⟨rfl, by decide⟩ (by decide)
  rw [outT, if_pos rfl, finalize_all hadd, hash_all] at hev
  have hf := hfin rfl
  rw [finalize_all hadd, hash_all] at hf
  have ⟨he, hsub⟩ := eval_shape (init := .jet (.core .sha256Ctx8Init))
    (loop := forWhile 3 bodyT) (tail := tailT) (s := ctx8Encode ctx8Init) rfl hev (ev_tail env _)
  rw [prog_eq]
  exact ⟨he, hash_all, ctx8Encode s, hsub hf⟩

theorem certified : ElementsCertified cmr skel Policy :=
  elements_certified_of_wp skel_cmr fun env _ _ =>
    let ⟨he, hp⟩ := eval_prog env
    wp_of_eval (t := prog ⟨⟩) (by decide) (prog_agree ⟨⟩) he hp

theorem sound : ElementsSound cmr skel Policy :=
  elements_certified_sound certified

theorem live : ElementsLive cmr skel prog :=
  ⟨testEnv cmr, ⟨⟩, testEnv_wf cmr, rfl, prog_agree ⟨⟩, (eval_prog _).1⟩

end Examples.HashLoop
