import Examples.Common
import Examples.P2MS.Live
import Examples.P2MS.Policy

open Simplicity Simplicity2Lean Examples.Common

namespace Examples.P2MS

/-- At least `k` distinct keys from `pks` have signed `env` in `tr`. -/
private def AtLeast (env : ElementsEnv) (tr : ElementsTrace) : Nat → List Nat → Prop
  | 0, _ => True
  | _ + 1, [] => False
  | k + 1, pk :: pks => (SignedBy pk env tr ∧ AtLeast env tr k pks) ∨ AtLeast env tr (k + 1) pks

private theorem AtLeast.mono {env : ElementsEnv} {tr₁ tr₂ : ElementsTrace} {k : Nat} {pks : List Nat}
    (sub : tr₁ ⊆ tr₂) : AtLeast env tr₁ k pks → AtLeast env tr₂ k pks := by
  induction pks generalizing k with
  | nil => cases k <;> exact id
  | cons pk pks ih =>
    cases k with
    | zero => exact id
    | succ k => exact Or.imp (And.imp (SignedBy.mono sub) ih) ih

private theorem AtLeast.skip {env : ElementsEnv} {tr : ElementsTrace} {k : Nat} {pk : Nat}
    {pks : List Nat} (h : AtLeast env tr k pks) : AtLeast env tr k (pk :: pks) := by
  cases k with | zero => trivial | succ _ => exact .inr h

/-- `s7` implements `checksig_add`: an optional signature either leaves the counter
unchanged or verifies `pk` and increments the counter by 1. -/
private theorem wp_add (env : ElementsEnv) (c : Nat) (seen : List Nat) (pk : BitVec 256)
    (opt : UVal) (tr : ElementsTrace) {Q : UVal → ElementsTrace → Prop}
    (h : AtLeast env tr c seen)
    (next : ∀ tr' c', c' ≤ c + 1 → AtLeast env tr' c' (pk.toNat :: seen) →
      Q (toU_word 3 (BitVec.ofNat 8 c')) tr') :
    wp ElementsJet.jetSem env s7 Q
      (.pair (toU_word 3 (BitVec.ofNat 8 c)) (.pair (toU_word 8 pk) opt)) tr := by
  cases opt with
  | inl => exact next tr c (Nat.le_succ c) h.skip
  | inr sig =>
    refine wp_frame AtLeast.mono h ?_
    refine wp_checksig env pk sig _ fun _ signed => ?_
    refine wp_frame SignedBy.mono signed ?_
    intro a b e hi
    cases toU_eq_word e
    change some (WordJet.sum .w8 false (BitWidth.w8.read (BitWidth.w8.write (BitVec.ofNat 8 c))) 1) = some b at hi
    simp only [BitWidth.read, BitWidth.write, Bijection.right_inv] at hi
    cases Option.some.inj hi
    -- The carry assertion only rules out overflow.
    intro _ _ _ _ _ _ _ _ signed' h'
    change Q (toU ((Ty.wordEquiv 3).invFun (BitVec.ofNat 8 c + 1#8 + 0#8))) _
    rw [BitVec.add_zero, show BitVec.ofNat 8 c + 1#8 = BitVec.ofNat 8 (c + 1) by
      apply BitVec.eq_of_toNat_eq; simp, toU_word_eq]
    exact next _ (c + 1) (Nat.le_refl _) (.inl ⟨signed', h'⟩)
  | _ => trivial

theorem certified : ElementsCertified cmr skel Policy := by
  apply elements_certified_of_wp skel_cmr
  intro env _ _ sigs
  cases sigs with
  | pair s₁ tail =>
    refine wp_add env 0 [] _ s₁ _ trivial fun _ c₁ hc₁ h₁ => ?_
    cases tail with
    | pair s₂ s₃ =>
      refine wp_add env c₁ _ _ s₂ _ h₁ fun _ c₂ hc₂ h₂ => ?_
      refine wp_add env c₂ _ _ s₃ _ h₂ fun _ c₃ hc₃ h₃ => ?_
      change wp ElementsJet.jetSem env (.comp (.jet (.core (.scalar (.eq .w8)))) (.jet (.core .verify)))
        (fun _ => Policy env) (.pair (toU_word 3 (BitVec.ofNat 8 c₃)) (toU_word 3 2)) _
      refine wp_frame AtLeast.mono h₃ ?_
      refine wp_eq env .w8 (BitVec.ofNat 8 c₃) 2 _ fun _ heq h => ?_
      have hc : c₃ = 2 := by
        have hnat : (BitVec.ofNat 8 c₃).toNat = (2#8).toNat := congrArg BitVec.toNat heq
        rwa [BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by omega : c₃ < 2 ^ 8)] at hnat
      subst hc
      simp only [AtLeast, or_false, and_true, and_false] at h
      rcases h with ⟨p3, p2 | p1⟩ | ⟨p2, p1⟩
      · exact .inr (.inr ⟨p2, p3⟩)
      · exact .inr (.inl ⟨p1, p3⟩)
      · exact .inl ⟨p1, p2⟩
    | _ => trivial
  | _ => trivial

theorem sound : ElementsSound cmr skel Policy :=
  elements_certified_sound certified

-- BIP-340 with d = 1 and 2, zero auxiliary randomness and (testEnv cmr).sigAllHash.
private def witness : Witness :=
  ⟨(.inr (SecpJet.write 0xda6745f2576c6e9bb125ae5d3d7b4b28471c292a170f8a9149685fc88dc28433,
          SecpJet.write 0xb326f8541dae257f0e5c84849d2cbe309a05a88bda2a860028ccc090d5d50a47),
    .inr (SecpJet.write 0xa398c6f124b0caad6d5ca1925cfa1a50d2fee90bbddf9483c7395ce2412ee540,
          SecpJet.write 0x807a28b4ee4fd7737279a89fde2cb2382cb189753b66c10abf3e0b064e290080),
    .inl ())⟩

theorem live : ElementsLive cmr skel prog :=
  ⟨testEnv cmr, witness, testEnv_wf cmr, rfl, prog_agree witness, by decide +kernel⟩

end Examples.P2MS
