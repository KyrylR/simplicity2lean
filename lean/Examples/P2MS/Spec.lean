import Examples.P2MS.Live
import Examples.P2MS.Policy
import Examples.Schnorr

open Simplicity Simplicity2Lean Examples.Schnorr

namespace Examples.P2MS

private theorem SignedBy.mono {pk : Nat} {env : ElementsEnv} {tr₁ tr₂ : ElementsTrace}
    (sub : tr₁ ⊆ tr₂) (h : SignedBy pk env tr₁) : SignedBy pk env tr₂ :=
  let ⟨r, s, hm, hv⟩ := h; ⟨r, s, sub hm, hv⟩

-- Node 88 implements checksig_add. Only a verified signature can raise the counter.
private theorem wp_add (env : ElementsEnv) (count : BitVec 8) (pk : BitVec 256)
    (opt : UVal) (tr : ElementsTrace) {Q : UVal → ElementsTrace → Prop}
    (skip : Q (toU_word 3 count) tr)
    (inc : ∀ tr', tr ⊆ tr' → SignedBy pk.toNat env tr' → Q (toU_word 3 (count + 1)) tr') :
    wp ElementsJet.jetSem env n88 Q
      (.pair (toU_word 3 count) (.pair (toU_word 8 pk) opt)) tr := by
  cases opt with
  | inl => exact skip
  | inr sig =>
    intro _ _ _ he
    cases Option.some.inj he
    refine wp_verify env pk sig _
      (Q := fun _ => wp ElementsJet.jetSem env n84 (fun b => wp ElementsJet.jetSem env n82 Q (.pair .unit b))
        (.pair sig (.pair (toU_word 3 count) (.pair (toU_word 8 pk) (.inr sig)))))
      fun tr₁ sub₁ signed => ?_
    intro a b e h
    rw [← toU_word_eq] at e
    cases toU_inj e
    change some (WordJet.sum .w8 false (BitWidth.w8.read (BitWidth.w8.write count)) 1) = some b at h
    simp only [BitWidth.read, BitWidth.write, Bijection.right_inv] at h
    cases Option.some.inj h
    -- The carry assertion can only reject the result.
    repeat intro
    change Q (toU ((Ty.wordEquiv 3).invFun (count + 1 + 0#8))) _
    rw [BitVec.add_zero, toU_word_eq]
    exact inc _
      (fun _ hm => List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _
        (sub₁ (List.mem_cons_of_mem _ hm)))))
      (SignedBy.mono (fun _ hm =>
        List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ hm))) signed)
  | _ => trivial

-- Node 139 checks the final counter with eq_8 followed by verify.
private theorem wp_threshold (env : ElementsEnv) (count : BitVec 8) (rest : UVal) (tr : ElementsTrace)
    {P : ElementsTrace → Prop} (ok : ∀ tr', tr ⊆ tr' → count = 2 → P tr') :
    wp ElementsJet.jetSem env n139 (fun _ => P) (.pair (toU_word 3 count) rest) tr := by
  rw [← toU_word_eq]
  exact wp_eq env .w8 count 2 tr ok

theorem certified : ElementsCertified cmr skel Policy := by
  apply elements_certified_of_wp skel_cmr
  intro env _ _ sigs
  cases sigs with
  | pair s₁ tail =>
    refine wp_add env 0 _ s₁ _ ?_ (fun _ _ h₁ => ?_)
    all_goals cases tail <;> try trivial
    all_goals
      rename_i s₂ s₃
      refine wp_add env _ _ s₂ _ ?_ (fun _ sub₂ h₂ => ?_) <;>
        refine wp_add env _ _ s₃ _ ?_ (fun _ sub₃ h₃ => ?_) <;>
        refine wp_threshold env _ _ _ (P := Policy env) ?_
    -- Five of the eight presence patterns fail the threshold.
    all_goals intro _ sub₄ h; try exact absurd h (by decide +kernel)
    · exact .inr (.inr ⟨h₂.mono (fun _ hc => sub₄ (sub₃ hc)), h₃.mono sub₄⟩)
    · exact .inr (.inl ⟨h₁.mono (fun _ hc => sub₄ (sub₃ hc)), h₃.mono sub₄⟩)
    · exact .inl ⟨h₁.mono (fun _ hc => sub₄ (sub₂ hc)), h₂.mono sub₄⟩
  | _ => trivial

theorem sound (env : ElementsEnv) (t : Term ElementsJet .unit .unit)
    (wf : env.WF) (hs : env.scriptCmr = cmr) (h : Merkle.cmr ElementsJet.jetRoot t = cmr)
    (he : eval ElementsJet.jetSem env t () = some ()) :
    Policy env (evalTrace ElementsJet.jetSem env t () []) ∨ Collision ElementsJet.jetRoot skel t :=
  elements_certified_sound certified env t wf hs h he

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
