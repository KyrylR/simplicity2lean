import Examples.P2MS.Skel
import Examples.P2MS.Live
import Examples.P2MS.Policy
import Examples.Schnorr

open Simplicity Simplicity2Lean Examples.Schnorr

namespace Examples.P2MS

private theorem read_byte {x : (Ty.word 3).Sem} {n : BitVec 8}
    (h : toU x = toU_word 3 n) : BitWidth.w8.read x = n := by
  rw [← toU_word_eq] at h
  rw [toU_inj h]
  exact (Ty.wordEquiv 3).right_inv n

-- Node 88 implements checksig_add. Only a verified signature can raise the counter.
private theorem wp_add (env : ElementsEnv) (count : BitVec 8) (pk : BitVec 256)
    (opt : UVal) {Q : UVal → Prop}
    (skip : Q (toU_word 3 count))
    (inc : SignedBy pk.toNat env → Q (toU_word 3 (count + 1))) :
    wp ElementsJet.jetSem env n88 Q
      (.pair (toU_word 3 count) (.pair (toU_word 8 pk) opt)) := by
  cases opt with
  | inl => exact skip
  | inr sig =>
    intro _ _ _ he
    cases Option.some.inj he
    refine wp_verify env pk sig ?_
    intro signed a b e h
    change some (WordJet.sum .w8 false (BitWidth.w8.read a) 1) = some b at h
    rw [read_byte e] at h
    cases Option.some.inj h
    -- The carry assertion can only reject the result.
    repeat intro
    change Q (toU ((Ty.wordEquiv 3).invFun (count + 1 + 0#8)))
    rw [BitVec.add_zero (count + 1), toU_word_eq]
    exact inc signed
  | _ => trivial

-- Node 139 checks the final counter with eq_8 followed by verify.
private theorem wp_threshold (env : ElementsEnv) (count : BitVec 8) (rest : UVal) {P : Prop}
    (ok : count = 2 → P) :
    wp ElementsJet.jetSem env n139 (fun _ => P) (.pair (toU_word 3 count) rest) := by
  rintro ⟨a, b⟩ bit h he
  obtain ⟨ha, hb⟩ := UVal.pair.inj h
  change some (CoreJet.ofBit (BitWidth.w8.read a == BitWidth.w8.read b)) = some bit at he
  rw [read_byte ha, read_byte hb] at he
  cases Option.some.inj he
  intro c _ hc hv
  cases toU_inj hc
  cases e : count == 2 with
  | false => erw [e] at hv; cases hv
  | true => exact ok (eq_of_beq e)

theorem certified : ElementsCertified cmr skel Policy := by
  apply elements_certified_of_wp skel_cmr
  intro env _ _ sigs
  cases sigs with
  | pair s₁ tail =>
    refine wp_add env 0 _ s₁ ?_ (fun h₁ => ?_)
    all_goals cases tail <;> try trivial
    all_goals
      rename_i s₂ s₃
      refine wp_add env _ _ s₂ ?_ (fun h₂ => ?_) <;>
        refine wp_add env _ _ s₃ ?_ (fun h₃ => ?_) <;>
        refine wp_threshold env _ _ (P := Policy env) ?_
    -- Five of the eight presence patterns fail the threshold.
    all_goals intro h; try exact absurd h (by decide +kernel)
    · exact .inr (.inr ⟨h₂, h₃⟩)
    · exact .inr (.inl ⟨h₁, h₃⟩)
    · exact .inl ⟨h₁, h₂⟩
  | _ => trivial

theorem sound (env : ElementsEnv) (t : Term ElementsJet .unit .unit)
    (wf : env.WF) (hs : env.scriptCmr = cmr) (h : Merkle.cmr ElementsJet.jetRoot t = cmr)
    (he : eval ElementsJet.jetSem env t () = some ()) :
    Policy env ∨ Collision ElementsJet.jetRoot skel t :=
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
