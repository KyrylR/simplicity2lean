import Examples.Common
import Examples.LastWill.Live
import Examples.LastWill.Policy

open Simplicity Simplicity2Lean Examples.Common

namespace Examples.LastWill

theorem certified : ElementsCertified cmr skel Policy :=
  elements_certified_of_wp skel_cmr fun env wf _ => fun
    -- Inheritance requires a relative lock of at least 25,920 blocks.
    | .inl _ => jet_wp_unit rfl <| wp_le .w32 fun _ version => jet_wp_map fun cur hcur => by
      refine jet_wp_word_unary ?_
      dsimp only [WordJet.eval]

      split
      · trivial
      next enabled =>

      split
      · trivial
      next blocks =>

      exact wp_le .w16 fun _ distance => jet_wp_unit rfl <| jet_signed fun _ signed =>
        .inl ⟨⟨version, cur, hcur, Nat.lt_of_not_ge enabled, Bool.eq_false_iff.mpr blocks, distance⟩,
          signed _⟩

    -- A cold-key signature suffices on its own.
    | .inr (.inl _) => jet_wp_unit rfl <| jet_signed fun _ signed => .inr (.inl (signed _))

    -- The hot key requires exactly two outputs, one preserving the spent script hash and one for fees.
    | .inr (.inr _) => jet_wp_unit rfl <| jet_signed fun _ signed => by
      refine wp_frame (k := .comp _ _) SignedBy.mono (signed _) <|
        jet_wp_unit rfl <| wp_eq .w32 fun _ _ count => ?_

      have len : env.cache.tx.outputs.length = 2 :=
        (Nat.mod_eq_of_lt wf.counts.2).symm.trans (congrArg BitVec.toNat count)
      have outputs := List.eq_getElem_of_length_eq_two _ len

      exact jet_wp_map fun cur hcur =>
        jet_lookup rfl (List.getElem?_eq_getElem (len.symm ▸ Nat.zero_lt_two)) <|
        wp_eq256 fun _ scripts =>
        jet_lookup rfl (List.getElem?_eq_getElem (len.symm ▸ Nat.one_lt_two)) <|
        wp_verify_bit (Q := fun _ tr => SignedBy hotPk env tr → Policy env tr)
          fun _ _ fee signed' => .inr (.inr ⟨signed', cur, _, _, hcur, outputs, scripts.symm, fee⟩)

    | .unit | .pair _ _ | .inr .unit | .inr (.pair _ _) => trivial

theorem sound : ElementsSound cmr skel Policy := elements_certified_sound certified

/-- The hot key preserves the spent `OP_TRUE` script hash while assigning the full 1 L-BTC balance to fees. -/
def feeDrainEnv : ElementsEnv :=
  sampleRun cmr (SHA256.hashBytes [0x51]) 100_000_000 0 (some 100_000_000)

theorem feeDrainEnv_wf : feeDrainEnv.WF := sampleRun_wf _ _ _ _ _

private def hotWitness : Witness := ⟨.inr (.inr (testSig feeDrainEnv .three))⟩

private theorem hot_eval :
    Simplicity.eval ElementsJet.jetSem feeDrainEnv (prog hotWitness) () = some () := by decide +kernel

theorem not_certified_nonzero_output : ¬ ElementsCertified cmr skel
    (fun env _ => env.cache.tx.outputs[0]?.map Elements.Output.amount ≠ some (.explicit 0)) :=
  fun h => h.2 feeDrainEnv _ (prog_agree hotWitness) hot_eval feeDrainEnv_wf rfl rfl

/-- The hot key alone can burn the whole covenant balance as fee while the covenant output carries 0 sats because `recursive_covenant()` never compares amounts. -/
theorem hot_key_fee_drain_live :
    ∃ (env : ElementsEnv) (cur : Elements.Input) (out0 out1 : Elements.Output) (w : Witness),
      env.WF ∧ env.scriptCmr = cmr ∧
      Elements.current env = some cur ∧ cur.amount = .explicit 100_000_000 ∧
      env.cache.tx.outputs = [out0, out1] ∧
      out0.script = cur.base.spentScriptHash ∧ out0.amount = .explicit 0 ∧
      Elements.isFee out1 = true ∧ out1.amount = .explicit 100_000_000 ∧
      Agree ElementsJet.jetRoot skel (prog w) ∧
      Simplicity.eval ElementsJet.jetSem env (prog w) () = some () :=
  ⟨feeDrainEnv, _, _, _, hotWitness, feeDrainEnv_wf,
    rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, prog_agree hotWitness, hot_eval⟩

theorem live : ElementsLive cmr skel prog :=
  ⟨feeDrainEnv, hotWitness, feeDrainEnv_wf, rfl, prog_agree hotWitness, hot_eval⟩

end Examples.LastWill
