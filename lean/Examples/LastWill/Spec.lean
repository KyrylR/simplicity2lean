import Examples.Common
import Examples.LastWill.Live
import Examples.LastWill.Policy

open Simplicity Simplicity2Lean Examples.Common

namespace Examples.LastWill

section

variable {env : ElementsEnv} {tr : ElementsTrace}

/-- `s2` implements `enforce_relative_distance`, requiring version ≥ 2 and a block-based BIP-68 relative locktime of at least 25,920 blocks. -/
private theorem wp_distance {Q : UVal → ElementsTrace → Prop}
    (next : ∀ tr', RelativeBlockLock 25920 env → Q .unit tr') :
    wp ElementsJet.jetSem env s2 Q (toU_word 4 25920) tr :=
  jet_wp_unit rfl <| wp_le .w32 fun _ version => jet_wp_map fun cur hcur => by
    refine jet_wp_word_unary ?_
    dsimp only [WordJet.eval]
    split; · trivial
    next enabled =>
    split; · trivial
    next blocks =>
    exact wp_le .w16 fun tr' h =>
      next tr' ⟨version, cur, hcur, Nat.lt_of_not_ge enabled, Bool.eq_false_iff.mpr blocks, h⟩

/-- `s9` implements `recursive_covenant`, requiring exactly two outputs where output 0 keeps the spent script hash and output 1 is a fee output. -/
private theorem wp_refresh (wf : env.WF) (signed : SignedBy hotPk env tr) :
    wp ElementsJet.jetSem env s9 (fun _ => Policy env) .unit tr := by
  refine wp_frame SignedBy.mono signed (jet_wp_unit rfl (wp_eq .w32 fun _ _ count => ?_))
  have len : env.cache.tx.outputs.length = 2 := by
    simpa [BitVec.toNat_ofNat, Nat.mod_eq_of_lt wf.counts.2] using congrArg BitVec.toNat count
  have ho := List.eq_getElem_of_length_eq_two _ len
  exact jet_wp_map fun cur hcur =>
    jet_wp_output rfl (List.getElem?_eq_getElem (len.symm ▸ Nat.zero_lt_two)) <|
    wp_eq256 fun _ scripts =>
    jet_wp_output rfl (List.getElem?_eq_getElem (len.symm ▸ Nat.one_lt_two)) <|
    wp_verify_bit (Q := fun _ tr' => SignedBy hotPk env tr' → Policy env tr')
      fun _ _ fee signed' => .inr (.inr ⟨signed', cur, _, _, hcur, ho, scripts.symm, fee⟩)

end

theorem certified : ElementsCertified cmr skel Policy :=
  elements_certified_of_wp skel_cmr fun _ wf _ => fun
    | .inl _ => wp_distance fun _ lock => wp_checksig fun _ signed => .inl ⟨lock, signed⟩
    | .inr (.inl _) => wp_checksig fun _ signed => .inr (.inl signed)
    | .inr (.inr _) => wp_checksig fun _ signed => wp_refresh wf signed
    | .unit | .pair _ _ | .inr .unit | .inr (.pair _ _) => trivial

theorem sound : ElementsSound cmr skel Policy := elements_certified_sound certified

/-- A one-L-BTC test run using `OP_TRUE` as the sample spent and output script.
The hot-key refresh preserves its hash while assigning the full value to fees. -/
def feeDrainEnv : ElementsEnv :=
  sampleRun cmr (SHA256.hashBytes [0x51]) 100_000_000 0 (some 100_000_000)
theorem feeDrainEnv_wf : feeDrainEnv.WF := sampleRun_wf _ _ _ _ _

-- BIP-340 with d = 3 (even y, no negation), zero auxiliary randomness, and feeDrainEnv.sigAllHash.
private def hotWitness : Witness :=
  ⟨.inr (.inr (
    SecpJet.write 0x4f20e364fc3ee0071f95e8b0aafbfd0a4630bd8cdbed151027877d67ddc6bff9,
    SecpJet.write 0xe8dc9a246f43191e6404523ea1859996833b35ad963f8b1e7d6e09e7872448a8
  ))⟩

private theorem hot_eval :
    Simplicity.eval ElementsJet.jetSem feeDrainEnv (prog hotWitness) () = some () := by decide +kernel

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
