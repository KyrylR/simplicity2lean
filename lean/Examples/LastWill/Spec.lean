import Examples.Common
import Examples.LastWill.Live
import Examples.LastWill.Policy

open Simplicity Simplicity2Lean Examples.Common CoreJet

namespace Examples.LastWill

variable (env : ElementsEnv) {Q : UVal → ElementsTrace → Prop}

/-- `s3` implements `enforce_relative_distance`: version ≥ 2 and a block-based
BIP-68 relative locktime of at least 25920 blocks. -/
private theorem wp_distance (tr : ElementsTrace)
    (next : ∀ tr', RelativeBlockLock 25920 env → Q .unit tr') :
    wp ElementsJet.jetSem env s3 Q (toU_word 4 25920) tr := by
  intro _ _ _ hv
  cases Option.some.inj hv
  rw [toU_ofU32]
  refine wp_le env .w32 2 env.cache.tx.header.version _ fun _ version => ?_
  intro _ _ _ hc
  obtain ⟨cur, hcur, rfl⟩ := Option.map_eq_some_iff.mp hc
  refine jet_wp_elim fun _ he => ?_
  change some (WordJet.parseSequence.eval false (BitWidth.w32.read (ofU32 cur.base.sequence), _, _, _)) = _ at he
  simp only [WordJet.eval, BitWidth.read, BitWidth.exp, ofU32, Bijection.right_inv] at he
  split at he
  · cases Option.some.inj he; trivial
  rename_i enabled
  split at he
  · cases Option.some.inj he; trivial
  rename_i blocks
  cases Option.some.inj he
  change wp ElementsJet.jetSem env (.comp (.jet (.core (.scalar (.le .w16)))) (.jet (.core .verify))) _
    (.pair (toU_word 4 25920) (toU (BitWidth.w16.write (cur.base.sequence.setWidth 16)))) _
  rw [toU_write]
  exact wp_le env .w16 25920 (cur.base.sequence.setWidth 16) _ fun tr' h =>
    next tr' ⟨version, cur, hcur, Nat.lt_of_not_ge enabled, Bool.eq_false_iff.mpr blocks, h⟩

/-- `s14` implements `recursive_covenant`: exactly two outputs, where output 0
keeps the spent script hash and output 1 is a fee output. -/
private theorem wp_refresh (wf : env.WF) {tr : ElementsTrace} (signed : SignedBy hotPk env tr) :
    wp ElementsJet.jetSem env s14 (fun _ => Policy env) .unit tr := by
  refine wp_frame SignedBy.mono signed ?_
  intro _ _ _ hn
  cases Option.some.inj hn
  rw [toU_ofU32]
  refine wp_eq env .w32 (BitVec.ofNat 32 env.cache.tx.outputs.length) 2 _ fun _ count => ?_
  have len : env.cache.tx.outputs.length = 2 := by
    have := congrArg BitVec.toNat count
    rwa [BitVec.toNat_ofNat, Nat.mod_eq_of_lt wf.counts.2] at this
  rcases ho : env.cache.tx.outputs with _ | ⟨out0, _ | ⟨out1, _ | _⟩⟩
  · simp [ho] at len
  · simp [ho] at len
  · intro _ _ _ hc
    obtain ⟨cur, hcur, rfl⟩ := Option.map_eq_some_iff.mp hc
    refine jet_wp_elim (a := ofU32 0) fun _ h => ?_
    change some (Tx.optional (fun o : Elements.Output => ofHash256 o.script)
      env.cache.tx.outputs[0]?) = some _ at h
    rw [ho] at h
    cases Option.some.inj h
    refine wp_eq256 env cur.base.spentScriptHash out0.script _ fun _ scripts => ?_
    refine jet_wp_elim (a := ofU32 1) fun _ h => ?_
    change some (Tx.optional (fun o : Elements.Output => ofBit (Elements.isFee o))
      env.cache.tx.outputs[1]?) = some _ at h
    rw [ho] at h
    cases Option.some.inj h
    exact wp_verify_bit env (Elements.isFee out1) _
      (Q := fun _ tr' => SignedBy hotPk env tr' → Policy env tr')
      fun _ fee signed' => .inr (.inr ⟨signed', cur, out0, out1, hcur, ho, scripts.symm, fee⟩)
  · simp [ho] at len

theorem certified : ElementsCertified cmr skel Policy := by
  apply elements_certified_of_wp skel_cmr
  intro env wf _ action
  cases action with
  | inl sig =>
    exact wp_distance env _ fun _ lock => wp_checksig env _ sig _ fun _ signed => .inl ⟨lock, signed⟩
  | inr other =>
    cases other with
    | inl sig => exact wp_checksig env _ sig _ fun _ signed => .inr (.inl signed)
    | inr sig => exact wp_checksig env _ sig _ fun _ signed => wp_refresh env wf signed
    | _ => trivial
  | _ => trivial

theorem sound : ElementsSound cmr skel Policy :=
  elements_certified_sound certified

/-- One L-BTC under the covenant script `OP_TRUE`. The refresh keeps the
script in output 0 but moves the entire value into the explicit fee output. -/
def feeDrainEnv : ElementsEnv :=
  sampleRun cmr (SHA256.hashBytes [0x51]) 100_000_000 0 (some 100_000_000)

theorem feeDrainEnv_wf : feeDrainEnv.WF :=
  sampleRun_wf cmr (SHA256.hashBytes [0x51]) 100_000_000 0 (some 100_000_000)

-- BIP-340 with d = 3 (even y, so no negation), zero auxiliary randomness
-- and feeDrainEnv.sigAllHash.
private def hotWitness : Witness :=
  ⟨.inr (.inr
    (SecpJet.write 0x4f20e364fc3ee0071f95e8b0aafbfd0a4630bd8cdbed151027877d67ddc6bff9,
     SecpJet.write 0xe8dc9a246f43191e6404523ea1859996833b35ad963f8b1e7d6e09e7872448a8))⟩

/-- `recursive_covenant()` never compares amounts: the hot key alone can burn
the whole covenant balance as fee while the covenant output carries 0 sats. -/
theorem hot_key_fee_drain_live :
    ∃ (env : ElementsEnv) (cur : Elements.Input) (out0 out1 : Elements.Output) (w : Witness),
      env.WF ∧ env.scriptCmr = cmr ∧
      Elements.current env = some cur ∧ cur.amount = .explicit 100_000_000 ∧
      env.cache.tx.outputs = [out0, out1] ∧
      out0.script = cur.base.spentScriptHash ∧ out0.amount = .explicit 0 ∧
      Elements.isFee out1 = true ∧ out1.amount = .explicit 100_000_000 ∧
      Agree ElementsJet.jetRoot skel (prog w) ∧
      Simplicity.eval ElementsJet.jetSem env (prog w) () = some () :=
  ⟨feeDrainEnv, _, _, _, hotWitness, feeDrainEnv_wf, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl,
    prog_agree hotWitness, by decide +kernel⟩

theorem live : ElementsLive cmr skel prog :=
  let ⟨env, _, _, _, w, wf, hs, _, _, _, _, _, _, _, ha, he⟩ := hot_key_fee_drain_live
  ⟨env, w, wf, hs, ha, he⟩

end Examples.LastWill
