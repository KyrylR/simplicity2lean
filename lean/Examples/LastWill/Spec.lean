import Examples.LastWill.Skel
import Examples.LastWill.Live
import Examples.LastWill.Policy
import Examples.Schnorr

open Simplicity Simplicity2Lean Examples.Schnorr CoreJet

namespace Examples.LastWill

variable (env : ElementsEnv) {Q : UVal → Prop}

private theorem wp_checksig (pk : BitVec 256) (sig : UVal)
    (next : SignedBy pk.toNat env → Q .unit) :
    wp ElementsJet.jetSem env n86 Q (.pair (toU_word 8 pk) sig) := by
  intro _ _ _ he
  cases Option.some.inj he
  exact wp_verify env pk sig next

private theorem wp_assert {A : Ty} (j : CoreJet A (.word 0)) (a : A.Sem) (b : Bool)
    (h : j.eval a = some (ofBit b)) (next : b = true → Q .unit) :
    wp ElementsJet.jetSem env (.comp (.jet (.core j)) n19) Q (toU a) := by
  apply jet_wp_elim
  intro _ he
  cases Option.some.inj (h.symm.trans he)
  intro c _ hc hv
  cases toU_inj hc
  cases b
  · cases hv
  · exact next rfl

private theorem wp_distance (next : 2 ≤ env.cache.tx.header.version.toNat →
    (∃ cur, Elements.current env = some cur ∧ cur.base.sequence.toNat < 2 ^ 31 ∧
      cur.base.sequence.getLsbD 22 = false ∧ 25920 ≤ (cur.base.sequence.setWidth 16).toNat) →
    Q .unit) :
    wp ElementsJet.jetSem env n57 Q (toU_word 4 25920) := by
  intro _ _ _ hv
  cases Option.some.inj hv
  rw [← toU_word_eq]
  refine wp_assert env (.scalar (.le .w32)) (ofU32 2, ofU32 env.cache.tx.header.version)
    (decide (2 ≤ env.cache.tx.header.version.toNat)) ?_ ?_
  · change some (ofBit (decide ((BitWidth.w32.read _).toNat ≤ (BitWidth.w32.read _).toNat))) = _
    simp only [BitWidth.read, ofU32, BitWidth.exp, Bijection.right_inv]
    rfl
  intro version _ _ _ hc
  change (Elements.current env).map (fun cur => ofU32 cur.base.sequence) = some _ at hc
  obtain ⟨cur, hcur, rfl⟩ := Option.map_eq_some_iff.mp hc
  apply jet_wp_elim
  intro _ he
  change some (WordJet.parseSequence.eval false (BitWidth.w32.read (ofU32 cur.base.sequence),
    _, _, _)) = _ at he
  simp only [WordJet.eval, BitWidth.read, BitWidth.exp, ofU32, Bijection.right_inv] at he
  split at he
  · cases Option.some.inj he; trivial
  rename_i enabled
  split at he
  · cases Option.some.inj he; trivial
  rename_i blocks
  cases Option.some.inj he
  refine wp_assert env (.scalar (.le .w16)) (BitWidth.w16.write 25920,
    BitWidth.w16.write (cur.base.sequence.setWidth 16))
    (decide (25920 ≤ (cur.base.sequence.setWidth 16).toNat)) ?_ ?_
  · change some (ofBit (decide ((BitWidth.w16.read _).toNat ≤ (BitWidth.w16.read _).toNat))) = _
    simp only [BitWidth.read, BitWidth.write, Bijection.right_inv]
    rfl
  exact fun h => next (of_decide_eq_true version)
    ⟨cur, hcur, Nat.lt_of_not_ge enabled, Bool.eq_false_iff.mpr blocks, of_decide_eq_true h⟩

private theorem wp_refresh (wf : env.WF) (signed : SignedBy hotPk env) :
    wp ElementsJet.jetSem env n160 (fun _ => Policy env) .unit := by
  intro _ _ _ hn
  cases Option.some.inj hn
  refine wp_assert env (.scalar (.eq .w32))
    (ofU32 (BitVec.ofNat 32 env.cache.tx.outputs.length), ofU32 2)
    (BitVec.ofNat 32 env.cache.tx.outputs.length == 2) ?_ ?_
  · change some (ofBit (BitWidth.w32.read _ == BitWidth.w32.read _)) = _
    simp only [BitWidth.read, ofU32, BitWidth.exp, Bijection.right_inv]
    rfl
  intro count _ _ _ hc
  have len := congrArg BitVec.toNat (eq_of_beq count)
  rw [BitVec.toNat_ofNat, Nat.mod_eq_of_lt wf.counts.2] at len
  change env.cache.tx.outputs.length = 2 at len
  change (Elements.current env).map (fun cur => ofHash256 cur.base.spentScriptHash) = some _ at hc
  obtain ⟨cur, hcur, rfl⟩ := Option.map_eq_some_iff.mp hc
  have h₀ := List.getElem?_eq_getElem (l := env.cache.tx.outputs) (i := 0) (by omega)
  have h₁ := List.getElem?_eq_getElem (l := env.cache.tx.outputs) (i := 1) (by omega)
  refine jet_wp_elim (a := ofU32 0) ?_
  intro _ h
  change some (Tx.optional (fun o : Elements.Output => ofHash256 o.script)
    env.cache.tx.outputs[0]?) = some _ at h
  rw [h₀] at h
  cases Option.some.inj h
  refine wp_assert env .eq256 (ofHash256 cur.base.spentScriptHash,
    ofHash256 env.cache.tx.outputs[0].script)
    (decide (cur.base.spentScriptHash = env.cache.tx.outputs[0].script)) ?_ ?_
  · simp only [CoreJet.eval, toHash256, ofHash256, Bijection.right_inv, Hash256.ofBitVec_toBitVec]
  intro scripts
  refine jet_wp_elim (a := ofU32 1) ?_
  intro _ h
  change some (Tx.optional (fun o : Elements.Output => ofBit (Elements.isFee o))
    env.cache.tx.outputs[1]?) = some _ at h
  rw [h₁] at h
  cases Option.some.inj h
  -- The unwrap feeds the fee bit straight into verify.
  intro bit _ hb hv
  cases toU_inj hb
  change CoreJet.verify.eval (ofBit (Elements.isFee env.cache.tx.outputs[1])) = some _ at hv
  cases fee : Elements.isFee env.cache.tx.outputs[1] with
  | false => rw [fee] at hv; cases hv
  | true =>
    exact .inr (.inr
      ⟨signed, len, cur, _, _, hcur, h₀, h₁, (of_decide_eq_true scripts).symm, fee⟩)

theorem certified : ElementsCertified cmr skel Policy := by
  apply elements_certified_of_wp skel_cmr
  intro env wf _ action
  cases action with
  | inl sig =>
    refine wp_distance env (fun v d => ?_)
    exact wp_checksig env _ sig (fun h => .inl ⟨v, d, h⟩)
  | inr other =>
    cases other with
    | inl sig => exact wp_checksig env _ sig (fun h => .inr (.inl h))
    | inr sig => exact wp_checksig env _ sig (wp_refresh env wf)
    | _ => trivial
  | _ => trivial

theorem sound (env : ElementsEnv) (t : Term ElementsJet .unit .unit)
    (wf : env.WF) (hs : env.scriptCmr = cmr) (h : Merkle.cmr ElementsJet.jetRoot t = cmr)
    (he : Simplicity.eval ElementsJet.jetSem env t () = some ()) :
    Policy env ∨ Collision ElementsJet.jetRoot skel t :=
  elements_certified_sound certified env t wf hs h he

/-- One L-BTC under the covenant script `OP_TRUE`. The refresh keeps the
script in output 0 but moves the entire value into the explicit fee output. -/
def feeDrainEnv : ElementsEnv :=
  let i := Elements.prepareInput ⟨.zero, 0, 0xffffffff, .zero, none, SHA256.hashBytes [0x51]⟩
    none (.explicit Elements.lbtcAsset) (.explicit 100_000_000)
    ⟨.zero, .zero, .absent, .absent, [], []⟩
  let o₀ := Elements.prepareOutput (.explicit Elements.lbtcAsset) (.explicit 0) .absent
    [0x51] [] []
  let o₁ := Elements.prepareOutput (.explicit Elements.lbtcAsset) (.explicit 100_000_000) .absent
    [] [] []
  Elements.run (Elements.prepareCache ⟨⟨2, 0, .zero⟩, [i], [o₀, o₁]⟩)
    ⟨0xbe, .ofBitVec (BitVec.ofNat 256 Secp.G.1), cmr, []⟩ .zero 0

theorem feeDrainEnv_wf : feeDrainEnv.WF where
  inputs := by
    intro i hi
    cases List.mem_singleton.mp hi
    exact ⟨_, _, _, _, _, rfl⟩
  outputs := by
    intro o ho
    rcases List.mem_cons.mp ho with rfl | ho
    · exact ⟨_, _, _, _, _, _, rfl⟩
    cases List.mem_singleton.mp ho
    exact ⟨_, _, _, _, _, _, rfl⟩
  counts := by change 1 < 2^32 ∧ 2 < 2^32; decide +kernel
  hashes := rfl
  current := Nat.zero_lt_one
  path := Nat.zero_le _
  computed := rfl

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
