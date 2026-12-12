import Examples.LastWill.Live
import Examples.LastWill.Policy
import Examples.Schnorr

open Simplicity Simplicity2Lean Examples.Schnorr CoreJet

namespace Examples.LastWill

private theorem SignedBy.mono {pk : Nat} {env : ElementsEnv} {tr₁ tr₂ : ElementsTrace}
    (sub : tr₁ ⊆ tr₂) (h : SignedBy pk env tr₁) : SignedBy pk env tr₂ :=
  let ⟨r, s, hm, hv⟩ := h; ⟨r, s, sub hm, hv⟩

variable (env : ElementsEnv) {Q : UVal → ElementsTrace → Prop}

private theorem wp_checksig (pk : BitVec 256) (sig : UVal) (tr : ElementsTrace)
    (next : ∀ tr', tr ⊆ tr' → SignedBy pk.toNat env tr' → Q .unit tr') :
    wp ElementsJet.jetSem env n86 Q (.pair (toU_word 8 pk) sig) tr := by
  intro _ _ _ he
  cases Option.some.inj he
  exact wp_verify env pk sig _ fun tr' sub h =>
    next tr' (fun _ hc => sub (List.mem_cons_of_mem _ hc)) h

private theorem wp_distance (tr : ElementsTrace)
    (next : ∀ tr', 2 ≤ env.cache.tx.header.version.toNat →
      (∃ cur, Elements.current env = some cur ∧ cur.base.sequence.toNat < 2 ^ 31 ∧
        cur.base.sequence.getLsbD 22 = false ∧ 25920 ≤ (cur.base.sequence.setWidth 16).toNat) →
      Q .unit tr') :
    wp ElementsJet.jetSem env n57 Q (toU_word 4 25920) tr := by
  intro _ _ _ hv
  cases Option.some.inj hv
  rw [← toU_word_eq]
  refine wp_le env .w32 2 env.cache.tx.header.version _ fun _ _ version => ?_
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
  exact wp_le env .w16 25920 (cur.base.sequence.setWidth 16) _ fun tr' _ h =>
    next tr' version ⟨cur, hcur, Nat.lt_of_not_ge enabled, Bool.eq_false_iff.mpr blocks, h⟩

private theorem wp_refresh (wf : env.WF) {tr : ElementsTrace} (signed : SignedBy hotPk env tr) :
    wp ElementsJet.jetSem env n160 (fun _ => Policy env) .unit tr := by
  intro _ _ _ hn
  cases Option.some.inj hn
  refine wp_eq env .w32 (BitVec.ofNat 32 env.cache.tx.outputs.length) 2 _ fun _ sub₁ count => ?_
  have len : env.cache.tx.outputs.length = 2 := by
    have := congrArg BitVec.toNat count
    rwa [BitVec.toNat_ofNat, Nat.mod_eq_of_lt wf.counts.2] at this
  intro _ _ _ hc
  obtain ⟨cur, hcur, rfl⟩ := Option.map_eq_some_iff.mp hc
  have h₀ := List.getElem?_eq_getElem (l := env.cache.tx.outputs) (i := 0) (by omega)
  have h₁ := List.getElem?_eq_getElem (l := env.cache.tx.outputs) (i := 1) (by omega)
  refine jet_wp_elim (a := ofU32 0) fun _ h => ?_
  change some (Tx.optional (fun o : Elements.Output => ofHash256 o.script)
    env.cache.tx.outputs[0]?) = some _ at h
  rw [h₀] at h
  cases Option.some.inj h
  refine wp_eq256 env cur.base.spentScriptHash env.cache.tx.outputs[0].script _ fun _ sub₂ scripts => ?_
  refine jet_wp_elim (a := ofU32 1) fun _ h => ?_
  change some (Tx.optional (fun o : Elements.Output => ofBit (Elements.isFee o))
    env.cache.tx.outputs[1]?) = some _ at h
  rw [h₁] at h
  cases Option.some.inj h
  exact wp_verify_bit env (Elements.isFee env.cache.tx.outputs[1]) _ (Q := fun _ => Policy env)
    fun _ sub₃ fee =>
      .inr (.inr ⟨signed.mono fun _ hc => sub₃ (List.mem_cons_of_mem _ (sub₂ (List.mem_cons_of_mem _
        (List.mem_cons_of_mem _ (sub₁ (List.mem_cons_of_mem _ hc)))))),
        len, cur, _, _, hcur, h₀, h₁, scripts.symm, fee⟩)

theorem certified : ElementsCertified cmr skel Policy := by
  apply elements_certified_of_wp skel_cmr
  intro env wf _ action
  cases action with
  | inl sig =>
    exact wp_distance env _ fun _ v d => wp_checksig env _ sig _ fun _ _ h => .inl ⟨v, d, h⟩
  | inr other =>
    cases other with
    | inl sig => exact wp_checksig env _ sig _ fun _ _ h => .inr (.inl h)
    | inr sig => exact wp_checksig env _ sig _ fun _ _ h => wp_refresh env wf h
    | _ => trivial
  | _ => trivial

theorem sound (env : ElementsEnv) (t : Term ElementsJet .unit .unit)
    (wf : env.WF) (hs : env.scriptCmr = cmr) (h : Merkle.cmr ElementsJet.jetRoot t = cmr)
    (he : Simplicity.eval ElementsJet.jetSem env t () = some ()) :
    Policy env (evalTrace ElementsJet.jetSem env t () []) ∨ Collision ElementsJet.jetRoot skel t :=
  elements_certified_sound certified env t wf hs h he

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
