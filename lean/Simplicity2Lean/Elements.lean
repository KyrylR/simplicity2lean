import Simplicity2Lean.Certified
import SimplicityCore.Spec.Jets.Elements

open Simplicity

namespace Simplicity2Lean

abbrev ElementsEnv := Simplicity.Elements.Run
def ElementsEnv.scriptCmr (env : ElementsEnv) : Hash256 := env.tap.scriptCmr

/-- The conditions on the spec view of a prepared Elements run. The raw
buffers and fee table are implementation details erased by the view.
Both explicit and confidential amounts are admitted by preparation. -/
structure ElementsEnv.WF (env : ElementsEnv) : Prop where
  inputs : ∀ i ∈ env.cache.tx.inputs, ∃ b p a v r, i = Elements.prepareInput b p a v r
  outputs : ∀ o ∈ env.cache.tx.outputs, ∃ a v n s r p, o = Elements.prepareOutput a v n s r p
  counts : env.cache.tx.inputs.length < 2 ^ 32 ∧ env.cache.tx.outputs.length < 2 ^ 32
  hashes : env.cache = Elements.prepareCache env.cache.tx
  current : env.ix.toNat < env.cache.tx.inputs.length
  path : env.tap.path.length ≤ 128
  computed : env = Elements.run env.cache env.tap env.genesis env.ix

-- Enumerate the two upstream tables once. The membership proof links
-- each row to the dependent entry used by the Elements semantics.
private def roots : List Hash256 :=
  ElementsJet.inherited.map (fun row => .ofBitVec row.2) ++
  ElementsJet.extensions.map (fun row => .ofBitVec row.root)

private def root (i : Fin ElementsJet.count) : Hash256 :=
  .ofBitVec (ElementsJet.entry i.val i.isLt).root

set_option maxRecDepth 2048 in
private theorem root_mem (i : Fin ElementsJet.count) : (root i, i.val) ∈ roots.zipIdx := by
  have n : (ElementsJet.inherited.map fun r => Hash256.ofBitVec r.2).length = CoreJet.count :=
    (List.length_map _).trans (by decide +kernel)
  rw [List.mk_mem_zipIdx_iff_getElem?, roots, root, ElementsJet.entry]
  cases Nat.decLt i.val CoreJet.count with
  | isTrue h =>
    rw [List.getElem?_append_left (n ▸ h), List.getElem?_map, List.getElem?_eq_getElem h]; rfl
  | isFalse h =>
    rw [List.getElem?_append_right (n ▸ Nat.le_of_not_lt h), n, List.getElem?_map,
      List.getElem?_eq_getElem]; rfl

-- The first word modulo 13350 separates these 471 roots. Pack the inverse
-- into nine-bit slots. Only the checked left inverse below matters for soundness.
private def offset (h : Hash256) : Nat := h.w0.toNat % 13350 * 9

private def rootTable : Nat :=
  roots.zipIdx.foldl (fun acc (r, i) => acc ||| (i <<< offset r)) 0

private def inverse (h : Hash256) : Nat := (rootTable >>> offset h) &&& (2 ^ 9 - 1)

private abbrev ValidRoot (r : Hash256) (j : Nat) : Prop :=
  inverse r = j ∧ r ≠ Merkle.cmrUnit ∧ r ≠ Merkle.cmrIden ∧ r ≠ Merkle.cmrWitness

private theorem check_roots (i : Fin ElementsJet.count) : ValidRoot (root i) i.val := by
  have h : roots.zipIdx.all (fun p => decide (ValidRoot p.1 p.2)) = true := by decide +kernel
  have good := List.all_eq_true.mp h _ (root_mem i)
  exact of_decide_eq_true good

theorem elementsJet_injective : JetInjective ElementsJet.jetRoot where
  inj j₁ j₂ e := by
    let pack (i : Fin ElementsJet.count) : Σ A B, ElementsJet A B :=
      let r := ElementsJet.entry i.val i.isLt; ⟨r.src, r.tgt, r.jet⟩
    let i₁ : Fin ElementsJet.count := ⟨j₁.id, j₁.id_lt⟩
    let i₂ : Fin ElementsJet.count := ⟨j₂.id, j₂.id_lt⟩
    have h : i₁ = i₂ :=
      Fin.ext ((check_roots i₁).1 ▸ (check_roots i₂).1 ▸ congrArg inverse e)
    exact (ElementsJet.entry_jet j₁).symm.trans
      ((congrArg pack h).trans (ElementsJet.entry_jet j₂))
  disjoint j := (check_roots ⟨j.id, j.id_lt⟩).2

abbrev ElementsTrace := List (JetCall ElementsJet)

/-- A valid BIP-340 signature by `pk` over `env.sigAllHash` was verified during execution. -/
def SignedBy (pk : Nat) (env : ElementsEnv) (tr : ElementsTrace) : Prop :=
  ∃ r s, ⟨.core (.curve .bip0340Verify),
    ((SecpJet.write pk, CoreJet.ofHash256 env.sigAllHash), r, s), ()⟩ ∈ tr ∧
    Secp.bip0340Verify pk env.sigAllHash.toBitVec.toNat (SecpJet.read r) (SecpJet.read s) = true

theorem SignedBy.mono {pk : Nat} {env : ElementsEnv} {tr₁ tr₂ : ElementsTrace}
    (sub : tr₁ ⊆ tr₂) : SignedBy pk env tr₁ → SignedBy pk env tr₂ := by
  rintro ⟨r, s, hm, hv⟩; exact ⟨r, s, sub hm, hv⟩

abbrev ElementsCertified (H : Hash256) (k : Skel ElementsJet)
    (P : ElementsEnv → ElementsTrace → Prop) : Prop :=
  Certified ElementsJet.jetSem H k
    (fun (env : ElementsEnv) tr => env.WF → env.scriptCmr = H → P env tr)

abbrev ElementsSound (H : Hash256) (k : Skel ElementsJet)
    (P : ElementsEnv → ElementsTrace → Prop) : Prop :=
  ∀ (env : ElementsEnv) (t : Term ElementsJet .unit .unit),
    env.WF → env.scriptCmr = H → Merkle.cmr ElementsJet.jetRoot t = H →
    eval ElementsJet.jetSem env t () = some () →
    P env (evalTrace ElementsJet.jetSem env t () []) ∨ Collision ElementsJet.jetRoot k t

abbrev ElementsLive {W : Type} (H : Hash256) (k : Skel ElementsJet)
    (prog : W → Term ElementsJet .unit .unit) : Prop :=
  ∃ (env : ElementsEnv) (w : W), env.WF ∧ env.scriptCmr = H ∧
    Agree ElementsJet.jetRoot k (prog w) ∧
    eval ElementsJet.jetSem env (prog w) () = some ()

variable {H : Hash256} {k : Skel ElementsJet} {P : ElementsEnv → ElementsTrace → Prop}

theorem elements_certified_of_wp (h : k.cmr ElementsJet.jetRoot = H)
    (hw : ∀ env : ElementsEnv, env.WF → env.scriptCmr = H →
      wp ElementsJet.jetSem env k (fun _ tr => P env tr) .unit []) : ElementsCertified H k P :=
  ⟨h, fun env _ ha he wf hc => bridge (Q := fun _ tr => P env tr) ha he (hw env wf hc)⟩

theorem elements_certified_sound (hc : ElementsCertified H k P) : ElementsSound H k P :=
  fun env t wf hs h he => (certified_sound elementsJet_injective hc env t h he).imp_left (· wf hs)

-- Lean generates equation lemmas on first use. Request them here so they stay in this module.
private theorem eqns_owned : True :=
  let _ := @ElementsEnv.eq_1; let _ := @ElementsEnv.eq_def
  let _ := @ElementsEnv.scriptCmr.eq_1; let _ := @ElementsEnv.scriptCmr.eq_def
  let _ := @ElementsTrace.eq_1; let _ := @ElementsTrace.eq_def
  let _ := @SignedBy.eq_1; let _ := @SignedBy.eq_def
  let _ := @ElementsCertified.eq_1; let _ := @ElementsCertified.eq_def
  let _ := @ElementsSound.eq_1; let _ := @ElementsSound.eq_def
  let _ := @ElementsLive.eq_1; let _ := @ElementsLive.eq_def
  trivial

end Simplicity2Lean
