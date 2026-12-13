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
  counts : env.cache.tx.inputs.length < 2^32 ∧ env.cache.tx.outputs.length < 2^32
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
  have len : roots.length = ElementsJet.count := by decide +kernel
  refine List.mem_iff_getElem.mpr ⟨i.val, by rw [List.length_zipIdx, len]; exact i.isLt, ?_⟩
  rw [List.getElem_zipIdx, Nat.zero_add]
  unfold roots root ElementsJet.entry
  have n : ElementsJet.inherited.length = CoreJet.count := by decide +kernel
  cases Nat.decLt i.val CoreJet.count with
  | isTrue h =>
    rw [List.getElem_append_left (by rw [List.length_map, n]; exact h), List.getElem_map]
    rfl
  | isFalse h =>
    rw [List.getElem_append_right (by rw [List.length_map, n]; exact Nat.le_of_not_lt h),
        List.getElem_map]
    simp only [List.length_map, n]
    rfl

-- The first word modulo 13350 separates these 471 roots. Pack the inverse
-- into nine-bit slots. Only the checked left inverse below matters for soundness.
private def offset (h : Hash256) : Nat := h.w0.toNat % 13350 * 9

private def rootTable : Nat :=
  roots.zipIdx.foldl (fun acc (r, i) => acc ||| (i <<< offset r)) 0

private def inverse (h : Hash256) : Nat :=
  (rootTable >>> offset h) &&& (2 ^ 9 - 1)

private theorem check_roots (i : Fin ElementsJet.count) :
    inverse (root i) = i.val ∧ root i ≠ Merkle.cmrUnit ∧
    root i ≠ Merkle.cmrIden ∧ root i ≠ Merkle.cmrWitness := by
  have h : roots.zipIdx.all (fun (r, j) => decide (inverse r = j ∧ r ≠ Merkle.cmrUnit ∧
      r ≠ Merkle.cmrIden ∧ r ≠ Merkle.cmrWitness)) = true := by decide +kernel
  have good := List.all_eq_true.mp h _ (root_mem i)
  exact of_decide_eq_true good

private def entryJet (i : Fin ElementsJet.count) : Σ A B, ElementsJet A B :=
  let r := ElementsJet.entry i.val i.isLt
  ⟨r.src, r.tgt, r.jet⟩

theorem elementsJet_injective : JetInjective ElementsJet.jetRoot where
  inj j₁ j₂ e := by
    have h : j₁.id = j₂.id := calc
      j₁.id = inverse (root ⟨j₁.id, j₁.id_lt⟩) := (check_roots ⟨j₁.id, j₁.id_lt⟩).1.symm
      _ = inverse (root ⟨j₂.id, j₂.id_lt⟩) := congrArg inverse e
      _ = j₂.id := (check_roots ⟨j₂.id, j₂.id_lt⟩).1
    calc (⟨_, _, j₁⟩ : Σ A B, ElementsJet A B)
      _ = entryJet ⟨j₁.id, j₁.id_lt⟩ := (ElementsJet.entry_jet j₁).symm
      _ = entryJet ⟨j₂.id, j₂.id_lt⟩ := congrArg entryJet (Fin.ext h)
      _ = ⟨_, _, j₂⟩ := ElementsJet.entry_jet j₂
  disjoint j := (check_roots ⟨j.id, j.id_lt⟩).2

abbrev ElementsTrace := List (JetCall ElementsJet)

/-- A valid BIP-340 signature by `pk` over `env.sigAllHash` was verified during execution. -/
def SignedBy (pk : Nat) (env : ElementsEnv) (tr : ElementsTrace) : Prop :=
  ∃ r s, ⟨.core (.curve .bip0340Verify),
    ((SecpJet.write pk, CoreJet.ofHash256 env.sigAllHash), r, s), ()⟩ ∈ tr ∧
    Secp.bip0340Verify pk env.sigAllHash.toBitVec.toNat (SecpJet.read r) (SecpJet.read s) = true

theorem SignedBy.mono {pk : Nat} {env : ElementsEnv} {tr₁ tr₂ : ElementsTrace}
    (sub : tr₁ ⊆ tr₂) (h : SignedBy pk env tr₁) : SignedBy pk env tr₂ :=
  let ⟨r, s, hm, hv⟩ := h; ⟨r, s, sub hm, hv⟩

abbrev ElementsCertified (H : Hash256) (k : Skel ElementsJet)
    (P : ElementsEnv → ElementsTrace → Prop) : Prop :=
  Certified ElementsJet.jetSem H k (fun (env : ElementsEnv) tr => env.WF → env.scriptCmr = H → P env tr)

abbrev ElementsSound (H : Hash256) (k : Skel ElementsJet)
    (P : ElementsEnv → ElementsTrace → Prop) : Prop :=
  ∀ (env : ElementsEnv) (t : Term ElementsJet .unit .unit),
    env.WF → env.scriptCmr = H → Merkle.cmr ElementsJet.jetRoot t = H →
    eval ElementsJet.jetSem env t () = some () →
    P env (evalTrace ElementsJet.jetSem env t () []) ∨ Collision ElementsJet.jetRoot k t

abbrev ElementsLive {W : Type} (H : Hash256) (k : Skel ElementsJet)
    (prog : W → Term ElementsJet .unit .unit) : Prop :=
  ∃ (env : ElementsEnv) (w : W), env.WF ∧ env.scriptCmr = H ∧
    Agree ElementsJet.jetSem.toJetRoot k (prog w) ∧
    eval ElementsJet.jetSem env (prog w) () = some ()

variable {H : Hash256} {k : Skel ElementsJet} {P : ElementsEnv → ElementsTrace → Prop}

theorem elements_certified_of_wp (h : k.cmr ElementsJet.jetRoot = H)
    (hw : ∀ env : ElementsEnv, env.WF → env.scriptCmr = H →
      wp ElementsJet.jetSem env k (fun _ tr => P env tr) .unit []) : ElementsCertified H k P :=
  ⟨h, fun env _ ha he wf hc => bridge (Q := fun _ tr => P env tr) ha he (hw env wf hc)⟩

theorem elements_certified_live {W : Type} {prog : W → Term ElementsJet .unit .unit}
    (hc : ElementsCertified H k P) (hl : ElementsLive H k prog) :
    ∃ (env : ElementsEnv) (w : W), env.WF ∧ env.scriptCmr = H ∧
      P env (evalTrace ElementsJet.jetSem env (prog w) () []) :=
  let ⟨env, w, wf, h, ha, he⟩ := hl
  ⟨env, w, wf, h, hc.2 env (prog w) ha he wf h⟩

theorem elements_certified_sound (hc : ElementsCertified H k P)
    (env : ElementsEnv) (t : Term ElementsJet .unit .unit) (wf : env.WF) (hs : env.scriptCmr = H)
    (h : Merkle.cmr ElementsJet.jetRoot t = H) (he : eval ElementsJet.jetSem env t () = some ()) :
    P env (evalTrace ElementsJet.jetSem env t () []) ∨ Collision ElementsJet.jetRoot k t :=
  (certified_sound elementsJet_injective hc env t h he).imp_left fun p => p wf hs

end Simplicity2Lean
