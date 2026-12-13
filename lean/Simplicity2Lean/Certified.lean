import Simplicity2Lean.Skel

open Simplicity

namespace Simplicity2Lean

variable {J : Ty → Ty → Type}

structure JetInjective (jr : Merkle.JetRoot J) : Prop where
  inj : ∀ {A₁ B₁ A₂ B₂} (j₁ : J A₁ B₁) (j₂ : J A₂ B₂), jr.cmr j₁ = jr.cmr j₂ →
    (⟨A₁, B₁, j₁⟩ : Σ A B, J A B) = ⟨A₂, B₂, j₂⟩
  disjoint : ∀ {A B} (j : J A B), jr.cmr j ≠ Merkle.cmrUnit ∧
    jr.cmr j ≠ Merkle.cmrIden ∧ jr.cmr j ≠ Merkle.cmrWitness

variable {jr : Merkle.JetRoot J} {A B : Ty} {k : Skel J} {t : Term J A B}

theorem Collision.headCollision (c : Collision jr k t) : ∃ h₁ h₂, HeadCollision jr h₁ h₂ := by
  induction c with
  | here _ h => exact ⟨_, _, h⟩
  | _ => assumption

private theorem leaf_inj (hi : JetInjective jr) {a b : CmrHead (Σ A B, J A B)}
    (e : a.hash jr = b.hash jr) (ha : a.isJetOrConstLeaf = true) (hb : b.isJetOrConstLeaf = true) :
    a = b := by
  have ne : Merkle.cmrIden ≠ Merkle.cmrUnit ∧ Merkle.cmrIden ≠ Merkle.cmrWitness ∧
      Merkle.cmrUnit ≠ Merkle.cmrWitness := by decide +kernel

  cases a <;> cases ha <;> cases b <;> cases hb
  all_goals first
    | rfl | exact congrArg CmrHead.jet (hi.inj _ _ e)
    | exact absurd e ne.1 | exact absurd e.symm ne.1
    | exact absurd e ne.2.1 | exact absurd e.symm ne.2.1
    | exact absurd e ne.2.2 | exact absurd e.symm ne.2.2
    | exact absurd e (hi.disjoint _).1 | exact absurd e.symm (hi.disjoint _).1
    | exact absurd e (hi.disjoint _).2.1 | exact absurd e.symm (hi.disjoint _).2.1
    | exact absurd e (hi.disjoint _).2.2 | exact absurd e.symm (hi.disjoint _).2.2

private theorem compare_head (hi : JetInjective jr) (e : k.cmr jr = Merkle.cmr jr t)
    (same : k.head jr = some (head jr t) → Agree jr k t ∨ Collision jr k t) :
    Agree jr k t ∨ Collision jr k t := by
  cases hk : k.head jr with
  | none => cases k <;> first | exact .inl (.hidden e.symm) | cases hk
  | some a =>
    letI : DecidableEq (Σ A B, J A B) := fun ⟨_, _, j₁⟩ ⟨_, _, j₂⟩ =>
      match decEq (jr.cmr j₁) (jr.cmr j₂) with
      | isTrue h => isTrue (hi.inj j₁ j₂ h)
      | isFalse h => isFalse fun eq => by
        cases eq
        exact h rfl

    cases decEq a (head jr t) with
    | isTrue h => exact same (h ▸ hk)
    | isFalse h =>
      have ha : a.hash jr = k.cmr jr := by cases k <;> cases hk <;> rfl
      have ht : (head jr t).hash jr = Merkle.cmr jr t := by cases t <;> rfl
      have eq := ha.trans (e.trans ht.symm)
      exact .inr (.here hk ⟨h, eq, fun ⟨l, r⟩ => h (leaf_inj hi eq l r)⟩)

private theorem compare_children {P₁ Q₁ P₂ Q₂ P Q : Prop}
    (mkA : P₁ → P₂ → P) (mkL : Q₁ → Q) (mkR : Q₂ → Q) : P₁ ∨ Q₁ → P₂ ∨ Q₂ → P ∨ Q
  | .inl a₁, .inl a₂ => .inl (mkA a₁ a₂)
  | .inr c₁, _ => .inr (mkL c₁)
  | .inl _, .inr c₂ => .inr (mkR c₂)

theorem agree_or_collision (hi : JetInjective jr) (e : k.cmr jr = Merkle.cmr jr t) :
    Agree jr k t ∨ Collision jr k t := by
  induction t generalizing k
  all_goals
    refine compare_head hi e fun h => ?_
    cases k <;> try cases h
  case iden | unit | witness | fail | word | jet => exact .inl (by constructor)
  case injl ih _ => exact (ih (CmrHead.injl.inj (Option.some.inj h))).imp .injl .injl
  case injr ih _ => exact (ih (CmrHead.injr.inj (Option.some.inj h))).imp .injr .injr
  case take ih _ => exact (ih (CmrHead.take.inj (Option.some.inj h))).imp .take .take
  case drop ih _ => exact (ih (CmrHead.drop.inj (Option.some.inj h))).imp .drop .drop
  case comp l r _ _ =>
    obtain ⟨h₁, h₂⟩ := CmrHead.comp.inj (Option.some.inj h)
    exact compare_children .comp (.compL · h₂) (.compR h₁) (l h₁) (r h₂)
  case pair l r _ _ =>
    obtain ⟨h₁, h₂⟩ := CmrHead.pair.inj (Option.some.inj h)
    exact compare_children .pair (.pairL · h₂) (.pairR h₁) (l h₁) (r h₂)
  case case l r _ _ =>
    obtain ⟨h₁, h₂⟩ := CmrHead.case.inj (Option.some.inj h)
    exact compare_children .case (.caseL · h₂) (.caseR h₁) (l h₁) (r h₂)
  case assertl ih _ _ =>
    obtain ⟨h₁, h₂⟩ := CmrHead.case.inj (Option.some.inj h)
    exact (ih h₁).imp (.case_assertl · h₂) (.assertl · h₂)
  case assertr ih _ _ =>
    obtain ⟨h₁, h₂⟩ := CmrHead.case.inj (Option.some.inj h)
    exact (ih h₂).imp (.case_assertr h₁) (.assertr h₁)

/-- A skeleton `k` certifies `P` at commitment `H` when `k` commits to `H` and every agreeing successful evaluation satisfies `P` on its executed jet trace. -/
def Certified {Env : Type} (js : JetSem J Env) (H : Hash256) (k : Skel J)
    (P : Env → List (JetCall J) → Prop) : Prop :=
  k.cmr js.toJetRoot = H ∧
  ∀ env (t : Term J .unit .unit),
    Agree js.toJetRoot k t → eval js env t () = some () → P env (evalTrace js env t () [])

theorem certified_sound {Env : Type} {js : JetSem J Env} {H : Hash256}
    {P : Env → List (JetCall J) → Prop} (hi : JetInjective js.toJetRoot)
    (hc : Certified js H k P) (env : Env) (t : Term J .unit .unit)
    (h : Merkle.cmr js.toJetRoot t = H) (he : eval js env t () = some ()) :
    P env (evalTrace js env t () []) ∨ Collision js.toJetRoot k t :=
  (agree_or_collision hi (hc.1.trans h.symm)).imp_left fun ha => hc.2 env t ha he

-- Generate equation lemmas here so downstream modules cannot acquire them.
private theorem eqns_owned : True :=
  let _ := @Certified.eq_1
  let _ := @Certified.eq_def
  trivial

end Simplicity2Lean
