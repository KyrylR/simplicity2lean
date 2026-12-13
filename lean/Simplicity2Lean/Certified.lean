import Simplicity2Lean.Skel

open Simplicity

namespace Simplicity2Lean

/-- One step of the commitment computation.
Only the left child of a disconnect is committed, and assertions use the same head as `case`. -/
inductive CmrHead (Jet : Type) where
  | iden | unit | witness
  | injl (h : Hash256) | injr (h : Hash256) | take (h : Hash256) | drop (h : Hash256)
  | disconnect (h : Hash256)
  | comp (l r : Hash256) | case (l r : Hash256) | pair (l r : Hash256) | fail (h₁ h₂ : Hash256)
  | word (n : Nat) (w : BitVec (2 ^ n))
  | jet (j : Jet)
  deriving DecidableEq

variable {J : Ty → Ty → Type}

def CmrHead.hash (jr : Merkle.JetRoot J) : CmrHead (Σ A B, J A B) → Hash256
  | .iden => Merkle.cmrIden | .unit => Merkle.cmrUnit | .witness => Merkle.cmrWitness
  | .injl h => Merkle.cmrInjl h | .injr h => Merkle.cmrInjr h
  | .take h => Merkle.cmrTake h | .drop h => Merkle.cmrDrop h
  | .disconnect h => Merkle.cmrDisconnect h
  | .comp l r => Merkle.cmrComp l r | .case l r => Merkle.cmrCase l r
  | .pair l r => Merkle.cmrPair l r | .fail h₁ h₂ => Merkle.cmrFail h₁ h₂
  | .word n w => Merkle.wordCmr n w | .jet ⟨_, _, j⟩ => jr.cmr j

/-- Leaves distinguished by `JetInjective` for jets and by computation for the fixed `iden`, `unit`, and `witness` commitments. -/
def CmrHead.isJetOrConstLeaf {Jet : Type} : CmrHead Jet → Bool
  | .iden | .unit | .witness | .jet _ => true
  | _ => false

def head (jr : Merkle.JetRoot J) : {A B : Ty} → Term J A B → CmrHead (Σ A B, J A B)
  | _, _, .iden => .iden | _, _, .unit => .unit | _, _, .witness _ => .witness
  | _, _, .injl t => .injl (Merkle.cmr jr t) | _, _, .injr t => .injr (Merkle.cmr jr t)
  | _, _, .take t => .take (Merkle.cmr jr t) | _, _, .drop t => .drop (Merkle.cmr jr t)
  | _, _, .disconnect s _ => .disconnect (Merkle.cmr jr s)
  | _, _, .comp s t => .comp (Merkle.cmr jr s) (Merkle.cmr jr t)
  | _, _, .case s t => .case (Merkle.cmr jr s) (Merkle.cmr jr t)
  | _, _, .pair s t => .pair (Merkle.cmr jr s) (Merkle.cmr jr t)
  | _, _, .assertl s h => .case (Merkle.cmr jr s) h
  | _, _, .assertr h t => .case h (Merkle.cmr jr t)
  | _, _, .fail h₁ h₂ => .fail h₁ h₂ | _, _, .word n w => .word n w
  | _, _, .jet j => .jet ⟨_, _, j⟩

def Skel.head (jr : Merkle.JetRoot J) : Skel J → Option (CmrHead (Σ A B, J A B))
  | .iden => some .iden | .unit => some .unit | .witness => some .witness
  | .injl t => some (.injl (t.cmr jr)) | .injr t => some (.injr (t.cmr jr))
  | .take t => some (.take (t.cmr jr)) | .drop t => some (.drop (t.cmr jr))
  | .comp s t => some (.comp (s.cmr jr) (t.cmr jr))
  | .case s t => some (.case (s.cmr jr) (t.cmr jr))
  | .pair s t => some (.pair (s.cmr jr) (t.cmr jr))
  | .fail h₁ h₂ => some (.fail h₁ h₂) | .word n w => some (.word n w)
  | .jet j => some (.jet ⟨_, _, j⟩) | .hidden _ => none

structure JetInjective (jr : Merkle.JetRoot J) : Prop where
  inj : ∀ {A₁ B₁ A₂ B₂} (j₁ : J A₁ B₁) (j₂ : J A₂ B₂), jr.cmr j₁ = jr.cmr j₂ →
    (⟨A₁, B₁, j₁⟩ : Σ A B, J A B) = ⟨A₂, B₂, j₂⟩
  disjoint : ∀ {A B} (j : J A B), jr.cmr j ≠ Merkle.cmrUnit ∧
    jr.cmr j ≠ Merkle.cmrIden ∧ jr.cmr j ≠ Merkle.cmrWitness

def HeadCollision (jr : Merkle.JetRoot J) (h₁ h₂ : CmrHead (Σ A B, J A B)) : Prop :=
  h₁ ≠ h₂ ∧ h₁.hash jr = h₂.hash jr ∧
    ¬ (h₁.isJetOrConstLeaf = true ∧ h₂.isJetOrConstLeaf = true)

/-- A path to unequal heads with the same hash.
At a binary node the sibling commitment must also match, even if the sibling was pruned. -/
inductive Collision (jr : Merkle.JetRoot J) : Skel J → {A B : Ty} → Term J A B → Prop where
  | here {A B k} {t : Term J A B} {h} :
      k.head jr = some h → HeadCollision jr h (head jr t) → Collision jr k t
  | compL {A B C l r} {s : Term J A B} {t : Term J B C} :
      Collision jr l s → r.cmr jr = Merkle.cmr jr t → Collision jr (.comp l r) (.comp s t)
  | compR {A B C l r} {s : Term J A B} {t : Term J B C} :
      l.cmr jr = Merkle.cmr jr s → Collision jr r t → Collision jr (.comp l r) (.comp s t)
  | injl {A B C k} {t : Term J A B} : Collision jr k t → Collision jr (.injl k) (.injl (C := C) t)
  | injr {A B C k} {t : Term J A C} : Collision jr k t → Collision jr (.injr k) (.injr (B := B) t)
  | caseL {A B C D l r} {s : Term J (.prod A C) D} {t : Term J (.prod B C) D} :
      Collision jr l s → r.cmr jr = Merkle.cmr jr t → Collision jr (.case l r) (.case s t)
  | caseR {A B C D l r} {s : Term J (.prod A C) D} {t : Term J (.prod B C) D} :
      l.cmr jr = Merkle.cmr jr s → Collision jr r t → Collision jr (.case l r) (.case s t)
  | pairL {A B C l r} {s : Term J A B} {t : Term J A C} :
      Collision jr l s → r.cmr jr = Merkle.cmr jr t → Collision jr (.pair l r) (.pair s t)
  | pairR {A B C l r} {s : Term J A B} {t : Term J A C} :
      l.cmr jr = Merkle.cmr jr s → Collision jr r t → Collision jr (.pair l r) (.pair s t)
  | take {A B C k} {t : Term J A C} : Collision jr k t → Collision jr (.take k) (.take (B := B) t)
  | drop {A B C k} {t : Term J B C} : Collision jr k t → Collision jr (.drop k) (.drop (A := A) t)
  | assertl {A B C D l r} {s : Term J (.prod A C) D} {h} :
      Collision jr l s → r.cmr jr = h → Collision jr (.case l r) (.assertl (B := B) s h)
  | assertr {A B C D l r} {t : Term J (.prod B C) D} {h} :
      l.cmr jr = h → Collision jr r t → Collision jr (.case l r) (.assertr (A := A) h t)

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
  let _ := @instDecidableEqCmrHead.eq_1
  let _ := @instDecidableEqCmrHead.eq_def
  let _ := @instDecidableEqCmrHead.decEq.eq_1
  let _ := @instDecidableEqCmrHead.decEq.eq_def
  let _ := @CmrHead.hash.eq_1
  let _ := @CmrHead.hash.eq_def
  let _ := @CmrHead.isJetOrConstLeaf.eq_1
  let _ := @CmrHead.isJetOrConstLeaf.eq_def
  let _ := @head.eq_1
  let _ := @head.eq_def
  let _ := @Skel.head.eq_1
  let _ := @Skel.head.eq_def
  let _ := @HeadCollision.eq_1
  let _ := @HeadCollision.eq_def
  let _ := @Certified.eq_1
  let _ := @Certified.eq_def
  trivial

end Simplicity2Lean
