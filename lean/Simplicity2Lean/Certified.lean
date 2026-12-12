import Simplicity2Lean.Skel

open Simplicity

namespace Simplicity2Lean

/-- One step of the commitment computation. Only the left child of a
disconnect is committed, and assertions use the same head as case. -/
inductive CmrHead (J : Ty → Ty → Type) where
  | iden
  | comp (l r : Hash256)
  | unit
  | injl (h : Hash256)
  | injr (h : Hash256)
  | case (l r : Hash256)
  | pair (l r : Hash256)
  | take (h : Hash256)
  | drop (h : Hash256)
  | fail (h₁ h₂ : Hash256)
  | witness
  | disconnect (h : Hash256)
  | word (n : Nat) (w : BitVec (2 ^ n))
  | jet {A B : Ty} (j : J A B)

variable {J : Ty → Ty → Type}

def CmrHead.hash (jr : Merkle.JetRoot J) : CmrHead J → Hash256
  | .iden => Merkle.cmrIden
  | .comp l r => Merkle.cmrComp l r
  | .unit => Merkle.cmrUnit
  | .injl h => Merkle.cmrInjl h
  | .injr h => Merkle.cmrInjr h
  | .case l r => Merkle.cmrCase l r
  | .pair l r => Merkle.cmrPair l r
  | .take h => Merkle.cmrTake h
  | .drop h => Merkle.cmrDrop h
  | .fail h₁ h₂ => Merkle.cmrFail h₁ h₂
  | .witness => Merkle.cmrWitness
  | .disconnect h => Merkle.cmrDisconnect h
  | .word n w => Merkle.wordCmr n w
  | .jet j => jr.cmr j

def CmrHead.isJetOrConstLeaf : CmrHead J → Bool
  | .iden | .unit | .witness | .jet _ => true
  | _ => false

def head (jr : Merkle.JetRoot J) : {A B : Ty} → Term J A B → CmrHead J
  | _, _, .iden => .iden
  | _, _, .comp s t => .comp (Merkle.cmr jr s) (Merkle.cmr jr t)
  | _, _, .unit => .unit
  | _, _, .injl t => .injl (Merkle.cmr jr t)
  | _, _, .injr t => .injr (Merkle.cmr jr t)
  | _, _, .case s t => .case (Merkle.cmr jr s) (Merkle.cmr jr t)
  | _, _, .pair s t => .pair (Merkle.cmr jr s) (Merkle.cmr jr t)
  | _, _, .take t => .take (Merkle.cmr jr t)
  | _, _, .drop t => .drop (Merkle.cmr jr t)
  | _, _, .assertl s h => .case (Merkle.cmr jr s) h
  | _, _, .assertr h t => .case h (Merkle.cmr jr t)
  | _, _, .fail h₁ h₂ => .fail h₁ h₂
  | _, _, .witness _ => .witness
  | _, _, .disconnect s _ => .disconnect (Merkle.cmr jr s)
  | _, _, .word n w => .word n w
  | _, _, .jet j => .jet j

theorem cmr_head (jr : Merkle.JetRoot J) {A B : Ty} (t : Term J A B) :
    (head jr t).hash jr = Merkle.cmr jr t := by cases t <;> rfl

def Skel.head (jr : Merkle.JetRoot J) : Skel J → Option (CmrHead J)
  | .iden => some .iden
  | .comp s t => some (.comp (s.cmr jr) (t.cmr jr))
  | .unit => some .unit
  | .injl t => some (.injl (t.cmr jr))
  | .injr t => some (.injr (t.cmr jr))
  | .case s t => some (.case (s.cmr jr) (t.cmr jr))
  | .pair s t => some (.pair (s.cmr jr) (t.cmr jr))
  | .take t => some (.take (t.cmr jr))
  | .drop t => some (.drop (t.cmr jr))
  | .fail h₁ h₂ => some (.fail h₁ h₂)
  | .witness => some .witness
  | .word n w => some (.word n w)
  | .jet j => some (.jet j)
  | .hidden _ => none

structure JetInjective (jr : Merkle.JetRoot J) : Prop where
  inj : ∀ {A₁ B₁ A₂ B₂} (j₁ : J A₁ B₁) (j₂ : J A₂ B₂), jr.cmr j₁ = jr.cmr j₂ →
    (⟨A₁, B₁, j₁⟩ : Σ A B, J A B) = ⟨A₂, B₂, j₂⟩
  disjoint : ∀ {A B} (j : J A B), jr.cmr j ≠ Merkle.cmrUnit ∧
    jr.cmr j ≠ Merkle.cmrIden ∧ jr.cmr j ≠ Merkle.cmrWitness

def HeadCollision (jr : Merkle.JetRoot J) (h₁ h₂ : CmrHead J) : Prop :=
  h₁ ≠ h₂ ∧ h₁.hash jr = h₂.hash jr ∧
    ¬ (h₁.isJetOrConstLeaf = true ∧ h₂.isJetOrConstLeaf = true)

variable {jr : Merkle.JetRoot J} {A B : Ty} {k : Skel J} {t : Term J A B}

private theorem leaf_inj (hi : JetInjective jr) {a b : CmrHead J} (e : a.hash jr = b.hash jr)
    (ha : a.isJetOrConstLeaf = true) (hb : b.isJetOrConstLeaf = true) : a = b := by
  cases a <;> try contradiction
  all_goals cases b <;> try contradiction
  all_goals simp only [CmrHead.hash] at e
  case jet.unit => exact absurd e (hi.disjoint _).1
  case jet.iden => exact absurd e (hi.disjoint _).2.1
  case jet.witness => exact absurd e (hi.disjoint _).2.2
  case unit.jet => exact absurd e.symm (hi.disjoint _).1
  case iden.jet => exact absurd e.symm (hi.disjoint _).2.1
  case witness.jet => exact absurd e.symm (hi.disjoint _).2.2
  case jet.jet => exact congrArg (fun p : Σ A B, J A B => CmrHead.jet p.2.2) (hi.inj _ _ e)
  all_goals first | rfl | exact absurd e (by decide +kernel)

/-- A path to unequal heads with the same hash. At a binary node the
sibling commitment must also match, even if the sibling was pruned. -/
inductive Collision (jr : Merkle.JetRoot J) : Skel J → {A B : Ty} → Term J A B → Prop where
  | here {A B : Ty} {k : Skel J} {t : Term J A B} {h : CmrHead J} :
      k.head jr = some h → HeadCollision jr h (head jr t) → Collision jr k t
  | compL {A B C : Ty} {l r : Skel J} {s : Term J A B} {t : Term J B C} :
      Collision jr l s → r.cmr jr = Merkle.cmr jr t → Collision jr (.comp l r) (.comp s t)
  | compR {A B C : Ty} {l r : Skel J} {s : Term J A B} {t : Term J B C} :
      l.cmr jr = Merkle.cmr jr s → Collision jr r t → Collision jr (.comp l r) (.comp s t)
  | injl {A B C : Ty} {k : Skel J} {t : Term J A B} :
      Collision jr k t → Collision jr (.injl k) (.injl (C := C) t)
  | injr {A B C : Ty} {k : Skel J} {t : Term J A C} :
      Collision jr k t → Collision jr (.injr k) (.injr (B := B) t)
  | caseL {A B C D : Ty} {l r : Skel J} {s : Term J (.prod A C) D} {t : Term J (.prod B C) D} :
      Collision jr l s → r.cmr jr = Merkle.cmr jr t → Collision jr (.case l r) (.case s t)
  | caseR {A B C D : Ty} {l r : Skel J} {s : Term J (.prod A C) D} {t : Term J (.prod B C) D} :
      l.cmr jr = Merkle.cmr jr s → Collision jr r t → Collision jr (.case l r) (.case s t)
  | pairL {A B C : Ty} {l r : Skel J} {s : Term J A B} {t : Term J A C} :
      Collision jr l s → r.cmr jr = Merkle.cmr jr t → Collision jr (.pair l r) (.pair s t)
  | pairR {A B C : Ty} {l r : Skel J} {s : Term J A B} {t : Term J A C} :
      l.cmr jr = Merkle.cmr jr s → Collision jr r t → Collision jr (.pair l r) (.pair s t)
  | take {A B C : Ty} {k : Skel J} {t : Term J A C} :
      Collision jr k t → Collision jr (.take k) (.take (B := B) t)
  | drop {A B C : Ty} {k : Skel J} {t : Term J B C} :
      Collision jr k t → Collision jr (.drop k) (.drop (A := A) t)
  | assertl {A B C D : Ty} {l r : Skel J} {s : Term J (.prod A C) D} {h : Hash256} :
      Collision jr l s → r.cmr jr = h → Collision jr (.case l r) (.assertl (B := B) s h)
  | assertr {A B C D : Ty} {l r : Skel J} {t : Term J (.prod B C) D} {h : Hash256} :
      l.cmr jr = h → Collision jr r t → Collision jr (.case l r) (.assertr (A := A) h t)

theorem Collision.headCollision (c : Collision jr k t) : ∃ h₁ h₂, HeadCollision jr h₁ h₂ := by
  induction c with
  | here _ h => exact ⟨_, _, h⟩
  | _ => assumption

private theorem compare_heads (hi : JetInjective jr) (e : k.cmr jr = Merkle.cmr jr t)
    {a : CmrHead J} (hk : k.head jr = some a)
    (same : a = head jr t → Agree jr k t ∨ Collision jr k t) :
    Agree jr k t ∨ Collision jr k t := by
  by_cases h : a = head jr t
  · exact same h
  have ha : a.hash jr = k.cmr jr := by cases k <;> cases hk <;> rfl
  have eq := ha.trans (e.trans (cmr_head jr t).symm)
  exact .inr (.here hk ⟨h, eq, fun ⟨l, r⟩ => h (leaf_inj hi eq l r)⟩)

theorem agree_or_collision (hi : JetInjective jr) (e : k.cmr jr = Merkle.cmr jr t) :
    Agree jr k t ∨ Collision jr k t := by
  induction k generalizing A B
  case hidden => exact .inl (.hidden e.symm)
  all_goals
    apply compare_heads hi e rfl
    intro h
    cases t <;> unfold head at h <;> injection h
  case iden => exact .inl .iden
  case unit => exact .inl .unit
  case witness => exact .inl .witness
  case fail => subst_vars; exact .inl .fail
  case word => subst_vars; exact .inl .word
  case jet => subst_vars; exact .inl .jet
  case injl ih _ _ _ h => exact (ih h).imp Agree.injl Collision.injl
  case injr ih _ _ _ h => exact (ih h).imp Agree.injr Collision.injr
  case take ih _ _ _ h => exact (ih h).imp Agree.take Collision.take
  case drop ih _ _ _ h => exact (ih h).imp Agree.drop Collision.drop
  case comp l r _ _ _ h₁ h₂ =>
    rcases l h₁ with a | c
    · exact (r h₂).imp (.comp a) (.compR h₁)
    · exact .inr (.compL c h₂)
  case pair l r _ _ _ _ h₁ h₂ =>
    rcases l h₁ with a | c
    · exact (r h₂).imp (.pair a) (.pairR h₁)
    · exact .inr (.pairL c h₂)
  case case.case l r _ _ _ _ _ h₁ h₂ =>
    rcases l h₁ with a | c
    · exact (r h₂).imp (.case a) (.caseR h₁)
    · exact .inr (.caseL c h₂)
  case assertl l _ _ _ _ _ _ h₁ h₂ =>
    exact (l h₁).imp (fun a => .case_assertl a h₂) (fun c => .assertl c h₂)
  case assertr _ r _ _ _ _ _ h₁ h₂ =>
    exact (r h₂).imp (.case_assertr h₁) (.assertr h₁)

def Certified {Env : Type} (js : JetSem J Env) (H : Hash256) (k : Skel J)
    (P : Env → List (JetCall J) → Prop) : Prop :=
  k.cmr js.toJetRoot = H ∧
  ∀ env (t : Term J .unit .unit),
    Agree js.toJetRoot k t → eval js env t () = some () →
    P env (evalTrace js env t () [])

def Live {Env W : Type} (js : JetSem J Env) (k : Skel J) (prog : W → Term J .unit .unit) : Prop :=
  ∃ env w, Agree js.toJetRoot k (prog w) ∧ eval js env (prog w) () = some ()

variable {Env W : Type} {js : JetSem J Env} {H : Hash256} {P : Env → List (JetCall J) → Prop}
    {prog : W → Term J .unit .unit}

theorem certified_of_wp (h : k.cmr js.toJetRoot = H)
    (hw : ∀ env, wp js env k (fun _ tr => P env tr) .unit []) : Certified js H k P :=
  ⟨h, fun env _ ha he => bridge (Q := fun _ tr => P env tr) ha he (hw env)⟩

theorem certified_live (hc : Certified js H k P) (hl : Live js k prog) :
    ∃ env w, P env (evalTrace js env (prog w) () []) :=
  let ⟨env, w, ha, he⟩ := hl
  ⟨env, w, hc.2 env (prog w) ha he⟩

theorem certified_sound (hi : JetInjective js.toJetRoot) (hc : Certified js H k P)
    (env : Env) (t : Term J .unit .unit) (h : Merkle.cmr js.toJetRoot t = H)
    (he : eval js env t () = some ()) :
    P env (evalTrace js env t () []) ∨ Collision js.toJetRoot k t :=
  (agree_or_collision hi (hc.1.trans h.symm)).imp_left fun ha => hc.2 env t ha he

end Simplicity2Lean
