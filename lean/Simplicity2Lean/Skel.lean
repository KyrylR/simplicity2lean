import Simplicity2Lean.UVal
import SimplicityCore.Spec.Semantics

open Simplicity

namespace Simplicity2Lean

/-- A commitment tree with types and witness values erased. -/
inductive Skel (J : Ty → Ty → Type) where
  | iden
  | comp (s t : Skel J)
  | unit
  | injl (t : Skel J)
  | injr (t : Skel J)
  | case (s t : Skel J)
  | pair (s t : Skel J)
  | take (t : Skel J)
  | drop (t : Skel J)
  | fail (h₁ h₂ : Hash256)
  | witness
  | word (n : Nat) (w : BitVec (2 ^ n))
  | jet {A B : Ty} (j : J A B)
  | hidden (h : Hash256)

variable {J : Ty → Ty → Type}

def Skel.cmr (jr : Merkle.JetRoot J) : Skel J → Hash256
  | .iden => Merkle.cmrIden
  | .comp s t => Merkle.cmrComp (s.cmr jr) (t.cmr jr)
  | .unit => Merkle.cmrUnit
  | .injl t => Merkle.cmrInjl (t.cmr jr)
  | .injr t => Merkle.cmrInjr (t.cmr jr)
  | .case s t => Merkle.cmrCase (s.cmr jr) (t.cmr jr)
  | .pair s t => Merkle.cmrPair (s.cmr jr) (t.cmr jr)
  | .take t => Merkle.cmrTake (t.cmr jr)
  | .drop t => Merkle.cmrDrop (t.cmr jr)
  | .fail h₁ h₂ => Merkle.cmrFail h₁ h₂
  | .witness => Merkle.cmrWitness
  | .word n w => Merkle.wordCmr n w
  | .jet j => jr.cmr j
  | .hidden h => h

/-- An assertion supplies only the commitment of the branch it pruned. -/
inductive Agree (jr : Merkle.JetRoot J) : Skel J → {A B : Ty} → Term J A B → Prop where
  | iden {A : Ty} : Agree jr .iden (.iden (A := A))
  | comp {A B C : Ty} {l r : Skel J} {s : Term J A B} {t : Term J B C} :
      Agree jr l s → Agree jr r t → Agree jr (.comp l r) (.comp s t)
  | unit {A : Ty} : Agree jr .unit (.unit (A := A))
  | injl {A B C : Ty} {k : Skel J} {t : Term J A B} :
      Agree jr k t → Agree jr (.injl k) (.injl (C := C) t)
  | injr {A B C : Ty} {k : Skel J} {t : Term J A C} :
      Agree jr k t → Agree jr (.injr k) (.injr (B := B) t)
  | case {A B C D : Ty} {l r : Skel J} {s : Term J (.prod A C) D} {t : Term J (.prod B C) D} :
      Agree jr l s → Agree jr r t → Agree jr (.case l r) (.case s t)
  | pair {A B C : Ty} {l r : Skel J} {s : Term J A B} {t : Term J A C} :
      Agree jr l s → Agree jr r t → Agree jr (.pair l r) (.pair s t)
  | take {A B C : Ty} {k : Skel J} {t : Term J A C} :
      Agree jr k t → Agree jr (.take k) (.take (B := B) t)
  | drop {A B C : Ty} {k : Skel J} {t : Term J B C} :
      Agree jr k t → Agree jr (.drop k) (.drop (A := A) t)
  | case_assertl {A B C D : Ty} {l r : Skel J} {s : Term J (.prod A C) D} {h : Hash256} :
      Agree jr l s → r.cmr jr = h → Agree jr (.case l r) (.assertl (B := B) s h)
  | case_assertr {A B C D : Ty} {l r : Skel J} {t : Term J (.prod B C) D} {h : Hash256} :
      l.cmr jr = h → Agree jr r t → Agree jr (.case l r) (.assertr (A := A) h t)
  | fail {A B : Ty} {h₁ h₂ : Hash256} :
      Agree jr (.fail h₁ h₂) (.fail (A := A) (B := B) h₁ h₂)
  | witness {A B : Ty} {b : B.Sem} : Agree jr .witness (.witness (A := A) b)
  | word {n : Nat} {w : BitVec (2 ^ n)} : Agree jr (.word n w) (.word n w)
  | jet {A B : Ty} {j : J A B} : Agree jr (.jet j) (.jet j)
  | hidden {A B : Ty} {t : Term J A B} {h : Hash256} :
      Merkle.cmr jr t = h → Agree jr (.hidden h) t

variable {A B : Ty} {k : Skel J} {t : Term J A B}

theorem agree_cmr {jr : Merkle.JetRoot J} (h : Agree jr k t) :
    k.cmr jr = Merkle.cmr jr t := by
  induction h <;> simp only [Skel.cmr, Merkle.cmr, *]

variable {Env : Type}

/-- All successful outcomes must satisfy the postcondition. An unknown
subtree must be unreachable, while failure has no successful outcome. -/
def wp (js : JetSem J Env) (env : Env) : Skel J → (UVal → Prop) → UVal → Prop
  | .iden => fun Q x => Q x
  | .comp s t => fun Q => wp js env s (wp js env t Q)
  | .unit => fun Q _ => Q .unit
  | .injl t => fun Q => wp js env t (fun y => Q (.inl y))
  | .injr t => fun Q => wp js env t (fun y => Q (.inr y))
  | .case s t => fun Q x => match x with
    | .pair (.inl a) c => wp js env s Q (.pair a c)
    | .pair (.inr b) c => wp js env t Q (.pair b c)
    | _ => True
  | .pair s t => fun Q x => wp js env s (fun a => wp js env t (fun b => Q (.pair a b)) x) x
  | .take t => fun Q x => match x with
    | .pair a _ => wp js env t Q a
    | _ => True
  | .drop t => fun Q x => match x with
    | .pair _ b => wp js env t Q b
    | _ => True
  | .fail _ _ => fun _ _ => True
  | .witness => fun Q _ => ∀ u, Q u
  | .word n w => fun Q _ => Q (toU_word n w)
  | .jet (A := A) (B := B) j => fun Q x =>
    ∀ (a : A.Sem) (b : B.Sem), toU a = x → js.sem j env a = some b → Q (toU b)
  | .hidden _ => fun _ _ => False

variable {js : JetSem J Env} {env : Env}

theorem wp_mono {Q₁ Q₂ : UVal → Prop} {x : UVal} (h : ∀ u, Q₁ u → Q₂ u) :
    wp js env k Q₁ x → wp js env k Q₂ x := by
  induction k generalizing Q₁ Q₂ x with
  | iden | unit | word => exact h _
  | comp _ _ l r => exact l (fun _ => r h)
  | injl _ ih | injr _ ih => exact ih (fun _ => h _)
  | case _ _ l r =>
    unfold wp
    split
    · exact l h
    · exact r h
    · exact id
  | pair _ _ l r => exact l (fun _ => r (fun _ => h _))
  | take _ ih | drop _ ih => cases x <;> first | exact ih h | exact id
  | fail | hidden => exact id
  | witness => exact fun hw u => h u (hw u)
  | jet => exact fun hw a b e f => h _ (hw a b e f)

theorem bridge {x : A.Sem} {y : B.Sem} {Q : UVal → Prop}
    (ha : Agree js.toJetRoot k t) (he : eval js env t x = some y)
    (hw : wp js env k Q (toU x)) : Q (toU y) := by
  induction ha generalizing Q with
  | iden | unit => cases Option.some.inj he; exact hw
  | comp _ _ l r =>
    obtain ⟨_, h₁, h₂⟩ := Option.bind_eq_some_iff.mp he
    exact r h₂ (l h₁ hw)
  | injl _ ih | injr _ ih =>
    obtain ⟨_, h, e⟩ := Option.bind_eq_some_iff.mp he
    cases Option.some.inj e
    exact ih h hw
  | case _ _ l r =>
    rcases x with ⟨a | b, c⟩
    · exact l (x := (a, c)) he hw
    · exact r (x := (b, c)) he hw
  | pair _ _ l r =>
    obtain ⟨_, h₁, hrest⟩ := Option.bind_eq_some_iff.mp he
    obtain ⟨_, h₂, e⟩ := Option.bind_eq_some_iff.mp hrest
    cases Option.some.inj e
    exact r h₂ (l h₁ hw)
  | take _ ih => exact ih (x := x.1) he hw
  | drop _ ih => exact ih (x := x.2) he hw
  | case_assertl _ _ ih =>
    rcases x with ⟨a | b, c⟩
    · exact ih (x := (a, c)) he hw
    · cases he
  | case_assertr _ _ ih =>
    rcases x with ⟨a | b, c⟩
    · cases he
    · exact ih (x := (b, c)) he hw
  | fail => cases he
  | witness => exact hw _
  | word => cases Option.some.inj he; rw [toU_word_eq]; exact hw
  | jet => exact hw x y rfl he
  | hidden => exact False.elim hw

end Simplicity2Lean
