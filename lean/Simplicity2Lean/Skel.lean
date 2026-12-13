import SimplicityCore.Spec.Semantics

import Simplicity2Lean.UVal

open Simplicity

namespace Simplicity2Lean

/-- A commitment tree with types and witness values erased. -/
inductive Skel (J : Ty → Ty → Type) where
  | iden | unit | witness
  | injl (t : Skel J) | injr (t : Skel J) | take (t : Skel J) | drop (t : Skel J)
  | comp (s t : Skel J) | case (s t : Skel J) | pair (s t : Skel J)
  | fail (h₁ h₂ : Hash256) | hidden (h : Hash256)
  | word (n : Nat) (w : BitVec (2 ^ n))
  | jet {A B : Ty} (j : J A B)

variable {J : Ty → Ty → Type}

def Skel.cmr (jr : Merkle.JetRoot J) : Skel J → Hash256
  | .iden => Merkle.cmrIden | .unit => Merkle.cmrUnit | .witness => Merkle.cmrWitness
  | .injl t => Merkle.cmrInjl (t.cmr jr) | .injr t => Merkle.cmrInjr (t.cmr jr)
  | .take t => Merkle.cmrTake (t.cmr jr) | .drop t => Merkle.cmrDrop (t.cmr jr)
  | .comp s t => Merkle.cmrComp (s.cmr jr) (t.cmr jr)
  | .case s t => Merkle.cmrCase (s.cmr jr) (t.cmr jr)
  | .pair s t => Merkle.cmrPair (s.cmr jr) (t.cmr jr)
  | .fail h₁ h₂ => Merkle.cmrFail h₁ h₂ | .hidden h => h
  | .word n w => Merkle.wordCmr n w | .jet j => jr.cmr j

/-- A deterministic skeleton contains neither `witness` nor `hidden` nodes, so any agreeing term's successful outcome is fixed by the input and environment (`wp_of_eval`). -/
def Skel.isDet : Skel J → Bool
  | .iden | .unit | .fail _ _ | .word _ _ | .jet _ => true
  | .injl t | .injr t | .take t | .drop t => t.isDet
  | .comp s t | .case s t | .pair s t => s.isDet && t.isDet
  | .witness | .hidden _ => false

/-- Structural agreement between an erased skeleton `k` and a typed term `t`.
Combinators match node-for-node, `case` matches an assertion whose pruned branch shares its commitment, and `hidden h` matches any subtree with commitment `h`. -/
inductive Agree (jr : Merkle.JetRoot J) : Skel J → {A B : Ty} → Term J A B → Prop where
  | iden {A} : Agree jr .iden (.iden (A := A))
  | comp {A B C l r} {s : Term J A B} {t : Term J B C} :
      Agree jr l s → Agree jr r t → Agree jr (.comp l r) (.comp s t)
  | unit {A} : Agree jr .unit (.unit (A := A))
  | injl {A B C k} {t : Term J A B} : Agree jr k t → Agree jr (.injl k) (.injl (C := C) t)
  | injr {A B C k} {t : Term J A C} : Agree jr k t → Agree jr (.injr k) (.injr (B := B) t)
  | case {A B C D l r} {s : Term J (.prod A C) D} {t : Term J (.prod B C) D} :
      Agree jr l s → Agree jr r t → Agree jr (.case l r) (.case s t)
  | pair {A B C l r} {s : Term J A B} {t : Term J A C} :
      Agree jr l s → Agree jr r t → Agree jr (.pair l r) (.pair s t)
  | take {A B C k} {t : Term J A C} : Agree jr k t → Agree jr (.take k) (.take (B := B) t)
  | drop {A B C k} {t : Term J B C} : Agree jr k t → Agree jr (.drop k) (.drop (A := A) t)
  | case_assertl {A B C D l r} {s : Term J (.prod A C) D} {h} :
      Agree jr l s → r.cmr jr = h → Agree jr (.case l r) (.assertl (B := B) s h)
  | case_assertr {A B C D l r} {t : Term J (.prod B C) D} {h} :
      l.cmr jr = h → Agree jr r t → Agree jr (.case l r) (.assertr (A := A) h t)
  | fail {A B h₁ h₂} : Agree jr (.fail h₁ h₂) (.fail (A := A) (B := B) h₁ h₂)
  | witness {A} {B : Ty} {b : B.Sem} : Agree jr .witness (.witness (A := A) b)
  | word {n w} : Agree jr (.word n w) (.word n w)
  | jet {A B} {j : J A B} : Agree jr (.jet j) (.jet j)
  | hidden {A B} {t : Term J A B} {h} : Merkle.cmr jr t = h → Agree jr (.hidden h) t

/-- Any skeleton and term in `Agree` share the same commitment Merkle root. -/
theorem agree_cmr {jr : Merkle.JetRoot J} {A B : Ty} {k : Skel J} {t : Term J A B}
    (h : Agree jr k t) : k.cmr jr = Merkle.cmr jr t := by
  induction h <;> simp only [Skel.cmr, Merkle.cmr, *]

/-- A single successful jet invocation executed during evaluation. -/
structure JetCall (J : Ty → Ty → Type) where
  {A B : Ty}
  jet : J A B
  arg : A.Sem
  res : B.Sem

variable {Env : Type}

/-- Collect successful jet invocations along an evaluation of `t` on `x` in reverse execution order, including successful prefixes of failed runs. -/
def evalTrace (js : JetSem J Env) (env : Env) :
    {A B : Ty} → Term J A B → A.Sem → List (JetCall J) → List (JetCall J)
  | _, _, .iden, _, tr => tr
  | _, _, .unit, _, tr => tr
  | _, _, .fail _ _, _, tr => tr
  | _, _, .witness _, _, tr => tr
  | _, _, .word _ _, _, tr => tr
  | _, _, .injl t, x, tr => evalTrace js env t x tr
  | _, _, .injr t, x, tr => evalTrace js env t x tr
  | _, _, .take t, (a, _), tr => evalTrace js env t a tr
  | _, _, .drop t, (_, b), tr => evalTrace js env t b tr
  | _, _, .case s _, (.inl a, c), tr => evalTrace js env s (a, c) tr
  | _, _, .case _ t, (.inr b, c), tr => evalTrace js env t (b, c) tr
  | _, _, .assertl s _, (.inl a, c), tr => evalTrace js env s (a, c) tr
  | _, _, .assertl _ _, (.inr _, _), tr => tr
  | _, _, .assertr _ _, (.inl _, _), tr => tr
  | _, _, .assertr _ t, (.inr b, c), tr => evalTrace js env t (b, c) tr
  | _, _, .comp s t, x, tr =>
    let tr₁ := evalTrace js env s x tr
    match eval js env s x with | some y => evalTrace js env t y tr₁ | none => tr₁
  | _, _, .pair s t, x, tr =>
    let tr₁ := evalTrace js env s x tr
    match eval js env s x with | some _ => evalTrace js env t x tr₁ | none => tr₁
  | _, _, .disconnect s t, x, tr =>
    let arg := ((Ty.wordEquiv 8).invFun (Merkle.cmr js.toJetRoot t).toBitVec, x)
    let tr₁ := evalTrace js env s arg tr
    match eval js env s arg with | some (_, mid) => evalTrace js env t mid tr₁ | none => tr₁
  | _, _, .jet j, x, tr =>
    match js.sem j env x with | some y => ⟨j, x, y⟩ :: tr | none => tr

/-- Every successful outcome must satisfy the postcondition over the final erased value and executed jet trace.
An unknown subtree must be unreachable, while failure has no successful outcome. -/
def wp (js : JetSem J Env) (env : Env) :
    Skel J → (UVal → List (JetCall J) → Prop) → UVal → List (JetCall J) → Prop
  | .iden => id
  | .comp s t => fun Q => wp js env s (wp js env t Q)
  | .unit => fun Q _ => Q .unit
  | .injl t => fun Q => wp js env t (fun y => Q (.inl y))
  | .injr t => fun Q => wp js env t (fun y => Q (.inr y))
  | .case s t => fun Q x tr => match x with
    | .pair (.inl a) c => wp js env s Q (.pair a c) tr
    | .pair (.inr b) c => wp js env t Q (.pair b c) tr
    | _ => True
  | .pair s t => fun Q x => wp js env s (fun a => wp js env t (fun b => Q (.pair a b)) x) x
  | .take t => fun Q x tr => match x with | .pair a _ => wp js env t Q a tr | _ => True
  | .drop t => fun Q x tr => match x with | .pair _ b => wp js env t Q b tr | _ => True
  | .fail _ _ => fun _ _ _ => True
  | .witness => fun Q _ tr => ∀ u, Q u tr
  | .word n w => fun Q _ => Q (toU_word n w)
  | .jet (A := A) (B := B) j => fun Q x tr =>
    ∀ (a : A.Sem) (b : B.Sem), toU a = x → js.sem j env a = some b → Q (toU b) (⟨j, a, b⟩ :: tr)
  | .hidden _ => fun _ _ _ => False

variable {A B : Ty} {k : Skel J} {t : Term J A B} {js : JetSem J Env} {env : Env}

theorem evalTrace_subset {x : A.Sem} {tr : List (JetCall J)} :
    tr ⊆ evalTrace js env t x tr := by
  induction t generalizing tr with
  | iden | unit | fail | witness | word => exact List.Subset.refl _
  | injl _ ih | injr _ ih | take _ ih | drop _ ih => exact ih
  | case _ _ l r =>
    rcases x with ⟨_ | _, _⟩
    · exact l
    · exact r
  | assertl _ _ ih | assertr _ _ ih =>
    rcases x with ⟨_ | _, _⟩ <;> first | exact ih | exact List.Subset.refl _
  | comp _ _ l r | pair _ _ l r | disconnect _ _ l r =>
    simp only [evalTrace]
    split <;> first | exact l.trans r | exact l
  | jet =>
    unfold evalTrace
    split <;> first | exact List.Subset.refl _ | exact List.subset_cons_self _ _

theorem wp_weaken {Q₁ Q₂ : UVal → List (JetCall J) → Prop} {x : UVal} {tr : List (JetCall J)}
    (h : ∀ u tr', tr ⊆ tr' → Q₁ u tr' → Q₂ u tr') :
    wp js env k Q₁ x tr → wp js env k Q₂ x tr := by
  induction k generalizing Q₁ Q₂ x tr with
  | iden | unit | word => exact h _ _ (List.Subset.refl _)
  | comp _ _ l r | pair _ _ l r => exact l fun _ _ sl => r fun _ _ sr => h _ _ (sl.trans sr)
  | injl _ ih | injr _ ih => exact ih fun _ _ sub => h _ _ sub
  | case _ _ l r =>
    unfold wp
    split <;> first | exact l h | exact r h | exact id
  | take _ ih | drop _ ih => cases x <;> first | exact ih h | exact id
  | fail | hidden => exact id
  | witness => exact fun hw u => h u _ (List.Subset.refl _) (hw u)
  | jet => exact fun hw a b e f => h _ _ (List.subset_cons_self _ _) (hw a b e f)

theorem wp_frame {R : List (JetCall J) → Prop} {Q : UVal → List (JetCall J) → Prop}
    {x : UVal} {tr : List (JetCall J)}
    (hm : ∀ {tr₁ tr₂}, tr₁ ⊆ tr₂ → R tr₁ → R tr₂) (hr : R tr) :
    wp js env k (fun u tr' => R tr' → Q u tr') x tr → wp js env k Q x tr :=
  wp_weaken fun _ _ sub h => h (hm sub hr)

private abbrev Transfer (d : Bool) (P Q : Prop) : Prop := (P → Q) ∧ (d = true → Q → P)

private theorem Transfer.trans {d₁ d₂ : Bool} {P Q R : Prop}
    (h₁ : Transfer d₁ P Q) (h₂ : Transfer d₂ Q R) : Transfer (d₁ && d₂) P R :=
  ⟨h₂.1 ∘ h₁.1, fun hd r => have h := Bool.and_eq_true_iff.mp hd; h₁.2 h.1 (h₂.2 h.2 r)⟩

private theorem Transfer.weaken {d₁ d₂ : Bool} {P Q : Prop}
    (h : d₂ = true → d₁ = true) (t : Transfer d₁ P Q) : Transfer d₂ P Q :=
  ⟨t.1, t.2 ∘ h⟩

variable {x : A.Sem} {y : B.Sem} {tr : List (JetCall J)} {Q : UVal → List (JetCall J) → Prop}

private theorem wp_bridge (ha : Agree js.toJetRoot k t) (he : eval js env t x = some y) :
    Transfer k.isDet (wp js env k Q (toU x) tr) (Q (toU y) (evalTrace js env t x tr)) := by
  induction ha generalizing Q tr with
  | iden | unit | word =>
    cases he
    exact ⟨id, fun _ => id⟩
  | comp _ _ l r =>
    obtain ⟨_, h₁, h₂⟩ := Option.bind_eq_some_iff.mp he
    simp only [evalTrace, h₁]
    exact (l h₁).trans (r h₂)
  | injl _ ih | injr _ ih =>
    obtain ⟨_, h, e⟩ := Option.bind_eq_some_iff.mp he
    cases e
    exact ih h
  | case _ _ l r =>
    rcases x with ⟨a | b, c⟩
    · exact (l (x := (a, c)) he).weaken fun hd => (Bool.and_eq_true_iff.mp hd).1
    · exact (r (x := (b, c)) he).weaken fun hd => (Bool.and_eq_true_iff.mp hd).2
  | pair _ _ l r =>
    obtain ⟨_, h₁, hrest⟩ := Option.bind_eq_some_iff.mp he
    obtain ⟨_, h₂, e⟩ := Option.bind_eq_some_iff.mp hrest
    cases e
    simp only [evalTrace, h₁]
    exact (l h₁).trans (r h₂)
  | take _ ih => exact ih (x := x.1) he
  | drop _ ih => exact ih (x := x.2) he
  | case_assertl _ _ ih =>
    rcases x with ⟨a | _, c⟩
    · exact (ih (x := (a, c)) he).weaken fun hd => (Bool.and_eq_true_iff.mp hd).1
    · cases he
  | case_assertr _ _ ih =>
    rcases x with ⟨_ | b, c⟩
    · cases he
    · exact (ih (x := (b, c)) he).weaken fun hd => (Bool.and_eq_true_iff.mp hd).2
  | fail => cases he
  | witness => exact ⟨fun hw => hw _, fun hd => nomatch hd⟩
  | jet =>
    change js.sem _ env x = some y at he
    simp only [evalTrace, he]
    exact ⟨fun hw => hw x y rfl he, fun _ hq => jet_wp_val he hq⟩
  | hidden => exact ⟨False.elim, fun hd => nomatch hd⟩

theorem bridge (ha : Agree js.toJetRoot k t) (he : eval js env t x = some y)
    (hw : wp js env k Q (toU x) tr) : Q (toU y) (evalTrace js env t x tr) :=
  (wp_bridge ha he).1 hw

theorem wp_of_eval (hd : k.isDet = true) (ha : Agree js.toJetRoot k t)
    (he : eval js env t x = some y) (hq : Q (toU y) (evalTrace js env t x tr)) :
    wp js env k Q (toU x) tr :=
  (wp_bridge ha he).2 hd hq

-- Generate equation lemmas here so downstream modules cannot acquire them.
private theorem eqns_owned : True :=
  let _ := @Skel.cmr.eq_1
  let _ := @Skel.cmr.eq_def
  let _ := @Skel.isDet.eq_1
  let _ := @Skel.isDet.eq_def
  let _ := @evalTrace.eq_1
  let _ := @evalTrace.eq_def
  let _ := @wp.eq_1
  let _ := @wp.eq_def
  trivial

end Simplicity2Lean
