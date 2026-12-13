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

/-- Whether a skeleton has no `witness` or `hidden` nodes, so its outcome is
uniquely determined by the input value. -/
def Skel.isDet : Skel J → Bool
  | .iden | .unit | .fail _ _ | .word _ _ | .jet _ => true
  | .injl t | .injr t | .take t | .drop t => t.isDet
  | .comp s t | .case s t | .pair s t => s.isDet && t.isDet
  | .witness | .hidden _ => false

/-- An assertion supplies only the commitment of the branch it pruned. -/
inductive Agree (jr : Merkle.JetRoot J) : Skel J → {A B : Ty} → Term J A B → Prop where
  | iden {A} : Agree jr .iden (.iden (A := A))
  | comp {A B C l r} {s : Term J A B} {t : Term J B C} :
      Agree jr l s → Agree jr r t → Agree jr (.comp l r) (.comp s t)
  | unit {A} : Agree jr .unit (.unit (A := A))
  | injl {A B C k} {t : Term J A B} :
      Agree jr k t → Agree jr (.injl k) (.injl (C := C) t)
  | injr {A B C k} {t : Term J A C} :
      Agree jr k t → Agree jr (.injr k) (.injr (B := B) t)
  | case {A B C D l r} {s : Term J (.prod A C) D} {t : Term J (.prod B C) D} :
      Agree jr l s → Agree jr r t → Agree jr (.case l r) (.case s t)
  | pair {A B C l r} {s : Term J A B} {t : Term J A C} :
      Agree jr l s → Agree jr r t → Agree jr (.pair l r) (.pair s t)
  | take {A B C k} {t : Term J A C} :
      Agree jr k t → Agree jr (.take k) (.take (B := B) t)
  | drop {A B C k} {t : Term J B C} :
      Agree jr k t → Agree jr (.drop k) (.drop (A := A) t)
  | case_assertl {A B C D l r} {s : Term J (.prod A C) D} {h} :
      Agree jr l s → r.cmr jr = h → Agree jr (.case l r) (.assertl (B := B) s h)
  | case_assertr {A B C D l r} {t : Term J (.prod B C) D} {h} :
      l.cmr jr = h → Agree jr r t → Agree jr (.case l r) (.assertr (A := A) h t)
  | fail {A B h₁ h₂} :
      Agree jr (.fail h₁ h₂) (.fail (A := A) (B := B) h₁ h₂)
  | witness {A} {B : Ty} {b : B.Sem} : Agree jr .witness (.witness (A := A) b)
  | word {n w} : Agree jr (.word n w) (.word n w)
  | jet {A B} {j : J A B} : Agree jr (.jet j) (.jet j)
  | hidden {A B} {t : Term J A B} {h} :
      Merkle.cmr jr t = h → Agree jr (.hidden h) t

variable {A B : Ty} {k : Skel J} {t : Term J A B}

theorem agree_cmr {jr : Merkle.JetRoot J} (h : Agree jr k t) :
    k.cmr jr = Merkle.cmr jr t := by
  induction h <;> simp only [Skel.cmr, Merkle.cmr, *]

/-- A single successful jet invocation executed during evaluation. -/
structure JetCall (J : Ty → Ty → Type) where
  {A B : Ty}
  jet : J A B
  arg : A.Sem
  res : B.Sem

variable {Env : Type}

/-- Successful jet invocations accumulated along an evaluation of `t` on `x`,
matching short-circuit evaluation order on both succeeding and failing runs. -/
def evalTrace (js : JetSem J Env) (env : Env) :
    {A B : Ty} → Term J A B → A.Sem → List (JetCall J) → List (JetCall J)
  | _, _, .iden, _, tr | _, _, .unit, _, tr | _, _, .fail _ _, _, tr
  | _, _, .witness _, _, tr | _, _, .word _ _, _, tr => tr
  | _, _, .injl t, x, tr | _, _, .injr t, x, tr => evalTrace js env t x tr
  | _, _, .take t, (a, _), tr => evalTrace js env t a tr
  | _, _, .drop t, (_, b), tr => evalTrace js env t b tr
  | _, _, .case s _, (.inl a, c), tr => evalTrace js env s (a, c) tr
  | _, _, .case _ t, (.inr b, c), tr => evalTrace js env t (b, c) tr
  | _, _, .assertl s _, (.inl a, c), tr => evalTrace js env s (a, c) tr
  | _, _, .assertl _ _, (.inr _, _), tr => tr
  | _, _, .assertr _ t, (.inr b, c), tr => evalTrace js env t (b, c) tr
  | _, _, .assertr _ _, (.inl _, _), tr => tr
  | _, _, .comp s t, x, tr =>
    let tr₁ := evalTrace js env s x tr
    match eval js env s x with
    | some y => evalTrace js env t y tr₁
    | none => tr₁
  | _, _, .pair s t, x, tr =>
    let tr₁ := evalTrace js env s x tr
    match eval js env s x with
    | some _ => evalTrace js env t x tr₁
    | none => tr₁
  | _, _, .disconnect s t, x, tr =>
    let arg := ((Ty.wordEquiv 8).invFun (Merkle.cmr js.toJetRoot t).toBitVec, x)
    let tr₁ := evalTrace js env s arg tr
    match eval js env s arg with
    | some (_, mid) => evalTrace js env t mid tr₁
    | none => tr₁
  | _, _, .jet j, x, tr =>
    match js.sem j env x with
    | some y => ⟨j, x, y⟩ :: tr
    | none => tr

/-- All successful outcomes must satisfy the postcondition over the final
erased value and executed jet trace. An unknown subtree must be unreachable,
while failure has no successful outcome. -/
def wp (js : JetSem J Env) (env : Env) :
    Skel J → (UVal → List (JetCall J) → Prop) → UVal → List (JetCall J) → Prop
  | .iden => fun Q x tr => Q x tr
  | .comp s t => fun Q => wp js env s (wp js env t Q)
  | .unit => fun Q _ tr => Q .unit tr
  | .injl t => fun Q => wp js env t (fun y => Q (.inl y))
  | .injr t => fun Q => wp js env t (fun y => Q (.inr y))
  | .case s t => fun Q x tr => match x with
    | .pair (.inl a) c => wp js env s Q (.pair a c) tr
    | .pair (.inr b) c => wp js env t Q (.pair b c) tr
    | _ => True
  | .pair s t => fun Q x => wp js env s (fun a => wp js env t (fun b => Q (.pair a b)) x) x
  | .take t => fun Q x tr => match x with
    | .pair a _ => wp js env t Q a tr
    | _ => True
  | .drop t => fun Q x tr => match x with
    | .pair _ b => wp js env t Q b tr
    | _ => True
  | .fail _ _ => fun _ _ _ => True
  | .witness => fun Q _ tr => ∀ u, Q u tr
  | .word n w => fun Q _ tr => Q (toU_word n w) tr
  | .jet (A := A) (B := B) j => fun Q x tr =>
    ∀ (a : A.Sem) (b : B.Sem), toU a = x → js.sem j env a = some b → Q (toU b) (⟨j, a, b⟩ :: tr)
  | .hidden _ => fun _ _ _ => False

variable {js : JetSem J Env} {env : Env}

theorem evalTrace_sound {x : A.Sem} {tr : List (JetCall J)}
    (h : ∀ c ∈ tr, js.sem c.jet env c.arg = some c.res) :
    ∀ c ∈ evalTrace js env t x tr, js.sem c.jet env c.arg = some c.res := by
  induction t generalizing tr with
  | iden | unit | fail | witness | word => exact h
  | injl _ ih | injr _ ih | take _ ih | drop _ ih => exact ih h
  | case _ _ l r => rcases x with ⟨a | b, c⟩; exact l h; exact r h
  | assertl _ _ ih => rcases x with ⟨a | b, c⟩; exact ih h; exact h
  | assertr _ _ ih => rcases x with ⟨a | b, c⟩; exact h; exact ih h
  | comp _ _ l r | pair _ _ l r | disconnect _ _ l r =>
    unfold evalTrace; dsimp only; split
    · exact r (l h)
    · exact l h
  | jet j =>
    unfold evalTrace
    cases he : js.sem j env x with
    | none => exact h
    | some y => exact List.forall_mem_cons.mpr ⟨he, h⟩

theorem evalTrace_subset {x : A.Sem} {tr : List (JetCall J)} :
    tr ⊆ evalTrace js env t x tr := by
  induction t generalizing tr with
  | iden | unit | fail | witness | word => exact List.Subset.refl tr
  | injl _ ih | injr _ ih | take _ ih | drop _ ih => exact ih
  | case _ _ l r => rcases x with ⟨a | b, c⟩; exact l; exact r
  | assertl _ _ ih => rcases x with ⟨a | b, c⟩; exact ih; exact List.Subset.refl tr
  | assertr _ _ ih => rcases x with ⟨a | b, c⟩; exact List.Subset.refl tr; exact ih
  | comp _ _ l r | pair _ _ l r | disconnect _ _ l r =>
    unfold evalTrace; dsimp only; split
    · exact List.Subset.trans l r
    · exact l
  | jet j =>
    unfold evalTrace
    cases js.sem j env x with
    | none => exact List.Subset.refl tr
    | some _ => exact List.subset_cons_self _ _

theorem wp_weaken {Q₁ Q₂ : UVal → List (JetCall J) → Prop} {x : UVal} {tr : List (JetCall J)}
    (h : ∀ u tr', tr ⊆ tr' → Q₁ u tr' → Q₂ u tr') :
    wp js env k Q₁ x tr → wp js env k Q₂ x tr := by
  induction k generalizing Q₁ Q₂ x tr with
  | iden | unit | word => exact h _ _ (List.Subset.refl _)
  | comp _ _ l r => exact l fun _ _ sub => r fun _ _ sub' => h _ _ (sub.trans sub')
  | injl _ ih | injr _ ih => exact ih fun _ _ sub => h _ _ sub
  | case _ _ l r =>
    unfold wp
    split <;> first | exact l h | exact r h | exact id
  | pair _ _ l r => exact l fun _ _ sub => r fun _ _ sub' => h _ _ (sub.trans sub')
  | take _ ih | drop _ ih => cases x <;> first | exact ih h | exact id
  | fail | hidden => exact id
  | witness => exact fun hw u => h u _ (List.Subset.refl _) (hw u)
  | jet => exact fun hw a b e f => h _ _ (List.subset_cons_self _ _) (hw a b e f)

theorem wp_mono {Q₁ Q₂ : UVal → List (JetCall J) → Prop} {x : UVal} {tr : List (JetCall J)}
    (h : ∀ u tr', Q₁ u tr' → Q₂ u tr') :
    wp js env k Q₁ x tr → wp js env k Q₂ x tr :=
  wp_weaken fun u tr' _ => h u tr'

theorem wp_subset {Q : UVal → List (JetCall J) → Prop} {x : UVal} {tr : List (JetCall J)} :
    wp js env k (fun u tr' => tr ⊆ tr' → Q u tr') x tr → wp js env k Q x tr :=
  wp_weaken fun _ _ sub h => h sub

theorem wp_frame {R : List (JetCall J) → Prop} {Q : UVal → List (JetCall J) → Prop}
    {x : UVal} {tr : List (JetCall J)}
    (hm : ∀ {tr₁ tr₂}, tr₁ ⊆ tr₂ → R tr₁ → R tr₂) (hr : R tr) :
    wp js env k (fun u tr' => R tr' → Q u tr') x tr → wp js env k Q x tr :=
  wp_weaken fun _ _ sub h => h (hm sub hr)

theorem wp_mem {c : JetCall J} {Q : UVal → List (JetCall J) → Prop}
    {x : UVal} {tr : List (JetCall J)} (hc : c ∈ tr) :
    wp js env k (fun u tr' => c ∈ tr' → Q u tr') x tr → wp js env k Q x tr :=
  wp_weaken fun _ _ sub h => h (sub hc)

theorem bridge {x : A.Sem} {y : B.Sem} {tr : List (JetCall J)}
    {Q : UVal → List (JetCall J) → Prop}
    (ha : Agree js.toJetRoot k t) (he : eval js env t x = some y)
    (hw : wp js env k Q (toU x) tr) : Q (toU y) (evalTrace js env t x tr) := by
  induction ha generalizing Q tr with
  | iden | unit => cases he; exact hw
  | comp _ _ l r =>
    obtain ⟨_, h₁, h₂⟩ := Option.bind_eq_some_iff.mp he
    simp only [evalTrace, h₁]; exact r h₂ (l h₁ hw)
  | injl _ ih | injr _ ih =>
    obtain ⟨_, h, e⟩ := Option.bind_eq_some_iff.mp he
    cases e; exact ih h hw
  | case _ _ l r => rcases x with ⟨a | b, c⟩; exact l (x := (a, c)) he hw; exact r (x := (b, c)) he hw
  | pair _ _ l r =>
    obtain ⟨_, h₁, hrest⟩ := Option.bind_eq_some_iff.mp he
    obtain ⟨_, h₂, e⟩ := Option.bind_eq_some_iff.mp hrest
    cases e; simp only [evalTrace, h₁]; exact r h₂ (l h₁ hw)
  | take _ ih => exact ih (x := x.1) he hw
  | drop _ ih => exact ih (x := x.2) he hw
  | case_assertl _ _ ih => rcases x with ⟨a | b, c⟩; exact ih (x := (a, c)) he hw; cases he
  | case_assertr _ _ ih => rcases x with ⟨a | b, c⟩; cases he; exact ih (x := (b, c)) he hw
  | fail => cases he
  | witness => exact hw _
  | word => cases he; rw [toU_word_eq]; exact hw
  | jet =>
    change js.sem _ env x = some y at he
    simp only [evalTrace, he]; exact hw x y rfl he
  | hidden => exact False.elim hw

theorem wp_of_eval {x : A.Sem} {y : B.Sem} {tr : List (JetCall J)}
    {Q : UVal → List (JetCall J) → Prop}
    (hd : k.isDet = true) (ha : Agree js.toJetRoot k t)
    (he : eval js env t x = some y) (hq : Q (toU y) (evalTrace js env t x tr)) :
    wp js env k Q (toU x) tr := by
  induction ha generalizing Q tr with
  | iden | unit => cases he; exact hq
  | comp _ _ l r =>
    obtain ⟨hdl, hdr⟩ := Bool.and_eq_true_iff.mp hd
    obtain ⟨_, h₁, h₂⟩ := Option.bind_eq_some_iff.mp he
    simp only [evalTrace, h₁] at hq
    exact l hdl h₁ (r hdr h₂ hq)
  | injl _ ih | injr _ ih =>
    obtain ⟨_, h, e⟩ := Option.bind_eq_some_iff.mp he
    cases e; exact ih hd h hq
  | case _ _ l r =>
    obtain ⟨hdl, hdr⟩ := Bool.and_eq_true_iff.mp hd
    rcases x with ⟨a | b, c⟩
    · exact l hdl (x := (a, c)) he hq
    · exact r hdr (x := (b, c)) he hq
  | pair _ _ l r =>
    obtain ⟨hdl, hdr⟩ := Bool.and_eq_true_iff.mp hd
    obtain ⟨_, h₁, hrest⟩ := Option.bind_eq_some_iff.mp he
    obtain ⟨_, h₂, e⟩ := Option.bind_eq_some_iff.mp hrest
    cases e; simp only [evalTrace, h₁] at hq
    exact l hdl h₁ (r hdr h₂ hq)
  | take _ ih => exact ih hd (x := x.1) he hq
  | drop _ ih => exact ih hd (x := x.2) he hq
  | case_assertl _ _ ih =>
    obtain ⟨hdl, _⟩ := Bool.and_eq_true_iff.mp hd
    rcases x with ⟨a | b, c⟩; exact ih hdl (x := (a, c)) he hq; cases he
  | case_assertr _ _ ih =>
    obtain ⟨_, hdr⟩ := Bool.and_eq_true_iff.mp hd
    rcases x with ⟨a | b, c⟩; cases he; exact ih hdr (x := (b, c)) he hq
  | fail => cases he
  | witness | hidden => cases hd
  | word => cases he; rwa [toU_word_eq] at hq
  | jet =>
    change js.sem _ env x = some y at he
    simp only [evalTrace, he] at hq
    exact jet_wp_val he hq

end Simplicity2Lean
