import SimplicityCore.Spec.Ty

open Simplicity

namespace Simplicity2Lean

/-- Erase types so the same predicate applies after pruning and retyping. -/
inductive UVal where
  | unit : UVal
  | inl  : UVal → UVal
  | inr  : UVal → UVal
  | pair : UVal → UVal → UVal

def toU : {A : Ty} → A.Sem → UVal
  | .unit, _ => .unit
  | .sum _ _, .inl a => .inl (toU a)
  | .sum _ _, .inr b => .inr (toU b)
  | .prod _ _, (a, b) => .pair (toU a) (toU b)

theorem toU_inj : {A : Ty} → {x y : A.Sem} → toU x = toU y → x = y
  | .unit, (), (), _ => rfl
  | .sum _ _, .inl _, .inl _, h => congrArg Sum.inl (toU_inj (UVal.inl.inj h))
  | .sum _ _, .inr _, .inr _, h => congrArg Sum.inr (toU_inj (UVal.inr.inj h))
  | .prod _ _, (_, _), (_, _), h =>
    let ⟨h₁, h₂⟩ := UVal.pair.inj h
    Prod.ext (toU_inj h₁) (toU_inj h₂)

/-- Use the same high/low split as `Ty.wordEquiv`, without constructing the type tree. -/
def toU_word : (n : Nat) → BitVec (2 ^ n) → UVal
  | 0, w => if w.getLsbD 0 then .inr .unit else .inl .unit
  | n + 1, w => .pair (toU_word n (w.extractLsb' (2 ^ n) (2 ^ n)))
      (toU_word n (w.extractLsb' 0 (2 ^ n)))

theorem toU_word_succ (n : Nat) (w : BitVec (2 ^ (n + 1))) :
    toU_word (n + 1) w = .pair (toU_word n (w.extractLsb' (2 ^ n) (2 ^ n)))
      (toU_word n (w.extractLsb' 0 (2 ^ n))) := rfl

theorem toU_word_eq : (n : Nat) → (w : BitVec (2 ^ n)) →
    toU ((Ty.wordEquiv n).invFun w) = toU_word n w
  | 0, w => by simp only [Ty.wordEquiv, toU_word]; cases w.getLsbD 0 <;> rfl
  | n + 1, w => congr (congrArg UVal.pair (toU_word_eq n _)) (toU_word_eq n _)

theorem toU_eq_word {n : Nat} {w : BitVec (2 ^ n)} {x : (Ty.word n).Sem}
    (h : toU x = toU_word n w) : x = (Ty.wordEquiv n).invFun w :=
  toU_inj (h.trans (toU_word_eq n w).symm)

theorem jet_wp_elim {A B : Ty} {f : A.Sem → Option B.Sem} {a : A.Sem} {Q : A.Sem → B.Sem → Prop}
    (h : ∀ b, f a = some b → Q a b) :
    ∀ a' b, toU a' = toU a → f a' = some b → Q a' b :=
  fun _ b e => toU_inj e ▸ h b

theorem jet_wp_val {A B : Ty} {f : A.Sem → Option B.Sem} {a : A.Sem} {b : B.Sem}
    {Q : A.Sem → B.Sem → Prop} (he : f a = some b) (hq : Q a b) :
    ∀ a' b', toU a' = toU a → f a' = some b' → Q a' b' :=
  jet_wp_elim fun _ h => Option.some.inj (he.symm.trans h) ▸ hq

theorem jet_wp_unit {B : Ty} {f : Ty.unit.Sem → Option B.Sem} {b : B.Sem}
    {Q : Ty.unit.Sem → B.Sem → Prop} (he : f () = some b) (hq : Q () b) :
    ∀ a' b', toU (A := .unit) a' = .unit → f a' = some b' → Q a' b' :=
  jet_wp_val (A := .unit) he hq

theorem jet_wp_pair {A B C : Ty} {f : (Ty.prod A B).Sem → Option C.Sem} {a : A.Sem} {b : B.Sem}
    {Q : (Ty.prod A B).Sem → C.Sem → Prop} (h : ∀ c, f (a, b) = some c → Q (a, b) c) :
    ∀ p c, toU (A := .prod A B) p = .pair (toU a) (toU b) → f p = some c → Q p c :=
  jet_wp_elim (A := .prod A B) (a := (a, b)) h

end Simplicity2Lean
