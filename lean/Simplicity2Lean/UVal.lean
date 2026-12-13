import SimplicityCore.Spec.Ty

open Simplicity

namespace Simplicity2Lean

/-- Erase types so the same predicate applies after pruning and retyping. -/
inductive UVal | unit | inl (a : UVal) | inr (b : UVal) | pair (a b : UVal)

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

/-- Erased value of a constant `2^n`-bit word. -/
def toU_word (n : Nat) (w : BitVec (2 ^ n)) : UVal := toU ((Ty.wordEquiv n).invFun w)

theorem toU_eq_word {n : Nat} {w : BitVec (2 ^ n)} {x : (Ty.word n).Sem}
    (h : toU x = toU_word n w) : x = (Ty.wordEquiv n).invFun w := toU_inj h

theorem jet_wp_elim {A B : Ty} {f : A.Sem → Option B.Sem} {a : A.Sem}
    {Q : A.Sem → B.Sem → Prop} (h : ∀ b, f a = some b → Q a b) :
    ∀ a' b', toU a' = toU a → f a' = some b' → Q a' b' :=
  fun _ b' e => toU_inj e ▸ h b'

theorem jet_wp_val {A B : Ty} {f : A.Sem → Option B.Sem} {a : A.Sem} {b : B.Sem}
    {Q : A.Sem → B.Sem → Prop} (he : f a = some b) (hq : Q a b) :
    ∀ a' b', toU a' = toU a → f a' = some b' → Q a' b' :=
  jet_wp_elim fun _ h => Option.some.inj (he.symm.trans h) ▸ hq

theorem jet_wp_unit {B : Ty} {f : Ty.unit.Sem → Option B.Sem} {b : B.Sem}
    {Q : Ty.unit.Sem → B.Sem → Prop} (he : f () = some b) (hq : Q () b) :
    ∀ a' b', toU (A := .unit) a' = .unit → f a' = some b' → Q a' b' :=
  jet_wp_val (A := .unit) he hq

private theorem eqns_owned : True :=
  let _ := @toU.eq_1; let _ := @toU.eq_def; let _ := @toU_word.eq_1; trivial

end Simplicity2Lean
