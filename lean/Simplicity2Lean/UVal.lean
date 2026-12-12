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

theorem toU_inj {A : Ty} {x y : A.Sem} (h : toU x = toU y) : x = y := by
  induction A with
  | unit => rfl
  | sum _ _ l r =>
    cases x <;> cases y <;> unfold toU at h <;> try contradiction
    · exact congrArg Sum.inl (l (UVal.inl.inj h))
    · exact congrArg Sum.inr (r (UVal.inr.inj h))
  | prod _ _ l r =>
    obtain ⟨h₁, h₂⟩ := UVal.pair.inj h
    exact Prod.ext (l h₁) (r h₂)

/-- Use the same high/low split as `Ty.wordEquiv`, without constructing the type tree. -/
def toU_word : (n : Nat) → BitVec (2 ^ n) → UVal
  | 0, w => if w.getLsbD 0 then .inr .unit else .inl .unit
  | n + 1, w => .pair (toU_word n (w.extractLsb' (2 ^ n) (2 ^ n)))
      (toU_word n (w.extractLsb' 0 (2 ^ n)))

theorem toU_word_succ (n : Nat) (w : BitVec (2 ^ (n + 1))) :
    toU_word (n + 1) w = .pair (toU_word n (w.extractLsb' (2 ^ n) (2 ^ n)))
      (toU_word n (w.extractLsb' 0 (2 ^ n))) := rfl

theorem toU_word_eq (n : Nat) (w : BitVec (2 ^ n)) :
    toU ((Ty.wordEquiv n).invFun w) = toU_word n w := by
  induction n with
  | zero => simp only [Ty.wordEquiv, toU_word]; cases w.getLsbD 0 <;> rfl
  | succ n ih => simp only [Ty.wordEquiv, Ty.word, toU, toU_word_succ, ih]

theorem jet_wp_elim {A B : Ty} {f : A.Sem → Option B.Sem} {a : A.Sem} {Q : UVal → Prop}
    (h : ∀ b, f a = some b → Q (toU b)) :
    ∀ a' b, toU a' = toU a → f a' = some b → Q (toU b) := by
  intro a' b e
  exact toU_inj e ▸ h b

end Simplicity2Lean
