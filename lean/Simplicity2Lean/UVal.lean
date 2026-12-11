namespace Simplicity2Lean

/-- Untyped value universe used by `Skel` and demonic `wp` so safety proofs stay
invariant under post-pruning principal re-typing (M1). -/
inductive UVal where
  | unit : UVal
  | inl  : UVal → UVal
  | inr  : UVal → UVal
  | pair : UVal → UVal → UVal
  deriving DecidableEq, Repr

end Simplicity2Lean
