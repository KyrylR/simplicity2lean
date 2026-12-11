namespace Simplicity2Lean

/-- Untyped value universe used by `Skel` and demonic `wp` so safety proofs stay
invariant under post-pruning principal re-typing. -/
inductive UVal where
  | unit : UVal
  | inl  : UVal → UVal
  | inr  : UVal → UVal
  | pair : UVal → UVal → UVal

end Simplicity2Lean
