import Mathlib

/-- The general position coefficients for t parts of size r, by Rather's (3.5). -/
def RatherBalancedMultipartiteGP.coeff (r t k : ℕ) : ℕ :=
  if k = 0 then 1
  else if k = 1 then t * r
  else Nat.choose t k * r ^ k + t * Nat.choose r k

/-- Weak increase up to a peak and weak decrease through the degree. -/
def RatherBalancedMultipartiteGP.IsUnimodal (r t : ℕ) : Prop :=
  ∃ m : ℕ, m ≤ max r t ∧
    (∀ k : ℕ, k < m →
      RatherBalancedMultipartiteGP.coeff r t k ≤ RatherBalancedMultipartiteGP.coeff r t (k + 1)) ∧
    (∀ k : ℕ, m ≤ k → k < max r t →
      RatherBalancedMultipartiteGP.coeff r t (k + 1) ≤ RatherBalancedMultipartiteGP.coeff r t k)

/-- A proposed binomial-inequality criterion for Rather's unimodality classification. -/
def wishpool_target_prop : Prop :=
  ∀ r t : ℕ, 1 ≤ r → 2 ≤ t →
    (RatherBalancedMultipartiteGP.IsUnimodal r t ↔
      r ≤ 2 * t + 3 ∨ r ^ t + t * Nat.choose r t ≤ t * Nat.choose r (t + 1))
