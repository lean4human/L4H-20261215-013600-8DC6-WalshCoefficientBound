import Mathlib.Data.Fintype.Powerset
import Mathlib.Algebra.BigOperators.Group.Finset.Basic
import Mathlib.Analysis.Real.Sqrt

open scoped BigOperators

abbrev Family (n : ℕ) := Finset (Finset (Fin n))

def downset {n : ℕ} (F : Family n) : Prop :=
  ∀ A ∈ F, ∀ B ⊆ A, B ∈ F

def unnormalizedWalsh {n : ℕ} (F : Family n) (S : Finset (Fin n)) : ℤ :=
  ∑ A ∈ F, (-1 : ℤ) ^ (S ∩ A).card

def wishpool_target_prop : Prop :=
  ∀ n : ℕ, ∀ F : Family n, downset F → ∀ S : Finset (Fin n), ∀ i ∈ S,
    |unnormalizedWalsh F S| ≤ unnormalizedWalsh F {i}
