import Mathlib

def squareTail (n₀ : ℕ) : Set ℤ :=
  {z | ∃ n : ℤ, (n₀ : ℤ) ≤ n ∧ z = n ^ 2}

def integerDifference (A : Set ℤ) : Set ℤ :=
  {z | ∃ a ∈ A, ∃ b ∈ A, a - b = z}

def iteratedDifference (A : Set ℤ) : ℕ → Set ℤ
  | 0 => A
  | k + 1 => integerDifference (iteratedDifference A k)

def wishpool_target_prop : Prop :=
  ∀ n₀ : ℕ,
    iteratedDifference (squareTail n₀) 0 = squareTail n₀ ∧
    iteratedDifference (squareTail n₀) 1 =
      {z | z = 0 ∨
        (z % 2 = 1 ∧ 2 * (n₀ : ℤ) + 1 ≤ |z|) ∨
        (z % 4 = 0 ∧ 4 * ((n₀ : ℤ) + 1) ≤ |z|)} ∧
    (∀ k : ℕ, 2 ≤ k → iteratedDifference (squareTail n₀) k = Set.univ) ∧
    (⋃ k : ℕ, iteratedDifference (squareTail n₀) (k + 1)) = Set.univ ∧
    IsLeast {k : ℕ | iteratedDifference (squareTail n₀) k =
      iteratedDifference (squareTail n₀) (k + 1)} 2
