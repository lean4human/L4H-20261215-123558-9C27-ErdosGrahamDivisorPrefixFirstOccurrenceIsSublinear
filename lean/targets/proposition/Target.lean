import Mathlib

open scoped BigOperators

def erdos468PrefixSum (n t : ℕ) : ℕ :=
  ∑ d ∈ n.divisors.filter (fun d => 1 < d ∧ d ≤ t), d

def erdos468SmallWitness (N : ℕ) (ε : ℝ) : Prop :=
  ∃ n t : ℕ, 2 ≤ n ∧ t ∈ n.divisors ∧ 1 < t ∧
    erdos468PrefixSum n t = N ∧ (n : ℝ) ≤ ε * (N : ℝ)

def wishpool_target_prop : Prop :=
  ∀ ε : ℝ, 0 < ε → ∃ N₀ : ℕ, 2 ≤ N₀ ∧
    ∀ N : ℕ, N₀ ≤ N → erdos468SmallWitness N ε
