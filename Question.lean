module
public import Mathlib.Analysis.MeanInequalities

@[expose] public section

-- Adapted from FormalConjecturesForMathlib/Combinatorics/Hypergraph/Finite.lean (Apache-2.0)
namespace Finset
variable {V : Type*}
def IsUniform (H : Finset (Finset V)) (r : ℕ) : Prop := ∀ e ∈ H, e.card = r
def hypergraphInduce [DecidableEq V] (H : Finset (Finset V)) (S : Finset V) : Finset (Finset V) :=
  H.filter (· ⊆ S)
end Finset
/- Type comparison only. Derived from the Formal Conjectures Authors'
   Erdős problem 1075 under Apache-2.0. SHA-256 of the input statement file
   31c46bf0be82a0d7967b43d2320d734bae8356804a3ce4ec45df20dc37953e20 -/
namespace StatementReview
open Filter

/-- Erdős 1075. A counterexample to the uniform hypergraph jump assertion. Uniformity five suffices to refute the universal quantifier. -/
theorem solve1075 : ¬ (∀ r : ℕ, 3 ≤ r → ∃ c : ℝ, (r : ℝ)⁻¹ ^ r < c ∧
    ∀ ε : ℝ, 0 < ε → ∃ m : ℕ → ℕ, Tendsto m atTop atTop ∧
      ∀ᶠ n : ℕ in atTop, ∀ H : Finset (Finset (Fin n)),
        H.IsUniform r → (1 + ε) * ((n : ℝ) / r) ^ r ≤ H.card →
          ∃ S : Finset (Fin n), S.card = m n ∧
            c * (S.card : ℝ) ^ r ≤ (H.hypergraphInduce S).card) :=
  by sorry
end StatementReview
