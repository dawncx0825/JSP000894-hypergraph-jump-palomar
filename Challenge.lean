module
/-
Copyright 2026 The Formal Conjectures Authors.
Adapted from FormalConjectures/ErdosProblems/1075.lean and
FormalConjecturesForMathlib/Combinatorics/Hypergraph/Finite.lean.
Licensed under the Apache License, Version 2.0.
The proposed universal statement is isolated as a proposition.
-/
public import Mathlib.Analysis.MeanInequalities

@[expose] public section


open Filter

def Finset.IsUniform {V : Type*} (H : Finset (Finset V)) (r : ℕ) : Prop :=
  ∀ e ∈ H, e.card = r

def Finset.hypergraphInduce {V : Type*} [DecidableEq V] (H : Finset (Finset V))
    (S : Finset V) : Finset (Finset V) := H.filter (· ⊆ S)

namespace Erdos1075
def Statement : Prop :=
    ∀ r : ℕ, 3 ≤ r → ∃ c : ℝ, (r : ℝ)⁻¹ ^ r < c ∧
    ∀ ε : ℝ, 0 < ε → ∃ m : ℕ → ℕ, Tendsto m atTop atTop ∧
      ∀ᶠ n : ℕ in atTop, ∀ H : Finset (Finset (Fin n)),
        H.IsUniform r → (1 + ε) * ((n : ℝ) / r) ^ r ≤ H.card →
          ∃ S : Finset (Fin n), S.card = m n ∧
            c * (S.card : ℝ) ^ r ≤ (H.hypergraphInduce S).card
end Erdos1075
