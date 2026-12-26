module

public import Mathlib.Combinatorics.SimpleGraph.Finite
public import Mathlib.Data.Finset.Card
public import Mathlib.Tactic.Tauto
public import Mathlib.Tactic

@[expose] public section

open Finset

open scoped Classical

namespace Matboy

set_option maxHeartbeats 1000000

variable {V : Type*}

def bound (d : ℕ) : ℕ :=
  if d = 0 then 0 else 2 * (d * (d - 1)) + 1

/-- Proper edge colouring with empty two-colour cores. -/
structure Valid (G : SimpleGraph V) (s : Finset V)
    (k : ℕ) (c : V → V → ℕ) : Prop where
  symm : ∀ x y, c x y = c y x
  palette : ∀ x ∈ s, ∀ y ∈ s, G.Adj x y → c x y < k
  proper : ∀ x ∈ s, ∀ y ∈ s, ∀ z ∈ s,
    G.Adj x y → G.Adj x z → c x y = c x z → y = z
  forest : ∀ T : Set V, T.Nonempty → (∀ x ∈ T, x ∈ s) →
    ∀ a b : ℕ,
    (∀ x ∈ T, ∃ y ∈ T, ∃ z ∈ T,
      y ≠ z ∧ G.Adj x y ∧ G.Adj x z ∧
      (c x y = a ∨ c x y = b) ∧
      (c x z = a ∨ c x z = b)) → False

def Colorable [Fintype V] (G : SimpleGraph V) (k : ℕ) : Prop :=
  ∃ c : V → V → ℕ, Valid G univ k c

def Fits (p : Finset ℕ) (N : Finset V)
    (S : V → Finset ℕ) (f : V → ℕ) : Prop :=
  ∀ i ∈ N, ∀ j ∈ N,
    f i ∈ p ∧ (f i = f j → i = j) ∧
    (f i ∉ S j ∨ f j ∉ S i)

def Supply (V : Type*) (d k : ℕ) : Prop :=
  ∀ (N : Finset V) (S : V → Finset ℕ),
    N.card ≤ d →
    (∀ i ∈ N, (S i).card < d ∧ S i ⊆ range k) →
    ∃ f, Fits (range k) N S f

variable [Fintype V]

/-- Both upper bounds, including graphs of maximum degree zero. -/
theorem matboy (G : SimpleGraph V) [DecidableRel G.Adj] :
    (G.maxDegree ≤ 3 → Colorable G (G.maxDegree + 2)) ∧
    Colorable G (bound G.maxDegree) ∧
    bound G.maxDegree ≤ 2 * G.maxDegree ^ 2 := by
  sorry

/-- Lower bound for nonempty d-regular graphs with d ≥ 2. -/
theorem regular_lower (G : SimpleGraph V) [DecidableRel G.Adj]
    {d k : ℕ} (hne : Nonempty V) (hd : 2 ≤ d)
    (hr : ∀ x, G.degree x = d) (h : Colorable G k) :
    d + 1 ≤ k := by
  sorry

end Matboy
