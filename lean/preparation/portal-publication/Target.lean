import Mathlib.Combinatorics.SimpleGraph.Basic
import Mathlib.Combinatorics.SimpleGraph.Metric

universe u

/-- A vertex simultaneously on shortest paths for all three pairs. -/
def hellmuthIsTripleMedian {V : Type u} (G : SimpleGraph V) (x y z m : V) : Prop :=
  G.dist x m + G.dist m y = G.dist x y ∧
  G.dist x m + G.dist m z = G.dist x z ∧
  G.dist y m + G.dist m z = G.dist y z

/-- A median-consistent vertex, also called a medico. -/
def hellmuthIsMedico {V : Type u} (G : SimpleGraph V) (root : V) : Prop :=
  ∀ x y : V, ∃! m : V, hellmuthIsTripleMedian G root x y m

/-- The Boolean triples other than the deleted cube vertex (1, 1, 1). -/
abbrev HellmuthDeletedCubeVertex := {v : Fin 3 → Bool // v ≠ fun _ => true}

/-- The induced graph on the seven remaining vertices of the 3-cube. -/
def hellmuthDeletedCube : SimpleGraph HellmuthDeletedCubeVertex where
  Adj x y := ∃! i : Fin 3, x.val i ≠ y.val i
  symm := ⟨by
    intro x y h
    obtain ⟨i, hi, huniq⟩ := h
    exact ⟨i, Ne.symm hi, fun j hj => huniq j (Ne.symm hj)⟩⟩
  loopless := ⟨by
    intro x h
    obtain ⟨i, hi, _⟩ := h
    exact hi rfl⟩

/-- Hellmuth and Thekkumpadan Puthiyaveedu, Problem 1. Graph embeddings give
induced copies by preserving and reflecting adjacency. -/
def wishpool_target_prop : Prop :=
  ∀ (V : Type u) [Finite V] (G : SimpleGraph V) (k : ℕ),
    0 < k → G.Connected →
    Nonempty (Fin k ↪ {v : V // hellmuthIsMedico G v}) →
    (¬ ∀ v : V, hellmuthIsMedico G v) →
    Nonempty (hellmuthDeletedCube ↪g G) ∨
      Nonempty (completeBipartiteGraph (Fin 2) (Fin 3) ↪g G)
