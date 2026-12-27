import Mathlib.Logic.Equiv.Fin.Rotate
import Mathlib.Data.Fintype.Card
import Mathlib.Data.Nat.Choose.Basic
import Mathlib.Data.Set.Lattice.Disjoint
import Mathlib.Data.Set.Lattice.Image

def PacksDirectedCycles {V : Type} (A : V → V → Prop) (r : ℕ) : Prop :=
  ∃ (m : Fin r → ℕ) (c : ∀ i, Fin (m i) → V),
    (∀ i, 0 < m i ∧ Function.Injective (c i) ∧
      ∀ j, A (c i j) (c i (finRotate (m i) j))) ∧
    ∀ i j, i ≠ j →
      Disjoint (Set.range fun a => (c i a, c i (finRotate (m i) a)))
        (Set.range fun b => (c j b, c j (finRotate (m j) b)))

def wishpool_target_prop : Prop :=
  ∀ k r : ℕ, PacksDirectedCycles (fun u v : Fin (k + 1) => u ≠ v) r →
    r ≤ (k + 1).choose 2
