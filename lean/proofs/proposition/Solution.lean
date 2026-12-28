import Target
import Mathlib.Data.Fintype.Sum
import Mathlib.Data.Fintype.Prod

theorem wishpool_solution : wishpool_target_prop := by
  rintro k r ⟨m,c,h,d⟩
  let a (i : Fin r) : Fin (m i) := ⟨0,(h i).1⟩
  let b (i : Fin r) := finRotate (m i) (a i)
  let pick (i : Fin r) (t : Bool) := if t then b i else a i
  let arc (i : Fin r) (j : Fin (m i)) := (c i j, c i (finRotate (m i) j))
  let f : ((Fin r × Bool) ⊕ Fin (k+1)) → Fin (k+1) × Fin (k+1) :=
    Sum.elim (fun p => arc p.1 (pick p.1 p.2)) (fun v => (v,v))
  have inj : Function.Injective f := by
    rintro (⟨i,t⟩|v) (⟨j,u⟩|w) e
    · change arc i (pick i t) = arc j (pick j u) at e
      have ij : i = j := by
        by_contra ne
        exact Set.disjoint_left.mp (d i j ne) (show arc i (pick i t) ∈ Set.range (arc i) from ⟨pick i t,rfl⟩)
          ⟨pick j u,e.symm⟩
      subst j
      have p : c i (pick i t) = c i (pick i u) := congrArg Prod.fst e
      have ne : c i (a i) ≠ c i (b i) := (h i).2.2 _
      cases t <;> cases u
      · rfl
      · exact (ne p).elim
      · exact (ne p.symm).elim
      · rfl
    · exact ((h i).2.2 (pick i t) ((congrArg Prod.fst e).trans
        (congrArg Prod.snd e).symm)).elim
    · exact ((h j).2.2 (pick j u) ((congrArg Prod.fst e).symm.trans
        (congrArg Prod.snd e))).elim
    · exact congrArg Sum.inr (show v = w from congrArg Prod.fst e)
  have bound := Fintype.card_le_of_injective f inj
  simp only [Fintype.card_sum,Fintype.card_prod,Fintype.card_fin,Fintype.card_bool] at bound
  rw [Nat.choose_two_right, Nat.add_sub_cancel]
  rw [Nat.mul_add, Nat.mul_one] at bound
  omega
