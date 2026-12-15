import Proofs.WittSubspace.Subspace2WittSubspaceStruct306Part2
section

noncomputable section
namespace ExplicitBounds.WittSubspaceNs696
open Arithmetic2 Arithmetic2.Roth Arithmetic2.Roth.Subspace2
open _root_.NumberField

variable {K : Type} [Field K] [NumberField K]

private theorem inf_place_le_of_fin_place_lem_6 {n : ℕ} (v : FinitePlace K) (x : Fin n → K) : 0 ≤ finiteNorm v x :=
  Real.iSup_nonneg fun i => apply_nonneg v (x i)

private theorem witt_subspace_le_of_fin_place_lem_58 {n : ℕ} (v : FinitePlace K) (x : Fin n → K) (i : Fin n) :
    v (x i) ≤ finiteNorm v x :=
  le_ciSup (Set.finite_range fun i => v (x i)).bddAbove i

private theorem exp_le_of_inf_place_lem_4 {n : ℕ} (v : FinitePlace K) (y x : Fin n → K) :
    v (y ⬝ᵥ x) ≤ finiteNorm v x * finiteNorm v y := by
  unfold dotProduct
  refine Finset.sum_induction _ (fun z => v z ≤ finiteNorm v x * finiteNorm v y)
    (fun a b ha hb => (v.add_le a b).trans (max_le ha hb))
    (by simpa using mul_nonneg (inf_place_le_of_fin_place_lem_6 v x) (inf_place_le_of_fin_place_lem_6 v y)) fun i _ => ?_
  rw [map_mul, mul_comm]
  exact mul_le_mul (witt_subspace_le_of_fin_place_lem_58 v x i) (witt_subspace_le_of_fin_place_lem_58 v y i) (apply_nonneg v _) (inf_place_le_of_fin_place_lem_6 v x)

private theorem log_le_of_fin_place_lem {n : ℕ} (v : FinitePlace K) (y x : Fin n → K) :
    0 ≤ Real.log (finiteNorm v x * finiteNorm v y / v (y ⬝ᵥ x)) := by
  rcases (apply_nonneg v (y ⬝ᵥ x)).eq_or_lt with h | h
  · rw [← h, div_zero, Real.log_zero]
  · exact Real.log_nonneg ((one_le_div h).2 (exp_le_of_inf_place_lem_4 v y x))

theorem log_eq_lem_220 : WittSubspaceStruct306 := by
  intro K _ _ n q L x
  unfold finPlaceIdealNormIdealDef_6
  refine div_nonneg (finsum_nonneg fun v => le_min ?_ ?_) (Nat.cast_nonneg _)
  · exact mul_nonneg (Nat.cast_nonneg _) (Real.log_natCast_nonneg _)
  · exact Finset.sum_nonneg fun j _ => log_le_of_fin_place_lem v (L j) x

end ExplicitBounds.WittSubspaceNs696
