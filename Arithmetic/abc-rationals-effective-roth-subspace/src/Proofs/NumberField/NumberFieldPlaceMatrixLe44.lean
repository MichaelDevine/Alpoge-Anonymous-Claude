import Proofs.NumberField.NumberFieldPlaceFinrank60
section

noncomputable section
namespace aux_sym_4781.AuxNs4098
open aux_sym_5167 aux_sym_5167.AuxNs191 aux_sym_5167.AuxNs191.AuxNs380
open _root_.NumberField

variable {K : Type} [Field K] [NumberField K]

private theorem le_of_place_lem_122 {n : ℕ} (v : FinitePlace K) (x : Fin n → K) : 0 ≤ placeISupDef v x :=
  Real.iSup_nonneg fun i => apply_nonneg v (x i)

private theorem le_of_place_lem_59 {n : ℕ} (v : FinitePlace K) (x : Fin n → K) (i : Fin n) :
    v (x i) ≤ placeISupDef v x :=
  le_ciSup (Set.finite_range fun i => v (x i)).bddAbove i

private theorem le_of_place_lem_57 {n : ℕ} (v : FinitePlace K) (y x : Fin n → K) :
    v (y ⬝ᵥ x) ≤ placeISupDef v x * placeISupDef v y := by
  unfold dotProduct
  refine Finset.sum_induction _ (fun z => v z ≤ placeISupDef v x * placeISupDef v y)
    (fun a b ha hb => (v.add_le a b).trans (max_le ha hb))
    (by simpa using mul_nonneg (le_of_place_lem_122 v x) (le_of_place_lem_122 v y)) fun i _ => ?_
  rw [map_mul, mul_comm]
  exact mul_le_mul (le_of_place_lem_59 v x i) (le_of_place_lem_59 v y i) (apply_nonneg v _) (le_of_place_lem_122 v x)

private theorem log_le_of_place_lem_2 {n : ℕ} (v : FinitePlace K) (y x : Fin n → K) :
    0 ≤ Real.log (placeISupDef v x * placeISupDef v y / v (y ⬝ᵥ x)) := by
  rcases (apply_nonneg v (y ⬝ᵥ x)).eq_or_lt with h | h
  · rw [← h, div_zero, Real.log_zero]
  · exact Real.log_nonneg ((one_le_div h).2 (le_of_place_lem_57 v y x))

theorem aux_lem_31199 : numberFieldDef_213 := by
  intro K _ _ n q L x
  unfold placeFinrankIdealDef
  refine div_nonneg (finsum_nonneg fun v => le_min ?_ ?_) (Nat.cast_nonneg _)
  · exact mul_nonneg (Nat.cast_nonneg _) (Real.log_natCast_nonneg _)
  · exact Finset.sum_nonneg fun j _ => log_le_of_place_lem_2 v (L j) x

end aux_sym_4781.AuxNs4098
