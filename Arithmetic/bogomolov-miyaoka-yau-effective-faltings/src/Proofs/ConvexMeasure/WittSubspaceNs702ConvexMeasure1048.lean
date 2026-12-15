import Proofs.WittSubspace.WittSubspaceNs702WittSubspaceRule


open MeasureTheory Filter
open scoped NNReal
noncomputable section
namespace Arithmetic2.AllDegreesForm.WittSubspaceNs702
open PlacedTensorLiouville PlacedTensorLiouville.Heights CoreArithmeticNs3666 PlacedTensorLiouville.MatrixLinearNs1650 Arithmetic2.AllDegreesForm

namespace ConvexMeasureNs1994
variable {K : Type} [Field K] {M : ConvexMeasureNs826.{0} K}

theorem convex_measure_prop_lem_1048 {p D : ℕ} (hp : p ≠ 0) {N₁ N₂ : ConvexMeasureCellNs8 M}
    (hC : FilteredRingGrading.ConvexMeasureNs1104 (fun b : Bool => if b then N₂.up else N₁.up) (fun b => if b then N₂.deriv_norm_integral_le_lem_2 else N₁.deriv_norm_integral_le_lem_2))
    {y : M.F} (hk : FilteredRingGrading.WittSubspacePointsNs4 (N₁.up ⊞₂ N₂.up) (N₁.deriv_norm_integral_le_lem_2 ⊞₂ N₂.deriv_norm_integral_le_lem_2) y) {c : ℝ} (hF : N₁.WittSubspaceNs26 p D c y) (t : Kˣ) :
    MatrixLinearExpansionNs (convexMeasureDef_274 (N₁.tor p D t⁻¹) • y) (convexMeasureDef_274 (N₂.tor p D t) • y) ((c + c) / (p : ℝ) ^ D) := by
  obtain ⟨C, coord, -⟩ := hC.convex_measure_eq_lem_7418
  have H₁ : ConvexMeasureCellNs2 C fun q => q false :=
    ⟨measurable_pi_apply _, ConvexMeasureNs2146.convex_measure_prop_of_measurable_abs_lem_2 C (measurable_pi_apply _) fun a => (coord false a).1⟩
  have H₂ : ConvexMeasureCellNs2 C fun q => q true :=
    ⟨measurable_pi_apply _, ConvexMeasureNs2146.convex_measure_prop_of_measurable_abs_lem_2 C (measurable_pi_apply _) fun a => (coord true a).1⟩
  have e₁ : IsAbsLePred24 H₁ = N₁ := convex_measure_eq_of_abs_lem_16 H₁ (fun a => (coord false a).1) fun a => (coord false a).2
  have e₂ : IsAbsLePred24 H₂ = N₂ := convex_measure_eq_of_abs_lem_16 H₂ (fun a => (coord true a).1) fun a => (coord true a).2
  have eL : (H₁.add H₂).mem.toLp (fun q => q false + q true) = H₁.mem.toLp _ + H₂.mem.toLp _ :=
    H₁.mem.toLp_add H₂.mem
  have up : (IsAbsLePred24 (H₁.add H₂)).up = N₁.up ⊞₂ N₂.up := by
    rw [← e₁, ← e₂]
    show C.core_arithmetic_eq_of_matrix_lem_476 _ = C.core_arithmetic_eq_of_matrix_lem_476 _ ⊞₂ C.core_arithmetic_eq_of_matrix_lem_476 _
    rw [← C.convex_measure_eq_lem_2026]
    exact congrArg C.core_arithmetic_eq_of_matrix_lem_476 eL
  have deriv_norm_integral_le_lem_2 : (IsAbsLePred24 (H₁.add H₂)).deriv_norm_integral_le_lem_2 = N₁.deriv_norm_integral_le_lem_2 ⊞₂ N₂.deriv_norm_integral_le_lem_2 := by
    rw [← e₁, ← e₂]
    show C.core_arithmetic_eq_of_matrix_lem_476 _ = C.core_arithmetic_eq_of_matrix_lem_476 _ ⊞₂ C.core_arithmetic_eq_of_matrix_lem_476 _
    rw [← C.convex_measure_eq_lem_2026, ← neg_add]
    exact congrArg (fun f => C.core_arithmetic_eq_of_matrix_lem_476 (-f)) eL
  have polynomial_rings_prop_lem_2038 : (IsAbsLePred24 (H₁.add H₂)).WittSubspacePointsNs4 y := by
    show FilteredRingGrading.WittSubspacePointsNs4 _ _ y
    rw [up, deriv_norm_integral_le_lem_2]
    exact hk
  have F₀ : (IsAbsLePred24 (H₁.add H₂)).WittSubspaceNs26 p D 0 y := ConvexMeasureCellNs8.WittSubspaceNs26.convex_measure_le_lem_2492 polynomial_rings_prop_lem_2038
  have F₁ : (IsAbsLePred24 H₁).WittSubspaceNs26 p D c y := e₁ ▸ hF
  have F₂ : (IsAbsLePred24 H₂).WittSubspaceNs26 p D c y := by
    intro f hf hper
    have back : ∀ a, f (a - 1 / (p : ℝ) ^ D) = f a := fun a => by
      rw [← hper (a - 1 / (p : ℝ) ^ D), sub_add_cancel]
    have sh := convex_measure_eq_lem_6148 H₁ (H₁.add H₂) F₁ F₀ (φ := fun q : ℝ × ℝ => f (q.2 - q.1))
      (hf.comp (measurable_snd.sub measurable_fst))
      (fun b a => by simp only; rw [sub_add_eq_sub_sub, back])
      (fun a b => by simp only; rw [add_sub_right_comm, hper])
    rw [add_zero] at sh
    rw [convex_measure_eq_lem_5126 H₂ hf]
    convert sh using 2
    funext q
    simp
  have fix : convexMeasureDef_274 ((IsAbsLePred24 (H₁.add H₂)).tor p D t) • y = y :=
    convex_measure_eq_lem_7458 fun a => by rw [ConvexMeasureCellNs8.convex_measure_eq_lem_6262]; exact ConvexMeasureCellNs8.convex_measure_iff_lem_206 (polynomial_rings_prop_lem_2038 a) _
  have sum_ne_zero_of_abs_lem := convex_measure_prop_lem_1734 H₁ H₂ hp F₁ F₂ t
  rw [fix, e₁, e₂, map_mul, mul_smul] at sum_ne_zero_of_abs_lem
  have := sum_ne_zero_of_abs_lem.symm.smul (convexMeasureDef_274 (N₁.tor p D t))⁻¹
  rw [inv_smul_smul, ← map_inv, ← map_inv] at this
  exact this.symm

end ConvexMeasureNs1994
end Arithmetic2.AllDegreesForm.WittSubspaceNs702
