import Proofs.CoreArithmetic.PolynomialRingsNs482ArtinGaloisNs440
import Proofs.PolynomialRings.PolynomialRingsNs584ArtinGalois1442
import Proofs.CoreArithmetic.CoreArithmeticNs674SuppCoeffEq
import Proofs.MatrixLinear.MatrixLinearRegularNs2RegularMvpolyPoly320
import Proofs.WittSubspace.WittSubspaceNs992MatrixLinearEq

noncomputable section

open NumberField MvPolynomial Matrix
open scoped LaurentSeries

namespace Arithmetic2.MilnorWood.PolynomialRingsNs482
open Genus Genus.PolynomialRingsNs50 PolynomialRingsNs584 CoreArithmeticNs674 MatrixLinearRegularNs2 WittSubspaceNs992

private theorem matrix_linear_eq_lem_12850 {F : Type} [Field F] (y : F⸨X⸩) : y.map (RingHom.id F) = y := by
  ext n
  rfl

private theorem matrix_linear_prop_lem_634 {E : Type} [Field E] {k : ℕ} {y : E⸨X⸩} (ho : y.order = -(k : ℤ))
    (hl : y.leadingCoeff = 1) : CoreArithmeticEchelonNs2 k y := by
  have hy : y ≠ 0 := by
    intro h
    simp [h] at hl
  refine ⟨?_, fun n hn => HahnSeries.coeff_eq_zero_of_lt_order (by rwa [ho])⟩
  rw [← ho, ← hl, HahnSeries.leadingCoeff_eq]

theorem matrix_linear_eq_lem_4004 : IsCoreArithmeticEqPred152 := by
  intro cells val_fld_926 position val_fld_38 val_fld_716 val_fld_1270 schemes_curves_eq_lem_654 δ Δ hδ hΔ F _ _ G x hG polynomial_rings_eq_of_mvpoly_poly_lem_560 hx hx0
  obtain ⟨G₀, X₀, X, ρ, l, hpos, hX, hl, h_diff_on_diff_hyp_36, hreg⟩ :=
    polynomial_rings_prop_of_sum_lem_12 val_fld_926 position G x hG polynomial_rings_eq_of_mvpoly_poly_lem_560 hx hx0
  have h_step_hyp_41558 : lin_indep_eq_lem X = lin_indep_eq_lem X₀ := by
    simpa only [matrix_linear_eq_lem_12850] using (hreg F (RingHom.id F)).1
  have hA : IsPointedCurve (genus δ) (lin_indep_eq_lem X) := by
    rw [h_step_hyp_41558]
    exact polynomial_rings_prop_lem_120 cells val_fld_926 val_fld_38 val_fld_716 val_fld_1270 hδ hpos
  have hg : 0 < genus δ := Nat.choose_pos (by omega)
  refine ⟨X, ρ, hX, hA, fun w a hw ha h_step_hyp_49198 => witt_subspace_prop_of_mvpoly_poly_lem_270 val_fld_926 position schemes_curves_eq_lem_654
    (fun h => polynomial_rings_eq_lem_2698 val_fld_926 val_fld_38 val_fld_716 h) hδ hΔ hG polynomial_rings_eq_of_mvpoly_poly_lem_560 hx hx0 hX w a hw ha h_step_hyp_49198, ?_⟩
  intro E _ _ v ι μ hι
  set φ : F →+* E := algebraMap F E with hφ
  obtain ⟨C, h_step_hyp_35444, hCe, h_mem_hyp_258⟩ := (cells.core_arithmetic_eq_lem_24118.val_fld_5536 F (genus δ) (lin_indep_eq_lem X)).1 hA.2.1 hA.2.2
  obtain ⟨μ', Φ, hμ', hΦ, h_step_hyp_29754⟩ := core_arithmetic_eq_lem_1772 cells C h_step_hyp_35444 hCe h_mem_hyp_258 v ι μ hι
  set h_sum_eq_hyp_4 : Fin 3 → E⸨X⸩ := fun i => (X i).map φ with hXE
  have h_step_hyp_33388 : IsDerivCoeffEqZeroPred (map φ G) (φ ∘ x) h_sum_eq_hyp_4 (ρ.map φ) := ((val_fld_926 δ F G hG).2 x X ρ hX).2.1 E φ
  obtain ⟨h_step_hyp_38848, ρ', h_step_hyp_22134, h_le_hyp_10960⟩ := ((val_fld_926 δ E (map φ G) (hG.map φ)).2 (φ ∘ x) h_sum_eq_hyp_4 (ρ.map φ) h_step_hyp_33388).2.2.1 μ' Φ hΦ
  obtain ⟨D, h_step_hyp_43102, -, h_le_hyp_5952⟩ := polynomial_rings_eq_lem_2698 val_fld_926 val_fld_38 val_fld_716 hpos
  have hDF : D.ring = lin_indep_eq_lem X₀ := by
    have h_step_hyp_24296 : D.map (RingHom.id F) = D := by
      cases D
      simp only [CoreArithmeticNs2430.map, matrix_linear_eq_lem_12850]
    simpa only [h_step_hyp_24296, matrix_linear_eq_lem_12850] using h_le_hyp_5952 F (RingHom.id F)
  have h_step_hyp_63044 : lin_indep_eq_lem h_sum_eq_hyp_4 = lin_indep_eq_lem (fun i => (X₀ i).map φ) := (hreg E φ).1
  have hDE : (D.map φ).ring = lin_indep_eq_lem h_sum_eq_hyp_4 := by rw [h_step_hyp_63044, h_le_hyp_5952 E φ]
  have hmem : ∀ f ∈ lin_indep_eq_lem X, f.map φ ∈ lin_indep_eq_lem h_sum_eq_hyp_4 := by
    intro f hf
    rw [← hDE]
    exact ((cells.core_arithmetic_eq_lem_24118.val_fld_5560 F (genus δ) D h_step_hyp_43102).2.2.2.2.2.1 E φ).2.2.2.1 f (by rwa [hDF, ← h_step_hyp_41558])
  have h_mem_hyp_2074 : ∀ y ∈ Submodule.span E (Set.range ι), y ∈ lin_indep_eq_lem (Φ ∘ h_sum_eq_hyp_4) := by
    intro y hy
    induction hy using Submodule.span_induction with
    | mem _ h =>
      obtain ⟨f, rfl⟩ := h
      rw [h_step_hyp_29754 f, ← h_step_hyp_38848]
      exact Subalgebra.mem_map.2 ⟨_, hmem f.1 f.2, rfl⟩
    | zero => exact Subalgebra.zero_mem _
    | add _ _ _ _ h₁ h₂ => exact Subalgebra.add_mem _ h₁ h₂
    | smul a _ _ h =>
      exact core_arithmetic_mem_lem_1086 _ a h
  have hk : ∀ k ∈ Set.Icc (2 * genus δ) (4 * genus δ), ∃ y ∈ lin_indep_eq_lem (Φ ∘ h_sum_eq_hyp_4), CoreArithmeticEchelonNs2 k y ∧
      ConvexMeasureNs78 {w | v w ≤ 1} y := by
    intro k hk
    obtain ⟨y, hy, ho, hl, core_arithmetic_eq_lem_15176⟩ := hι.2.2 k hk
    exact ⟨y, h_mem_hyp_2074 y hy, matrix_linear_prop_lem_634 ho hl, core_arithmetic_eq_lem_15176⟩
  obtain ⟨y, hyr, h_step_hyp_56996, hyv⟩ := hk (2 * genus δ) ⟨le_rfl, by omega⟩
  obtain ⟨z, hzr, h_norm_sum_le_hyp_2, witt_subspace_prop_lem_538⟩ := hk (2 * genus δ + 1) ⟨by omega, by omega⟩
  obtain ⟨C', h_eq_hyp_4094, -, h_step_hyp_55858⟩ := (cells.val_fld_5428 E (genus δ) (D.map φ)
    μ' (((cells.core_arithmetic_eq_lem_24118.val_fld_5560 F (genus δ) D h_step_hyp_43102).2.2.2.2.2.1 E φ).1)).2.1 Φ hΦ
  have h_subset_hyp_78 : C'.ring = lin_indep_eq_lem (Φ ∘ h_sum_eq_hyp_4) := by rw [← h_step_hyp_55858.2, hDE, h_step_hyp_38848]
  have h_eq_hyp_5304 := polynomial_rings_eq_lem_5742 val_fld_926 hpos φ
  obtain ⟨c, hc0, hc⟩ := (val_fld_716 δ E _ _ h_eq_hyp_5304).2
  have h_subset_hyp_160 : ∀ j, Φ c * (Φ ∘ h_sum_eq_hyp_4) j ∈ lin_indep_eq_lem (Φ ∘ h_sum_eq_hyp_4) := by
    intro j
    have h₁ := (hreg E φ).2 c hc j
    rw [← h_step_hyp_63044] at h₁
    rw [Function.comp_apply, ← map_mul, ← h_step_hyp_38848]
    exact Subalgebra.mem_map.2 ⟨_, h₁, rfl⟩
  have h_step_hyp_4140 : ∑ i, φ (l i) * (φ ∘ x) i = 0 := by
    simp only [Function.comp_apply, ← map_mul, ← map_sum, hl, map_zero]
  have h_sum_hyp_36 : ∑ i, φ (l i) • (Φ ∘ h_sum_eq_hyp_4) i ≠ 0 := by
    have h₁ : ∑ i, φ (l i) • h_sum_eq_hyp_4 i = (∑ i, l i • X i).map φ := by
      ext n
      simp [hXE, Fin.sum_univ_three, map_add, map_mul]
    have h₂ : ∑ i, φ (l i) • (Φ ∘ h_sum_eq_hyp_4) i = Φ (∑ i, φ (l i) • h_sum_eq_hyp_4 i) := by
      simp only [Function.comp_apply, map_sum, core_arithmetic_eq_lem_21502]
    rw [h₂, h₁]
    intro h
    apply h_diff_on_diff_hyp_36
    have h' : (∑ i, l i • X i).map φ = 0 := (map_eq_zero_iff Φ Φ.injective).1 h
    ext n
    have h₃ : φ (∑ i, l i * (X i).coeff n) = 0 := by
      simpa [map_sum, map_mul] using congrArg (fun s => s.coeff n) h'
    simpa using (map_eq_zero φ).1 h₃
  obtain ⟨c', n, H, H', hc', h_step_hyp_49750, hH, h_lt_hyp_1960, coeff_ne_zero_of_val_lem, heq⟩ := matrix_linear_exists_of_sum_lem_4 cells hg h_step_hyp_22134 C'
    h_eq_hyp_4094 h_subset_hyp_78 (fun i => φ (l i)) h_step_hyp_4140 h_sum_hyp_36 (Φ c) ((map_ne_zero_iff Φ Φ.injective).2 hc0) h_subset_hyp_160 y z hyr hzr h_step_hyp_56996 h_norm_sum_le_hyp_2
  refine ⟨Φ ∘ h_sum_eq_hyp_4, ρ', c', y, z, n, H, H', h_step_hyp_22134, ?_, h_step_hyp_56996, h_norm_sum_le_hyp_2, hyv, witt_subspace_prop_lem_538, hc', h_step_hyp_49750, hH, h_lt_hyp_1960, coeff_ne_zero_of_val_lem, heq⟩
  rw [h_le_hyp_10960, hμ']
  rfl

end Arithmetic2.MilnorWood.PolynomialRingsNs482
