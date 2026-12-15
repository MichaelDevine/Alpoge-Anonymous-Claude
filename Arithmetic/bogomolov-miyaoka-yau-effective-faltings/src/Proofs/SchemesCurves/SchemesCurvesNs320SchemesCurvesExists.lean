module
public import Proofs.ArtinGalois.CoreArithmeticNs2554MvpolyPolyEq
public import Proofs.SchemesCurves.SchemesCurvesNs950SchemesCurves952

@[expose] public section

noncomputable section
namespace Arithmetic2.CompleteVarieties.CoreArithmeticNs2554.SchemesCurvesNs320
open AlgebraicGeometry IsLocalRing Arithmetic2.V.SchemeSetting SchemesCurvesPointsNs

variable {k : Type} [Field k] {V : SchemesCurvesPointsNs k}

theorem schemes_curves_exists_of_ideal_lem_2 {Y : V.X.IdealSheafData} (hY : Y ≠ ⊥) {U : V.X.affineOpens}
    (hU : ∃ x, x ∈ U.1) : ∃ x ∈ U.1, ∃ f ∈ IsAbsExistsPred368 Y x, f ≠ 0 := by
  obtain ⟨U', hU'⟩ : ∃ U' : V.X.affineOpens, Y.ideal U' ≠ ⊥ := by
    by_contra! H
    exact hY (Scheme.IdealSheafData.ext (funext H))
  obtain ⟨a, ha, ha0⟩ := Submodule.exists_mem_ne_zero_of_ne_bot hU'
  obtain ⟨z, hz⟩ := (TopologicalSpace.Opens.ne_bot_iff_nonempty _).1
    fun hb => ha0 ((basicOpen_eq_bot_iff a).1 hb)
  obtain ⟨x, hx⟩ := hU
  obtain ⟨y, h_step_hyp_54710, hyU⟩ := nonempty_preirreducible_inter U'.1.isOpen U.1.isOpen
    ⟨z, V.X.basicOpen_le a hz⟩ ⟨x, hx⟩
  have : Nonempty U'.1 := ⟨⟨y, h_step_hyp_54710⟩⟩
  refine ⟨y, hyU, _, ⟨U', h_step_hyp_54710, a, ha, rfl⟩, ?_⟩
  rw [Scheme.algebraMap_germ_eq_germToFunctionField V.X h_step_hyp_54710 a]
  exact fun h0 => ha0 (Scheme.germToFunctionField_injective V.X U'.1 (h0.trans (map_zero _).symm))

theorem schemes_curves_exists_of_ideal_lem_16 {Y : V.X.IdealSheafData} (hY : Y ≠ ⊥) {U : V.X.affineOpens}
    (hU : ∃ x, x ∈ U.1) {n : ℕ} {h : Fin n → V.K} (hh : IsSumIffPred4 Y U h) : ∃ i, h i ≠ 0 := by
  obtain ⟨x, hx, f, hf, core_arithmetic_eq_zero_lem_46⟩ := schemes_curves_exists_of_ideal_lem_2 hY hU
  obtain ⟨c, -, rfl⟩ := (hh x hx f).1 hf
  by_contra! H
  simp [H] at core_arithmetic_eq_zero_lem_46

theorem schemes_curves_mem_of_ideal_lem_58 {W : V.X.IdealSheafData} {U : V.X.affineOpens} {x : V.X}
    (hx : x ∈ U.1) {n : ℕ} {j : Fin n → V.K} (hj : IsSumIffPred4 W U j) (l : Fin n) : j l ∈ IsAbsExistsPred368 W x := by
  refine (hj x hx (j l)).2 ⟨fun i => if i = l then 1 else 0, fun i => ?_, by simp [ite_mul]⟩
  dsimp only
  split_ifs
  · exact ⟨1, map_one _⟩
  · exact ⟨0, map_zero _⟩

theorem val_le_of_ideal_lem {Y : V.X.IdealSheafData} {U : V.X.affineOpens} {x : V.X} (hx : x ∈ U.1)
    {n : ℕ} {h : Fin n → V.K} (hh : IsSumIffPred4 Y U h) {O : ValuationSubring V.K}
    (hO : ∀ f, PolynomialRingsNs314 x f → f ∈ O) {i₀ : Fin n} (hi₀ : ∀ i, O.valuation (h i) ≤ O.valuation (h i₀))
    {f : V.K} (hf : f ∈ IsAbsExistsPred368 Y x) : O.valuation f ≤ O.valuation (h i₀) := by
  obtain ⟨c, hc, rfl⟩ := (hh x hx f).1 hf
  refine Valuation.map_sum_le _ fun i _ => ?_
  rw [map_mul]
  exact (mul_le_of_le_one_left' ((O.valuation_le_one_iff _).2 (hO _ (hc i)))).trans (hi₀ i)

theorem matrix_det_prod_eq_lem_44 {K : Type} [Field K] [CharZero K] {m : ℕ} (d : Fin m → Derivation ℚ K K) (u : Fin m → K) :
    (Matrix.of fun a b => d b (u a) / u a).det = (∏ a, u a)⁻¹ * matrix_linear_eq_lem_128 d u := by
  rw [← Finset.prod_inv_distrib, matrix_linear_eq_lem_128, ← Matrix.det_mul_column]
  congr 1
  ext a b
  simp [div_eq_inv_mul]

end Arithmetic2.CompleteVarieties.CoreArithmeticNs2554.SchemesCurvesNs320

namespace Arithmetic2.CompleteVarieties.CoreArithmeticNs2554
open AlgebraicGeometry IsLocalRing Arithmetic2.V.SchemeSetting SchemesCurvesPointsNs SchemesCurvesNs320

theorem schemes_curves_eq_lem_416 : SchemesCurvesNs320 := by
  intro h_step_hyp_31332 h_le_hyp_3118 hFE h_step_hyp_40508 k _ _ V U s n t τ deriv_sum_eq_of_coeff_lem K φ κ Y W c h j hU ht diff_deriv_eq_lem_12 hK hκ hM hY hW
  obtain ⟨h_mem_hyp_2608, h_prod_ne_zero_hyp_6, h_step_hyp_6248⟩ := hM
  obtain ⟨i', hi'⟩ := schemes_curves_exists_of_ideal_lem_16 h_mem_hyp_2608 hU hY
  refine ⟨⟨i', hi'⟩, schemes_curves_exists_of_ideal_lem_16 h_prod_ne_zero_hyp_6 hU hW, fun l hl O hO h_step_hyp_50426 => ?_⟩
  have h_step_hyp_2238 : IsDivisorial k V.dim O := h_step_hyp_40508 k V.K V.dim O hO
  let S : Subalgebra k V.K := { O.toSubring with algebraMap_mem' := h_step_hyp_2238.1 }
  have hreg : ∀ f, (∀ x ∈ U.1, PolynomialRingsNs314 x f) → f ∈ O := fun f hf =>
    Algebra.adjoin_le (S := S) (by rintro _ ⟨i, rfl⟩; exact h_step_hyp_50426.2 i) ((ht f).1 hf)
  obtain ⟨x, hxU, hdom⟩ := h_step_hyp_31332 k V U O hU hreg
  have h_step_hyp_11550 : ∀ f, PolynomialRingsNs314 x f → f ∈ O := by
    rintro f ⟨a, rfl⟩
    exact hdom.1 a
  have h_le_hyp_5262 : κ ≠ 0 := fun h0 => (hκ x hxU).1 (by simp [h0])
  have h_ne_zero_hyp_34 : φ ≠ 0 := fun h0 => hK.1 (by simp [h0])
  have hη : IsIdealSumExistsPred x (κ⁻¹ • φ • finrankSubmoduleMatrixDef τ) := by
    rw [hK.2 x κ⁻¹]
    have := (hκ x hxU).2.2
    rwa [inv_div, div_eq_inv_mul] at this
  obtain ⟨u, g, f, h_step_hyp_53186, core_arithmetic_eq_zero_lem_46, h_step_hyp_15200, h_mem_hyp_4208⟩ :=
    h_step_hyp_6248 x O h_step_hyp_2238 h_step_hyp_11550 hdom.2 _ hη (j l) (schemes_curves_mem_of_ideal_lem_58 hxU hW l)
  have h_step_hyp_5298 := SchemesCurvesNs950.schemes_curves_prop_lem_952 hFE (h_le_hyp_3118 k V) deriv_sum_eq_of_coeff_lem diff_deriv_eq_lem_12 h_step_hyp_15200
  have h_mem_hyp_16 : κ⁻¹ * φ = g * (Matrix.of fun a b => deriv_sum_eq_of_coeff_lem b (u a) / u a).det := by
    rw [h_step_hyp_5298, matrix_det_prod_eq_lem_44]
    ring
  set D := (Matrix.of fun a b => deriv_sum_eq_of_coeff_lem b (u a) / u a).det
  have hg0 : g ≠ 0 := by
    rintro rfl
    simp [h_le_hyp_5262, h_ne_zero_hyp_34] at h_mem_hyp_16
  have : Nonempty (Fin n) := ⟨i'⟩
  obtain ⟨i₀, hi₀⟩ := Finite.exists_max fun i => O.valuation (h i)
  refine ⟨u, i₀, ?_⟩
  have matrix_linear_le_lem_796 : κ / (φ * j l) * D * (j l * g) = 1 := by
    calc κ / (φ * j l) * D * (j l * g) = κ * (g * D) / φ := by field_simp
      _ = 1 := by rw [← h_mem_hyp_16]; field_simp
  have h_eq_hyp_322 : (κ / (φ * j l)) ^ c.den * h i₀ ^ c.num * D ^ c.den * (j l * g) ^ c.den = h i₀ ^ c.num := by
    calc _ = (κ / (φ * j l) * D * (j l * g)) ^ c.den * h i₀ ^ c.num := by ring
      _ = h i₀ ^ c.num := by rw [matrix_linear_le_lem_796, one_pow, one_mul]
  have hA : O.valuation ((j l * g) ^ c.den) ≠ 0 := by simp [hl, hg0]
  have h_val_hyp_300 : O.valuation ((j l * g) ^ c.den) ≤ O.valuation (h i₀ ^ c.num) := by
    have hsplit : (j l * g) ^ c.den = ((j l * g) ^ c.den / f ^ c.num) * f ^ c.num := by
      field_simp
    rw [hsplit, map_mul]
    refine (mul_le_of_le_one_left' ((O.valuation_le_one_iff _).2 h_mem_hyp_4208)).trans ?_
    rw [map_pow, map_pow]
    exact pow_le_pow_left' (val_le_of_ideal_lem hxU hY h_step_hyp_11550 hi₀ h_step_hyp_53186) _
  rw [← h_eq_hyp_322, map_mul] at h_val_hyp_300
  have := mul_le_mul_left h_val_hyp_300 (O.valuation ((j l * g) ^ c.den))⁻¹
  rwa [mul_assoc, mul_inv_cancel₀ hA, mul_one] at this

end Arithmetic2.CompleteVarieties.CoreArithmeticNs2554
