import Proofs.CoreArithmetic.GenusMatrixLinearLe
import Proofs.CoreArithmetic.ArtinGaloisNs2220CoreArithmeticEq

noncomputable section

namespace Arithmetic2.MilnorWood.Genus.ArtinGaloisNs2220

open PolynomialRingsNs50 (ConvexMeasureNs20)
open LinearRecurrenceNs140 (IsAnalyticNatDegNormEventuallyPred IsSeparableProdEventuallyPred)
open PolynomialRingsNs50 (ConvexMeasureNs20)
open LinearRecurrenceNs140 (IsAnalyticNatDegNormEventuallyPred IsSeparableProdEventuallyPred)
open Set Filter Topology Metric IsLocalRing Cone
open scoped LaurentSeries

namespace PolynomialRingsNs820

theorem polynomial_rings_prop_lem_72 {K : Type} [Field K] [CharZero K] (O : ValuationSubring K)
    (hq : ∀ c : ℚ, (c : K) ∈ O) (n : ℕ) (hn : n ≠ 0) : IsUnit (n : O) := by
  have hmem : (n : K)⁻¹ ∈ O := by simpa using hq ((n : ℚ)⁻¹)
  refine isUnit_iff_exists_inv.2 ⟨⟨_, hmem⟩, Subtype.ext ?_⟩
  have : (n : K) ≠ 0 := Nat.cast_ne_zero.2 hn
  simp [this]

theorem polynomial_rings_prop_lem_238 {K : Type} [Field K] [CharZero K] (O : ValuationSubring K)
    (hq : ∀ c : ℚ, (c : K) ∈ O) (n : ℕ) (hn : n ≠ 0) : IsUnit (n : O.toSubring) := by
  have hmem : (n : K)⁻¹ ∈ O.toSubring := by simpa using hq ((n : ℚ)⁻¹)
  refine isUnit_iff_exists_inv.2 ⟨⟨_, hmem⟩, Subtype.ext ?_⟩
  have : (n : K) ≠ 0 := Nat.cast_ne_zero.2 hn
  simp [this]

theorem core_arithmetic_eq_lem_19632 {R R' : Type} [CommRing R] [CommRing R'] {g : ℕ} (D : CoreArithmeticNs2430 R g) (ρ : R →+* R')
    (j : ℕ) (w : ℤ) : (D.map ρ).c j w = ρ (D.c j w) := by
  simp [CoreArithmeticNs2430.c, CoreArithmeticNs2430.map, HahnSeries.map_coeff]

theorem core_arithmetic_prop_lem_28 (cells : ConvexMeasureNs20) {K : Type} [Field K] [CharZero K] (O : ValuationSubring K)
    (hq : ∀ c : ℚ, (c : K) ∈ O) {g : ℕ} (hg : 0 < g) (D : CoreArithmeticNs2430 K g) (core_arithmetic_eq_lem_15176 : D.CoreArithmeticModelNs)
    (hn : D.PolynomialRingsNs74) (prod_prop_lem : ∀ p ∈ matrixLinearDef_1230 g, D.c p.1 p.2 ∈ O) :
    ∃ D₀ : CoreArithmeticNs2430 O g, D₀.CoreArithmeticModelNs ∧ D₀.PolynomialRingsNs74 ∧ D₀.map O.subtype = D := by
  have core_arithmetic_eq_lem_7230 := (cells.core_arithmetic_eq_lem_24118.generate K O.toSubring g D hg
    (polynomial_rings_prop_lem_238 O hq _ (Nat.factorial_ne_zero _)) core_arithmetic_eq_lem_15176).2 hn prod_prop_lem
  obtain ⟨D₀, h1, h2, h3, -⟩ := (cells.core_arithmetic_eq_lem_24118.val_fld_5560 K g D core_arithmetic_eq_lem_15176).2.2.2.2.2.2 O O.subtype
    O.subtype_injective (fun j w => ⟨⟨_, core_arithmetic_eq_lem_7230 j w⟩, rfl⟩)
  exact ⟨D₀, h1, h3 hn, h2⟩

end PolynomialRingsNs820

theorem PolynomialRingsNs820 : IsCoreArithmeticEqPred1526 := by
  intro cells g S₀ Q co cell hg hD K _ _ r C C' sumDef_264 matrix_linear_exists_lem_288 polynomial_rings_eq_lem_5442 O ev h_step_hyp_14294 h_step_hyp_58940
  obtain ⟨z, hz, h_mem_hyp_2126, l, hl⟩ := h_step_hyp_58940
  obtain ⟨b, D, h_exists_hyp_20, matrix_linear_eq_lem_10524⟩ := (hD.forms K C sumDef_264 z).1 hz
  obtain ⟨⟨-, h_step_hyp_43102, h_step_hyp_51188, Φ, hΦ, -⟩, h_exists_hyp_264, -⟩ := h_exists_hyp_20
  have hq : ∀ c : ℚ, (c : K) ∈ O := h_step_hyp_14294.2.1
  have prod_prop_lem : ∀ p ∈ matrixLinearDef_1230 g, D.c p.1 p.2 ∈ O := by
    intro p hp
    have hp' : p ∈ Set.range co := by rw [hD.box.1]; exact hp
    obtain ⟨q, rfl⟩ := hp'
    have h := h_mem_hyp_2126 q
    rw [← matrix_linear_eq_lem_10524] at h
    exact h
  obtain ⟨D₀, abs_sum_le_lem_246, core_arithmetic_le_lem_1142, mvpoly_poly_coeff_eq_lem_106⟩ := PolynomialRingsNs820.core_arithmetic_prop_lem_28 cells O hq hg D h_step_hyp_43102 h_exists_hyp_264 prod_prop_lem
  subst mvpoly_poly_coeff_eq_lem_106
  refine ⟨D₀, Φ, abs_sum_le_lem_246, core_arithmetic_le_lem_1142, hΦ, ?_⟩
  have hdisc := hD.discr O D₀ z.1
    (PolynomialRingsNs820.polynomial_rings_prop_lem_72 O hq _ (Nat.factorial_ne_zero _)) abs_sum_le_lem_246 core_arithmetic_le_lem_1142 h_step_hyp_51188
  apply (hdisc ℂ ev).1
  refine ⟨l, ?_⟩
  have hcoe : ((MvPolynomial.aeval (D₀.combinatorics_graph_eq_of_finrank_lem co) (Q.δ z.1 l) : O) : K) =
      MvPolynomial.aeval z.2 (Q.δ z.1 l) := by
    have h := MvPolynomial.comp_aeval_apply (D₀.combinatorics_graph_eq_of_finrank_lem co) O.subtype.toIntAlgHom (Q.δ z.1 l)
    have e : (fun i => O.subtype.toIntAlgHom (D₀.combinatorics_graph_eq_of_finrank_lem co i)) =
        (D₀.map O.subtype).combinatorics_graph_eq_of_finrank_lem co := by
      funext i
      simp [CoreArithmeticNs2430.combinatorics_graph_eq_of_finrank_lem, PolynomialRingsNs820.core_arithmetic_eq_lem_19632]
    rw [e] at h
    rw [← matrix_linear_eq_lem_10524, ← h]
    rfl
  have hunit : IsUnit (MvPolynomial.aeval (D₀.combinatorics_graph_eq_of_finrank_lem co) (Q.δ z.1 l) : O) :=
    (O.valuation_eq_one_iff _).2 (by rw [hcoe]; exact hl)
  exact (hunit.map ev).ne_zero

end Arithmetic2.MilnorWood.Genus.ArtinGaloisNs2220
