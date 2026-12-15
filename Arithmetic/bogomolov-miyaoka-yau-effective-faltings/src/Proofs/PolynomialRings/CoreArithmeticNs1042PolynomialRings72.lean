import Proofs.CoreArithmetic.GenusMatrixLinearLe
import Proofs.CoreArithmetic.CoreArithmeticNs1042ConvexMeasureStruct48

noncomputable section

namespace Arithmetic2.MilnorWood.CoreArithmeticNs2162.CoreArithmeticNs1042

open Genus.ArtinGaloisNs2220
open Genus.ArtinGaloisNs2220 Set Cone Genus
open scoped LaurentSeries

namespace PolynomialRingsNs1780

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

theorem artin_galois_eq_lem_9782 {R R' : Type} [CommRing R] [CommRing R'] {g n : ℕ} (D : SchemesCurvesNs12 R g n)
    (ρ : R →+* R') (p : WittSubspaceNs16 n) : (D.map ρ).wittSubspaceDef_20 p = ρ (D.wittSubspaceDef_20 p) := by
  rcases p with p | p
  · exact core_arithmetic_eq_lem_19632 D.toCoreArithmeticNs2430 ρ p.1 p.2
  · rfl

theorem artin_galois_eq_of_mvpoly_poly_lem_134 {R R' : Type} [CommRing R] [CommRing R'] (ρ : R →+* R')
    (hρ : Function.Injective ρ) (p : ℕ → R) (y : R⸨X⸩) :
    value_2 (ρ ∘ p) (y.map ρ) = ρ (value_2 p y) := by
  unfold value_2
  have e : (fun l : ℕ => (y.map ρ).coeff (-(l : ℤ)) * (ρ ∘ p) l) =
      fun l : ℕ => ρ (y.coeff (-(l : ℤ)) * p l) := by
    funext l
    simp [HahnSeries.map_coeff]
  rw [e]
  by_cases hf : (Function.support fun l : ℕ => y.coeff (-(l : ℤ)) * p l).Finite
  · exact (map_finsum ρ hf).symm
  · have hs : (Function.support fun l : ℕ => ρ (y.coeff (-(l : ℤ)) * p l)) =
        Function.support fun l : ℕ => y.coeff (-(l : ℤ)) * p l := by
      ext l
      simp only [Function.mem_support, ne_eq]
      exact not_congr (map_eq_zero_iff ρ hρ)
    rw [finsum_of_infinite_support hf, finsum_of_infinite_support (hs ▸ hf), map_zero]

theorem core_arithmetic_prop_lem_28 (cells : Genus.PolynomialRingsNs50.ConvexMeasureNs20) {K : Type} [Field K] [CharZero K]
    (O : ValuationSubring K) (hq : ∀ c : ℚ, (c : K) ∈ O) {g : ℕ} (hg : 0 < g)
    (D : CoreArithmeticNs2430 K g) (core_arithmetic_eq_lem_15176 : D.CoreArithmeticModelNs) (hn : D.PolynomialRingsNs74)
    (prod_prop_lem : ∀ p ∈ Genus.matrixLinearDef_1230 g, D.c p.1 p.2 ∈ O) :
    ∃ D₀ : CoreArithmeticNs2430 O g, D₀.CoreArithmeticModelNs ∧ D₀.PolynomialRingsNs74 ∧ D₀.map O.subtype = D := by
  have core_arithmetic_eq_lem_7230 := (cells.core_arithmetic_eq_lem_24118.generate K O.toSubring g D hg
    (polynomial_rings_prop_lem_238 O hq _ (Nat.factorial_ne_zero _)) core_arithmetic_eq_lem_15176).2 hn prod_prop_lem
  obtain ⟨D₀, h1, h2, h3, -⟩ :=
    (cells.core_arithmetic_eq_lem_24118.val_fld_5560 K g D core_arithmetic_eq_lem_15176).2.2.2.2.2.2 O O.subtype O.subtype_injective
    (fun j w => ⟨⟨_, core_arithmetic_eq_lem_7230 j w⟩, rfl⟩)
  exact ⟨D₀, h1, h3 hn, h2⟩

end PolynomialRingsNs1780

theorem PolynomialRingsNs1780 : IsCoreArithmeticEqPred1792 := by
  intro mvpoly_poly_eventually_lem_40 g n S₀ Q co cell hg hD K _ _ r M M' sumDef_264 matrix_linear_exists_lem_288 polynomial_rings_eq_lem_5442 O ev h_step_hyp_14294 h_step_hyp_58940
  obtain ⟨z, hz, h_mem_hyp_2126, l, hl⟩ := h_step_hyp_58940
  obtain ⟨b, D, h_exists_hyp_20, matrix_linear_eq_lem_10524⟩ := (hD.forms K M sumDef_264 z).1 hz
  obtain ⟨⟨⟨-, -, h_step_hyp_51188, -⟩, h_exists_hyp_264, -⟩, h_step_hyp_43102, Φ, hΦ, -⟩ := h_exists_hyp_20
  have hq : ∀ c : ℚ, (c : K) ∈ O := h_step_hyp_14294.2.1
  have h_step_hyp_1538 : ∀ p ∈ matrixLinearDef_1230 g n, D.wittSubspaceDef_20 p ∈ O := by
    intro p hp
    have hp' : p ∈ Set.range co := by rw [hD.box.1]; exact hp
    obtain ⟨q, rfl⟩ := hp'
    have h := h_mem_hyp_2126 q
    rw [← matrix_linear_eq_lem_10524] at h
    exact h
  have prod_prop_lem : ∀ p ∈ Genus.matrixLinearDef_1230 g, D.c p.1 p.2 ∈ O := fun p hp =>
    h_step_hyp_1538 (Sum.inl p) (Finset.inl_mem_disjSum.2 hp)
  obtain ⟨D₀, abs_sum_le_lem_246, core_arithmetic_le_lem_1142, mvpoly_poly_coeff_eq_lem_106⟩ :=
    PolynomialRingsNs1780.core_arithmetic_prop_lem_28 mvpoly_poly_eventually_lem_40.cells O hq hg D.toCoreArithmeticNs2430 h_step_hyp_43102.1 h_exists_hyp_264 prod_prop_lem
  have core_arithmetic_eq_lem_7230 : ∀ j w, D.c j w ∈ O := by
    intro j w
    rw [← mvpoly_poly_coeff_eq_lem_106, PolynomialRingsNs1780.core_arithmetic_eq_lem_19632]
    exact (D₀.c j w).2
  have zmodDef_48 : ∀ i j, D.val i j ∈ O := by
    intro i j
    have matrix_linear_eq_lem_8968 := mvpoly_poly_eventually_lem_40.core_arithmetic_eq_lem_4442 K g D.toCoreArithmeticNs2430 h_step_hyp_43102.1
    refine (matrix_linear_eq_lem_8968.2 (D.val i) (h_step_hyp_43102.2 i)).2.2.2.1 O.toSubring core_arithmetic_eq_lem_7230 ?_ j
    intro j' hj'
    exact h_step_hyp_1538 (Sum.inr (i, j')) (Finset.inr_mem_disjSum.2 (Finset.mem_product.2
      ⟨Finset.mem_univ _, Finset.mem_Icc.2 hj'⟩))
  obtain ⟨IsArtinGaloisEqPred1512, h_step_hyp_14740⟩ := D
  simp only at mvpoly_poly_coeff_eq_lem_106 zmodDef_48 h_step_hyp_51188 h_exists_hyp_264 h_step_hyp_43102 matrix_linear_eq_lem_10524 hΦ h_step_hyp_1538
  subst mvpoly_poly_coeff_eq_lem_106
  let D₁ : SchemesCurvesNs12 O g n := ⟨D₀, fun i j => ⟨h_step_hyp_14740 i j, zmodDef_48 i j⟩⟩
  have hD1 : D₁.map O.subtype = ⟨D₀.map O.subtype, h_step_hyp_14740⟩ := rfl
  have h_eq_hyp_1756 : ∀ i, IsWittSubspacePropPred52 D₀ (D₁.val i) := by
    intro i
    obtain ⟨h0, val_fld_2332, hmul⟩ := h_step_hyp_43102.2 i
    refine ⟨Subtype.ext h0, fun j hj => Subtype.ext (val_fld_2332 j hj), fun a b => ?_⟩
    apply O.subtype_injective
    have e := PolynomialRingsNs1780.artin_galois_eq_of_mvpoly_poly_lem_134 O.subtype O.subtype_injective (D₁.val i)
      (D₀.f a * D₀.f b)
    have hm : (D₀.f a * D₀.f b).map O.subtype =
        (D₀.map O.subtype).f a * (D₀.map O.subtype).f b := by
      exact HahnSeries.map_mul (O.subtype.toNonUnitalRingHom) (x := D₀.f a) (y := D₀.f b)
    rw [hm] at e
    rw [← e, map_mul]
    exact hmul a b
  have hv1 : D₁.CoreArithmeticModelNs := ⟨abs_sum_le_lem_246, h_eq_hyp_1756⟩
  refine ⟨D₁, Φ, hv1, core_arithmetic_le_lem_1142, hΦ, ?_⟩
  have hdisc := hD.discr O D₁ z.1
    (PolynomialRingsNs1780.polynomial_rings_prop_lem_72 O hq _ (Nat.factorial_ne_zero _)) hv1 core_arithmetic_le_lem_1142 h_step_hyp_51188
  apply (hdisc ℂ ev).1
  refine ⟨l, ?_⟩
  have hcoe : ((MvPolynomial.aeval (D₁.wittSubspaceDef_20 ∘ co) (Q.δ z.1 l) : O) : K) =
      MvPolynomial.aeval z.2 (Q.δ z.1 l) := by
    have h := MvPolynomial.comp_aeval_apply (D₁.wittSubspaceDef_20 ∘ co) O.subtype.toIntAlgHom (Q.δ z.1 l)
    have e : (fun i => O.subtype.toIntAlgHom ((D₁.wittSubspaceDef_20 ∘ co) i)) =
        (D₁.map O.subtype).wittSubspaceDef_20 ∘ co := by
      funext i
      simp [PolynomialRingsNs1780.artin_galois_eq_lem_9782]
    rw [e, hD1, matrix_linear_eq_lem_10524] at h
    rw [← h]
    rfl
  have hunit : IsUnit (MvPolynomial.aeval (D₁.wittSubspaceDef_20 ∘ co) (Q.δ z.1 l) : O) :=
    (O.valuation_eq_one_iff _).2 (by rw [hcoe]; exact hl)
  exact (hunit.map ev).ne_zero

end Arithmetic2.MilnorWood.CoreArithmeticNs2162.CoreArithmeticNs1042
