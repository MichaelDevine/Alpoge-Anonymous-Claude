import Proofs.CoreArithmetic.ProjectiveVarietiesCoreArithmeticStruct194
import Proofs.PolynomialRings.PolynomialRingsNs1402Mono
import Proofs.ArtinGalois.PolynomialRingsNs2340ArtinGaloisStruct12
set_option autoImplicit false

open MvPolynomial SmoothHypersurfaces
namespace ProjectiveVarieties
open PolynomialRingsNs2340

theorem PolynomialRingsNs2340.supp_coeff_eq_lem_2 {s N d : ℕ} {A B : Type} [CommRing A] [CommRing B] (f : A →+* B) (x : IsMatrixSumEqPred s N d → A) (y : IsMatrixSumEqPred s N d → B) (h : ∀ i, f (x i) = y i) :
    map f (sumDef_518 x) = sumDef_518 y := by
  unfold sumDef_518
  rw [map_sum]
  exact Finset.sum_congr rfl fun α _ => by rw [map_monomial, h]

theorem PolynomialRingsNs2340.submoduleDef_184 (k : IsSubmoduleCoeffExistsPred) {s N d : ℕ} {A B : Type} [CommRing A] [CommRing B] (f : A →+* B) (x : IsMatrixSumEqPred s N d → A) (y : IsMatrixSumEqPred s N d → B)
    (h : ∀ i, f (x i) = y i) : complexAnalyticDef_134 f (mvpoly_poly_log_height_le_lem_8 d (sumDef_518 x)) = mvpoly_poly_log_height_le_lem_8 d (sumDef_518 y) := by
  obtain ⟨e, -, he⟩ := (k s N d).1
  funext β
  refine MvPolynomial.ext _ _ fun α => ?_
  unfold complexAnalyticDef_134
  rw [coeff_map, he, he, ← supp_coeff_eq_lem_2 f x y h, coeff_map]

theorem polynomial_rings_eq_lem_5850 : CoreArithmeticStruct302 → SmoothHypersurfaces.PrimeSpectrumIdealValStruct2 → IsComplexAnalyticEqPred92 → IsMatrixLinearEqPred1894 → MvpolyPolyStruct78 → ArtinGaloisNs2378 := by
  intro k absDef_184 gg mvpolyPolyDef_182 st s N n d a b r
  obtain ⟨c, hc⟩ := st (IsMatrixSumEqPred s N d) (fun c L _ _ y => ∀ H : ℝ, Module.finrank ℚ L ≤ r → 1 ≤ H → ComplexAnalyticNs74 n d a b (sumDef_518 y) → (∀ α, PolynomialRingsNs56 H (y α)) →
    ∃ D : ℕ, 0 < D ∧ (D : ℝ) ≤ c * H ^ c ∧ ∀ O : ValuationSubring L, O.valuation (D : L) = 1 → IsIdealExistsPred78 n d a b O (sumDef_518 y))
    (fun c c' l L _ _ y h H h1 h2 h3 h4 => (h H h1 h2 h3 h4).imp fun D p => ⟨p.1, p.2.1.trans (mono h2 l l), p.2.2⟩) fun K _ _ x hx => by
      obtain ⟨A₀, _, _, _, _, _, π, mvpoly_poly_ideal_mem_lem_34, p1, p2⟩ := ArtinGaloisStruct12 x hx
      have ne : ∀ P, π P ≠ 0 → aeval x (map (algebraMap ℤ ℚ) P) ≠ 0 := fun P h => by
        rw [aeval_map_algebraMap, ← p1]
        exact (map_ne_zero_iff _ (IsFractionRing.injective A₀ K)).2 h
      have rel : ∀ (L : Type) [Field L] [NumberField L] (y : IsMatrixSumEqPred s N d → L), (∀ P : MvPolynomial (IsMatrixSumEqPred s N d) ℚ, aeval x P = 0 → aeval y P = 0) →
          ∀ P : MvPolynomial (IsMatrixSumEqPred s N d) ℤ, aeval x P = 0 → aeval y P = 0 := fun L _ _ y h P e =>
        (aeval_map_algebraMap ℚ y P).symm.trans (h _ ((aeval_map_algebraMap ℚ x P).trans e))
      have x0 : ∀ i, algebraMap A₀ K (π (X i)) = x i := fun i => (p1 _).trans (aeval_X _ _)
      by_cases g : ComplexAnalyticNs74 n d a b (sumDef_518 x)
      swap
      · obtain ⟨u, u0, hu⟩ := gg s N n d a b A₀ K (sumDef_518 fun i : IsMatrixSumEqPred s N d => π (X i)) ((k.matrixSumMatrixDef_20 s N A₀ 0).2.2.2.2.1 d _).1
        obtain ⟨P, rfl⟩ := mvpoly_poly_ideal_mem_lem_34 u
        refine ⟨_, 0, ne P u0, fun L _ _ y h1 h2 H _ _ h3 _ => (g ?_).elim⟩
        obtain ⟨φ, hφ⟩ := p2 L y (rel L y h1)
        rw [aeval_map_algebraMap, ← hφ] at h2
        rw [← supp_coeff_eq_lem_2 φ (fun i => π (X i)) y fun i => (hφ _).trans (aeval_X _ _)] at h3
        rw [← supp_coeff_eq_lem_2 _ _ x x0]
        exact hu L φ h2 h3
      obtain ⟨T₁, f₁, t₁⟩ := k.val_fld_5356 N n d a b K _ _ g.nice.1
      obtain ⟨T₂, f₂, t₂⟩ := k.val_fld_5390 N K _ _ g.nice.2.1
      obtain ⟨α₀, a0⟩ : ∃ α, x α ≠ 0 := by_contra fun h => g.ne (Finset.sum_eq_zero fun α _ => by
        rw [not_not.1 fun e => h ⟨α, e⟩, monomial_zero])
      obtain ⟨u, u0, A, _, j, e, e1, e2, matrix_linear_eq_lem_9940, matrix_linear_eq_lem_662⟩ := core_arithmetic_eq_lem_236 A₀ (insert (x α₀)⁻¹ (T₁ ∪ T₂)) ((f₁.union f₂).insert _)
      obtain ⟨P, rfl⟩ := mvpoly_poly_ideal_mem_lem_34 u
      have x1 : ∀ i, e (j (π (X i))) = x i := fun i => (matrix_linear_eq_lem_9940 _).trans (x0 i)
      have fa := t₁ A e _ e1 (fun t m => e2 (Or.inr (Or.inl m))) (submoduleDef_184 k.mvpoly_poly_log_height_le_lem_8 e _ x x1)
      have sp := t₂ A e _ e1 (fun t m => e2 (Or.inr (Or.inr m))) (submoduleDef_184 k.mvpoly_poly_log_height_le_lem_8 e _ x x1)
      obtain ⟨v, core_arithmetic_eq_lem_15176⟩ := e2 (Set.mem_insert _ _)
      have un : j (π (X α₀)) * v = 1 := e1 (by rw [map_mul, x1, core_arithmetic_eq_lem_15176, map_one, mul_inv_cancel₀ a0])
      obtain ⟨c, hc⟩ := IsMvpolyPolyCardExistsPred10 P
      obtain ⟨c', hc'⟩ := abelian_heights_le_lem_14 c r
      refine ⟨_, c', ne P u0, fun L _ _ y h1 h2 H hr hH _ h4 => ?_⟩
      rw [aeval_map_algebraMap] at h2
      obtain ⟨B, WittSubspaceNs1172, SchemesCurvesNs650, CoreArithmeticNs626⟩ := hc' H hH
      have hB : ∀ ι : L →+* ℂ, ‖ι (aeval y P)‖ ≤ B := fun ι => by
        rw [polynomial_rings_eq_of_mvpoly_poly_lem_4]; exact (hc _ H hH fun i => (h4 i).2 ι).trans SchemesCurvesNs650
      obtain ⟨D, CoreArithmeticNs646, ⟨z, matrix_linear_mem_lem_1776, matrix_linear_ne_zero_lem_38⟩, D1⟩ := SmoothHypersurfaces.PolynomialRingsNs1402.norm_integral_eq_of_measurable_lem hr (int (fun i => (h4 i).1) P) h2 WittSubspaceNs1172 hB
      obtain ⟨ι⟩ : Nonempty (L →+* ℂ) := inferInstance
      refine ⟨D, CoreArithmeticNs646, ((D1 ι).trans (mul_le_mul_of_nonneg_right (hB ι) (pow_nonneg (zero_le_one.trans WittSubspaceNs1172) r))).trans CoreArithmeticNs626, fun O hO => ?_⟩
      have mem : ∀ w : L, IsIntegral ℤ w → w ∈ O := fun w h =>
        (absDef_184.1 L 1 w one_pos).2 ⟨0, by rw [pow_zero, one_mul]; exact h⟩ O (by rw [Nat.cast_one, map_one])
      obtain ⟨y', hy⟩ : ∃ y' : IsMatrixSumEqPred s N d → O, ∀ i, O.subtype (y' i) = y i := ⟨fun i => ⟨y i, mem _ (h4 i).1⟩, fun _ => rfl⟩
      have ev : ∀ Q : MvPolynomial (IsMatrixSumEqPred s N d) ℤ, O.subtype (aeval y' Q) = aeval y Q := fun Q => by rw [polynomial_rings_eq_of_mvpoly_poly_lem_4, funext hy]
      obtain ⟨φ, hφ⟩ := p2 O y' fun Q q => O.subtype_injective ((ev Q).trans ((rel L y h1 Q q).trans (map_zero _).symm))
      obtain ⟨ψ, hψ⟩ := matrix_linear_eq_lem_662 O φ (by
        rw [matrix_linear_ne_zero_lem_38, ← ev] at hO
        rw [hφ]
        exact tensor_liouville_prop_lem_2 O _ ⟨z, mem z matrix_linear_mem_lem_1776⟩ hO)
      have core_arithmetic_le_lem_1694 : ∀ i, ψ (j (π (X i))) = y' i := fun i => (hψ _).trans ((hφ _).trans (aeval_X _ _))
      obtain ⟨g1, -, -, g2⟩ := (k.gen N A _ (mvpoly_poly_log_height_le_lem_8 d (sumDef_518 fun i : IsMatrixSumEqPred s N d => j (π (X i))))).2.2.2 O ψ
      have fa' := g2 n d a b fa
      have h_exists_hyp_290 := ((k.sat N A _).2.2.2.2.2.2 O ψ).2.2.2.1 sp
      rw [← g1] at h_exists_hyp_290
      rw [submoduleDef_184 k.mvpoly_poly_log_height_le_lem_8 ψ _ y' core_arithmetic_le_lem_1694] at fa' h_exists_hyp_290
      have om : ∀ t : O, O.subtype t ∈ O ∧ (IsUnit t → O.valuation (O.subtype t) = 1) := fun t => ⟨t.2, (O.valuation_eq_one_iff t).1⟩
      refine ⟨⟨fun α => ?_, α₀.1, ?_⟩, gen (mvpoly_poly_log_height_le_lem_8 d (sumDef_518 y')), ?_, mvpolyPolyDef_182 N _ O _ _ fa'.2.1 h_exists_hyp_290, fa'.2.2⟩
      · rw [← supp_coeff_eq_lem_2 O.subtype y' y hy, coeff_map]
        exact (om _).1
      · rw [((k.matrixSumMatrixDef_20 s N L 0).2.2.2.2.1 d y).2, ← hy]
        exact (om _).2 (IsUnit.of_mul_eq_one (ψ v) (by rw [← core_arithmetic_le_lem_1694, ← map_mul, un, map_one]))
      · unfold polyIdealPrimeDef
        rw [← ((k.gen N O _ (mvpoly_poly_log_height_le_lem_8 d (sumDef_518 y'))).2.2.2 L O.subtype).1, submoduleDef_184 k.mvpoly_poly_log_height_le_lem_8 O.subtype y' y hy]
  refine ⟨c, fun L _ _ F H h1 h2 h3 h4 => ?_⟩
  have e := ((k.matrixSumMatrixDef_20 s N L F).2.2.2.1 d h3.matrix_linear_eq_zero_lem_420).2.2.2
  have := hc L (fun α : IsMatrixSumEqPred s N d => F.coeff α.1) H h1 h2 (by rwa [e]) fun α => h4 α.1
  rwa [e] at this

end ProjectiveVarieties
