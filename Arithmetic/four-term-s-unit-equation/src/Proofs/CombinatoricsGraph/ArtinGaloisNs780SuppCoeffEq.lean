import Proofs.SchemesCurves.ArtinGaloisNs780AbsSumNe
import Proofs.SchemesCurves.ArtinGaloisNs780SchemesCurvesLt

noncomputable section
namespace Arithmetic2.ArtinGaloisNs780
open Classical Arithmetic2.CoreArithmeticNs2070 Arithmetic2.ArtinGaloisNs304

namespace CombinatoricsGraphNs370
variable {K F : Type} [NormedField K] [Field F] [Algebra K F]
local notation "ι" => algebraMap K F

theorem supp_coeff_eq_of_poly_lem (w : Valuation F Γ) (P : Polynomial K) (S : Finset ℕ) (hS : ∀ n ∉ S, P.coeff n = 0) :
    P.support.sup (fun n => w (ι (P.coeff n))) = S.sup (fun n => w (ι (P.coeff n))) := by
  apply le_antisymm
  · refine Finset.sup_le fun n hn => Finset.le_sup (f := fun n => w (ι (P.coeff n))) ?_
    by_contra h
    exact (Polynomial.mem_support_iff.1 hn) (hS n h)
  · refine Finset.sup_le fun n _ => ?_
    by_cases h : P.coeff n = 0
    · simp [h]
    · exact Finset.le_sup (f := fun n => w (ι (P.coeff n))) (Polynomial.mem_support_iff.2 h)

theorem combinatorics_graph_eq_lem_2382 {t : F} {w : Valuation F Γ} (hw : w ∈ PolynomialRingsNs106 K t) : w t = 1 := by
  have := hw.2 Polynomial.X
  simpa using this

theorem combinatorics_graph_subset_lem_22 (t : F) : PolynomialRingsNs106 K t ⊆ PolynomialRingsNs106 K t⁻¹ := by
  intro w hw
  refine ⟨hw.1, fun P => ?_⟩
  have ht := combinatorics_graph_eq_lem_2382 hw
  have t0 : t ≠ 0 := by rintro rfl; simp at ht
  letI := invertibleOfNonzero (inv_ne_zero t0)
  have e := Polynomial.eval₂_reverse_mul_pow (algebraMap K F) t⁻¹ P
  rw [invOf_eq_inv, inv_inv] at e
  rw [Polynomial.aeval_def, ← e, map_mul, map_pow, map_inv₀, ht, inv_one, one_pow, mul_one,
    ← Polynomial.aeval_def, hw.2 P.reverse]
  have hd : ∀ n ∉ Finset.range (P.natDegree + 1), P.coeff n = 0 := fun n hn =>
    Polynomial.coeff_eq_zero_of_natDegree_lt (by simp at hn; omega)
  have hr : ∀ n ∉ Finset.range (P.natDegree + 1), P.reverse.coeff n = 0 := fun n hn => by
    simp at hn
    rw [Polynomial.coeff_reverse, Polynomial.revAt_eq_self_of_lt (by omega)]
    exact Polynomial.coeff_eq_zero_of_natDegree_lt (by omega)
  rw [supp_coeff_eq_of_poly_lem w _ _ hr, supp_coeff_eq_of_poly_lem w _ _ hd]
  apply le_antisymm
  · refine Finset.sup_le fun n hn => ?_
    have hn' : n ≤ P.natDegree := by simp at hn; omega
    rw [Polynomial.coeff_reverse, Polynomial.revAt_le hn']
    exact Finset.le_sup (f := fun n => w (ι (P.coeff n))) (Finset.mem_range.2 (by omega))
  · refine Finset.sup_le fun n hn => ?_
    have hn' : n ≤ P.natDegree := by simp at hn; omega
    have : P.coeff n = P.reverse.coeff (P.natDegree - n) := by
      rw [Polynomial.coeff_reverse, Polynomial.revAt_le (Nat.sub_le _ _), Nat.sub_sub_self hn']
    rw [this]
    exact Finset.le_sup (f := fun n => w (ι (P.reverse.coeff n))) (Finset.mem_range.2 (by omega))

theorem matrix_linear_eq_of_mvpoly_poly_lem_592 (t : F) : PolynomialRingsNs106 K t⁻¹ = PolynomialRingsNs106 K t :=
  Set.Subset.antisymm (by simpa using combinatorics_graph_subset_lem_22 (K := K) t⁻¹) (combinatorics_graph_subset_lem_22 t)

theorem deg_eventually_lem {t : F} {w : Valuation F Γ} (hw : w ∈ PolynomialRingsNs106 K t) (g : F) (n : ℕ) : w (g / t ^ n) = w g := by
  rw [map_div₀, map_pow, combinatorics_graph_eq_lem_2382 hw, one_pow, div_one]

theorem mvpoly_poly_eq_lem_4 {t g' g : F} (n : ℕ) (e : g' = g / t ^ n) (r : ℝ) : Le K t⁻¹ g' r ↔ Le K t g r := by
  unfold Le
  rw [matrix_linear_eq_of_mvpoly_poly_lem_592]
  constructor <;> intro H w hw c hc
  · have := H w hw c hc
    rwa [e, deg_eventually_lem hw] at this
  · rw [e, deg_eventually_lem hw]
    exact H w hw c hc

theorem combinatorics_graph_iff_lem_102 {t g' g : F} (n : ℕ) (e : g' = g / t ^ n) (r : ℝ) : ArtinGaloisFramesNs K t⁻¹ g' r ↔ ArtinGaloisFramesNs K t g r :=
  exists_congr fun r' => and_congr_right fun _ => mvpoly_poly_eq_lem_4 n e r'

theorem combinatorics_graph_iff_lem_2 {t g : F} {r : ℝ} : Le K t (-g) r ↔ Le K t g r := by
  unfold Le
  simp only [Valuation.map_neg]

def sumDef_8 : Fin 4 → Fin 4 := ![2, 3, 0, 1]
theorem combinatorics_graph_eq_lem_2540 : sumDef_8 0 = 2 := rfl
theorem core_arithmetic_eq_lem_3370 : sumDef_8 1 = 3 := rfl
theorem combinatorics_graph_eq_zero_lem_438 : sumDef_8 2 = 0 := rfl
theorem combinatorics_graph_ne_lem_56 : sumDef_8 3 = 1 := rfl
theorem combinatorics_graph_ne_lem_46 : ∀ i j : Fin 4, i ≠ j → sumDef_8 i ≠ sumDef_8 j := by decide

def submoduleAbsDef_8 (a : Fin 4 → F) : Fin 4 → F := fun k => a (sumDef_8 k) / a 1

theorem combinatorics_graph_eq_lem_4030 (D : Derivation K F F) (b : Fin 4 → F) {s : F} (hs : s ≠ 0) (i j : Fin 4) :
    mvpoly_poly_coeff_ne_zero_lem D (fun k => b k / s) i j = mvpoly_poly_coeff_ne_zero_lem D b i j / s ^ 2 := by
  have hd : ∀ x, D (x / s) = (D x - x / s * D s) / s := fun x => by
    have e : D x = D (x / s * s) := by rw [div_mul_cancel₀ x hs]
    rw [Derivation.leibniz, smul_eq_mul, smul_eq_mul] at e
    rw [eq_div_iff hs]
    linear_combination -e
  simp only [mvpoly_poly_coeff_ne_zero_lem, hd]
  field_simp
  ring

section
variable [IsUltrametricDist K] [IsAlgClosed K] [CharZero K]
variable {D : Derivation K F F} {a : Fin 4 → F} {la : K}

theorem combinatorics_graph_eq_lem_2334 (hs : ConvexMeasureNs30 D a la) : submoduleAbsDef_8 a 1 = (a 1)⁻¹ := by
  simp only [submoduleAbsDef_8, core_arithmetic_eq_lem_3370, hs.one, one_div]

theorem combinatorics_graph_eq_lem_6032 (i : Fin 4) : submoduleAbsDef_8 a i = a (sumDef_8 i) / a 1 ^ 1 := by rw [pow_one]; rfl

theorem combinatorics_graph_eq_lem_2316 (hs : ConvexMeasureNs30 D a la) (i j : Fin 4) :
    polynomialRingsDef_1072 D (submoduleAbsDef_8 a) (-la) i j = -polynomialRingsDef_1072 D a la (sumDef_8 i) (sumDef_8 j) / a 1 ^ 2 := by
  simp only [polynomialRingsDef_1072]
  rw [show submoduleAbsDef_8 a = (fun k => a (sumDef_8 k) / a 1) from rfl, combinatorics_graph_eq_lem_4030 D _ (hs.IsSubmoduleMatrixMatrixIffPred.ne 1)]
  show mvpoly_poly_coeff_ne_zero_lem D a (sumDef_8 j) (sumDef_8 i) / a 1 ^ 2 / ι (-la) = -(mvpoly_poly_coeff_ne_zero_lem D a (sumDef_8 j) (sumDef_8 i) / ι la) / a 1 ^ 2
  rw [map_neg, div_neg]
  ring

theorem combinatorics_graph_eq_lem_5908 (hs : ConvexMeasureNs30 D a la) : ConvexMeasureNs30 D (submoduleAbsDef_8 a) (-la) := by
  have a1 := hs.IsSubmoduleMatrixMatrixIffPred.ne 1
  have witt_subspace_eq_lem_2668 : a 0 ^ 8 + 1 = a 1 ^ 8 + a 2 ^ 8 := by simpa [hs.one] using hs.IsSubmoduleMatrixMatrixIffPred.eq
  have h_dvd_hyp_98 : ∀ x : F, (x / a 1) ^ 8 = x ^ 8 * (a 1 ^ 8)⁻¹ := fun x => by rw [div_pow, div_eq_mul_inv]
  refine ⟨hs.flow, hs.polynomial_rings_mem_of_has_deriv_deriv_lem, ⟨?_, ?_, ⟨?_, ?_, ?_⟩, ?_⟩, ?_, ?_, neg_ne_zero.2 hs.ne, ?_, ?_⟩
  · simp only [submoduleAbsDef_8, combinatorics_graph_eq_lem_2540, core_arithmetic_eq_lem_3370, combinatorics_graph_eq_zero_lem_438, combinatorics_graph_ne_lem_56, hs.one, h_dvd_hyp_98]
    linear_combination (-(a 1 ^ 8)⁻¹) * witt_subspace_eq_lem_2668
  · intro i
    exact div_ne_zero (hs.IsSubmoduleMatrixMatrixIffPred.ne _) a1
  · intro h
    simp only [submoduleAbsDef_8, combinatorics_graph_eq_lem_2540, core_arithmetic_eq_lem_3370, hs.one, h_dvd_hyp_98] at h
    have h' := mul_right_cancel₀ (inv_ne_zero (pow_ne_zero 8 a1)) h
    exact hs.IsSubmoduleMatrixMatrixIffPred.off.1 (by linear_combination witt_subspace_eq_lem_2668 + h')
  · intro h
    simp only [submoduleAbsDef_8, combinatorics_graph_eq_lem_2540, combinatorics_graph_eq_zero_lem_438, h_dvd_hyp_98] at h
    exact hs.IsSubmoduleMatrixMatrixIffPred.off.2.1 (mul_right_cancel₀ (inv_ne_zero (pow_ne_zero 8 a1)) h).symm
  · intro h
    simp only [submoduleAbsDef_8, combinatorics_graph_eq_lem_2540, combinatorics_graph_ne_lem_56, h_dvd_hyp_98, ← add_mul] at h
    have h' := (mul_eq_zero.1 h).resolve_right (inv_ne_zero (pow_ne_zero 8 a1))
    apply hs.IsSubmoduleMatrixMatrixIffPred.off.2.2
    rw [hs.one]
    linear_combination witt_subspace_eq_lem_2668 + h'
  · intro i j hij
    rw [show submoduleAbsDef_8 a = (fun k => a (sumDef_8 k) / a 1) from rfl, combinatorics_graph_eq_lem_4030 D _ a1]
    exact div_ne_zero (hs.IsSubmoduleMatrixMatrixIffPred.core_arithmetic_exists_lem_1016 _ _ (combinatorics_graph_ne_lem_46 i j hij)) (pow_ne_zero 2 a1)
  · intro u hu i j hij
    have hm : ∀ k, u (submoduleAbsDef_8 a k) = u (a (sumDef_8 k)) * (u (a 1))⁻¹ := fun k => by
      rw [show submoduleAbsDef_8 a k = a (sumDef_8 k) / a 1 from rfl, map_div₀, div_eq_mul_inv]
    have H := hs.IsConvexMeasureIffPred18 u hu (sumDef_8 i) (sumDef_8 j) (combinatorics_graph_ne_lem_46 i j hij)
    unfold CoreArithmeticNs2070.norm_le_lem at H ⊢
    simp only [hm]
    refine le_antisymm (max_le (Finset.le_sup (f := fun k => u (a (sumDef_8 k)) * (u (a 1))⁻¹) (Finset.mem_univ i))
      (Finset.le_sup (f := fun k => u (a (sumDef_8 k)) * (u (a 1))⁻¹) (Finset.mem_univ j))) (Finset.sup_le fun k _ => ?_)
    have hk : u (a (sumDef_8 k)) ≤ max (u (a (sumDef_8 i))) (u (a (sumDef_8 j))) :=
      (Finset.le_sup (f := fun k => u (a k)) (Finset.mem_univ (sumDef_8 k))).trans_eq H.symm
    rcases le_max_iff.1 hk with h | h
    · exact le_max_of_le_left (mul_le_mul_left h _)
    · exact le_max_of_le_right (mul_le_mul_left h _)
  · simp only [submoduleAbsDef_8, combinatorics_graph_ne_lem_56]
    exact div_self a1
  · intro i j
    rw [combinatorics_graph_eq_lem_2334 hs]
    refine ⟨(mvpoly_poly_eq_lem_4 1 (combinatorics_graph_eq_lem_6032 i) 1).2 (hs.le (sumDef_8 i) (sumDef_8 j)).1, ?_⟩
    rw [mvpoly_poly_eq_lem_4 2 (combinatorics_graph_eq_lem_2316 hs i j) 1, combinatorics_graph_iff_lem_2]
    exact (hs.le _ _).2
  · rw [combinatorics_graph_eq_lem_2334 hs, combinatorics_graph_iff_lem_102 2 (g := polynomialRingsDef_1072 D a la 0 2 - a 0 * a 2) ?_ 1]
    · exact hs.speed
    · rw [combinatorics_graph_eq_lem_2316 hs]
      simp only [submoduleAbsDef_8, combinatorics_graph_eq_lem_2540, combinatorics_graph_eq_zero_lem_438, polynomialRingsDef_1072, mvpoly_poly_coeff_ne_zero_lem]
      ring

theorem combinatorics_graph_eq_lem_3166 (hs : ConvexMeasureNs30 D a la) : Transcendental K (a 1) := by
  intro h
  obtain ⟨c, hc⟩ := hs.polynomial_rings_mem_of_has_deriv_deriv_lem.2 _ h
  apply hs.IsSubmoduleMatrixMatrixIffPred.core_arithmetic_exists_lem_1016 1 3 (by decide)
  simp [mvpoly_poly_coeff_ne_zero_lem, hs.one, ← hc]

theorem combinatorics_graph_prop_of_norm_lem (hSp : ExpanderPlaquetteDuality) (h_integrable_hyp_114 : IsSchemesCurvesEqPred4) (h2 : ‖(2 : K)‖ = 1 / 2) (hwi : ArtinGaloisNs1314 D) (hs : ConvexMeasureNs30 D a la) :
    SchemesCurvesNs180 D a la :=
  ⟨hs, hSp K F D a la h2 hs.polynomial_rings_mem_of_has_deriv_deriv_lem (combinatorics_graph_eq_lem_3166 hs), h_integrable_hyp_114 K F D a la h2 hwi hs⟩

theorem combinatorics_graph_eq_lem_910 (hs : ConvexMeasureNs30 D a la) : sum_eq_lem_636 (submoduleAbsDef_8 a) = schemesCurvesDef_700 a / a 1 ^ 1 := by
  have a1 := hs.IsSubmoduleMatrixMatrixIffPred.ne 1
  simp only [sum_eq_lem_636, schemesCurvesDef_700, submoduleAbsDef_8, combinatorics_graph_eq_zero_lem_438]
  field_simp <;> ring

theorem combinatorics_graph_iff_lem_264 (hs : ConvexMeasureNs30 D a la) : schemesCurvesDef_700 (submoduleAbsDef_8 a) = sum_eq_lem_636 a / a 1 ^ 1 := by
  simp only [sum_eq_lem_636, schemesCurvesDef_700, submoduleAbsDef_8, combinatorics_graph_eq_lem_2540, core_arithmetic_eq_lem_3370, hs.one]
  ring

theorem combinatorics_graph_iff_lem_484 (hs : ConvexMeasureNs30 D a la) : IsMatrixLinearPropPred40 K (submoduleAbsDef_8 a) ↔ IsMatrixLinearPropPred40 K a := by
  unfold IsMatrixLinearPropPred40
  rw [combinatorics_graph_eq_lem_2334 hs, mvpoly_poly_eq_lem_4 1 (combinatorics_graph_eq_lem_910 hs), mvpoly_poly_eq_lem_4 1 (combinatorics_graph_iff_lem_264 hs)]
  exact and_comm

theorem combinatorics_graph_iff_lem_52 (hs : ConvexMeasureNs30 D a la) : PlaquetteModels K (submoduleAbsDef_8 a) ↔ PlaquetteModels K a := by
  unfold PlaquetteModels
  rw [combinatorics_graph_eq_lem_2334 hs, combinatorics_graph_iff_lem_102 1 (combinatorics_graph_eq_lem_910 hs), combinatorics_graph_iff_lem_102 1 (combinatorics_graph_iff_lem_264 hs)]
  exact and_comm

theorem combinatorics_graph_iff_lem_140 (hs : ConvexMeasureNs30 D a la) (v : K) : CoreArithmeticNs3258 K (submoduleAbsDef_8 a) v ↔ CoreArithmeticNs3258 K a v := by
  have a1 := hs.IsSubmoduleMatrixMatrixIffPred.ne 1
  have e1 : sum_eq_lem_636 (submoduleAbsDef_8 a) - ι v * (1 + (a 1)⁻¹) = (schemesCurvesDef_700 a - ι v * (1 + a 1)) / a 1 ^ 1 := by
    simp only [sum_eq_lem_636, schemesCurvesDef_700, submoduleAbsDef_8, combinatorics_graph_eq_zero_lem_438]
    field_simp <;> ring
  have e2 : schemesCurvesDef_700 (submoduleAbsDef_8 a) - ι v * (1 + (a 1)⁻¹) = (sum_eq_lem_636 a - ι v * (1 + a 1)) / a 1 ^ 1 := by
    simp only [sum_eq_lem_636, schemesCurvesDef_700, submoduleAbsDef_8, combinatorics_graph_eq_lem_2540, core_arithmetic_eq_lem_3370, hs.one]
    field_simp <;> ring
  unfold CoreArithmeticNs3258
  rw [combinatorics_graph_eq_lem_2334 hs, combinatorics_graph_iff_lem_102 1 e1, combinatorics_graph_iff_lem_102 1 e2]
  exact and_comm

theorem combinatorics_graph_iff_lem_110 (hs : ConvexMeasureNs30 D a la) : ArtinGaloisNs1996 K (submoduleAbsDef_8 a) ↔ ArtinGaloisNs1996 K a := by
  unfold ArtinGaloisNs1996
  simp only [combinatorics_graph_iff_lem_140 hs]

theorem combinatorics_graph_prop_lem_1128 (hs : ConvexMeasureNs30 D a la) {r : ℝ} (h : CoreArithmeticNs2110 K (submoduleAbsDef_8 a 1) (submoduleAbsDef_8 a 0) (submoduleAbsDef_8 a 1) (submoduleAbsDef_8 a 2) r) :
    CoreArithmeticNs2110 K (a 1) (a 2) 1 (a 0 * a 1) r := by
  have a1 := hs.IsSubmoduleMatrixMatrixIffPred.ne 1
  obtain ⟨k, c, hk, hc, h⟩ := h
  refine ⟨k, c, hk, hc, ?_⟩
  rw [combinatorics_graph_eq_lem_2334 hs] at h
  refine (mvpoly_poly_eq_lem_4 2 ?_ r).1 h
  simp only [submoduleAbsDef_8, combinatorics_graph_eq_lem_2540, combinatorics_graph_eq_zero_lem_438]
  field_simp <;> ring

theorem combinatorics_graph_eq_of_norm_lem (h2 : ‖(2 : K)‖ = 1 / 2) (hR : SchemesCurvesNs180 D a la) : ArtinGaloisNs1996 K a → ¬ IsMatrixLinearPropPred40 K a := by
  rintro ⟨v, core_arithmetic_eq_lem_15176, -, ⟨r', hr', hle⟩, -⟩ ⟨hd, -⟩
  haveI := hR.val_iff_lem_392
  obtain ⟨Φ, -⟩ := hR.matrixDef_10 ∅ Set.finite_empty
  have hw := Φ.matrix_linear_dvd_of_ideal_prime_lem Φ.root
  have hl : convex_measure_le_lem_54 (1 / 4) < 1 := Real.rpow_lt_one_of_one_lt_of_neg one_lt_two (by norm_num)
  obtain ⟨c, hc1, norm_le_lem_26⟩ := combinatorics_graph_eq_lem_6382 h2 (max_lt (hr'.trans_eq core_arithmetic_eq_lem_15176) hl)
  have e1 := hle _ hw c ((le_max_left _ _).trans hc1)
  have e2 := hd _ hw c ((le_max_right _ _).trans hc1)
  have h1 : (Φ.S Φ.root).polynomial_rings_lt_lem_158 (ι (1 : K)) = 1 := by simp
  have cont_eq_lem_72 : (Φ.S Φ.root).polynomial_rings_lt_lem_158 (ι c) < 1 := by
    refine lt_of_not_ge fun h => ?_
    have := (hw.1 1 c).1 (by rw [h1]; exact h)
    rw [norm_one] at this
    linarith
  have IsMvpolyPolyLtPred22 : (Φ.S Φ.root).polynomial_rings_lt_lem_158 (ι v) = 1 := by
    rw [← h1]
    exact le_antisymm ((hw.1 v 1).2 (by rw [core_arithmetic_eq_lem_15176, norm_one])) ((hw.1 1 v).2 (by rw [core_arithmetic_eq_lem_15176, norm_one]))
  have wl : 1 ≤ (Φ.S Φ.root).polynomial_rings_lt_lem_158 (1 + a 1) := by
    have := Φ.log_eventually_lem_8 Φ.root (-1)
    rwa [map_neg, map_one, sub_neg_eq_add, add_comm] at this
  have := Valuation.map_sub_le _ e2 e1
  rw [sub_sub_cancel, map_mul, IsMvpolyPolyLtPred22, one_mul] at this
  exact absurd (wl.trans this) (not_le.2 cont_eq_lem_72)
end

theorem ideal_exists_of_prime_lem [IsUltrametricDist K] [IsAlgClosed K] [CharZero K] {D : Derivation K F F} {a : Fin 4 → F} {la : K}
    (hSp : ExpanderPlaquetteDuality) (h_integrable_hyp_114 : IsSchemesCurvesEqPred4) (h_step_hyp_19804 : One) (polynomialRingsDef_310 : CoreArithmeticNs6) (h_not_hyp_100 : CoreArithmeticNs128)
    (h_step_hyp_11352 : MatrixLinearNs2836) (h_step_hyp_9506 : PolynomialRingsNs100) (h_step_hyp_21620 : CombinatoricsGraphNs314) (h2 : ‖(2 : K)‖ = 1 / 2) (hwi : ArtinGaloisNs1314 D)
    (hs : ConvexMeasureNs30 D a la) (hg : ArtinGaloisNs1996 K a ∨ PlaquetteModels K a ∧ CoreArithmeticNs2236 K a) : IsPolynomialRingsEqPred1046 (sum_eq_lem_2612 a) := by
  have hR := combinatorics_graph_prop_of_norm_lem hSp h_integrable_hyp_114 h2 hwi hs
  have h_le_hyp_14146 := combinatorics_graph_prop_of_norm_lem hSp h_integrable_hyp_114 h2 hwi (combinatorics_graph_eq_lem_5908 hs)
  have hnd : ¬ IsMatrixLinearPropPred40 K a := by
    rcases hg with g | ⟨-, f⟩
    · exact combinatorics_graph_eq_of_norm_lem h2 hR g
    · exact h_not_hyp_100 K F D a la h2 hR f
  have hgd : ArtinGaloisNs1996 K a ∨ PlaquetteModels K a := hg.imp id And.left
  have hF := h_step_hyp_19804 K F D a la h2 hR hgd hnd
  obtain ⟨hC, hQ⟩ := polynomialRingsDef_310 K F D a la h2 hR hF
  have h_eq_hyp_1120 := h_step_hyp_19804 K F D (submoduleAbsDef_8 a) (-la) h2 h_le_hyp_14146 (by rwa [combinatorics_graph_iff_lem_110 hs, combinatorics_graph_iff_lem_52 hs]) (by rwa [combinatorics_graph_iff_lem_484 hs])
  obtain ⟨-, h_eq_hyp_5318⟩ := polynomialRingsDef_310 K F D (submoduleAbsDef_8 a) (-la) h2 h_le_hyp_14146 h_eq_hyp_1120
  have hN : MatrixLinearExpansionNs K a (convex_measure_le_lem_54 (1 / 2)) := ⟨hQ, combinatorics_graph_prop_lem_1128 hs h_eq_hyp_5318⟩
  obtain ⟨r, hr, log_le_fld_16⟩ := h_step_hyp_11352 K F D a la h2 hR hC hN
  exact h_step_hyp_21620 K F D a la h2 hR hC (h_step_hyp_9506 K F D a la h2 hR hC r hr log_le_fld_16)

theorem combinatorics_graph_prop_lem_460 {R : Type} [Field R] {u v : Fin 4 → R} (τ : Equiv.Perm (Fin 4)) (μ : R) (hμ : μ ≠ 0)
    (h : ∀ k, u k = μ ^ 8 * v (τ k)) : IsPolynomialRingsEqPred1046 u → IsPolynomialRingsEqPred1046 v := by
  rintro ⟨σ, α, A, B, C, E, hα, h0, h1, h2, h3, e1, e2⟩
  have val_fld_5732 : μ ^ 8 ≠ 0 := pow_ne_zero 8 hμ
  refine ⟨σ.trans τ, α, A / μ, B / μ, C / μ, E / μ, hα, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · rw [div_pow, h0, h, Equiv.trans_apply, mul_div_cancel_left₀ _ val_fld_5732]
  · rw [div_pow, h1, h, Equiv.trans_apply, mul_div_cancel_left₀ _ val_fld_5732]
  · rw [div_pow, h2, h, Equiv.trans_apply, neg_div, mul_div_cancel_left₀ _ val_fld_5732]
  · rw [div_pow, h3, h, Equiv.trans_apply, neg_div, mul_div_cancel_left₀ _ val_fld_5732]
  · calc (A / μ) ^ 2 + (B / μ) ^ 2 = (A ^ 2 + B ^ 2) / μ ^ 2 := by ring
      _ = α * (C / μ) * (E / μ) := by rw [e1]; ring
  · calc (C / μ) ^ 2 + (E / μ) ^ 2 = (C ^ 2 + E ^ 2) / μ ^ 2 := by ring
      _ = α * (A / μ) * (B / μ) := by rw [e2]; ring

theorem abs_le_of_sum_lem {D : Derivation K F F} {ζ : K} (hζ : ζ ^ 8 = -1) {a : Fin 4 → F} (hs : ArtinGaloisNs1284.CoreArithmeticOneNs D a) (i : Fin 3) :
    IsPolynomialRingsEqPred1046 (sum_eq_lem_2612 fun j => ArtinGaloisNs1284.lin_indep_exists_lem (ι ζ) i a j / ArtinGaloisNs1284.lin_indep_exists_lem (ι ζ) i a 3) → IsPolynomialRingsEqPred1046 (sum_eq_lem_2612 a) := by
  have h_eq_hyp_6650 : (ι ζ) ^ 8 = -1 := by rw [← map_pow, hζ, map_neg, map_one]
  have z0 : ι ζ ≠ 0 := by
    intro h
    rw [h] at h_eq_hyp_6650
    norm_num at h_eq_hyp_6650
  have a0 := hs.ne
  have a1 := hs.ne 1
  have a3 := hs.ne 3
  fin_cases i
  · refine combinatorics_graph_prop_lem_460 1 (a 3)⁻¹ (inv_ne_zero a3) fun k => ?_
    fin_cases k <;> simp [sum_eq_lem_2612, ArtinGaloisNs1284.lin_indep_exists_lem, a3] <;> field_simp
  · refine combinatorics_graph_prop_lem_460 (Equiv.swap 1 2) (a 3)⁻¹ (inv_ne_zero a3) fun k => ?_
    fin_cases k <;> simp [sum_eq_lem_2612, ArtinGaloisNs1284.lin_indep_exists_lem, a3, Equiv.swap_apply_of_ne_of_ne] <;> field_simp
  · refine combinatorics_graph_prop_lem_460 (Equiv.swap 1 3) (ι ζ / a 1) (div_ne_zero z0 a1) fun k => ?_
    fin_cases k <;> simp [sum_eq_lem_2612, ArtinGaloisNs1284.lin_indep_exists_lem, a1, z0, div_pow, mul_pow, h_eq_hyp_6650, Equiv.swap_apply_of_ne_of_ne] <;>
      field_simp <;> ring
end CombinatoricsGraphNs370

theorem combinatorics_graph_eq_lem_5822 : IsSchemesCurvesEqPred138 := by
  intro hSp h_integrable_hyp_114 hSt h_step_hyp_19804 polynomialRingsDef_310 h_not_hyp_100 h_step_hyp_11352 h_step_hyp_9506 h_step_hyp_21620 K F _ _ _ _ _ _ D a _ h2 hfl hcu hwi h_exists_hyp_20
  obtain ⟨ζ, hζ⟩ := IsAlgClosed.exists_pow_nat_eq (-1 : K) (by norm_num : 0 < 8)
  obtain ⟨i, la, h⟩ := hSt K F D a ζ h2 hζ hfl hcu hwi h_exists_hyp_20
  dsimp only at h
  exact CombinatoricsGraphNs370.abs_le_of_sum_lem hζ h_exists_hyp_20 i (CombinatoricsGraphNs370.ideal_exists_of_prime_lem hSp h_integrable_hyp_114 h_step_hyp_19804 polynomialRingsDef_310 h_not_hyp_100 h_step_hyp_11352 h_step_hyp_9506 h_step_hyp_21620 h2 hwi h.1 h.2)

end Arithmetic2.ArtinGaloisNs780
