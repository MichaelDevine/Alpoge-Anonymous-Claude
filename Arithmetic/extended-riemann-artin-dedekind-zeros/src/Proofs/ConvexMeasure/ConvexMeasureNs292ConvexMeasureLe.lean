module

public import Proofs.ConvexMeasure.FilterConvexMeasureNs1330
public import Proofs.CoreArithmetic.FilterZmod308
import Proofs.MatrixLinear.ConvexMeasureNs1508MatrixLinearMatrix
import Proofs.ConvexMeasure.AnalyticZeroFreeArtinGaloisLe
import Proofs.ConvexMeasure.AnalyticZeroFreeMvpolyPolySum
import Proofs.ConvexMeasure.PlacedTensorLiouvilleConvexMeasureLePart37
import Proofs.ConvexMeasure.MatrixLinearNs370ConvexMeasureEqPart32
import Proofs.ConvexMeasure.PlacedTensorLiouvilleConvexMeasureEqPart91
import Proofs.ConvexMeasure.PlacedTensorLiouvilleConvexMeasureLePart64
import Proofs.ConvexMeasure.PlacedTensorLiouvilleMetricConvexMeasureEqPart2
import Proofs.ConvexMeasure.MatrixLinearNs370FieldCorePart2
import Proofs.ConvexMeasure.MatrixLinearNs370LogLePred30Part2

@[expose] public section

open MeasureTheory
open scoped NNReal BigOperators

noncomputable section

namespace ArtinDedekindLSeries.Filter.ConvexMeasureNs292

open AnalyticZeroFree PlacedTensorLiouville PlacedTensorLiouville.MatrixLinearNs370 CoreArithmeticNs3666 ArtinDedekindLSeries.ConvexMeasureNs188 ArtinDedekindLSeries.Filter

namespace ConvexMeasureNs1004

theorem convex_measure_le_lem_1030 (sc : CoreArithmeticNs3364) {t : ℝ} (ht : sc.T ≤ t) : 6 / t ≤ ConvexMeasureNs1482.tendstoDef sc 2 := by
  have hT : (100 : ℝ) ≤ sc.T := sc.artin_galois_le_lem_1846
  have val_fld_2864 : (0 : ℝ) < sc.T := by linarith
  set s : ℝ := sc.T ^ ((1 : ℝ) / 9) with h_step_hyp_2560
  have hs0 : 0 < s := Real.rpow_pos_of_pos val_fld_2864 _
  have h_step_hyp_62156 : s ^ (9 : ℕ) = sc.T := by
    rw [h_step_hyp_2560, ← Real.rpow_natCast, ← Real.rpow_mul val_fld_2864.le]
    norm_num
  have h_sum_hyp_8 : ConvexMeasureNs1482.tendstoDef sc 2 = s⁻¹ := by
    rw [ConvexMeasureNs1482.tendstoDef, Real.rpow_neg val_fld_2864.le, h_step_hyp_2560]
    norm_num
  have h_sqrt_le_hyp_54 : (3 / 2 : ℝ) ≤ s := by
    by_contra h
    push_neg at h
    have h_eq_hyp_32 : s ^ (9 : ℕ) < (3 / 2 : ℝ) ^ (9 : ℕ) := pow_lt_pow_left₀ h hs0.le (by norm_num)
    rw [h_step_hyp_62156] at h_eq_hyp_32
    norm_num at h_eq_hyp_32
    linarith
  have h_le_hyp_11532 : (6 : ℝ) ≤ s ^ (8 : ℕ) := by
    have h_dvd_hyp_98 : (3 / 2 : ℝ) ^ (8 : ℕ) ≤ s ^ (8 : ℕ) := pow_le_pow_left₀ (by norm_num) h_sqrt_le_hyp_54 8
    norm_num at h_dvd_hyp_98
    linarith
  have matrix_linear_exists_lem_1318 : 0 < t := by linarith
  rw [h_sum_hyp_8, div_le_iff₀ matrix_linear_exists_lem_1318]
  have h1 : s ^ (8 : ℕ) = s⁻¹ * s ^ (9 : ℕ) := by
    field_simp
  have h2 : s⁻¹ * s ^ (9 : ℕ) ≤ s⁻¹ * t := mul_le_mul_of_nonneg_left (by rw [h_step_hyp_62156]; exact ht) (inv_nonneg.2 hs0.le)
  linarith

theorem matrix_linear_eq_lem_2092 {A : MatrixLinearNs110} {u : A.M.F} {t : ℝ≥0} (ht : 0 < t) {R : ℕ}
    (hu : ConvexMeasureExactNs u (R / t)) : (t • u).convex_measure_le_lem_8 (R : ℝ≥0) = t • u := by
  have matrix_linear_exists_lem_1318 : (0 : ℝ) < t := by exact_mod_cast ht
  obtain ⟨h1, h2⟩ := hu
  apply FilteredRingGrading.ext
  funext a
  rw [FilteredRingGrading.convex_measure_le_lem_2954, FilteredRingGrading.convex_measure_eq_lem_7182 (ne_of_gt ht)]
  split_ifs with c1 c2
  · symm
    apply top_unique
    rw [← h1]
    apply u.anti
    push_cast at c1
    rw [div_le_iff₀ matrix_linear_exists_lem_1318, neg_mul, div_mul_cancel₀ _ matrix_linear_exists_lem_1318.ne']
    linarith
  · rfl
  · symm
    apply h2
    push_cast at c2
    exact div_lt_div_of_pos_right (by linarith) matrix_linear_exists_lem_1318

theorem convex_measure_eq_of_prime_lem_20 {P : Nat.Primes} (h7 : 7 ≤ (P : ℕ)) {a b : ℤ} (ha0 : 0 ≤ a) (matrix_linear_eq_lem_2406 : a ≤ 2)
    (polynomial_rings_eq_lem_496 : 0 ≤ b) (hb2 : b ≤ 2) (h : ((a : ℤ) : PrimeZmodPrimeStruct P) = ((b : ℤ) : PrimeZmodPrimeStruct P)) : a = b := by
  have e : ∀ c : ℤ, ((c : ℤ) : PrimeZmodPrimeStruct P) = algebraMap (ZMod (P : ℕ)) (PrimeZmodPrimeStruct P) (c : ZMod (P : ℕ)) :=
    fun c => (map_intCast _ c).symm
  rw [e a, e b] at h
  have h' := (algebraMap (ZMod (P : ℕ)) (PrimeZmodPrimeStruct P)).injective h
  have hd := (ZMod.intCast_eq_intCast_iff_dvd_sub a b (P : ℕ)).1 h'
  have hz : b - a = 0 := by
    refine Int.eq_zero_of_abs_lt_dvd hd ?_
    have : |b - a| ≤ 2 := abs_le.2 ⟨by linarith, by linarith⟩
    have h_eq_hyp_3808 : (7 : ℤ) ≤ (P : ℕ) := by exact_mod_cast h7
    linarith
  linarith

end ConvexMeasureNs1004

open ConvexMeasureNs1004

open Classical in
theorem convex_measure_le_lem_1562 : ∃ c : ℕ, ∀ (w : AnalyticZeroFree.CombinatoricsGraphNs232) (sc : CoreArithmeticNs3364) (g : CoreArithmeticNs2422), ConvexMeasureNs1330 c sc g →
    ∀ (t : ℝ≥0) (R : ℕ), sc.T ≤ t → (t : ℝ) ≤ g.β * sc.T → (t : ℝ) * sc.G ^ 2 ≤ R → (R : ℝ) ≤ sc.G ^ 4 →
    ∀ {Γ : Type} [Fintype Γ] (z : Fin 3 → ConvexMeasureNs1988 w Γ) {o : ℝ}, 0 ≤ o → o ≤ 1 → (∀ i, PolynomialRingsNs52.WittSubspaceNs982 (z i) (R / t) o) →
    ∀ {D : ℝ}, (∀ i, PolynomialRingsNs52.WittSubspaceNs42 (z i) (R / t) D o) → D ≤ sc.G ^ 20 →
    ∀ X : towerBound → Γ, MatrixLinearNs1134 X → sc.ω.ConvexMeasureNs2124 (1 / 16) fun P => 7 ≤ (P : ℕ) →
      ∀ (y : Fin 3 → (w.core P).W'.M.F) (z' : (OnePoint (ZMod (P : ℕ))) → (w.core P).W'.M.F),
        (∀ i, (y i).integrable_integral_eq_of_tendsto_lem = 0) →
        z' ((0 : (ZMod (P : ℕ))) : (OnePoint (ZMod (P : ℕ)))) = t • y 0 → z' ((1 : (ZMod (P : ℕ))) : (OnePoint (ZMod (P : ℕ)))) = t • y 1 →
        z' ((2 : (ZMod (P : ℕ))) : (OnePoint (ZMod (P : ℕ)))) = t • y 2 →
        dist (w.A.primeDef_126 P ((PolynomialRingsNs52.polynomial_rings_mem_of_has_deriv_deriv_lem inj_eq_lem_582 (1, 0) t R z).Y X))
          ((w.core P).convexMeasureDef_4 ((3 * t)⁻¹ • zmodDef_6 (P : ℕ) {((0 : (ZMod (P : ℕ))) : (OnePoint (ZMod (P : ℕ)))), ((1 : (ZMod (P : ℕ))) : (OnePoint (ZMod (P : ℕ)))),
            ((2 : (ZMod (P : ℕ))) : (OnePoint (ZMod (P : ℕ))))} z' OnePoint.infty)) ≤
          ∑ i, dist (w.A.primeDef_126 P ((z i).Y X)) ((w.core P).convexMeasureDef_4 (y i)) + 2 * o + ConvexMeasureNs1482.tendstoDef sc 2 := by
  classical
  refine ⟨460, ?_⟩
  intro w sc g hE t R h_tendsto_hyp_58 h_step_hyp_60990 h_norm_le_hyp_128 h_eq_hyp_8782 Γ _ z o h_le_hyp_1724 h_le_hyp_1830 h_mem_hyp_2100 D h_step_hyp_12788 h_le_hyp_8456 X hX
  have hm : mass_2 (w.A.M.Sub Unit) = 1 := convex_measure_eq_lem_2252 w.A
  have hT : (100 : ℝ) ≤ sc.T := sc.artin_galois_le_lem_1846
  have h_step_hyp_47444 : sc.T ≤ sc.G := sc.polynomial_rings_le_lem_1844
  have val_fld_2938 : (1 : ℝ) ≤ sc.G := by linarith
  have h_ne_zero_hyp_1506 : (0 : ℝ) < sc.G := by linarith
  have matrix_linear_exists_lem_1318 : (0 : ℝ) < t := by linarith
  have h_lt_hyp_462 : (0 : ℝ≥0) < t := by exact_mod_cast matrix_linear_exists_lem_1318
  have h_le_hyp_7936 : (t : ℝ) ≤ sc.G ^ 2 := by
    have h1 : (t : ℝ) * sc.G ^ 2 ≤ sc.G ^ 2 * sc.G ^ 2 := by
      have := h_norm_le_hyp_128.trans h_eq_hyp_8782
      nlinarith
    exact le_of_mul_le_mul_right h1 (by positivity)
  have hz : ∀ i, w.ConvexMeasureNs14 ((z i).Y X) (R / t) D o := fun i => h_step_hyp_12788 i X hX
  choose u hu hud using hz
  have hr : ∀ i, ∃ y' : w.A.M.F, w.A.ConvexMeasureReductionNs2 y' ∧ ConvexMeasureNs1194 y' 1 (t * (R / t) + 2 * 1) ∧ w.d.D y' ≤ t * D ∧
      dist y' (t • u i) ≤ 2 * 1 := by
    intro i
    obtain ⟨y', h1, h2, h3, h4, -, -, -⟩ :=
      ConvexMeasureNs1136.abs_exists_lem_516 w.witt_subspace_eq_of_mvpoly_poly_lem_350 ((hu i).smul w.witt_subspace_eq_of_mvpoly_poly_lem_350 t) one_pos
    exact ⟨y', h1, h2, h3, h4⟩
  choose hasDerivDef_8 hfin h_log_eq_hyp_4 hD hdu using hr
  have h_eq_hyp_6530 : (t : ℝ) * (R / t) = R := by field_simp
  have val_fld_5684 : ∀ i, ConvexMeasureNs2026.ConvexMeasureNs836 (hasDerivDef_8 i) (R + 2) := by
    intro i
    obtain ⟨m1, log_sum_prod_exists_lem, abelian_heights_eq_lem_2914⟩ := h_log_eq_hyp_4 i
    rw [h_eq_hyp_6530] at log_sum_prod_exists_lem abelian_heights_eq_lem_2914
    refine ⟨fun a => by simpa using m1 a, ?_, ?_⟩
    · convert log_sum_prod_exists_lem using 2
      push_cast
      ring
    · apply abelian_heights_eq_lem_2914
      push_cast
      linarith
  have h_norm_lt_hyp_44 : ∀ i, dist (hasDerivDef_8 i) (t • (z i).Y X) ≤ t * o + 2 := by
    intro i
    calc dist (hasDerivDef_8 i) (t • (z i).Y X) ≤ dist (hasDerivDef_8 i) (t • u i) + dist (t • u i) (t • (z i).Y X) :=
          dist_triangle _ _ _
      _ ≤ 2 * 1 + t * o := by
          rw [PlacedTensorLiouville.CoreArithmeticNs3666.convex_measure_eq_zero_lem]
          exact add_le_add (hdu i) (mul_le_mul_of_nonneg_left (hud i) t.2)
      _ = t * o + 2 := by ring
  have h_step_hyp_18 : ∀ i, dist (ConvexMeasureNs2026.convex_measure_eq_lem_3002 R (t • (z i).Y X)) (hasDerivDef_8 i) ≤ t * o + 3 := by
    intro i
    set x := t • (z i).Y X with hx
    have e1 : dist (x.convex_measure_le_lem_8 (R : ℝ≥0)) (ConvexMeasureNs2026.convex_measure_eq_lem_3002 R x) ≤ 1 := by
      have h1 := FilteredRingGrading.convex_measure_le_lem_3330 (δ := 1) (θ := 0) one_pos (x.convex_measure_le_lem_8 (R : ℝ≥0))
      rw [hm, Real.sqrt_one, mul_one] at h1
      exact h1
    have polynomial_rings_eq_lem_148 : (t • u i).convex_measure_le_lem_8 (R : ℝ≥0) = t • u i := matrix_linear_eq_lem_2092 h_lt_hyp_462 (hu i).range
    have e2 : dist (x.convex_measure_le_lem_8 (R : ℝ≥0)) (t • u i) ≤ t * o := by
      calc dist (x.convex_measure_le_lem_8 (R : ℝ≥0)) (t • u i) = dist (x.convex_measure_le_lem_8 (R : ℝ≥0)) ((t • u i).convex_measure_le_lem_8 (R : ℝ≥0)) := by
            rw [polynomial_rings_eq_lem_148]
        _ ≤ dist x (t • u i) := by simpa using (FilteredRingGrading.abs_integral_eq_lem_10 (R : ℝ≥0)).dist_le_mul x (t • u i)
        _ = t * dist ((z i).Y X) (u i) := by rw [hx, PlacedTensorLiouville.CoreArithmeticNs3666.convex_measure_eq_zero_lem]
        _ ≤ t * o := by rw [dist_comm]; exact mul_le_mul_of_nonneg_left (hud i) t.2
    have h_step_hyp_50370 : dist (ConvexMeasureNs2026.convex_measure_eq_lem_3002 R x) (x.convex_measure_le_lem_8 (R : ℝ≥0)) ≤ 1 := by rw [dist_comm]; exact e1
    have matrix_linear_eq_lem_9940 : dist (t • u i) (hasDerivDef_8 i) ≤ 2 * 1 := by rw [dist_comm]; exact hdu i
    have matrix_linear_eq_lem_662 := dist_triangle4 (ConvexMeasureNs2026.convex_measure_eq_lem_3002 R x) (x.convex_measure_le_lem_8 (R : ℝ≥0)) (t • u i) (hasDerivDef_8 i)
    linarith
  have hcop : IsCoprime (((1 : ℤ), (0 : ℤ)) : ℤ × ℤ).1 (((1 : ℤ), (0 : ℤ)) : ℤ × ℤ).2 := isCoprime_one_left
  have h_step_hyp_20590 : ∀ v, PolynomialRingsNs52.matrixDef_26 ((![0, 1, 2] : Fin 3 → ℤ) v) 0 0 * (((1 : ℤ), (0 : ℤ)) : ℤ × ℤ).1 +
      PolynomialRingsNs52.matrixDef_26 ((![0, 1, 2] : Fin 3 → ℤ) v) 0 1 * (((1 : ℤ), (0 : ℤ)) : ℤ × ℤ).2 ≠ 0 := by
    intro v
    simp [PolynomialRingsNs52.matrixDef_26]
  set E := matrixDetDef_40 (fun v => PolynomialRingsNs52.matrixDef_26 ((![0, 1, 2] : Fin 3 → ℤ) v)) (fun v => PolynomialRingsNs52.det_inj_ne_zero_lem_2 _)
    (PolynomialRingsNs52.convex_measure_ne_of_inj_lem inj_eq_lem_582) hasDerivDef_8 (R + 2) val_fld_5684 with h_step_hyp_46612
  have h_ne_hyp_50 : E.MatrixLinearNs2764 (primeDef ((1 : ℤ), (0 : ℤ))) :=
    convex_measure_prop_of_matrix_det_lem_2 (fun v => PolynomialRingsNs52.det_inj_ne_zero_lem_2 _) (PolynomialRingsNs52.convex_measure_ne_of_inj_lem inj_eq_lem_582) hcop h_step_hyp_20590 hasDerivDef_8 (R + 2) val_fld_5684
  have polynomial_rings_eq_lem_1442 : primeDef ((1 : ℤ), (0 : ℤ)) ≠ 0 := h_ne_hyp_50.1
  have hF : E.matrixLinearDef_38.convex_measure_eq_lem_120 (primeDef ((1 : ℤ), (0 : ℤ))) = E.convex_measure_eq_lem_120 (primeDef ((1 : ℤ), (0 : ℤ))) := ConvexMeasureNs2026.Data2.convex_measure_ne_zero_lem_170 E h_ne_hyp_50
  set PolynomialRingsNs1206 := PolynomialRingsNs52.injDef_34 inj_eq_lem_582 t R z X with h_step_hyp_4904
  have core_arithmetic_eq_lem_3242 := ConvexMeasureNs2026.sum_le_lem_754 PolynomialRingsNs1206 E rfl (primeDef ((1 : ℤ), (0 : ℤ))) polynomial_rings_eq_lem_1442
  have has_deriv_eq_lem_62 : ∑ v, dist (PolynomialRingsNs1206.z v) (E.z v) ≤ 3 * (t * o + 3) := by
    calc ∑ v, dist (PolynomialRingsNs1206.z v) (E.z v) ≤ ∑ _v : Fin 3, ((t : ℝ) * o + 3) := Finset.sum_le_sum fun v _ => h_step_hyp_18 v
      _ = 3 * (t * o + 3) := by
          rw [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
          push_cast
          ring
  set S : ℝ := sc.G ^ 23 with hS
  have h_le_hyp_64 : (100 : ℝ) ≤ sc.G := by linarith
  have h_step_hyp_45194 : sc.G ≤ S := le_self_pow₀ val_fld_2938 (by norm_num)
  have h_le_hyp_6842 : sc.G ^ 5 ≤ S := pow_le_pow_right₀ val_fld_2938 (by norm_num)
  have h_le_hyp_3026 : 3 * sc.G ^ 22 ≤ S := by
    have : sc.G ^ 23 = sc.G * sc.G ^ 22 := by ring
    rw [hS, this]
    exact mul_le_mul_of_nonneg_right (by linarith) (by positivity)
  have h_le_hyp_1344 : (100 : ℝ) ≤ S := h_le_hyp_64.trans h_step_hyp_45194
  have h_le_hyp_6056 : 1 / S ≤ 1 / 16 := one_div_le_one_div_of_le (by norm_num) (by linarith)
  have hH : ∀ v, matrixMatrixDef_2 (PolynomialRingsNs52.matrixDef_26 ((![0, 1, 2] : Fin 3 → ℤ) v)) ≤ 2 := by
    intro v
    unfold matrixMatrixDef_2
    refine Finset.sup_le fun q _ => ?_
    rcases q with ⟨i, j⟩
    fin_cases v <;> fin_cases i <;> fin_cases j <;> simp [PolynomialRingsNs52.matrixDef_26]
  have diff_on_diff_exists_lem_8 : Real.log ((2 : ℕ) : ℝ) ≤ S := by
    have h2 : Real.log 2 < 1 := by have := Real.log_two_lt_d9; linarith
    push_cast
    linarith
  have hρ : ((3 : ℕ) : ℝ) * ((R + 2 : ℕ) : ℝ) ≤ S := by
    push_cast
    have val_fld_2790 : (1 : ℝ) ≤ sc.G ^ 4 := one_le_pow₀ val_fld_2938
    have h_eq_hyp_32 : 9 * sc.G ^ 4 ≤ sc.G ^ 5 := by
      have : sc.G ^ 5 = sc.G * sc.G ^ 4 := by ring
      rw [this]
      exact mul_le_mul_of_nonneg_right (by linarith) (by positivity)
    linarith
  have hB : ∑ v, w.d.D (hasDerivDef_8 v) ≤ S := by
    have matrix_linear_le_lem_796 : ∀ v, w.d.D (hasDerivDef_8 v) ≤ sc.G ^ 22 := by
      intro v
      refine (hD v).trans ?_
      rcases le_total D 0 with hD0 | hD0
      · have : (t : ℝ) * D ≤ 0 := mul_nonpos_of_nonneg_of_nonpos t.2 hD0
        have : (0 : ℝ) ≤ sc.G ^ 22 := by positivity
        linarith
      · have : sc.G ^ 22 = sc.G ^ 2 * sc.G ^ 20 := by ring
        rw [this]
        exact mul_le_mul h_le_hyp_7936 h_le_hyp_8456 hD0 (by positivity)
    calc ∑ v, w.d.D (hasDerivDef_8 v) ≤ ∑ _v : Fin 3, sc.G ^ 22 := Finset.sum_le_sum fun v _ => matrix_linear_le_lem_796 v
      _ = 3 * sc.G ^ 22 := by simp
      _ ≤ S := h_le_hyp_3026
  have hΛ : S ^ 20 ≤ sc.ω.Λ := by
    have : S ^ 20 = sc.G ^ 460 := by rw [hS, ← pow_mul]
    rw [this]
    exact hE.prop_fld_1558
  have h_step_hyp_56812 := ArtinDedekindLSeries.CoreArithmeticNs2200.ConvexMeasureNs1508.matrix_linear_prop_of_matrix_det_lem_42 w.witt_subspace_eq_of_mvpoly_poly_lem_350 sc.ω h_le_hyp_1344 h_le_hyp_6056
    (fun v => PolynomialRingsNs52.matrixDef_26 ((![0, 1, 2] : Fin 3 → ℤ) v)) (fun v => PolynomialRingsNs52.det_inj_ne_zero_lem_2 _) (PolynomialRingsNs52.convex_measure_ne_of_inj_lem inj_eq_lem_582) hH hcop
    (by norm_num) diff_on_diff_exists_lem_8 hasDerivDef_8 val_fld_5684 hfin hρ hB hΛ
  refine ConvexMeasureNs10.ConvexMeasureNs2124.mono sc.ω h_step_hyp_56812 le_rfl ?_
  intro P _ hQ h7 y z' hy0 h_step_hyp_21172 matrix_linear_eq_lem_13028 hz2
  set nd : Fin 3 → OnePoint (PrimeZmodPrimeStruct P) := fun v => ((((![0, 1, 2] : Fin 3 → ℤ) v : ℤ) : PrimeZmodPrimeStruct P) : OnePoint (PrimeZmodPrimeStruct P))
    with hnd
  have h_inj_hyp_336 : Function.Injective nd := by
    intro a b hab
    have h := OnePoint.coe_injective hab
    have hν : ∀ v : Fin 3, 0 ≤ (![0, 1, 2] : Fin 3 → ℤ) v ∧ (![0, 1, 2] : Fin 3 → ℤ) v ≤ 2 := by
      intro v; fin_cases v <;> simp
    exact inj_eq_lem_582 (convex_measure_eq_of_prime_lem_20 h7 (hν a).1 (hν a).2 (hν b).1 (hν b).2 h)
  have artin_galois_le_lem_3434 : ∀ v, mvpolyPolySumDef_34 (PolynomialRingsNs52.matrixDef_26 ((![0, 1, 2] : Fin 3 → ℤ) v)) (ConvexMeasureNs2026.IsConvexMeasureExistsPred2 (nd v)) = 0 := by
    intro v
    simp [mvpolyPolySumDef_34, PolynomialRingsNs52.matrixDef_26, ConvexMeasureNs2026.IsConvexMeasureExistsPred2, nd]
  have hs' : (OnePoint.infty : OnePoint (PrimeZmodPrimeStruct P)) ∉ Set.range nd := by
    rintro ⟨v, core_arithmetic_eq_lem_15176⟩
    exact OnePoint.coe_ne_infty _ core_arithmetic_eq_lem_15176
  have h_step_hyp_45128 : (ConvexMeasureNs2026.IsConvexMeasureExistsPred2 (OnePoint.infty : OnePoint (PrimeZmodPrimeStruct P))).1 * (((((1 : ℤ), (0 : ℤ)) : ℤ × ℤ).2 : ℤ) : PrimeZmodPrimeStruct P) =
      (ConvexMeasureNs2026.IsConvexMeasureExistsPred2 (OnePoint.infty : OnePoint (PrimeZmodPrimeStruct P))).2 * (((((1 : ℤ), (0 : ℤ)) : ℤ × ℤ).1 : ℤ) : PrimeZmodPrimeStruct P) := by
    simp [ConvexMeasureNs2026.IsConvexMeasureExistsPred2]
  have key := hQ nd h_inj_hyp_336 artin_galois_le_lem_3434 OnePoint.infty hs' h_step_hyp_45128
    (fun s => (w.core P).convexMeasureDef_4 (z' (Function.invFun (PlacedTensorLiouville.MatrixLinearNs370.linear_recurrence_le_lem (P : ℕ)) s)))
  have h_step_hyp_56842 : ∀ v, nd v = PlacedTensorLiouville.MatrixLinearNs370.linear_recurrence_le_lem (P : ℕ)
      ((((![0, 1, 2] : Fin 3 → ℤ) v : ℤ) : ZMod (P : ℕ)) : OnePoint (ZMod (P : ℕ))) := by
    intro v
    simp [PlacedTensorLiouville.MatrixLinearNs370.linear_recurrence_le_lem, nd]
  have IsConvexMeasureExistsPred82 : ∀ v, (w.core P).convexMeasureDef_4 (z' (Function.invFun (PlacedTensorLiouville.MatrixLinearNs370.linear_recurrence_le_lem (P : ℕ)) (nd v))) =
      t • (w.core P).convexMeasureDef_4 (y v) := by
    intro v
    rw [h_step_hyp_56842 v, Function.leftInverse_invFun (PlacedTensorLiouville.MatrixLinearNs370.linear_recurrence_le_lem (P : ℕ)).injective, ← Core.convex_measure_eq_zero_lem_566]
    congr 1
    fin_cases v
    · simpa using h_step_hyp_21172
    · simpa using matrix_linear_eq_lem_13028
    · simpa using hz2
  have hC : (({((0 : ZMod (P : ℕ)) : OnePoint (ZMod (P : ℕ))), ((1 : ZMod (P : ℕ)) : OnePoint (ZMod (P : ℕ))),
      ((2 : ZMod (P : ℕ)) : OnePoint (ZMod (P : ℕ)))} : Finset (OnePoint (ZMod (P : ℕ)))).map
        (PlacedTensorLiouville.MatrixLinearNs370.linear_recurrence_le_lem (P : ℕ))) = Finset.univ.image nd := by
    ext x
    simp only [Finset.map_insert, Finset.map_singleton, Finset.mem_insert, Finset.mem_singleton,
      Finset.mem_image, Finset.mem_univ, true_and, Fin.exists_fin_succ, Fin.exists_fin_zero]
    have e0 : PlacedTensorLiouville.MatrixLinearNs370.linear_recurrence_le_lem (P : ℕ) ((0 : ZMod (P : ℕ)) : OnePoint (ZMod (P : ℕ))) = nd 0 := by
      rw [h_step_hyp_56842 0]
      have h0 : ((![0, 1, 2] : Fin 3 → ℤ) 0) = 0 := rfl
      rw [h0, Int.cast_zero]
    have e1 : PlacedTensorLiouville.MatrixLinearNs370.linear_recurrence_le_lem (P : ℕ) ((1 : ZMod (P : ℕ)) : OnePoint (ZMod (P : ℕ))) = nd 1 := by
      rw [h_step_hyp_56842 1]
      have h1 : ((![0, 1, 2] : Fin 3 → ℤ) 1) = 1 := rfl
      rw [h1, Int.cast_one]
    have e2 : PlacedTensorLiouville.MatrixLinearNs370.linear_recurrence_le_lem (P : ℕ) ((2 : ZMod (P : ℕ)) : OnePoint (ZMod (P : ℕ))) = nd 2 := by
      rw [h_step_hyp_56842 2]
      have h2 : ((![0, 1, 2] : Fin 3 → ℤ) 2) = 2 := rfl
      rw [h2, Int.cast_ofNat]
    simp only [Fin.succ_zero_eq_one, Fin.succ_one_eq_two]
    rw [e0, e1, e2]
    tauto
  have h_eq_hyp_534 : (w.core P).convexMeasureDef_4 (zmodDef_6 (P : ℕ) {((0 : ZMod (P : ℕ)) : OnePoint (ZMod (P : ℕ))),
        ((1 : ZMod (P : ℕ)) : OnePoint (ZMod (P : ℕ))), ((2 : ZMod (P : ℕ)) : OnePoint (ZMod (P : ℕ)))} z'
        OnePoint.infty) =
      convexMeasureDef_844 (P : ℕ) (Finset.univ.image nd)
        (fun s => (w.core P).convexMeasureDef_4 (z' (Function.invFun (PlacedTensorLiouville.MatrixLinearNs370.linear_recurrence_le_lem (P : ℕ)) s))) OnePoint.infty := by
    rw [← hC]
    unfold zmodDef_6 Core.convexMeasureDef_4
    rw [convex_measure_prop_lem_1358]
    rfl
  have hY : (PolynomialRingsNs52.polynomial_rings_mem_of_has_deriv_deriv_lem inj_eq_lem_582 (1, 0) t R z).Y X = (3 * t)⁻¹ • (PolynomialRingsNs1206.matrixLinearDef_38.convex_measure_eq_lem_120 (primeDef ((1 : ℤ), (0 : ℤ)))).matrix_linear_eq_lem_3254 := by
    show (((3 : ℕ) : ℝ≥0) * t)⁻¹ • _ = _
    rw [Nat.cast_ofNat]
    rfl
  rw [hY, MatrixLinearNs110.convex_measure_eq_lem_6320, Core.convex_measure_eq_zero_lem_566, PlacedTensorLiouville.CoreArithmeticNs3666.convex_measure_eq_zero_lem, h_eq_hyp_534]
  have hA1 : dist (w.A.primeDef_126 P (PolynomialRingsNs1206.matrixLinearDef_38.convex_measure_eq_lem_120 (primeDef ((1 : ℤ), (0 : ℤ)))).matrix_linear_eq_lem_3254) (w.A.primeDef_126 P (E.convex_measure_eq_lem_120 (primeDef ((1 : ℤ), (0 : ℤ)))).matrix_linear_eq_lem_3254)
      ≤ 3 * (t * o + 3) := by
    refine (convex_measure_le_lem_2554 P _ _).trans ((FilteredRingGrading.abs_le_lem_1176 hm _ _).trans ?_)
    rw [← hF]
    exact core_arithmetic_eq_lem_3242.trans has_deriv_eq_lem_62
  have h_sum_mem_hyp_162 : ∑ v, dist (w.A.primeDef_126 P (hasDerivDef_8 v))
      ((w.core P).convexMeasureDef_4 (z' (Function.invFun (PlacedTensorLiouville.MatrixLinearNs370.linear_recurrence_le_lem (P : ℕ)) (nd v)))) ≤
      ∑ v, ((t : ℝ) * o + 2 + t * dist (w.A.primeDef_126 P ((z v).Y X)) ((w.core P).convexMeasureDef_4 (y v))) := by
    refine Finset.sum_le_sum fun v _ => ?_
    rw [IsConvexMeasureExistsPred82 v]
    calc dist (w.A.primeDef_126 P (hasDerivDef_8 v)) (t • (w.core P).convexMeasureDef_4 (y v))
        ≤ dist (w.A.primeDef_126 P (hasDerivDef_8 v)) (w.A.primeDef_126 P (t • (z v).Y X)) +
          dist (w.A.primeDef_126 P (t • (z v).Y X)) (t • (w.core P).convexMeasureDef_4 (y v)) := dist_triangle _ _ _
      _ ≤ (t * o + 2) + t * dist (w.A.primeDef_126 P ((z v).Y X)) ((w.core P).convexMeasureDef_4 (y v)) := by
          refine add_le_add ((convex_measure_le_lem_2554 P _ _).trans (h_norm_lt_hyp_44 v)) (le_of_eq ?_)
          rw [MatrixLinearNs110.convex_measure_eq_lem_6320, PlacedTensorLiouville.CoreArithmeticNs3666.convex_measure_eq_zero_lem]
  have h_eq_hyp_8354 : ∑ v, ((w.core P).convexMeasureDef_4 (z' (Function.invFun (PlacedTensorLiouville.MatrixLinearNs370.linear_recurrence_le_lem (P : ℕ)) (nd v)))).integrable_integral_eq_of_tendsto_lem = 0 := by
    refine Finset.sum_eq_zero fun v _ => ?_
    rw [IsConvexMeasureExistsPred82 v, FilteredRingGrading.integral_le_lem_12, ((w.core P).convex_measure_eq_lem_6380 (y v)).2, hy0 v, mul_zero]
  rw [h_eq_hyp_8354, abs_zero, add_zero] at key
  have hK := hA1
  set A₀ := ∑ i, dist (w.A.primeDef_126 P ((z i).Y X)) ((w.core P).convexMeasureDef_4 (y i)) with hA₀
  have h_ne_zero_hyp_1368 : 0 ≤ A₀ := Finset.sum_nonneg fun i _ => dist_nonneg
  have det_eq_lem_132 : ∑ v, ((t : ℝ) * o + 2 + t * dist (w.A.primeDef_126 P ((z v).Y X)) ((w.core P).convexMeasureDef_4 (y v))) =
      3 * (t * o + 2) + t * A₀ := by
    rw [Finset.sum_add_distrib, ← Finset.mul_sum, Finset.sum_const, Finset.card_univ, Fintype.card_fin,
      nsmul_eq_mul]
    push_cast
    ring
  have h_le_hyp_7034 : dist (w.A.primeDef_126 P (PolynomialRingsNs1206.matrixLinearDef_38.convex_measure_eq_lem_120 (primeDef ((1 : ℤ), (0 : ℤ)))).matrix_linear_eq_lem_3254)
      (convexMeasureDef_844 (P : ℕ) (Finset.univ.image nd)
        (fun s => (w.core P).convexMeasureDef_4 (z' (Function.invFun (PlacedTensorLiouville.MatrixLinearNs370.linear_recurrence_le_lem (P : ℕ)) s))) OnePoint.infty) ≤
      3 * (t * o + 3) + (3 * (t * o + 2) + t * A₀) + 1 / 16 := by
    have := dist_triangle (w.A.primeDef_126 P (PolynomialRingsNs1206.matrixLinearDef_38.convex_measure_eq_lem_120 (primeDef ((1 : ℤ), (0 : ℤ)))).matrix_linear_eq_lem_3254)
      (w.A.primeDef_126 P (E.convex_measure_eq_lem_120 (primeDef ((1 : ℤ), (0 : ℤ)))).matrix_linear_eq_lem_3254)
      (convexMeasureDef_844 (P : ℕ) (Finset.univ.image nd)
        (fun s => (w.core P).convexMeasureDef_4 (z' (Function.invFun (PlacedTensorLiouville.MatrixLinearNs370.linear_recurrence_le_lem (P : ℕ)) s))) OnePoint.infty)
    linarith
  have h_sum_hyp_8 := convex_measure_le_lem_1030 sc h_tendsto_hyp_58
  have hcoe : (((3 * t)⁻¹ : ℝ≥0) : ℝ) = (3 * (t : ℝ))⁻¹ := by push_cast; ring
  rw [hcoe]
  have e : (3 * (t : ℝ))⁻¹ * (3 * (t * o + 3) + (3 * (t * o + 2) + t * A₀) + 1 / 16) =
      2 * o + A₀ / 3 + (5 + 1 / 48) / t := by
    field_simp
    ring
  have core_arithmetic_eq_lem_23628 : (5 + 1 / 48 : ℝ) / t ≤ 6 / t := div_le_div_of_nonneg_right (by norm_num) matrix_linear_exists_lem_1318.le
  calc (3 * (t : ℝ))⁻¹ * dist _ _ ≤ (3 * (t : ℝ))⁻¹ * (3 * (t * o + 3) + (3 * (t * o + 2) + t * A₀) + 1 / 16) :=
        mul_le_mul_of_nonneg_left h_le_hyp_7034 (by positivity)
    _ = 2 * o + A₀ / 3 + (5 + 1 / 48) / t := e
    _ ≤ A₀ + 2 * o + ConvexMeasureNs1482.tendstoDef sc 2 := by linarith

end ArtinDedekindLSeries.Filter.ConvexMeasureNs292
