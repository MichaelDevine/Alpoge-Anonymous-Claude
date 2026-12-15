module

public import Proofs.ConvexMeasure.ArtinDedekindLSeriesCoreArithmeticNs2922
public import Proofs.ConvexMeasure.ArtinDedekindLSeriesZmodLogZmod
public import Proofs.ConvexMeasure.PolynomialRingsNs50ExpExistsPrimePart3
public import Proofs.ConvexMeasure.WittSubspaceNs42ConvexMeasureLe
public import Proofs.ConvexMeasure.AnalyticZeroFreeSumIntegral
import Proofs.ConvexMeasure.AnalyticZeroFreeExpMem20

@[expose] public section

open MeasureTheory
open scoped NNReal BigOperators

noncomputable section

namespace ArtinDedekindLSeries.ConvexMeasureNs1106

open AnalyticZeroFree PlacedTensorLiouville PlacedTensorLiouville.MatrixLinearNs370 CoreArithmeticNs3666 ArtinDedekindLSeries

private theorem convex_measure_eq_lem_2612 {c c' : ℕ} (hcc : c ≤ c') {sc : CoreArithmeticNs3364} {g : CoreArithmeticNs2422} (h : ConvexMeasureNs326 c' sc g) : ConvexMeasureNs326 c sc g := by
  obtain ⟨⟨he, hτ⟩, hK, h_le_hyp_7728, h_step_hyp_55652, h_le_hyp_10894, h_mem_hyp_2684, hlo, h_step_hyp_14172, hY⟩ := h
  have val_fld_5822 : (1 : ℝ) ≤ sc.T := le_trans (by norm_num) sc.artin_galois_le_lem_1846
  have deriv_coeff_nat_deg_le_lem_6 : sc.T ^ c ≤ sc.T ^ c' := pow_le_pow_right₀ val_fld_5822 hcc
  have h_le_hyp_5008 : (1 : ℝ) ≤ g.β * sc.T := by
    have : (1 : ℝ) ≤ g.β := le_trans (one_le_pow₀ val_fld_5822) h_step_hyp_55652
    nlinarith
  have h_exists_hyp_204 : (g.β * sc.T) ^ c ≤ (g.β * sc.T) ^ c' := pow_le_pow_right₀ h_le_hyp_5008 hcc
  have hpos : 0 < sc.T ^ c := pow_pos (by linarith) c
  refine ⟨⟨le_trans he (inv_anti₀ hpos deriv_coeff_nat_deg_le_lem_6), hτ⟩, hK, h_le_hyp_7728, le_trans deriv_coeff_nat_deg_le_lem_6 h_step_hyp_55652, le_trans h_exists_hyp_204 h_le_hyp_10894,
    le_trans h_exists_hyp_204 h_mem_hyp_2684, hlo, ?_, hY⟩
  intro P hP
  obtain ⟨h1, h2⟩ := h_step_hyp_14172 P hP
  refine ⟨h1, le_trans h2 ?_⟩
  have hl : (0 : ℝ) ≤ (⌊sc.lo⌋₊ : ℝ) := Nat.cast_nonneg _
  have : (sc.T ^ c')⁻¹ ≤ (sc.T ^ c)⁻¹ := inv_anti₀ hpos deriv_coeff_nat_deg_le_lem_6
  nlinarith

private theorem convex_measure_le_lem_1732 {T s r : ℝ} (hs : 10 ≤ s) (hT : T = s ^ 2) (hr : r ≤ 3 / 2 * s) :
    (2 / T + 10 / T * (6 * r + 10 / T)) / 2 ≤ 100 / s := by
  subst hT
  have hs0 : 0 < s := by linarith
  have he : (2 / s ^ 2 + 10 / s ^ 2 * (6 * r + 10 / s ^ 2)) / 2 = (s ^ 2 + 30 * r * s ^ 2 + 50) / s ^ 4 := by
    field_simp
    ring
  rw [he, div_le_div_iff₀ (by positivity) hs0]
  have h3 : 0 ≤ s ^ 3 := by positivity
  have h1 := mul_le_mul_of_nonneg_right hr h3
  nlinarith [mul_le_mul_of_nonneg_right hs h3, mul_le_mul_of_nonneg_left hs (le_of_lt hs0)]

private theorem convex_measure_le_lem_2374 {T s r : ℝ} (hs : 10 ≤ s) (hT : T = s ^ 2) (hr : r ≤ 3 / 2 * s) :
    2 / T + 4 * (10 / T) * r ≤ 100 / s := by
  subst hT
  have hs0 : 0 < s := by linarith
  have he : 2 / s ^ 2 + 4 * (10 / s ^ 2) * r = (2 + 40 * r) / s ^ 2 := by
    field_simp
    ring
  rw [he, div_le_div_iff₀ (by positivity) hs0]
  nlinarith [mul_le_mul_of_nonneg_right hr (le_of_lt hs0)]

private theorem sqrt_le_lem_54 {x T : ℝ} (hx : 0 ≤ x) (h : x ^ 2 ≤ 8 * T) : x ≤ 2 * Real.sqrt (2 * T) := by
  calc x = Real.sqrt (x ^ 2) := (Real.sqrt_sq hx).symm
    _ ≤ Real.sqrt (8 * T) := Real.sqrt_le_sqrt h
    _ = 2 * Real.sqrt (2 * T) := by
      rw [show (8 : ℝ) * T = 2 ^ 2 * (2 * T) by ring, Real.sqrt_mul (by norm_num), Real.sqrt_sq (by norm_num)]

theorem convex_measure_prop_of_log_lem_66 (hH : IsExpGaloisExistsPred) : ∃ c₀ : ℕ, ∀ c : ℕ, c₀ ≤ c → ∀ (w : CombinatoricsGraphNs232), IsArtinGaloisEqPred1330 w.A →
    ∀ (sc : CoreArithmeticNs3364) (g : CoreArithmeticNs2422) (S z : ℝ), CoreArithmeticNs2922 c sc g S z →
    ∀ (a : ℕ → ℝ → ℝ≥0), g.CoreArithmeticNs2604 a → ∀ (q : ℕ) [NeZero q], Real.log q ≤ z →
    ∀ (J : w.ConvexMeasureNs1206 sc q a) (M : ℕ), (q : ℝ) * (g.β * sc.T) ^ c ≤ M → Real.log M + z ≤ sc.T / 2 →
      (∀ (Q : ℕ) [NeZero Q], M ≤ Q → Q ≤ M * q → Nonempty (w.ConvexMeasureNs1206 sc Q a)) →
    ∀ (q' : ℕ) [NeZero q'], (5 : ℝ) ^ sc.n * sc.T ^ c ≤ q' →
    ∀ ζ' : ZmodLogZmodStruct w sc q' a,
      (∀ X : towerBound → ZMod q', MatrixLinearNs1134 X → |norm_integral_eq_of_measurable_lem (ζ'.Y X) ^ 2 - sumIntegralDef sc.n a a| ≤ 1 / sc.T) →
    ∀ (CoreArithmeticNs3504 : ℕ) [NeZero CoreArithmeticNs3504], (∀ P ∈ sc.ω.S, Nat.Coprime CoreArithmeticNs3504 P) →
      (CoreArithmeticNs3504 : ℝ) * q' * (g.β * sc.T) ^ (2 * c) ≤ q →
    ∀ (X₁ : towerBound → ZMod q) (E : towerBound → ZMod CoreArithmeticNs3504) (X' : towerBound → ZMod q'), MatrixLinearNs1134 (fun o => (X₁ o, E o, X' o)) →
      |tensorLiouvilleDef_126 (J.Y fun o => X₁ o + ((E o).val : ZMod q) + ((CoreArithmeticNs3504 * (X' o).val : ℕ) : ZMod q))
               (IsMvpolyPolyIdealEqZeroPred12 w.A.toConvexMeasureNs210 (mvpoly_poly_eq_lem_28 X₁ E))| ≤ 100 / Real.sqrt sc.T ∧
      ∀ ρ : ℝ≥0, 1 ≤ ρ →
        dist ((J.Y fun o => X₁ o + ((E o).val : ZMod q) + ((CoreArithmeticNs3504 * (X' o).val : ℕ) : ZMod q)) ⊞₂
            ρ • IsMvpolyPolyIdealEqZeroPred12 w.A.toConvexMeasureNs210 (mvpoly_poly_eq_lem_28 X₁ E))
          (ζ'.Y X' ⊞₂ ρ • IsMvpolyPolyIdealEqZeroPred12 w.A.toConvexMeasureNs210 (mvpoly_poly_eq_lem_28 X₁ E)) ^ 2 ≤ 100 / Real.sqrt sc.T := by
  obtain ⟨cd, hcd⟩ := ArtinDedekindLSeries.PolynomialRingsNs50.exp_exists_of_prime_lem_4 hH
  refine ⟨cd + 3, ?_⟩
  intro c hc w hI sc g S z h_step_hyp_10188 a ht q _ hqz J M hM h_ne_zero_hyp_434 h_le_hyp_9956 q' _ hq' ζ' hζ' CoreArithmeticNs3504 _ h_le_hyp_12796 h_dvd_hyp_224 X₁ E X' hU
  have h_le_hyp_13692 : (100 : ℝ) ≤ sc.T := sc.artin_galois_le_lem_1846
  have val_fld_2864 : 0 < sc.T := by linarith
  have val_fld_5822 : (1 : ℝ) ≤ sc.T := by linarith
  have h_step_hyp_55652 : sc.T ^ c ≤ g.β := h_step_hyp_10188.exp_eventually_lem_18.2.2.2.1
  have h_step_hyp_45072 : (1 : ℝ) ≤ sc.T ^ c := one_le_pow₀ val_fld_5822
  have h_mem_hyp_3552 : (1 : ℝ) ≤ g.β * sc.T := by nlinarith
  have h_le_hyp_1344 : (100 : ℝ) ≤ S := le_trans h_step_hyp_10188.prop_fld_696 h_step_hyp_10188.core_arithmetic_le_lem_4808
  have hS2 : S ^ 2 ≤ sc.T := le_trans (pow_le_pow_right₀ (by linarith) (by omega)) h_step_hyp_10188.prop_fld_548
  have h_eq_hyp_6356 : z ≤ sc.T / 100 := by nlinarith [h_step_hyp_10188.core_arithmetic_le_lem_4808]
  have polynomial_rings_eq_lem_774 : (1 : ℝ) ≤ q := by exact_mod_cast Nat.one_le_iff_ne_zero.mpr (NeZero.ne q)
  have h_le_hyp_10924 : (1 : ℝ) ≤ q' := by exact_mod_cast Nat.one_le_iff_ne_zero.mpr (NeZero.ne q')
  have h_le_hyp_6240 : (1 : ℝ) ≤ CoreArithmeticNs3504 := by exact_mod_cast Nat.one_le_iff_ne_zero.mpr (NeZero.ne CoreArithmeticNs3504)
  have deriv_coeff_nat_deg_le_lem_6 : (g.β * sc.T) ^ cd ≤ (g.β * sc.T) ^ c := pow_le_pow_right₀ h_mem_hyp_3552 (by omega)
  have hpow2 : (g.β * sc.T) ^ c ≤ (g.β * sc.T) ^ (2 * c) := pow_le_pow_right₀ h_mem_hyp_3552 (by omega)
  have h_le_hyp_2962 : (1 : ℝ) ≤ (g.β * sc.T) ^ c := one_le_pow₀ h_mem_hyp_3552
  have h_le_hyp_14392 : (CoreArithmeticNs3504 : ℝ) ≤ q := by
    have h1 : (CoreArithmeticNs3504 : ℝ) ≤ CoreArithmeticNs3504 * q' * (g.β * sc.T) ^ (2 * c) := by
      have : (1 : ℝ) ≤ q' * (g.β * sc.T) ^ (2 * c) := one_le_mul_of_one_le_of_one_le h_le_hyp_10924 (one_le_pow₀ h_mem_hyp_3552)
      nlinarith
    linarith
  have h_le_hyp_7646 : CoreArithmeticNs3504 ≤ q := by exact_mod_cast h_le_hyp_14392
  have h_lt_hyp_2154 : (1 : ℝ) ≤ M := le_trans (one_le_mul_of_one_le_of_one_le polynomial_rings_eq_lem_774 h_le_hyp_2962) hM
  haveI : NeZero M := ⟨by intro h; rw [h] at h_lt_hyp_2154; norm_num at h_lt_hyp_2154⟩
  have hM1 : 1 ≤ M := Nat.one_le_iff_ne_zero.mpr (NeZero.ne M)
  have h_le_hyp_12158 : 1 ≤ q := Nat.one_le_iff_ne_zero.mpr (NeZero.ne q)
  have h_le_hyp_3090 : 1 ≤ CoreArithmeticNs3504 := Nat.one_le_iff_ne_zero.mpr (NeZero.ne CoreArithmeticNs3504)
  have val_fld_1388 : w.ConvexMeasureNs1206 sc M a := (h_le_hyp_9956 M le_rfl (Nat.le_mul_of_pos_right M h_le_hyp_12158)).some
  have h_step_hyp_27050 : w.ConvexMeasureNs1206 sc (CoreArithmeticNs3504 * M) a :=
    (h_le_hyp_9956 (CoreArithmeticNs3504 * M) (Nat.le_mul_of_pos_left M h_le_hyp_3090) (by rw [mul_comm M q]; exact Nat.mul_le_mul_right M h_le_hyp_7646)).some
  have h_log_hyp_546 : Real.log ((CoreArithmeticNs3504 * M : ℕ) : ℝ) ≤ sc.T / 2 := by
    rw [Nat.cast_mul, Real.log_mul (by positivity) (by positivity)]
    have := Real.log_le_log (by positivity) h_le_hyp_14392
    linarith
  have hsupp : ∀ j μ, a j μ ≠ 0 → ∃ i ∈ Finset.Ico 0 (0 + g.K), μ ∈ g.absDef_114 i := by
    intro j μ hj
    by_contra hno
    apply hj
    refine ht.2 j μ fun i hi hμ => hno ⟨i, ?_, hμ⟩
    simp [hi]
  have h_le_hyp_7728 : (g.K : ℝ) * g.η ≤ 1 := by
    have := Real.add_one_le_exp ((g.K : ℝ) * g.η)
    linarith [h_step_hyp_10188.exp_le_of_log_lem_10]
  have matrix_linear_eq_lem_5150 : Real.exp (((g.K : ℕ) : ℝ) * g.η) ≤ ((5 : ℕ) : ℝ) * (1 - 1 / sc.T) := by
    have : 1 / sc.T ≤ 1 / 100 := by gcongr
    have := h_step_hyp_10188.exp_le_of_log_lem_10
    push_cast
    linarith
  have hd := hcd w sc g (convex_measure_eq_lem_2612 (by omega) h_step_hyp_10188.exp_eventually_lem_18) (deriv_coeff_nat_deg_le_lem_6.trans h_step_hyp_10188.prop_fld_2206) 5 Nat.prime_five
    (by push_cast; linarith) 0 g.K (by simp) (by simpa using matrix_linear_eq_lem_5150) a sc.n le_rfl J.convex_measure_eq_lem_2594 J.le_one ht hsupp q'
    (by
      have : sc.T ^ cd ≤ sc.T ^ c := pow_le_pow_right₀ val_fld_5822 (by omega)
      have h5 : (0 : ℝ) ≤ ((5 : ℕ) : ℝ) ^ sc.n := by positivity
      exact le_trans (mul_le_mul_of_nonneg_left this h5) (by exact_mod_cast hq'))
    ζ' CoreArithmeticNs3504 h_le_hyp_12796 q
    (by
      have h0 : (0 : ℝ) ≤ CoreArithmeticNs3504 * q' := by positivity
      exact le_trans (mul_le_mul_of_nonneg_left (deriv_coeff_nat_deg_le_lem_6.trans hpow2) h0) h_dvd_hyp_224)
    (by linarith) M
    (by
      have h0 : (0 : ℝ) ≤ q := by positivity
      exact le_trans (mul_le_mul_of_nonneg_left deriv_coeff_nat_deg_le_lem_6 h0) hM)
    h_log_hyp_546 val_fld_1388 h_step_hyp_27050 J X₁ E X' hU
  have h_le_hyp_6554 : MatrixLinearNs1134 (mvpoly_poly_eq_lem_28 X₁ (mvpoly_poly_eq_lem_28 E X')) := hU
  have hU' : MatrixLinearNs1134 (mvpoly_poly_eq_lem_28 (mvpoly_poly_eq_lem_28 X₁ E) X') := CombinatoricsGraphNs104.convex_measure_eq_lem_4042 h_le_hyp_6554 (Equiv.prodAssoc _ _ _).symm
  obtain ⟨norm_le_lem_26, hX', hind⟩ := convex_measure_iff_lem_102.mp hU'
  obtain ⟨hX₁, -, h_step_hyp_48452⟩ := convex_measure_iff_lem_102.mp h_le_hyp_6554
  have h_det_hyp_82 : MatrixLinearNs1134 fun o => X₁ o + ((E o).val : ZMod q) + ((CoreArithmeticNs3504 * (X' o).val : ℕ) : ZMod q) := by
    have h := (Indep.wittSubspaceDef_454 hX₁ h_step_hyp_48452 fun v : ZMod CoreArithmeticNs3504 × ZMod q' =>
      Equiv.addRight (((v.1).val : ZMod q) + ((CoreArithmeticNs3504 * v.2.val : ℕ) : ZMod q))).1
    convert h using 2 with o
    simp [mvpoly_poly_eq_lem_28, add_assoc]
  have ha : (J.Y fun o => X₁ o + ((E o).val : ZMod q) + ((CoreArithmeticNs3504 * (X' o).val : ℕ) : ZMod q)).integrable_integral_eq_of_tendsto_lem = 0 := J.mean _ h_det_hyp_82
  have h_exists_hyp_164 : (ζ'.Y X').integrable_integral_eq_of_tendsto_lem = 0 := ζ'.mean _ hX'
  have hfix : ConvexMeasureConeNs2 X' (ζ'.Y X') := ζ'.fix _ hX'
  have h_step_hyp_49376 : H (mvpoly_poly_eq_lem_28 X₁ E) ≤ 2 * sc.T := by
    rw [norm_le_lem_26.H, Fintype.card_prod, ZMod.card, ZMod.card, Nat.cast_mul, Real.log_mul (by positivity) (by positivity)]
    have := Real.log_le_log (by positivity) h_le_hyp_14392
    linarith
  have h_eq_hyp_1590 : 100 * sc.e * sc.T ≤ 1 / sc.T := by
    have artin_galois_eq_lem_7246 : sc.e ≤ (sc.T ^ c)⁻¹ := h_step_hyp_10188.exp_eventually_lem_18.1.1
    have h3 : sc.T ^ 3 ≤ sc.T ^ c := pow_le_pow_right₀ val_fld_5822 (by omega)
    have h_eq_hyp_9622 : (sc.T ^ c)⁻¹ ≤ (sc.T ^ 3)⁻¹ := inv_anti₀ (by positivity) h3
    have hee : sc.e * sc.T ≤ (sc.T ^ 3)⁻¹ * sc.T := mul_le_mul_of_nonneg_right (artin_galois_eq_lem_7246.trans h_eq_hyp_9622) val_fld_2864.le
    have coreArithmeticDef_2274 : (sc.T ^ 3)⁻¹ * sc.T * 100 ≤ 1 / sc.T := by
      rw [show (sc.T ^ 3)⁻¹ * sc.T * 100 = 100 / sc.T ^ 2 by field_simp, div_le_div_iff₀ (by positivity) val_fld_2864]
      nlinarith
    nlinarith
  have hg : sumIntegralDef sc.n a a ≤ z := by
    have h1 := convex_measure_le_of_measurable_lem_44 (n := sc.n) ht J.le_one J.convex_measure_eq_lem_2594.1
    have h2 : (sc.n : ℝ) * ((g.K : ℝ) * g.η) ≤ z * 1 :=
      mul_le_mul h_step_hyp_10188.inj_le_lem_42 h_le_hyp_7728 (by have := g.val_fld_6058; positivity) (by linarith [h_step_hyp_10188.prop_fld_696])
    linarith
  have h_exists_hyp_54 := abs_le.mp (CombinatoricsGraphNs232.ConvexMeasureNs1206.abs_le_of_zmod_lem w J h_det_hyp_82)
  have h_norm_hyp_56 := abs_le.mp (hζ' X' hX')
  have h_le_hyp_14072 : 1 / sc.T ≤ 1 := by rw [div_le_one val_fld_2864]; exact val_fld_5822
  have hna : norm_integral_eq_of_measurable_lem (J.Y fun o => X₁ o + ((E o).val : ZMod q) + ((CoreArithmeticNs3504 * (X' o).val : ℕ) : ZMod q)) ≤
      2 * Real.sqrt (2 * sc.T) := sqrt_le_lem_54 (convex_measure_eq_zero_lem_728 _) (by linarith [h_exists_hyp_54.1, h_exists_hyp_54.2, h_norm_hyp_56.1, h_norm_hyp_56.2])
  have hnx : norm_integral_eq_of_measurable_lem (ζ'.Y X') ≤ 2 * Real.sqrt (2 * sc.T) := sqrt_le_lem_54 (convex_measure_eq_zero_lem_728 _) (by linarith [h_exists_hyp_54.1, h_exists_hyp_54.2, h_norm_hyp_56.1, h_norm_hyp_56.2])
  have hn : |norm_integral_eq_of_measurable_lem (J.Y fun o => X₁ o + ((E o).val : ZMod q) + ((CoreArithmeticNs3504 * (X' o).val : ℕ) : ZMod q)) ^ 2 -
      norm_integral_eq_of_measurable_lem (ζ'.Y X') ^ 2| ≤ 2 / sc.T := by
    have h_step_hyp_50432 : 2 / sc.T = 1 / sc.T + 1 / sc.T := by ring
    rw [abs_le, h_step_hyp_50432]; constructor <;> linarith [h_exists_hyp_54.1, h_exists_hyp_54.2, h_norm_hyp_56.1, h_norm_hyp_56.2]
  obtain ⟨s, hs⟩ : ∃ s, s = Real.sqrt sc.T := ⟨_, rfl⟩
  have h_ne_zero_hyp_1336 : 10 ≤ s := by
    rw [hs, show (10 : ℝ) = Real.sqrt (10 ^ 2) by rw [Real.sqrt_sq (by norm_num)]]
    exact Real.sqrt_le_sqrt (by linarith)
  have h_sum_hyp_338 : sc.T = s ^ 2 := by rw [hs, Real.sq_sqrt val_fld_2864.le]
  have hr : Real.sqrt (2 * sc.T) ≤ 3 / 2 * s := by
    have h_step_hyp_47814 : 2 * sc.T ≤ (3 / 2 * s) ^ 2 := by
      rw [show (3 / 2 * s) ^ 2 = 9 / 4 * s ^ 2 by ring, ← h_sum_hyp_338]
      linarith
    calc Real.sqrt (2 * sc.T) ≤ Real.sqrt ((3 / 2 * s) ^ 2) := Real.sqrt_le_sqrt h_step_hyp_47814
      _ = 3 / 2 * s := Real.sqrt_sq (by linarith)
  rw [← hs]
  refine ⟨?_, fun ρ hρ => ?_⟩
  · have h := ArtinDedekindLSeries.PolynomialRingsNs50.WittSubspaceNs42.sqrt_abs_le_lem_6 w.A norm_le_lem_26.1 hX'.1 hind.symm ha h_exists_hyp_164 hfix h_step_hyp_49376 hna hnx hd hn
    exact h.trans (convex_measure_le_lem_1732 h_ne_zero_hyp_1336 h_sum_hyp_338 hr)
  · have h := ArtinDedekindLSeries.PolynomialRingsNs50.WittSubspaceNs42.convex_measure_le_of_sqrt_abs_lem w.A norm_le_lem_26.1 hX'.1 hind.symm ha h_exists_hyp_164 hfix h_step_hyp_49376 hna hnx hd hn hρ
    exact h.trans (convex_measure_le_lem_2374 h_ne_zero_hyp_1336 h_sum_hyp_338 hr)

end ArtinDedekindLSeries.ConvexMeasureNs1106
