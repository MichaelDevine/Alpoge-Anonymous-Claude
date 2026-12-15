module

public import Proofs.ConvexMeasure.ArtinDedekindLSeriesZmodLogZmod
public import Proofs.ConvexMeasure.AnalyticZeroFreeSumIntegral
public import Proofs.ConvexMeasure.AnalyticZeroFreeCoreArithmeticNs2604
public import Proofs.ConvexMeasure.ConvexMeasureNs1482Zmod336
public import Proofs.ConvexMeasure.ConvexMeasureNs1388ConvexMeasure668
public import Proofs.ConvexMeasure.ConvexMeasureNs1388ArtinGaloisDisjoint
public import Proofs.ConvexMeasure.ConvexMeasureNs1388LogLe1432
public import Proofs.ConvexMeasure.ConvexMeasureNs1388CombinatoricsGraphLe

@[expose] public section

open MeasureTheory
open scoped NNReal BigOperators

noncomputable section

namespace ArtinDedekindLSeries.PolynomialRingsNs50

open AnalyticZeroFree PlacedTensorLiouville PlacedTensorLiouville.MatrixLinearNs370 CoreArithmeticNs3666

theorem exp_exists_of_prime_lem (hS : IsExpGaloisExistsPred) :
    ∃ c : ℕ, ∀ (w : AnalyticZeroFree.CombinatoricsGraphNs232) (sc : CoreArithmeticNs3364) (g : CoreArithmeticNs2422), ConvexMeasureNs326 c sc g → (g.β * sc.T) ^ c ≤ sc.G →
    ∀ q₀ : ℕ, q₀.Prime → (q₀ : ℝ) ≤ sc.T →
    ∀ l L : ℕ, l + L ≤ g.K → Real.exp (L * g.η) ≤ q₀ * (1 - 1 / sc.T) →
    ∀ (a : ℕ → ℝ → ℝ≥0) (m : ℕ), m ≤ sc.n → ConvexMeasureNs1910 m a → (∀ j μ, a j μ ≤ 1) → g.CoreArithmeticNs2604 a →
      (∀ j μ, a j μ ≠ 0 → ∃ i ∈ Finset.Ico l (l + L), μ ∈ g.absDef_114 i) →
    ∀ (q : ℕ) [NeZero q], (q₀ : ℝ) ^ m * sc.T ^ c ≤ q → Real.log q ≤ sc.T / 4 →
      ∃ ζ : ArtinDedekindLSeries.ZmodLogZmodStruct w sc q a, ∀ X : towerBound → ZMod q, MatrixLinearNs1134 X →
        |norm_integral_eq_of_measurable_lem (ζ.Y X) ^ 2 - sumIntegralDef sc.n a a| ≤ 1 / sc.T ∧
          |tensorLiouvilleDef_126 (ζ.Y X) (IsMvpolyPolyIdealEqZeroPred12 w.A.toConvexMeasureNs210 X) - IsPrimeSumIntegralNeZeroPred sc.n a| ≤ 1 / sc.T ∧
          w.ConvexMeasureNs14 (ζ.Y X) sc.G sc.G (1 / sc.T) := by
  obtain ⟨cS, hSt⟩ := ConvexMeasureNs1388.log_zmod_le_lem_6 hS
  obtain ⟨artinGaloisDef_92, h_ne_zero_hyp_872⟩ := ConvexMeasureNs1388.log_le_lem_1432 hS
  obtain ⟨cN, h_eq_hyp_1912⟩ := ConvexMeasureNs1388.log_abs_zmod_le_lem hS
  obtain ⟨artinGaloisDef_324, hIn⟩ := ConvexMeasureNs1388.exp_le_lem_442 hS (artinGaloisDef_92 + cN)
  refine ⟨cS + artinGaloisDef_92 + artinGaloisDef_324, ?_⟩
  intro w sc g hR hG q₀ hq₀ h_le_hyp_7478 l L h_step_hyp_45838 hL a m hm hst hle hon h_le_hyp_860 q _ hq h_log_hyp_70
  have h_closed_hyp_32 : ConvexMeasureNs1388.MatrixLinearNs708 (cS + artinGaloisDef_92 + artinGaloisDef_324) sc g q₀ l L m a q :=
    ⟨hR, hG, hq₀, h_le_hyp_7478, h_step_hyp_45838, hL, hm, hst, hle, hon, h_le_hyp_860, hq, h_log_hyp_70⟩
  obtain ⟨val_fld_650, h_lt_hyp_2108, h_step_hyp_14264, h_le_hyp_13034, Q₀, _, h_step_hyp_43780, h_step_hyp_37974, h_log_le_hyp_1158, ⟨J₀⟩⟩ := hIn w sc g q₀ l L m a q (h_closed_hyp_32.mono (by omega))
  have hT : 100 ≤ sc.T := sc.artin_galois_le_lem_1846
  have core_arithmetic_eq_lem_5888 : ∀ X : towerBound → ZMod q, MatrixLinearNs1134 X → ∃ B₀ : towerBound → ZMod Q₀, MatrixLinearNs1134 (mvpoly_poly_eq_lem_28 B₀ X) := by
    intro X hX
    obtain ⟨E, hE, hi⟩ := sum_eq_zero_of_submodule_card_lem (ZMod Q₀) hX.1
    exact ⟨E, convex_measure_iff_lem_102.2 ⟨hE, hX, hi⟩⟩
  refine ⟨{ toConvexMeasureNs1988 := ConvexMeasureNs1988.proj (ConvexMeasureNs1388.convex_measure_exists_lem_262 J₀ q), cell := ?_ }, ?_⟩
  · intro Q _ hQ h_log_hyp_64 J B X hBX
    have h_step_hyp_45218 : MatrixLinearNs1134 (mvpoly_poly_eq_lem_28 B X) := hBX
    obtain ⟨B₀, hB₀⟩ := core_arithmetic_eq_lem_5888 X (convex_measure_iff_lem_102.1 h_step_hyp_45218).2.1
    show dist _ ((ConvexMeasureNs1988.proj (ConvexMeasureNs1388.convex_measure_exists_lem_262 J₀ q)).Y X ⊞₂ _) ≤ _
    rw [ConvexMeasureNs1988.convex_measure_eq_lem_4878 _ B₀ X hB₀, ConvexMeasureNs1388.convex_measure_eq_of_zmod_lem_110]
    have h1 := hSt w sc g q₀ l L m a q (h_closed_hyp_32.mono (by omega)) Q hQ h_log_hyp_64 J B X h_step_hyp_45218
    have h2 := h_ne_zero_hyp_872 (artinGaloisDef_92 + cN) (by omega) w sc g q₀ l L m a q (h_closed_hyp_32.mono (by omega)) val_fld_650 h_lt_hyp_2108 h_step_hyp_14264 Q hQ h_log_hyp_64
      Q₀ h_step_hyp_43780 h_log_le_hyp_1158 J J₀ B B₀ X h_step_hyp_45218 hB₀
    have h3 : dist (absDef_484 X (J.Y (mvpolyPolyDef_12 B (core_arithmetic_iff_lem_206 X)) ⊞₂ IsMvpolyPolyIdealEqZeroPred12 w.A.toConvexMeasureNs210 B) ⊞₂ IsMvpolyPolyIdealEqZeroPred12 w.A.toConvexMeasureNs210 B)
        (absDef_484 X (J₀.Y (mvpolyPolyDef_12 B₀ (core_arithmetic_iff_lem_206 X)) ⊞₂ IsMvpolyPolyIdealEqZeroPred12 w.A.toConvexMeasureNs210 B₀) ⊞₂ IsMvpolyPolyIdealEqZeroPred12 w.A.toConvexMeasureNs210 B) ≤ 3 / (4 * sc.T) := by
      refine (convex_measure_eq_lem_7224 _ _ _ _).trans ?_
      rw [dist_self, add_zero]
      exact h2
    have h4 : (4 * sc.T)⁻¹ + 3 / (4 * sc.T) ≤ 1 / sc.T := by
      have val_fld_2864 : 0 < sc.T := by linarith
      have : (4 * sc.T)⁻¹ + 3 / (4 * sc.T) = 1 / sc.T := by field_simp; ring
      exact this.le
    exact (dist_triangle _ _ _).trans ((add_le_add h1 h3).trans h4)
  · intro X hX
    obtain ⟨B₀, hB₀⟩ := core_arithmetic_eq_lem_5888 X hX
    show |norm_integral_eq_of_measurable_lem ((ConvexMeasureNs1988.proj (ConvexMeasureNs1388.convex_measure_exists_lem_262 J₀ q)).Y X) ^ 2 - _| ≤ _ ∧
      |tensorLiouvilleDef_126 ((ConvexMeasureNs1988.proj (ConvexMeasureNs1388.convex_measure_exists_lem_262 J₀ q)).Y X) _ - _| ≤ _ ∧
      w.ConvexMeasureNs14 ((ConvexMeasureNs1988.proj (ConvexMeasureNs1388.convex_measure_exists_lem_262 J₀ q)).Y X) _ _ _
    rw [ConvexMeasureNs1988.convex_measure_eq_lem_4878 _ B₀ X hB₀, ConvexMeasureNs1388.convex_measure_eq_of_zmod_lem_110]
    have hA1 : 1 ≤ (ConvexMeasureNs1388.polyDef_24 sc (artinGaloisDef_92 + cN) val_fld_650 h_lt_hyp_2108).T := by show (1 : ℝ) ≤ 4 * sc.T; linarith
    have h_le_hyp_4876 : (q : ℝ) * (ConvexMeasureNs1388.polyDef_24 sc (artinGaloisDef_92 + cN) val_fld_650 h_lt_hyp_2108).T ^ cN ≤ Q₀ :=
      (mul_le_mul_of_nonneg_left (pow_le_pow_right₀ hA1 (by omega)) (by positivity)).trans h_step_hyp_37974
    obtain ⟨hn, hip, y, hy, hd⟩ := h_eq_hyp_1912 w _ g q₀ l L m a q (h_step_hyp_14264.mono (by omega)) Q₀ h_le_hyp_4876 h_log_le_hyp_1158 J₀ B₀ X hB₀
    have h_step_hyp_26376 : 1 / (ConvexMeasureNs1388.polyDef_24 sc (artinGaloisDef_92 + cN) val_fld_650 h_lt_hyp_2108).T ≤ 1 / sc.T := by
      show 1 / (4 * sc.T) ≤ 1 / sc.T
      exact one_div_le_one_div_of_le (by linarith) (by linarith)
    have h_step_hyp_40434 : (ConvexMeasureNs1388.polyDef_24 sc (artinGaloisDef_92 + cN) val_fld_650 h_lt_hyp_2108).G ^ 10 ≤ sc.G := by
      show (max (4 * sc.T) (sc.G ^ ((1 : ℝ) / 10))) ^ 10 ≤ sc.G
      rcases le_total (4 * sc.T) (sc.G ^ ((1 : ℝ) / 10)) with h | h
      · rw [max_eq_right h, ConvexMeasureNs1388.zmod_eq_lem_654 (by linarith [sc.polynomial_rings_le_lem_1844])]
      · rw [max_eq_left h]; exact h_le_hyp_13034
    replace hy := hy.mono h_step_hyp_40434 h_step_hyp_40434
    exact ⟨hn.trans h_step_hyp_26376, hip.trans h_step_hyp_26376, y, hy, hd.trans h_step_hyp_26376⟩

theorem exp_exists_of_prime_lem_10 (hS : IsExpGaloisExistsPred) :
    ∃ c : ℕ, ∀ (w : AnalyticZeroFree.CombinatoricsGraphNs232) (sc : CoreArithmeticNs3364) (g : CoreArithmeticNs2422), ConvexMeasureNs326 c sc g → (g.β * sc.T) ^ c ≤ sc.G →
    ∀ q₀ : ℕ, q₀.Prime → (q₀ : ℝ) ≤ sc.T →
    ∀ l L : ℕ, l + L ≤ g.K → Real.exp (L * g.η) ≤ q₀ * (1 - 1 / sc.T) →
    ∀ (a : ℕ → ℝ → ℝ≥0) (m : ℕ), m ≤ sc.n → ConvexMeasureNs1910 m a → (∀ j μ, a j μ ≤ 1) → g.CoreArithmeticNs2604 a →
      (∀ j μ, a j μ ≠ 0 → ∃ i ∈ Finset.Ico l (l + L), μ ∈ g.absDef_114 i) →
    ∀ (q : ℕ) [NeZero q], (q₀ : ℝ) ^ m * sc.T ^ c ≤ q → Real.log q ≤ sc.T / 4 →
      ∃ ζ : ArtinDedekindLSeries.ZmodLogZmodStruct w sc q a, ArtinDedekindLSeries.ConvexMeasureNs1482.AbsZmodStruct2 ζ := by
  obtain ⟨c, hc⟩ := exp_exists_of_prime_lem hS
  refine ⟨c, ?_⟩
  intro w sc g hR hG q₀ hq₀ h_le_hyp_7478 l L h_step_hyp_45838 matrix_linear_eq_lem_5150 a m hm ha polynomial_rings_lt_lem_106 hon h_le_hyp_860 q _ hq hlq
  obtain ⟨ζ, hζ⟩ := hc w sc g hR hG q₀ hq₀ h_le_hyp_7478 l L h_step_hyp_45838 matrix_linear_eq_lem_5150 a m hm ha polynomial_rings_lt_lem_106 hon h_le_hyp_860 q hq hlq
  exact ⟨ζ, ⟨fun X hX => (hζ X hX).1, fun X hX => (hζ X hX).2.1, fun X hX => (hζ X hX).2.2⟩⟩

end ArtinDedekindLSeries.PolynomialRingsNs50
