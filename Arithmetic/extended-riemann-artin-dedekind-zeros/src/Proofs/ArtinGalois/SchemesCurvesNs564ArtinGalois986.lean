module

public import Proofs.ArtinGalois.SchemesCurvesNs564Sqrt2
public import Proofs.CoreArithmetic.ArtinGaloisNs720CoreArithmeticLe
public import Proofs.ArtinGalois.ArtinGaloisNs720WittSubspace102
public import Proofs.ArtinGalois.ArtinGaloisNs720ArtinGaloisLe
public import Proofs.ArtinGalois.ArtinGaloisNs720CardLe50
public import Proofs.ArtinGalois.ArtinGaloisNs720ZmodEq760
public import Proofs.ArtinGalois.ArtinGaloisNs720CombinatoricsGraphLt
public import Proofs.ArtinGalois.ArtinGaloisNs2932ZmodEq760

@[expose] public section

noncomputable section
open MeasureTheory
open scoped BigOperators NumberField NNReal
namespace ArtinDedekindLSeries.SchemesCurvesNs564
open PlacedTensorLiouville PlacedTensorLiouville.MatrixLinearNs370 CoreArithmeticNs3666 CoreArithmeticNs176 AnalyticZeroFree AnalyticZeroFree.Field

namespace ArtinGaloisNs720

theorem artin_galois_prop_lem_986 {X : Type*} [MetricSpace X] [CoreArithmeticNs3666 X] [CoreArithmeticNs176 X] {x₁ x₂ y₁ y₂ Φ R : X}
    {g Z T M K : ℝ} (IsConvexMeasureExistsPred82 : 100 ≤ Z) (hK : 1 ≤ K) (hM : 1 ≤ M) (val_fld_5822 : (K ^ 2 * Z ^ 4) ^ 2 ≤ T)
    (val_fld_6406 : K ^ 2 * Z ^ 4 * M * Z ^ 2 ≤ T) (hg : g ≤ Z ^ 3) (hn₁ : norm_integral_eq_of_measurable_lem y₁ ^ 2 ≤ g + T⁻¹)
    (hn₂ : norm_integral_eq_of_measurable_lem y₂ ^ 2 ≤ g + T⁻¹) (hΦ : dist Φ R ≤ √g + (K ^ 2 * Z ^ 4)⁻¹)
    (hi₁ : g - (K ^ 2 * Z ^ 4)⁻¹ ≤ tensorLiouvilleDef_126 Φ x₁) (hi₂ : g - (K ^ 2 * Z ^ 4)⁻¹ ≤ tensorLiouvilleDef_126 Φ x₂)
    (hd₁ : dist x₁ y₁ ≤ (T ^ 2)⁻¹) (hd₂ : dist x₂ y₂ ≤ (T ^ 2)⁻¹) (hR : norm_integral_eq_of_measurable_lem R ≤ M * (Z * T))
    (hS : tensorLiouvilleDef_126 R (y₁ ⊞₂ y₂) ≤ norm_integral_eq_of_measurable_lem (y₁ ⊞₂ y₂) * (K ^ 2 * Z ^ 4)⁻¹) : dist y₁ y₂ ≤ K⁻¹ := by
  obtain ⟨W, hW⟩ : ∃ W : ℝ, W = K ^ 2 * Z ^ 4 := ⟨_, rfl⟩
  rw [← hW] at val_fld_5822 val_fld_6406 hΦ hi₁ hi₂ hS
  have val_fld_588 : 1 ≤ Z := by linarith
  have h_step_hyp_1252 : 100 ≤ Z ^ 4 := IsConvexMeasureExistsPred82.trans (le_self_pow₀ val_fld_588 (by norm_num))
  have hK2 : 1 ≤ K ^ 2 := one_le_pow₀ hK
  have h_le_hyp_3480 : 100 ≤ W := by
    rw [hW]
    have := mul_le_mul hK2 h_step_hyp_1252 (by norm_num) (by linarith)
    linarith
  have h_eq_hyp_5340 : 0 < W := by linarith
  have h_lt_hyp_1728 : 0 < T := lt_of_lt_of_le (pow_pos h_eq_hyp_5340 2) val_fld_5822
  obtain ⟨w, hw⟩ : ∃ w : ℝ, w = W⁻¹ := ⟨_, rfl⟩
  obtain ⟨t, ht⟩ : ∃ t : ℝ, t = T⁻¹ := ⟨_, rfl⟩
  rw [← hw] at hΦ hi₁ hi₂ hS
  rw [← ht] at hn₁ hn₂
  have hw0 : 0 < w := by rw [hw]; exact inv_pos.2 h_eq_hyp_5340
  have core_arithmetic_exists_lem_718 : w ≤ 1 / 100 := by
    rw [hw, one_div]
    exact inv_anti₀ (by norm_num) h_le_hyp_3480
  have matrix_linear_exists_lem_1318 : 0 < t := by rw [ht]; exact inv_pos.2 h_lt_hyp_1728
  have h_step_hyp_57022 : t ≤ w ^ 2 := by
    rw [ht, hw, inv_pow]
    exact inv_anti₀ (pow_pos h_eq_hyp_5340 2) val_fld_5822
  have hww : w ^ 2 ≤ w / 100 := by
    have := mul_le_mul_of_nonneg_left core_arithmetic_exists_lem_718 hw0.le
    rw [sq]
    linarith
  have h_step_hyp_55402 : M * Z ^ 2 * t ≤ w := by
    rw [ht, hw, ← div_eq_mul_inv, div_le_iff₀ h_lt_hyp_1728, ← div_eq_inv_mul, le_div_iff₀ h_eq_hyp_5340]
    linarith
  have h_tendsto_hyp_58 : T * t = 1 := by rw [ht]; exact mul_inv_cancel₀ h_lt_hyp_1728.ne'
  have has_deriv_eq_lem_62 : (T ^ 2)⁻¹ = t ^ 2 := by rw [ht, inv_pow]
  rw [has_deriv_eq_lem_62] at hd₁ hd₂
  obtain ⟨s, hs⟩ : ∃ s : ℝ, s = √g := ⟨_, rfl⟩
  rw [← hs] at hΦ
  have hs0 : 0 ≤ s := by rw [hs]; exact Real.sqrt_nonneg _
  have h_ne_zero_hyp_1822 : s ≤ Z ^ 2 := by
    have complex_analytic_lt_lem_12 : Z ^ 3 ≤ Z ^ 4 := pow_le_pow_right₀ val_fld_588 (by norm_num)
    calc s = √g := hs
      _ ≤ √((Z ^ 2) ^ 2) := Real.sqrt_le_sqrt (by linarith [show (Z ^ 2) ^ 2 = Z ^ 4 by ring])
      _ = Z ^ 2 := Real.sqrt_sq (by positivity)
  have hgs : g ≤ s ^ 2 ∧ s ^ 2 ≤ g + t := by
    rcases le_or_gt 0 g with hg0 | hg0
    · rw [hs, Real.sq_sqrt hg0]
      exact ⟨le_rfl, by linarith⟩
    · rw [hs, Real.sqrt_eq_zero_of_nonpos hg0.le]
      have := sq_nonneg (norm_integral_eq_of_measurable_lem y₁)
      constructor <;> norm_num <;> linarith
  have hy : ∀ y : X, norm_integral_eq_of_measurable_lem y ^ 2 ≤ g + t → norm_integral_eq_of_measurable_lem y ≤ s + w := by
    intro y hy
    by_contra h
    push_neg at h
    have h1 := mul_self_lt_mul_self (add_nonneg hs0 hw0.le) h
    have h2 : (s + w) * (s + w) = s ^ 2 + w ^ 2 + 2 * (s * w) := by ring
    have h3 : norm_integral_eq_of_measurable_lem y * norm_integral_eq_of_measurable_lem y = norm_integral_eq_of_measurable_lem y ^ 2 := by ring
    have h4 := mul_nonneg hs0 hw0.le
    linarith [hgs.1]
  have hq : ∀ x y : X, tensorLiouvilleDef_126 Φ x - (dist Φ R + norm_integral_eq_of_measurable_lem R) * dist x y ≤ tensorLiouvilleDef_126 Φ y := by
    intro x y
    have q := convex_measure_le_lem_486 Φ R x y
    have a := abs_le_lem_896 R x y
    have e : (dist Φ R + norm_integral_eq_of_measurable_lem R) * dist x y = dist Φ R * dist x y + norm_integral_eq_of_measurable_lem R * dist x y := by ring
    linarith [le_abs_self (tensorLiouvilleDef_126 R x - tensorLiouvilleDef_126 R y)]
  have h_sum_hyp_8 : ∀ x y : X, dist x y ≤ t ^ 2 → (dist Φ R + norm_integral_eq_of_measurable_lem R) * dist x y ≤ 2 * w := by
    intro x y hxy
    have h0 := dist_nonneg (x := x) (y := y)
    have h_step_hyp_14068 := convex_measure_eq_zero_lem_728 R
    have hb : 0 ≤ Z ^ 2 + 1 + M * (Z * T) :=
      add_nonneg (by positivity) (mul_nonneg (by linarith) (mul_nonneg (by linarith) h_lt_hyp_1728.le))
    have h1 : (dist Φ R + norm_integral_eq_of_measurable_lem R) * dist x y ≤ (Z ^ 2 + 1 + M * (Z * T)) * t ^ 2 :=
      mul_le_mul (by linarith) hxy h0 hb
    have h2 : (Z ^ 2 + 1 + M * (Z * T)) * t ^ 2 = (Z ^ 2 + 1) * t * t + M * Z * (T * t) * t := by ring
    rw [h_tendsto_hyp_58, mul_one] at h2
    have h5 : Z ^ 2 * t ≤ M * Z ^ 2 * t := by
      have := mul_le_mul_of_nonneg_right hM (mul_nonneg (sq_nonneg Z) matrix_linear_exists_lem_1318.le)
      linarith
    have core_arithmetic_eq_lem_23628 : (Z ^ 2 + 1) * t = Z ^ 2 * t + t := by ring
    have h3 : (Z ^ 2 + 1) * t ≤ 1 := by linarith
    have h7 := mul_le_mul_of_nonneg_right h3 matrix_linear_exists_lem_1318.le
    have hp : 0 ≤ M * Z * t := mul_nonneg (mul_nonneg (by linarith) (by linarith)) matrix_linear_exists_lem_1318.le
    have h_dvd_hyp_98 := mul_le_mul_of_nonneg_left IsConvexMeasureExistsPred82 hp
    have h_eq_hyp_32 : M * Z * t * Z = M * Z ^ 2 * t := by ring
    linarith
  have hy₁ := hy y₁ hn₁
  have hy₂ := hy y₂ hn₂
  have h_eq_hyp_7382 := hq x₁ y₁
  have h_eq_hyp_8524 := hq x₂ y₂
  have he₁ := h_sum_hyp_8 x₁ y₁ hd₁
  have he₂ := h_sum_hyp_8 x₂ y₂ hd₂
  have polynomial_rings_eq_lem_496 := convex_measure_eq_zero_lem_728 (y₁ ⊞₂ y₂)
  have hS' := mul_le_mul_of_nonneg_left (show w ≤ 4 * w by linarith) polynomial_rings_eq_lem_496
  have key := core_arithmetic_le_lem_4844 (x₁ := y₁) (x₂ := y₂) (Φ := Φ) (R := R) (s := s) (ε := 4 * w) hs0
    (by linarith) (by linarith) (by linarith) (by linarith) (by linarith [hgs.2]) (by linarith [hgs.2])
    (by linarith)
  have hfin : 8 * (4 * w) * (3 * s + 2 * (4 * w) + 1) ≤ (K⁻¹) ^ 2 := by
    have hZ2 : 10000 ≤ Z ^ 2 := by
      have := mul_le_mul IsConvexMeasureExistsPred82 IsConvexMeasureExistsPred82 (by norm_num) (by linarith)
      rw [sq]
      linarith
    have hA : 3 * s + 2 * (4 * w) + 1 ≤ 4 * Z ^ 2 := by linarith
    have h1 := mul_le_mul_of_nonneg_left hA (by linarith : (0 : ℝ) ≤ 8 * (4 * w))
    have hz : 128 * Z ^ 2 * (Z ^ 4)⁻¹ ≤ 1 := by
      rw [← div_eq_mul_inv, div_le_one (pow_pos (by linarith) 4)]
      have := mul_le_mul_of_nonneg_right (show (128 : ℝ) ≤ Z ^ 2 by linarith) (sq_nonneg Z)
      linarith [show Z ^ 4 = Z ^ 2 * Z ^ 2 by ring]
    have h2 : 128 * Z ^ 2 * w ≤ (K⁻¹) ^ 2 := by
      rw [hw, hW, inv_pow]
      calc 128 * Z ^ 2 * (K ^ 2 * Z ^ 4)⁻¹ = (K ^ 2)⁻¹ * (128 * Z ^ 2 * (Z ^ 4)⁻¹) := by
            rw [mul_inv]; ring
        _ ≤ (K ^ 2)⁻¹ * 1 := mul_le_mul_of_nonneg_left hz (by positivity)
        _ = (K ^ 2)⁻¹ := mul_one _
    have e : 8 * (4 * w) * (4 * Z ^ 2) = 128 * Z ^ 2 * w := by ring
    linarith
  exact (pow_le_pow_iff_left₀ dist_nonneg (inv_nonneg.2 (by linarith)) two_ne_zero).1 (key.trans hfin)

end ArtinGaloisNs720

variable {L : Type} [Field L] [NumberField L] [IsGalois ℚ L]

theorem core_arithmetic_prop_lem_1624 : ∀ κ k : ℕ, ∃ k' c : ℕ, ∀ E : SchemesCurvesNs564 L, E.ConvexMeasureSitesNs2 c →
    ∀ (m r : ℕ) (a : ConvexMeasureNs884 L) {ν : Type} [Fintype ν] [DecidableEq ν] (b : ν → ConvexMeasureNs884 L) (q : ν → ℕ)
      [∀ i, NeZero (q i)] (CombinatoricsGraphNs270 : ∀ i, towerBound → convexMeasureDef_696 E.w.D (q i)) (Ê : towerBound → convexMeasureDef_696 E.w.D (E.P ^ r))
      (H₁ H₂ : towerBound → convexMeasureDef_696 E.w.D (E.artinGaloisDef_740 r)) (A₁ A₂ : towerBound → convexMeasureDef_696 E.w.D E.top) (Φ : E.S.R.F),
      (Fintype.card ν : ℝ) ≤ E.Z ^ κ → 1 ≤ m → (m : ℝ) ≤ E.Z → m ≤ E.sc.n → ConvexMeasureNs884.ArtinGaloisNs2186 E.g m a →
      (r : ℝ) ≤ E.Z ^ 3 → (∀ i, E.ArtinGaloisNs1154 m (b i) (q i)) →
      MatrixLinearNs1134 (fun ω => (Ê ω, H₁ ω, H₂ ω, fun i => CombinatoricsGraphNs270 i ω)) → MatrixLinearNs1134 A₁ → MatrixLinearNs1134 A₂ →
      card_abs_prod_le_lem (fun ω => E.w.artinGaloisDef_1058 1 A₁ ω ≠ E.w.artinGaloisDef_1058 1 Ê ω + ((E.P ^ r : ℕ) : 𝓞 L) * E.w.artinGaloisDef_1058 1 H₁ ω) ≤ E.sc.τ / 4 →
      card_abs_prod_le_lem (fun ω => E.w.artinGaloisDef_1058 1 A₂ ω ≠ E.w.artinGaloisDef_1058 1 Ê ω + ((E.P ^ r : ℕ) : 𝓞 L) * E.w.artinGaloisDef_1058 1 H₂ ω) ≤ E.sc.τ / 4 →
      dist Φ (E.S.zmodZmodDef (E.artinGaloisDef_332 b q CombinatoricsGraphNs270)) ≤ Real.sqrt (sumDef_634 m a a) + (E.Z ^ k')⁻¹ →
      sumDef_634 m a a - (E.Z ^ k')⁻¹ ≤ tensorLiouvilleDef_126 Φ (E.core_arithmetic_le_lem_14 a E.top A₁) →
      sumDef_634 m a a - (E.Z ^ k')⁻¹ ≤ tensorLiouvilleDef_126 Φ (E.core_arithmetic_le_lem_14 a E.top A₂) →
      E.IsArtinGaloisLePred38 m r (E.Z ^ k)⁻¹ a := by
  intro κ k
  obtain ⟨c₁, hS⟩ := ArtinGaloisNs720.card_le_lem_68 (L := L) κ (2 * k + 4)
  obtain ⟨c₂, hN⟩ := ArtinGaloisNs720.artin_galois_le_lem_3040 (L := L)
  obtain ⟨c₃, h_supp_mem_hyp_60⟩ := ArtinGaloisNs720.card_le_lem_780 (L := L)
  obtain ⟨c₄, hG⟩ := ArtinGaloisNs720.artin_galois_le_lem_3208 (L := L)
  obtain ⟨h_step_hyp_20200, hF⟩ := ArtinGaloisNs720.artin_galois_le_lem_3760 (L := L)
  obtain ⟨c₆, hA⟩ := ArtinGaloisNs720.artin_galois_ne_lem_148 (L := L)
  obtain ⟨h_le_hyp_1694, h_step_hyp_33862⟩ := ArtinGaloisNs720.artin_galois_le_lem_2688 (L := L)
  obtain ⟨h_computable_hyp_50, hUp⟩ := ArtinGaloisNs720.artin_galois_le_lem_3418 (L := L)
  obtain ⟨h_le_hyp_4112, val_fld_4958⟩ := ArtinGaloisNs720.artin_galois_prop_lem_1558 (L := L)
  obtain ⟨h_lt_hyp_120, h_ne_zero_hyp_1302⟩ := ArtinGaloisNs720.convex_measure_eq_lem_178 (L := L)
  obtain ⟨h_step_hyp_6174, hT⟩ := ArtinGaloisNs720.artin_galois_le_lem_444 (L := L)
  refine ⟨2 * k + 4, c₁ + c₂ + c₃ + c₄ + h_step_hyp_20200 + c₆ + h_le_hyp_1694 + h_computable_hyp_50 + h_le_hyp_4112 + h_lt_hyp_120 + h_step_hyp_6174 + (4 * k + κ + 20), ?_⟩
  intro E hE m r a ν _ _ b q _ CombinatoricsGraphNs270 Ê H₁ H₂ A₁ A₂ Φ hν hm1 h_mem_hyp_2948 hmn ha hr hb hU hA₁ hA₂ hp₁ hp₂ hΦ hi₁ hi₂
  have ok : ∀ c' : ℕ, c' ≤ c₁ + c₂ + c₃ + c₄ + h_step_hyp_20200 + c₆ + h_le_hyp_1694 + h_computable_hyp_50 + h_le_hyp_4112 + h_lt_hyp_120 + h_step_hyp_6174 + (4 * k + κ + 20) →
      E.ConvexMeasureSitesNs2 c' := fun c' h => SchemesCurvesNs564.ConvexMeasureSitesNs2.mono h hE
  obtain ⟨hU', h_lt_hyp_20, h_step_hyp_18682, h_step_hyp_43240, hUX⟩ := ArtinGaloisNs720.convex_measure_eq_lem_2242 hU
  have h_eq_hyp_5914 : E.ArtinGaloisNs1154 m a E.top := hF E (ok _ (by omega)) m a hm1 hmn h_mem_hyp_2948 ha
  have hu₁ := val_fld_4958 E (ok _ (by omega)) r Ê H₁ hr h_step_hyp_18682
  have hu₂ := val_fld_4958 E (ok _ (by omega)) r Ê H₂ hr h_step_hyp_43240
  have h_eq_hyp_5926 := hA E (ok _ (by omega)) m r a Ê H₁ A₁ h_eq_hyp_5914 hr h_step_hyp_18682 hA₁ hp₁
  have h_eq_hyp_7634 := hA E (ok _ (by omega)) m r a Ê H₂ A₂ h_eq_hyp_5914 hr h_step_hyp_43240 hA₂ hp₂
  have hn₁ := hN E (ok _ (by omega)) m E.top a (E.zmodDef_134 r Ê H₁ E.top) h_eq_hyp_5914 hu₁
  have hn₂ := hN E (ok _ (by omega)) m E.top a (E.zmodDef_134 r Ê H₂ E.top) h_eq_hyp_5914 hu₂
  have hfix := h_ne_zero_hyp_1302 E (ok _ (by omega)) m r a Ê H₁ H₂ h_eq_hyp_5914 hr h_lt_hyp_20
  have h_step_hyp_15028 := hS E (ok _ (by omega)) m b q CombinatoricsGraphNs270 (fun ω => (Ê ω, H₁ ω, H₂ ω)) _ hν hb hU' hfix
  have hnR := h_supp_mem_hyp_60 E (ok _ (by omega)) m b q CombinatoricsGraphNs270 hb hUX
  have h_step_hyp_9926 := hG E (ok _ (by omega)) m a ha h_mem_hyp_2948
  have IsConvexMeasureExistsPred82 : 100 ≤ E.Z := E.prop_fld_1142
  have val_fld_588 : 1 ≤ E.Z := by linarith
  have h_le_hyp_10528 : E.Z ^ (4 * k + κ + 20) ≤ E.sc.T := (ok _ (by omega)).2.1
  have h_mem_hyp_1310 : (E.Z ^ k) ^ 2 * E.Z ^ 4 = E.Z ^ (2 * k + 4) := by ring
  have val_fld_5822 : ((E.Z ^ k) ^ 2 * E.Z ^ 4) ^ 2 ≤ E.sc.T := by
    rw [h_mem_hyp_1310, ← pow_mul]
    exact (pow_le_pow_right₀ val_fld_588 (by omega)).trans h_le_hyp_10528
  have val_fld_6406 : (E.Z ^ k) ^ 2 * E.Z ^ 4 * E.Z ^ κ * E.Z ^ 2 ≤ E.sc.T := by
    rw [h_mem_hyp_1310, ← pow_add, ← pow_add]
    exact (pow_le_pow_right₀ val_fld_588 (by omega)).trans h_le_hyp_10528
  have hR : norm_integral_eq_of_measurable_lem (E.S.zmodZmodDef (E.artinGaloisDef_332 b q CombinatoricsGraphNs270)) ≤ E.Z ^ κ * (E.Z * E.sc.T) :=
    hnR.trans (mul_le_mul_of_nonneg_right hν (mul_nonneg (by linarith) (le_trans (pow_nonneg (by linarith) _) h_le_hyp_10528)))
  rw [← h_mem_hyp_1310] at hΦ hi₁ hi₂ h_step_hyp_15028
  have h_eq_hyp_3334 := ArtinGaloisNs720.artin_galois_prop_lem_986 IsConvexMeasureExistsPred82 (one_le_pow₀ val_fld_588) (one_le_pow₀ val_fld_588) val_fld_5822 val_fld_6406 h_step_hyp_9926 hn₁ hn₂
    hΦ hi₁ hi₂ h_eq_hyp_5926 h_eq_hyp_7634 hR h_step_hyp_15028
  have h_step_hyp_18170 := hUp E (ok _ (by omega)) r Ê H₁ H₂ hr h_lt_hyp_20
  refine hT E (ok _ (by omega)) m r _ a h_eq_hyp_5914 (E.zmodDef_134 r Ê H₁ E.top) H₂ h_step_hyp_18170 ?_
  rw [h_step_hyp_33862 E (ok _ (by omega)) r Ê H₁ H₂ hr]
  exact h_eq_hyp_3334

end ArtinDedekindLSeries.SchemesCurvesNs564

end
