module

public import Proofs.ConvexMeasure.MatrixLinearNs370ConvexMeasureNs1472Part6
public import Proofs.ConvexMeasure.MatrixLinearNs370ConvexMeasureEqPart50
import Proofs.ConvexMeasure.ConvexMeasureNs64ConvexMeasureExistsPart2

@[expose] public section

open Filter Topology MeasureTheory
open scoped NNReal ENNReal BigOperators
noncomputable section
namespace PlacedTensorLiouville.MatrixLinearNs370
open CoreArithmeticNs3666

def Sc.IsCoreArithmeticLePred110 (s : Sc) (κ : ℕ) : ℕ := ⌈s.t ^ κ⌉₊

variable {A : MatrixLinearNs110} {d : ConvexMeasureNs62 A} {C : ℝ} {n C₀ : ℕ} (hA : IsLogLePred30 d C) (h₀ : 10 ≤ C₀)
include hA h₀
theorem convex_measure_eventually_lem_70 (C₁ : ℝ) {κ : ℕ} (hκ : 3 ≤ κ) : ∃ C' : ℕ, ∀ᶠ s : Sc in val_eq_lem_8,
    ∀ (𝒮 : ConvexMeasureNs1988 A n C₀ s) (j : ℕ), j < n →
    ∀ α z ε₁ ε₂ D₁ D₂ : ℝ, 30 * s.CoreArithmeticNs2686 n C₀ ≤ z → z ≤ C₁ * s.J → 1 / 2 ≤ α → α ≤ 1 →
    IsZmodPropPred26 d 𝒮 (fun p => (𝒮 p).T.PolynomialRingsNs2238 j α) (z / 2 + s.CoreArithmeticNs2686 n C₀) ε₁ D₁ →
    IsZmodPropPred26 d 𝒮 (fun p => (𝒮 p).T.G j) (z - Real.log (IsLogExpEventuallyPred z)) ε₂ D₂ →
    s.IsCoreArithmeticLePred110 κ * (ε₁ + ε₂) ≤ √(absDef_16 s.IsConvexMeasureLePred) / (16 * √n * √s.t) → D₁ ≤ s.J ^ 2 / 2 →
    D₂ ≤ s.J ^ 2 / 2 →
    IsZmodPropPred26 d 𝒮 (fun p => (𝒮 p).T.PolynomialRingsNs2238 j (α - 1 / s.IsCoreArithmeticLePred110 κ)) z
      (ε₁ + ε₂ + 2 * s.IsConvexMeasureLePred * √(absDef_16 s.IsConvexMeasureLePred) / s.IsCoreArithmeticLePred110 κ + s.coreArithmeticDef_1504 (κ + 5))
      (D₁ + D₂ + s.MatrixLinearNs108 * Real.log (IsLogExpEventuallyPred z) + s.lam ^ C') := by
  obtain ⟨C', hd⟩ := ConvexMeasureNs64.convex_measure_eventually_lem_2 (n := n) hA h₀ C₁ κ
  refine ⟨C', ?_⟩
  filter_upwards [hd, ConvexMeasureNs64.convex_measure_le_lem_4098 (κ := κ) (by omega)] with s hd ⟨h5, _, h2⟩ 𝒮 j hj
  exact hd 𝒮 j (s.IsCoreArithmeticLePred110 κ) hj h5 h2

omit hA in
theorem convex_measure_le_lem_222 {j a c : ℕ} (hj : j ≤ n) (h : ConvexMeasureNs1472 d n C₀ j (a + 1) c)
    (hA : IsLogLePred30 d C) : ∀ᶠ s : Sc in val_eq_lem_8,
    ∀ (𝒮 : ConvexMeasureNs1988 A n C₀ s) (z : ℝ), s.CoreArithmeticNs2686 n C₀ ≤ z → z ≤ 30 * s.CoreArithmeticNs2686 n C₀ →
    IsZmodPropPred26 d 𝒮 (fun p => (𝒮 p).T.G j) z (s.coreArithmeticDef_1504 a) (s.lam ^ c) := by
  filter_upwards [h, ConvexMeasureNs64.convex_measure_le_lem_14 (n := n) hA h₀, ConvexMeasureNs40.submoduleDef_50 n (C₀ := C₀) (by omega),
    convex_measure_le_lem_2348 n (C₀ := C₀) (by omega), convex_measure_eventually_lem_116 2 0 a, convex_measure_le_lem_2824 1 (a + 1), convex_measure_lt_lem_288, convex_measure_eventually_lem_42 1, convex_measure_eventually_lem_10 0]
    with s h tr submoduleDef_50 ⟨hΔ, _, _⟩ h2 hti ⟨_, anti, _⟩ matrix_eq_zero_lem_168 ht 𝒮 z hz hz'
  have hz₀ : 0 ≤ z := by linarith
  have hb : (1 : ℝ) ≤ s.ArtinGaloisStruct12 n C₀ := (one_le_pow₀ matrix_eq_zero_lem_168).trans (Nat.le_ceil _)
  have log_height_finrank_log_le_lem_8 : Real.exp z ≤ s.matrix_linear_le_lem_4 n C₀ (ex n j) :=
    calc Real.exp z ≤ Real.exp (30 * s.CoreArithmeticNs2686 n C₀) := Real.exp_le_exp.2 hz'
      _ = Real.exp (s.CoreArithmeticNs2686 n C₀) ^ 30 := by rw [← Real.exp_nat_mul]; norm_num
      _ = (s.ArtinGaloisStruct12 n C₀ : ℝ) ^ 30 := by rw [Sc.CoreArithmeticNs2686, Real.exp_log (by linarith)]
      _ ≤ (s.ArtinGaloisStruct12 n C₀ : ℝ) ^ ex n j := pow_le_pow_right₀ hb (by unfold ex; omega)
      _ ≤ s.matrix_linear_le_lem_4 n C₀ (ex n j) := by simp only [Sc.matrix_linear_le_lem_4]; push_cast; linarith
  have hL := exp_abs_le_lem_14 (J := s.J) (by linarith) hz₀ 0
  obtain ⟨y, hy, hl⟩ := h 𝒮 _ (submoduleDef_50 z _ hz hL) fun ω => (exp_abs_le_lem_26 hz₀ 0 ω).trans log_height_finrank_log_le_lem_8
  exact tr 𝒮 _ y _ z _ _ _ _ (fun p => ⟨((𝒮 p).T.convex_measure_le_lem_3974 j hj).eqv, (𝒮 p).T.convex_measure_prop_lem_922 j hj⟩) hz hL hy hl
    (anti (by omega)) (by norm_num at h2 hti; linarith)

theorem matrix_linear_eq_lem_13162 (C₁ : ℝ) {j : ℕ} (hj : j < n) (a' : ℕ) : ∃ a : ℕ, ∀ c : ℕ, ∃ C' : ℕ,
    ConvexMeasureNs1472 d n C₀ (j + 1) a c → ConvexMeasureNs136 d n C₀ C₁ j a c →
    ConvexMeasureNs136 d n C₀ C₁ (j + 1) a' C' := by
  refine ⟨a' + 3 + 6, fun c => ?_⟩
  obtain ⟨C₂, hdb⟩ := convex_measure_eventually_lem_70 (n := n) hA h₀ C₁ (κ := a' + 3) (by omega)
  obtain ⟨M, hM⟩ := ConvexMeasureNs64.convex_measure_eventually_lem_80 n h₀ C₁ c C₂
  refine ⟨M + 1, fun polynomial_rings_eq_of_mvpoly_poly_lem_560 log_height_finrank_log_le_lem_8 => ?_⟩
  have hjn : (j : ℝ) + 1 ≤ n := by exact_mod_cast hj
  filter_upwards [hdb, hM, convex_measure_le_lem_222 h₀ (a := a' + 3 + 5) hj polynomial_rings_eq_of_mvpoly_poly_lem_560 hA, log_height_finrank_log_le_lem_8, ConvexMeasureNs64.convex_measure_le_lem_940 C₁,
    ConvexMeasureNs64.convex_measure_le_lem_4098 (κ := a' + 3) (by omega), ConvexMeasureNs64.convex_measure_le_lem_1844 (n := n) (by omega) (a' + 3),
    ConvexMeasureNs64.convex_measure_le_lem_998 a', convex_measure_le_lem_2348 n (C₀ := C₀) (by omega), convex_measure_lt_lem_288, ConvexMeasureNs64.convex_measure_le_lem_2676, convex_measure_le_lem_2518]
    with s hdb ⟨hM₁, hM₂⟩ base log_height_finrank_log_le_lem_8 h_lin_indep_not_hyp ⟨h_step_hyp_51584, core_arithmetic_eq_lem_17526, core_arithmetic_eq_lem_1694⟩ h_sum_hyp_8 IsTensorLiouvillePropPred10 ⟨hΔ, _, _⟩ ⟨pos, _⟩ ⟨σ, _⟩
      ⟨ht, hl, _⟩ 𝒮 z hz hzJ
  have h_le_hyp_5000 : (5 : ℝ) ≤ (s.IsCoreArithmeticLePred110 (a' + 3) : ℝ) := by unfold Sc.IsCoreArithmeticLePred110; exact_mod_cast h_step_hyp_51584
  set k : ℝ := ((s.IsCoreArithmeticLePred110 (a' + 3) : ℕ) : ℝ)
  have h_log_le_hyp_124 : 0 ≤ s.lam ^ M := pow_nonneg (by linarith) _
  replace σ : 0 ≤ s.MatrixLinearNs108 := σ
  have h_step_hyp_52592 : 0 ≤ s.CoreArithmeticNs2686 n C₀ := by linarith
  have hcM : s.lam ^ c ≤ s.lam ^ M := by
    have := mul_nonneg σ (mul_nonneg n.cast_nonneg (show 0 ≤ s.CoreArithmeticNs2686 n C₀ + 1 by linarith))
    linarith [pow_nonneg (show 0 ≤ s.lam by linarith) C₂]
  have h_eq_hyp_5682 : ∀ r < ⌊5 * s.t⌋₊, (r : ℝ) ≤ 5 * s.t := fun r hr =>
    (Nat.cast_le.2 hr.le).trans (Nat.floor_le (by linarith))
  have key := ConvexMeasureNs64.convex_measure_exists_lem_160 (Δ := s.CoreArithmeticNs2686 n C₀) (Z := C₁ * s.J) (h := 1 / k)
    (N := ⌊5 * s.t⌋₊) (P := fun r α z => IsZmodPropPred26 d 𝒮 (fun p => (𝒮 p).T.PolynomialRingsNs2238 j α) z
      (ConvexMeasureNs64.tendstoDef s (a' + 3) k r) (s.MatrixLinearNs108 * (j + 1) * z + (r + 1) * s.lam ^ M))
    (by linarith) (by positivity) (fun r z h₁ h₂ => by
      have e := base 𝒮 z (by linarith) h₂
      simp only [ConvexMeasureNs64.convex_measure_lt_lem_374]
      refine ConvexMeasureNs64.convex_measure_prop_lem_1076 e ?_ ?_
      · have := pos (a' + 3 + 6); have := pos (a' + 3 + 5); have : 0 ≤ s.IsConvexMeasureLePred := sq_nonneg _
        exact le_add_of_nonneg_right (by positivity)
      · have : 0 ≤ s.MatrixLinearNs108 * (j + 1) * z := mul_nonneg (by positivity) (by linarith)
        nlinarith [r.cast_nonneg (α := ℝ)]) (fun r hr α z h₁ h₂ hα₁ hα₂ hP => by
      obtain ⟨-, hq₁, hq₂⟩ := ConvexMeasureNs64.log_le_lem_674 (z := z) (by linarith)
      have det_eq_lem_278 := (IsTensorLiouvillePropPred10 k r core_arithmetic_eq_lem_17526 r.cast_nonneg (h_eq_hyp_5682 r hr)).1
      have e₂ := log_height_finrank_log_le_lem_8 𝒮 (z - Real.log (IsLogExpEventuallyPred z)) (by linarith) (by linarith)
      have D₁ := (hM₂ (j + 1) (z / 2 + s.CoreArithmeticNs2686 n C₀) r hjn (by linarith) (by linarith) (h_eq_hyp_5682 r hr)).2
      have D₂ := (hM₂ j (z - Real.log (IsLogExpEventuallyPred z)) 0 (by linarith) (by linarith) (by linarith)
        (by linarith)).2
      have e := hdb 𝒮 j hj α z _ _ _ _ h₁ h₂ (by linarith) hα₂ hP e₂
        (h_sum_hyp_8 k r (by linarith) core_arithmetic_eq_lem_1694 (h_eq_hyp_5682 r hr)) D₁ (by linarith)
      refine ConvexMeasureNs64.convex_measure_prop_lem_1076 e (le_of_eq (by unfold ConvexMeasureNs64.tendstoDef; push_cast; ring)) ?_
      have sc := mul_le_mul_of_nonneg_left (ConvexMeasureNs64.convex_measure_le_lem_2994 (j := j) (n := n)
        (Δ := s.CoreArithmeticNs2686 n C₀) (by positivity) hjn h_step_hyp_52592 hq₁ hq₂) σ
      push_cast
      linear_combination sc + hM₁)
  obtain ⟨α, hα₁, hα₂, hfin⟩ := key _ le_rfl z hz hzJ
    (hzJ.trans (h_lin_indep_not_hyp.trans (le_mul_of_one_le_left (by positivity) (by linarith))))
  have ⟨det_eq_lem_278, fin⟩ := IsTensorLiouvillePropPred10 k _ core_arithmetic_eq_lem_17526 (Nat.cast_nonneg _) (Nat.floor_le (by linarith))
  intro L hL
  obtain ⟨y, hy, hlift⟩ := hfin L hL
  refine ⟨y, hy.mono le_rfl ?_, ConvexMeasureNs2124.mono hlift ?_ fun p H E hE => ?_⟩
  · have := (hM₂ j z _ (by linarith) (by linarith) hzJ (Nat.floor_le (by linarith))).1
    push_cast; linarith
  · linarith [show 0 ≤ (⌊5 * s.t⌋₊ : ℝ) * (1 / k) * √(absDef_16 s.IsConvexMeasureLePred) by positivity]
  refine (dist_triangle _ ((𝒮 p).convexMeasureDef_4 ((𝒮 p).T.PolynomialRingsNs2238 j α E)) _).trans ?_
  rw [ConvexMeasureIncNs.prime_iff_lem_38, ConvexMeasureNs64.convex_measure_eq_lem_4128 (𝒮 p).T hj ⟨by linarith, hα₂⟩ hE.1]
  nlinarith [H E hE, Real.sqrt_nonneg (absDef_16 s.IsConvexMeasureLePred)]

theorem convex_measure_eq_lem_3430 (C₁ : ℝ) (a : ℕ) : ConvexMeasureNs136 d n C₀ C₁ 0 a 0 := by
  filter_upwards [convex_measure_lt_lem_288, convex_measure_eventually_lem_10 0] with s ⟨hp, _⟩ ht 𝒮 z _ _ L _
  refine ⟨0, (IsRat.mvpoly_poly_eq_lem_20 hA).mono (by linarith) (by simp), ConvexMeasureNs2124.core_arithmetic_eq_lem_180 (hp a).le fun p E h => ?_⟩
  simpa [convex_measure_iff_lem_82.1 ((convex_measure_eq_lem_1674 p.1 0).2.trans convex_measure_iff_lem_362), (𝒮 p).T.convex_measure_eq_zero_lem_32 E h.1, ConvexMeasureIncNs.convex_measure_eq_zero_lem_332]
    using (hp a).le

end PlacedTensorLiouville.MatrixLinearNs370
