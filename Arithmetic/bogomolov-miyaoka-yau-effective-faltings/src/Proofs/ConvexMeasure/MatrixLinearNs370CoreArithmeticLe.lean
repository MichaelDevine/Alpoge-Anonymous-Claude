module

public import Proofs.ConvexMeasure.MatrixLinearNs370ConvexMeasureNs1472
public import Proofs.ConvexMeasure.MatrixLinearNs370ConvexMeasureEqPart25
import Proofs.ConvexMeasure.ConvexMeasureNs64ConvexMeasureExists

@[expose] public section

open Filter Topology MeasureTheory
open scoped NNReal ENNReal BigOperators
noncomputable section
namespace PlacedTensorLiouville.MatrixLinearNs370
open CoreArithmeticNs3666

def Sc.IsCoreArithmeticLePred110 (s : Sc) (κ : ℕ) : ℕ := ⌈s.t ^ κ⌉₊

variable {A : MatrixLinearNs110} {d : ConvexMeasureNs62 A} {C : ℝ} {n C₀ : ℕ} (hA : IsLogLePred30 d C) (h₀ : 10 ≤ C₀)
include hA h₀
theorem convex_measure_eventually_lem_70 (C₁ : ℝ) {κ : ℕ} (hκ : 3 ≤ κ) : ∃ C' : ℕ, ∀ᶠ s : Sc in val_eq_lem_8, ∀ (𝒮 : ConvexMeasureNs1988 A n C₀ s) (j : ℕ), j < n →
    ∀ α z ε₁ ε₂ D₁ D₂ : ℝ, 30 * s.CoreArithmeticNs2686 n C₀ ≤ z → z ≤ C₁ * s.J → 1 / 2 ≤ α → α ≤ 1 →
    IsZmodPropPred26 d 𝒮 (fun p => (𝒮 p).T.PolynomialRingsNs2238 j α) (z / 2 + s.CoreArithmeticNs2686 n C₀) ε₁ D₁ →
    IsZmodPropPred26 d 𝒮 (fun p => (𝒮 p).T.G j) (z - Real.log (IsLogExpEventuallyPred z)) ε₂ D₂ →
    s.IsCoreArithmeticLePred110 κ * (ε₁ + ε₂) ≤ √(absDef_16 s.IsConvexMeasureLePred) / (16 * √n * √s.t) → D₁ ≤ s.J ^ 2 / 2 → D₂ ≤ s.J ^ 2 / 2 →
    IsZmodPropPred26 d 𝒮 (fun p => (𝒮 p).T.PolynomialRingsNs2238 j (α - 1 / s.IsCoreArithmeticLePred110 κ)) z
      (ε₁ + ε₂ + 2 * s.IsConvexMeasureLePred * √(absDef_16 s.IsConvexMeasureLePred) / s.IsCoreArithmeticLePred110 κ + s.coreArithmeticDef_1504 (κ + 5))
      (D₁ + D₂ + s.MatrixLinearNs108 * Real.log (IsLogExpEventuallyPred z) + s.lam ^ C') := by
  obtain ⟨C', h⟩ := ConvexMeasureNs64.convex_measure_eventually_lem_2 (n := n) hA h₀ C₁ κ
  refine ⟨C', ?_⟩
  filter_upwards [h, ConvexMeasureNs64.convex_measure_le_lem_4098 (κ := κ) (by omega)] with s h ⟨h₁, _, h₂⟩ 𝒮 j hj using h 𝒮 j (s.IsCoreArithmeticLePred110 κ) hj h₁ h₂
omit hA in
theorem convex_measure_le_lem_222 {j a c : ℕ} (hj : j ≤ n) (h : ConvexMeasureNs1472 d n C₀ j (a + 1) c) (hA : IsLogLePred30 d C) : ∀ᶠ s : Sc in val_eq_lem_8,
    ∀ (𝒮 : ConvexMeasureNs1988 A n C₀ s) (z : ℝ), s.CoreArithmeticNs2686 n C₀ ≤ z → z ≤ 30 * s.CoreArithmeticNs2686 n C₀ →
    IsZmodPropPred26 d 𝒮 (fun p => (𝒮 p).T.G j) z (s.coreArithmeticDef_1504 a) (s.lam ^ c) := by
  filter_upwards [h, ConvexMeasureNs64.convex_measure_le_lem_14 (n := n) hA h₀, ConvexMeasureNs40.submoduleDef_50 n (C₀ := C₀) (by omega),
    convex_measure_le_lem_2348 n (C₀ := C₀) (by omega), convex_measure_eventually_lem_116 2 0 a, convex_measure_le_lem_2824 1 (a + 1), convex_measure_lt_lem_288, convex_measure_eventually_lem_10 1, convex_measure_eventually_lem_42 1]
    with s h matrix_linear_mem_lem_1702 submoduleDef_50 ⟨hΔ, _, hbase⟩ matrix_linear_eq_lem_4016 hti ⟨pos, _⟩ ht matrix_eq_zero_lem_168 𝒮 z hz hz'
  have hL := exp_abs_le_lem_14 (J := s.J) (z := z) (by linarith) (by linarith) 0
  have one : (1 : ℝ) ≤ s.ArtinGaloisStruct12 n C₀ := le_trans (one_le_mul_of_one_le_of_one_le
    (one_le_pow₀ (by linarith [one_le_pow₀ (n := C₀) matrix_eq_zero_lem_168])) (one_le_pow₀ matrix_eq_zero_lem_168)) hbase
  have size : Real.exp z ≤ s.matrix_linear_le_lem_4 n C₀ (ex n j) :=
    calc Real.exp z ≤ Real.exp ((30 : ℕ) * s.CoreArithmeticNs2686 n C₀) := Real.exp_le_exp.2 (by exact_mod_cast hz')
      _ = (s.ArtinGaloisStruct12 n C₀ : ℝ) ^ 30 := by rw [Real.exp_nat_mul, Sc.CoreArithmeticNs2686, Real.exp_log (by linarith)]
      _ ≤ (s.ArtinGaloisStruct12 n C₀ : ℝ) ^ ex n j := pow_le_pow_right₀ one (by unfold ex; omega)
      _ ≤ _ := by exact_mod_cast Nat.le_add_right _ 2
  obtain ⟨y, hy, hl⟩ := h 𝒮 _ (submoduleDef_50 z _ hz hL) fun ω => (exp_abs_le_lem_26 (by linarith) 0 ω).trans size
  rw [pow_zero, mul_one] at matrix_linear_eq_lem_4016
  exact matrix_linear_mem_lem_1702 𝒮 _ y _ z _ _ _ _ (fun p => ⟨((𝒮 p).T.convex_measure_le_lem_3974 j hj).eqv, (𝒮 p).T.convex_measure_prop_lem_922 j hj⟩) hz hL hy hl
    (by linarith [pos (a + 1)]) (by linarith)
theorem matrix_linear_eq_lem_13162 (C₁ : ℝ) {j : ℕ} (hj : j < n) (a' : ℕ) : ∃ a : ℕ, ∀ c : ℕ, ∃ C' : ℕ,
    ConvexMeasureNs1472 d n C₀ (j + 1) a c → ConvexMeasureNs136 d n C₀ C₁ j a c → ConvexMeasureNs136 d n C₀ C₁ (j + 1) a' C' := by
  refine ⟨a' + 3 + 6, fun c => ?_⟩
  obtain ⟨c', h_step_hyp_4156⟩ := convex_measure_eventually_lem_70 (n := n) hA h₀ C₁ (κ := a' + 3) (by omega)
  obtain ⟨M, hM⟩ := ConvexMeasureNs64.convex_measure_eventually_lem_80 n h₀ C₁ c c'
  refine ⟨M + 1, fun val_fld_2864 hT => ?_⟩
  filter_upwards [h_step_hyp_4156, hM, hT, convex_measure_le_lem_222 h₀ hj val_fld_2864 hA, ConvexMeasureNs64.convex_measure_le_lem_940 C₁, ConvexMeasureNs64.convex_measure_le_lem_4098 (κ := a' + 3) (by omega),
    ConvexMeasureNs64.convex_measure_le_lem_1844 (Nat.zero_lt_of_lt hj) (a' + 3), ConvexMeasureNs64.convex_measure_le_lem_998 a', ConvexMeasureNs64.convex_measure_le_lem_2676, ConvexMeasureNs64.convex_measure_le_lem_3912, convex_measure_lt_lem_288,
    convex_measure_le_lem_2348 n (C₀ := C₀) (by omega), convex_measure_le_lem_2518]
    with s h_step_hyp_4156 ⟨hB, hM⟩ hT hbase h_eq_hyp_5212 ⟨_, hk, hk'⟩ core_arithmetic_exists_lem_630 IsTensorLiouvillePropPred10 ⟨σ, _⟩ hw ⟨pos, _⟩ ⟨hΔ, _⟩ ⟨ht, core_arithmetic_prop_lem_1342, _⟩ 𝒮 z hz hzJ
  change 0 ≤ s.MatrixLinearNs108 at σ
  change s.t ^ (a' + 3) ≤ s.IsCoreArithmeticLePred110 (a' + 3) at hk
  change (s.IsCoreArithmeticLePred110 (a' + 3) : ℝ) ≤ _ at hk'
  set k : ℝ := (s.IsCoreArithmeticLePred110 (a' + 3) : ℝ)
  have hk₀ : 0 < k := lt_of_lt_of_le (by positivity) hk
  have hj' : (j : ℝ) + 1 ≤ n := by exact_mod_cast hj
  have hN : ∀ r ≤ ⌊5 * s.t⌋₊, (r : ℝ) ≤ 5 * s.t := fun r hr =>
    (Nat.cast_le.2 hr).trans (Nat.floor_le (by linarith))
  have deriv_coeff_nat_deg_le_lem_6 : ∀ m, 0 ≤ s.lam ^ m := fun m => pow_nonneg (by linarith) m
  have hn : 0 ≤ s.MatrixLinearNs108 * (n * (s.CoreArithmeticNs2686 n C₀ + 1)) := mul_nonneg σ (mul_nonneg n.cast_nonneg (by linarith))
  have unit : 0 ≤ s.coreArithmeticDef_1504 (a' + 3 + 6) + 2 * s.IsConvexMeasureLePred * √(absDef_16 s.IsConvexMeasureLePred) / k + s.coreArithmeticDef_1504 (a' + 3 + 5) := by
    have := hw.pos
    have := pos (a' + 3 + 6)
    have := pos (a' + 3 + 5)
    positivity
  let P : ℕ → ℝ → ℝ → Prop := fun r α z => IsZmodPropPred26 d 𝒮 (fun p => (𝒮 p).T.PolynomialRingsNs2238 j α) z (ConvexMeasureNs64.tendstoDef s (a' + 3) k r)
    (s.MatrixLinearNs108 * (j + 1) * z + (r + 1) * s.lam ^ M)
  have base : ∀ r z, 10 * s.CoreArithmeticNs2686 n C₀ ≤ z → z ≤ 30 * s.CoreArithmeticNs2686 n C₀ → P r 1 z := fun r z h₁ h₂ => by
    simp only [P, ConvexMeasureNs64.convex_measure_lt_lem_374]
    refine ConvexMeasureNs64.convex_measure_prop_lem_1076 (hbase 𝒮 z (by linarith) h₂) (le_add_of_nonneg_right (by positivity)) ?_
    have : 0 ≤ s.MatrixLinearNs108 * (j + 1) * z := mul_nonneg (by positivity) (by linarith)
    linarith [deriv_coeff_nat_deg_le_lem_6 c', mul_nonneg r.cast_nonneg (deriv_coeff_nat_deg_le_lem_6 M)]
  have step : ∀ r < ⌊5 * s.t⌋₊, ∀ α z, 30 * s.CoreArithmeticNs2686 n C₀ ≤ z → z ≤ C₁ * s.J → 1 - r * (1 / k) ≤ α → α ≤ 1 →
      P r α (z / 2 + s.CoreArithmeticNs2686 n C₀) → P (r + 1) (α - 1 / k) z := fun r hr α z h₁ h₂ a₁ a₂ H => by
    have hr' := hN r hr.le
    obtain ⟨-, q₁, q₂⟩ := ConvexMeasureNs64.log_le_lem_674 (show 0 ≤ z by linarith)
    have q₀ : 0 ≤ Real.log (IsLogExpEventuallyPred z) := Real.log_natCast_nonneg _
    have det_eq_lem_278 := (IsTensorLiouvillePropPred10 k r hk r.cast_nonneg hr').1
    have h_le_hyp_440 := (hM j (z - Real.log (IsLogExpEventuallyPred z)) 0 (by linarith) (by linarith) (by linarith) (by linarith)).2
    refine ConvexMeasureNs64.convex_measure_prop_lem_1076 (h_step_hyp_4156 𝒮 j hj α z _ _ _ _ h₁ h₂ (by linarith) a₂ H
      (hT 𝒮 _ (by linarith) (by linarith)) (core_arithmetic_exists_lem_630 k r hk₀ hk' hr')
      (hM _ _ r hj' (by linarith) (by linarith) hr').2 (by linarith [deriv_coeff_nat_deg_le_lem_6 c'])) (le_of_eq ?_) ?_
    · simp only [ConvexMeasureNs64.tendstoDef, Nat.cast_succ]
      ring
    · have := mul_le_mul_of_nonneg_left (ConvexMeasureNs64.convex_measure_le_lem_2994 (Δ := s.CoreArithmeticNs2686 n C₀) j.cast_nonneg hj'
        (by linarith) q₁ q₂) σ
      push_cast
      linarith
  obtain ⟨α, hα, hα', H⟩ := ConvexMeasureNs64.convex_measure_exists_lem_160 (by linarith) (by positivity) base step _ le_rfl z hz hzJ
    (hzJ.trans (h_eq_hyp_5212.trans (le_mul_of_one_le_left (by positivity) (by linarith))))
  intro L hL
  obtain ⟨y, hy, hl⟩ := H L hL
  obtain ⟨det_eq_lem_278, fin⟩ := IsTensorLiouvillePropPred10 k _ hk (Nat.cast_nonneg _) (hN _ le_rfl)
  have hw₀ : 0 ≤ ⌊5 * s.t⌋₊ * (1 / k) * √(absDef_16 s.IsConvexMeasureLePred) := by positivity
  refine ⟨y, hy.mono le_rfl ?_, ConvexMeasureNs2124.mono hl (by linarith) fun p hp E hE => ?_⟩
  · push_cast
    linarith [(hM 0 z _ n.cast_nonneg (by linarith) hzJ (hN _ le_rfl)).1]
  · have e := ConvexMeasureNs64.convex_measure_eq_lem_4128 (𝒮 p).T hj ⟨by linarith, hα'⟩ hE.1
    rw [← (𝒮 p).prime_iff_lem_38] at e
    refine (dist_triangle _ _ _).trans ((add_le_add (hp E hE) e.le).trans (le_trans ?_ fin))
    gcongr
    linarith
set_option linter.unusedSectionVars false in
theorem convex_measure_eq_lem_3430 (C₁ : ℝ) (a : ℕ) : ConvexMeasureNs136 d n C₀ C₁ 0 a 0 := by
  filter_upwards [convex_measure_lt_lem_288, convex_measure_eventually_lem_10 0] with s ⟨pos, _⟩ ht 𝒮 z _ _ L _
  refine ⟨0, (IsRat.mvpoly_poly_eq_lem_20 hA).mono (by linarith) (by simp), ConvexMeasureNs2124.core_arithmetic_eq_lem_180 (pos a).le fun p E hE => ?_⟩
  beta_reduce
  rw [(𝒮 p).T.convex_measure_eq_zero_lem_32 E hE.1, ConvexMeasureIncNs.convex_measure_eq_zero_lem_332]
  exact ((convex_measure_eq_lem_1674 p.1 0).2.trans convex_measure_iff_lem_362).trans_le (pos a).le

end PlacedTensorLiouville.MatrixLinearNs370
