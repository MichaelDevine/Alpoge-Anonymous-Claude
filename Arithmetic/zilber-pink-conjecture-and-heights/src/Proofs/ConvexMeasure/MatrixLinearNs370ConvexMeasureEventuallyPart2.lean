module
public import Proofs.ConvexMeasure.MatrixLinearNs370ConvexMeasureNs1472Part6
public import Proofs.ConvexMeasure.MatrixLinearNs370ConvexMeasureEqPart50
import Proofs.ConvexMeasure.ConvexMeasureNs64ConvexMeasureExistsPart2
public import Proofs.ConvexMeasure.ConvexMeasureBoxNsSitesConvexMeasureSites
public import Proofs.ConvexMeasure.ConvexMeasureNs64ConvexMeasureLePart10
public import Proofs.ConvexMeasure.MatrixLinearNs370CoreArithmeticLePart3

@[expose] public section
open Filter Topology MeasureTheory
open scoped NNReal ENNReal BigOperators
noncomputable section
namespace PlacedTensorLiouville.MatrixLinearNs370
variable [Arithmetic2.ConvexMeasureBoxNs.ConvexMeasureSitesNs]
open CoreArithmeticNs3666
variable {A : MatrixLinearNs110} {d : ConvexMeasureNs62 A} {C : ℝ} {n C₀ : ℕ} (hA : IsLogLePred30 d C) (h₀ : 10 ≤ C₀)
include hA h₀
theorem _root_.Arithmetic2.ConvexMeasureBoxNs.convex_measure_eventually_lem_70 (C₁ : ℝ) {κ : ℕ} (hκ : 3 ≤ κ)
    [Arithmetic2.ConvexMeasureBoxNs.AbelianHeightsNs314 (n : ℝ)] [Arithmetic2.ConvexMeasureBoxNs.AbelianHeightsNs314 (C₀ : ℝ)] [Arithmetic2.ConvexMeasureBoxNs.AbelianHeightsNs314 (C₁ : ℝ)] [Arithmetic2.ConvexMeasureBoxNs.AbelianHeightsNs314 (C : ℝ)] (h_le_hyp_2918 : κ + 6 ≤ Arithmetic2.ConvexMeasureBoxNs.ConvexMeasureSitesNs.al) : ∃ C' : ℕ, C' = 219 ∧ (∀ᶠ s : Sc in Arithmetic2.ConvexMeasureBoxNs.val_eq_lem_8, ∀ (𝒮 : Arithmetic2.ConvexMeasureBoxNs.ConvexMeasureNs1988 A n C₀ s) (j : ℕ), j < n →
    ∀ α z ε₁ ε₂ D₁ D₂ : ℝ, 30 * s.CoreArithmeticNs2686 n C₀ ≤ z → z ≤ C₁ * s.J → 1 / 2 ≤ α → α ≤ 1 →
    Arithmetic2.ConvexMeasureBoxNs.IsZmodPropPred26 d 𝒮 (fun p => (𝒮 p).T.PolynomialRingsNs2238 j α) (z / 2 + s.CoreArithmeticNs2686 n C₀) ε₁ D₁ →
    Arithmetic2.ConvexMeasureBoxNs.IsZmodPropPred26 d 𝒮 (fun p => (𝒮 p).T.G j) (z - Real.log (IsLogExpEventuallyPred z)) ε₂ D₂ →
    (Arithmetic2.ConvexMeasureBoxNs.IsCoreArithmeticLePred110 s) κ * (ε₁ + ε₂) ≤ √(absDef_16 (Arithmetic2.ConvexMeasureBoxNs.IsConvexMeasureLePred s)) / (16 * √n * √(Arithmetic2.ConvexMeasureBoxNs.coeff_abs_eq_zero_lem s)) → D₁ ≤ s.J ^ 2 / 2 → D₂ ≤ s.J ^ 2 / 2 →
    Arithmetic2.ConvexMeasureBoxNs.IsZmodPropPred26 d 𝒮 (fun p => (𝒮 p).T.PolynomialRingsNs2238 j (α - 1 / (Arithmetic2.ConvexMeasureBoxNs.IsCoreArithmeticLePred110 s) κ)) z
      (ε₁ + ε₂ + 2 * (Arithmetic2.ConvexMeasureBoxNs.IsConvexMeasureLePred s) * √(absDef_16 (Arithmetic2.ConvexMeasureBoxNs.IsConvexMeasureLePred s)) / (Arithmetic2.ConvexMeasureBoxNs.IsCoreArithmeticLePred110 s) κ + (Arithmetic2.ConvexMeasureBoxNs.coreArithmeticDef_1504 s) (κ + 5))
      (D₁ + D₂ + (Arithmetic2.ConvexMeasureBoxNs.MatrixLinearNs108 s) * Real.log (IsLogExpEventuallyPred z) + s.lam ^ C')) := by
  obtain ⟨C', h_step_hyp_24334, h⟩ := Arithmetic2.ConvexMeasureBoxNs.convex_measure_eventually_lem_2 (n := n) hA h₀ C₁ κ (Arithmetic2.ConvexMeasureBoxNs.convex_measure_le_lem_54 (by intro _ _; omega))
  refine ⟨C', by omega, ?_⟩
  filter_upwards [h,
    Arithmetic2.ConvexMeasureBoxNs.convex_measure_le_lem_4098 (κ := κ) (by omega)] with s h ⟨h₁, _, h₂⟩ 𝒮 j hj using h 𝒮 j ((Arithmetic2.ConvexMeasureBoxNs.IsCoreArithmeticLePred110 s) κ) hj h₁ h₂
omit hA in
theorem _root_.Arithmetic2.ConvexMeasureBoxNs.convex_measure_le_lem_222 {j a c : ℕ} (hj : j ≤ n) (h : Arithmetic2.ConvexMeasureBoxNs.ConvexMeasureNs1472 d n C₀ j (a + 1) c) (hA : IsLogLePred30 d C)
    [Arithmetic2.ConvexMeasureBoxNs.AbelianHeightsNs314 (n : ℝ)] [Arithmetic2.ConvexMeasureBoxNs.AbelianHeightsNs314 (C₀ : ℝ)] (h_le_hyp_2918 : a + 2 ≤ Arithmetic2.ConvexMeasureBoxNs.ConvexMeasureSitesNs.al) : ∀ᶠ s : Sc in Arithmetic2.ConvexMeasureBoxNs.val_eq_lem_8,
    ∀ (𝒮 : Arithmetic2.ConvexMeasureBoxNs.ConvexMeasureNs1988 A n C₀ s) (z : ℝ), s.CoreArithmeticNs2686 n C₀ ≤ z → z ≤ 30 * s.CoreArithmeticNs2686 n C₀ →
    Arithmetic2.ConvexMeasureBoxNs.IsZmodPropPred26 d 𝒮 (fun p => (𝒮 p).T.G j) z ((Arithmetic2.ConvexMeasureBoxNs.coreArithmeticDef_1504 s) a) (s.lam ^ c) := by
  filter_upwards [h,
    Arithmetic2.ConvexMeasureBoxNs.convex_measure_le_lem_14 (n := n) hA h₀,
    Arithmetic2.ConvexMeasureBoxNs.convex_measure_le_lem_3966 n (C₀ := C₀) (by omega),
    Arithmetic2.ConvexMeasureBoxNs.convex_measure_le_lem_2348 n (C₀ := C₀) (by omega),
    Arithmetic2.ConvexMeasureBoxNs.convex_measure_eventually_lem_116 2 0 a (Arithmetic2.ConvexMeasureBoxNs.convex_measure_le_lem_308 (by norm_num)),
    Arithmetic2.ConvexMeasureBoxNs.convex_measure_le_lem_2824 1 (a + 1) (Arithmetic2.ConvexMeasureBoxNs.convex_measure_le_lem_308 (by norm_num)) (Arithmetic2.ConvexMeasureBoxNs.convex_measure_le_lem_54 (by intro _ _; omega)),
    Arithmetic2.ConvexMeasureBoxNs.convex_measure_lt_lem_288,
    Arithmetic2.ConvexMeasureBoxNs.convex_measure_eventually_lem_10 1 (Arithmetic2.ConvexMeasureBoxNs.convex_measure_le_lem_308 (by norm_num)),
    Arithmetic2.ConvexMeasureBoxNs.convex_measure_eventually_lem_42 1 (Arithmetic2.ConvexMeasureBoxNs.convex_measure_le_lem_308 (by norm_num))]
    with s h matrix_linear_mem_lem_1702 submoduleDef_50 ⟨hΔ, _, hbase⟩ matrix_linear_eq_lem_4016 hti ⟨pos, _⟩ ht matrix_eq_zero_lem_168 𝒮 z hz hz'
  clear h_le_hyp_2918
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
theorem _root_.Arithmetic2.ConvexMeasureBoxNs.matrix_linear_eq_lem_13162 (C₁ : ℝ) {j : ℕ} (hj : j < n) (a' : ℕ)
    [Arithmetic2.ConvexMeasureBoxNs.AbelianHeightsNs314 (n : ℝ)] [Arithmetic2.ConvexMeasureBoxNs.AbelianHeightsNs314 (C₀ : ℝ)] [Arithmetic2.ConvexMeasureBoxNs.AbelianHeightsNs314 (C₁ : ℝ)] [Arithmetic2.ConvexMeasureBoxNs.AbelianHeightsNs314 (C : ℝ)] (h_le_hyp_2918 : a' + 10 ≤ Arithmetic2.ConvexMeasureBoxNs.ConvexMeasureSitesNs.al) : ∃ a : ℕ, a = a' + 9 ∧ (∀ c : ℕ, c + 225 ≤ Arithmetic2.ConvexMeasureBoxNs.ConvexMeasureSitesNs.be → ∃ C' : ℕ, C' = c + 224 ∧ (
    Arithmetic2.ConvexMeasureBoxNs.ConvexMeasureNs1472 d n C₀ (j + 1) a c → Arithmetic2.ConvexMeasureBoxNs.ConvexMeasureNs136 d n C₀ C₁ j a c → Arithmetic2.ConvexMeasureBoxNs.ConvexMeasureNs136 d n C₀ C₁ (j + 1) a' C')) := by
  refine ⟨a' + 3 + 6, by omega, fun c h_le_hyp_4588 => ?_⟩
  obtain ⟨c', h_step_hyp_24334, h_step_hyp_4156⟩ := Arithmetic2.ConvexMeasureBoxNs.convex_measure_eventually_lem_70 (n := n) hA h₀ C₁ (κ := a' + 3) (by omega) (Arithmetic2.ConvexMeasureBoxNs.convex_measure_le_lem_54 (by intro _ _; omega))
  obtain ⟨M, h_step_hyp_6592, hM⟩ := Arithmetic2.ConvexMeasureBoxNs.convex_measure_eventually_lem_80 n h₀ C₁ c c' (Arithmetic2.ConvexMeasureBoxNs.convex_measure_le_lem_54 (by intro _ _; omega))
  refine ⟨M + 1, by omega, fun val_fld_2864 hT => ?_⟩
  filter_upwards [h_step_hyp_4156,
    hM,
    hT,
    Arithmetic2.ConvexMeasureBoxNs.convex_measure_le_lem_222 (n := n) h₀ hj val_fld_2864 hA (Arithmetic2.ConvexMeasureBoxNs.convex_measure_le_lem_54 (by intro _ _; omega)),
    Arithmetic2.ConvexMeasureBoxNs.convex_measure_le_lem_940 C₁,
    Arithmetic2.ConvexMeasureBoxNs.convex_measure_le_lem_4098 (κ := a' + 3) (by omega),
    Arithmetic2.ConvexMeasureBoxNs.convex_measure_le_lem_1844 (n := n) (Nat.zero_lt_of_lt hj) (a' + 3),
    Arithmetic2.ConvexMeasureBoxNs.convex_measure_le_lem_998 a',
    Arithmetic2.ConvexMeasureBoxNs.convex_measure_le_lem_2676,
    Arithmetic2.ConvexMeasureBoxNs.convex_measure_le_lem_3912,
    Arithmetic2.ConvexMeasureBoxNs.convex_measure_lt_lem_288,
    Arithmetic2.ConvexMeasureBoxNs.convex_measure_le_lem_2348 n (C₀ := C₀) (by omega),
    Arithmetic2.ConvexMeasureBoxNs.convex_measure_le_lem_2518]
    with s h_step_hyp_4156 ⟨hB, hM⟩ hT hbase h_eq_hyp_5212 ⟨_, hk, hk'⟩ core_arithmetic_exists_lem_630 IsTensorLiouvillePropPred10 ⟨σ, _⟩ hw ⟨pos, _⟩ ⟨hΔ, _⟩ ⟨ht, core_arithmetic_prop_lem_1342, _⟩ 𝒮 z hz hzJ
  clear h_le_hyp_2918 h_le_hyp_4588 h_step_hyp_24334 h_step_hyp_6592
  change 0 ≤ (Arithmetic2.ConvexMeasureBoxNs.MatrixLinearNs108 s) at σ
  change (Arithmetic2.ConvexMeasureBoxNs.coeff_abs_eq_zero_lem s) ^ (a' + 3) ≤ (Arithmetic2.ConvexMeasureBoxNs.IsCoreArithmeticLePred110 s) (a' + 3) at hk
  change ((Arithmetic2.ConvexMeasureBoxNs.IsCoreArithmeticLePred110 s) (a' + 3) : ℝ) ≤ _ at hk'
  set k : ℝ := ((Arithmetic2.ConvexMeasureBoxNs.IsCoreArithmeticLePred110 s) (a' + 3) : ℝ)
  have hk₀ : 0 < k := lt_of_lt_of_le (by positivity) hk
  have hj' : (j : ℝ) + 1 ≤ n := by exact_mod_cast hj
  have hN : ∀ r ≤ ⌊5 * (Arithmetic2.ConvexMeasureBoxNs.coeff_abs_eq_zero_lem s)⌋₊, (r : ℝ) ≤ 5 * (Arithmetic2.ConvexMeasureBoxNs.coeff_abs_eq_zero_lem s) := fun r hr =>
    (Nat.cast_le.2 hr).trans (Nat.floor_le (by linarith))
  have deriv_coeff_nat_deg_le_lem_6 : ∀ m, 0 ≤ s.lam ^ m := fun m => pow_nonneg (by linarith) m
  have hn : 0 ≤ (Arithmetic2.ConvexMeasureBoxNs.MatrixLinearNs108 s) * (n * (s.CoreArithmeticNs2686 n C₀ + 1)) := mul_nonneg σ (mul_nonneg n.cast_nonneg (by linarith))
  have unit : 0 ≤ (Arithmetic2.ConvexMeasureBoxNs.coreArithmeticDef_1504 s) (a' + 3 + 6) + 2 * (Arithmetic2.ConvexMeasureBoxNs.IsConvexMeasureLePred s) * √(absDef_16 (Arithmetic2.ConvexMeasureBoxNs.IsConvexMeasureLePred s)) / k + (Arithmetic2.ConvexMeasureBoxNs.coreArithmeticDef_1504 s) (a' + 3 + 5) := by
    have := hw.pos
    have := pos (a' + 3 + 6)
    have := pos (a' + 3 + 5)
    positivity
  let P : ℕ → ℝ → ℝ → Prop := fun r α z => Arithmetic2.ConvexMeasureBoxNs.IsZmodPropPred26 d 𝒮 (fun p => (𝒮 p).T.PolynomialRingsNs2238 j α) z (Arithmetic2.ConvexMeasureBoxNs.tendstoDef s (a' + 3) k r)
    ((Arithmetic2.ConvexMeasureBoxNs.MatrixLinearNs108 s) * (j + 1) * z + (r + 1) * s.lam ^ M)
  have base : ∀ r z, 10 * s.CoreArithmeticNs2686 n C₀ ≤ z → z ≤ 30 * s.CoreArithmeticNs2686 n C₀ → P r 1 z := fun r z h₁ h₂ => by
    simp only [P, ConvexMeasureNs64.convex_measure_lt_lem_374]
    refine Arithmetic2.ConvexMeasureBoxNs.convex_measure_prop_lem_1076 (hbase 𝒮 z (by linarith) h₂) (le_add_of_nonneg_right (by positivity)) ?_
    have : 0 ≤ (Arithmetic2.ConvexMeasureBoxNs.MatrixLinearNs108 s) * (j + 1) * z := mul_nonneg (by positivity) (by linarith)
    linarith [deriv_coeff_nat_deg_le_lem_6 c', mul_nonneg r.cast_nonneg (deriv_coeff_nat_deg_le_lem_6 M)]
  have step : ∀ r < ⌊5 * (Arithmetic2.ConvexMeasureBoxNs.coeff_abs_eq_zero_lem s)⌋₊, ∀ α z, 30 * s.CoreArithmeticNs2686 n C₀ ≤ z → z ≤ C₁ * s.J → 1 - r * (1 / k) ≤ α → α ≤ 1 →
      P r α (z / 2 + s.CoreArithmeticNs2686 n C₀) → P (r + 1) (α - 1 / k) z := fun r hr α z h₁ h₂ a₁ a₂ H => by
    have hr' := hN r hr.le
    obtain ⟨-, q₁, q₂⟩ := ConvexMeasureNs64.log_le_lem_674 (show 0 ≤ z by linarith)
    have q₀ : 0 ≤ Real.log (IsLogExpEventuallyPred z) := Real.log_natCast_nonneg _
    have det_eq_lem_278 := (IsTensorLiouvillePropPred10 k r hk r.cast_nonneg hr').1
    have h_le_hyp_440 := (hM j (z - Real.log (IsLogExpEventuallyPred z)) 0 (by linarith) (by linarith) (by linarith) (by linarith)).2
    refine Arithmetic2.ConvexMeasureBoxNs.convex_measure_prop_lem_1076 (h_step_hyp_4156 𝒮 j hj α z _ _ _ _ h₁ h₂ (by linarith) a₂ H
      (hT 𝒮 _ (by linarith) (by linarith)) (core_arithmetic_exists_lem_630 k r hk₀ hk' hr')
      (hM _ _ r hj' (by linarith) (by linarith) hr').2 (by linarith [deriv_coeff_nat_deg_le_lem_6 c'])) (le_of_eq ?_) ?_
    · simp only [Arithmetic2.ConvexMeasureBoxNs.tendstoDef, Nat.cast_succ]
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
  have hw₀ : 0 ≤ ⌊5 * (Arithmetic2.ConvexMeasureBoxNs.coeff_abs_eq_zero_lem s)⌋₊ * (1 / k) * √(absDef_16 (Arithmetic2.ConvexMeasureBoxNs.IsConvexMeasureLePred s)) := by positivity
  refine ⟨y, hy.mono le_rfl ?_, ConvexMeasureNs2124.mono hl (by linarith) fun p hp E hE => ?_⟩
  · push_cast
    linarith [(hM 0 z _ n.cast_nonneg (by linarith) hzJ (hN _ le_rfl)).1]
  · have e := ConvexMeasureNs64.convex_measure_eq_lem_4128 (𝒮 p).T hj ⟨by linarith, hα'⟩ hE.1
    rw [← (𝒮 p).prime_iff_lem_38] at e
    refine (dist_triangle _ _ _).trans ((add_le_add (hp E hE) e.le).trans (le_trans ?_ fin))
    gcongr
    linarith
set_option linter.unusedSectionVars false in
theorem _root_.Arithmetic2.ConvexMeasureBoxNs.convex_measure_eq_lem_3430 (C₁ : ℝ) (a : ℕ) : Arithmetic2.ConvexMeasureBoxNs.ConvexMeasureNs136 d n C₀ C₁ 0 a 0 := by
  filter_upwards [Arithmetic2.ConvexMeasureBoxNs.convex_measure_lt_lem_288,
    Arithmetic2.ConvexMeasureBoxNs.convex_measure_eventually_lem_10 0 (Arithmetic2.ConvexMeasureBoxNs.convex_measure_le_lem_308 (by norm_num))] with s ⟨pos, _⟩ ht 𝒮 z _ _ L _
  refine ⟨0, (IsRat.mvpoly_poly_eq_lem_20 hA).mono (by linarith) (by simp), ConvexMeasureNs2124.core_arithmetic_eq_lem_180 (pos a).le fun p E hE => ?_⟩
  beta_reduce
  rw [(𝒮 p).T.convex_measure_eq_zero_lem_32 E hE.1, ConvexMeasureIncNs.convex_measure_eq_zero_lem_332]
  exact ((convex_measure_eq_lem_1674 p.1 0).2.trans convex_measure_iff_lem_362).trans_le (pos a).le
end PlacedTensorLiouville.MatrixLinearNs370
