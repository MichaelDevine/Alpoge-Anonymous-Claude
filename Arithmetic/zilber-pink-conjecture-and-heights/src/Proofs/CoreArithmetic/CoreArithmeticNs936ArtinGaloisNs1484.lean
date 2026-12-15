import Proofs.MatrixLinear.MatrixLinearNs1842WittSubspaceNs680

set_option autoImplicit false

noncomputable section

namespace OptimalSubvarieties.CombinatoricsGraphGenNs.CoreArithmeticNs936

open Filter Topology

variable {A : Type} [AddCommGroup A] [Module ℚ A]

def ArtinGaloisNs1484 (f : A → ℝ) (x y : A) : ℝ := (f (x + y) - f (x - y)) / 4

theorem core_arithmetic_eq_zero_lem_392 (f : A → ℝ) (hf : ∀ x y, f (x + y) + f (x - y) = 2 * f x + 2 * f y) :
    f 0 = 0 ∧ ∀ y, f (-y) = f y := by
  have h0 : f 0 = 0 := by
    have := hf 0 0
    rw [add_zero, sub_zero] at this
    linarith
  refine ⟨h0, fun y => ?_⟩
  have := hf 0 y
  rw [zero_add, zero_sub] at this
  linarith

theorem core_arithmetic_eq_lem_23100 (f : A → ℝ) (hf : ∀ x y, f (x + y) + f (x - y) = 2 * f x + 2 * f y) (u v y : A) :
    ArtinGaloisNs1484 f (u + v) y = ArtinGaloisNs1484 f u y + ArtinGaloisNs1484 f v y := by
  obtain ⟨h0, hneg⟩ := core_arithmetic_eq_zero_lem_392 f hf
  obtain ⟨x, x', hu, core_arithmetic_eq_lem_15176⟩ : ∃ x x' : A, x + x' = u ∧ x - x' = v :=
    ⟨(1 / 2 : ℚ) • (u + v), (1 / 2 : ℚ) • (u - v), by module, by module⟩
  subst hu core_arithmetic_eq_lem_15176
  have e0 : x + x' + (x - x') = x + x := by abel
  rw [e0]
  have linear_recurrence_eq_lem_486 : f (x + x' + y) + f (x - x' + y) = 2 * f (x + y) + 2 * f x' := by
    have := hf (x + y) x'
    rwa [show x + y + x' = x + x' + y by abel, show x + y - x' = x - x' + y by abel] at this
  have linear_recurrence_eq_lem_500 : f (x + x' - y) + f (x - x' - y) = 2 * f (x - y) + 2 * f x' := by
    have := hf (x - y) x'
    rwa [show x - y + x' = x + x' - y by abel, show x - y - x' = x - x' - y by abel] at this
  have linear_recurrence_eq_lem_320 : f (x + x + y) + f y = 2 * f (x + y) + 2 * f x := by
    have := hf (x + y) x
    rwa [show x + y + x = x + x + y by abel, show x + y - x = y by abel] at this
  have linear_recurrence_eq_lem_844 : f (x + x - y) + f (-y) = 2 * f (x - y) + 2 * f x := by
    have := hf (x - y) x
    rwa [show x - y + x = x + x - y by abel, show x - y - x = -y by abel] at this
  rw [hneg] at linear_recurrence_eq_lem_844
  unfold ArtinGaloisNs1484
  linarith

theorem core_arithmetic_eq_lem_17378 (f : A → ℝ) (hf : ∀ x y, f (x + y) + f (x - y) = 2 * f x + 2 * f y) (x : A) :
    ArtinGaloisNs1484 f x x = f x := by
  obtain ⟨h0, -⟩ := core_arithmetic_eq_zero_lem_392 f hf
  have := hf x x
  rw [sub_self, h0] at this
  unfold ArtinGaloisNs1484
  rw [sub_self, h0]
  linarith

theorem matrix_linear_eq_lem_3008 (f : A → ℝ) (hf : ∀ x y, f (x + y) + f (x - y) = 2 * f x + 2 * f y) (x y : A) :
    ArtinGaloisNs1484 f x y = ArtinGaloisNs1484 f y x := by
  obtain ⟨-, hneg⟩ := core_arithmetic_eq_zero_lem_392 f hf
  unfold ArtinGaloisNs1484
  rw [add_comm y x, show y - x = -(x - y) by abel, hneg]

def IsCoreArithmeticEqPred2210 (f : A → ℝ) (hf : ∀ x y, f (x + y) + f (x - y) = 2 * f x + 2 * f y) (y : A) : A →+ ℝ :=
  AddMonoidHom.mk' (fun u => ArtinGaloisNs1484 f u y) (fun u v => core_arithmetic_eq_lem_23100 f hf u v y)

def IsCoreArithmeticEqPred2670 (f : A → ℝ) (hf : ∀ x y, f (x + y) + f (x - y) = 2 * f x + 2 * f y) : A →ₗ[ℚ] A →ₗ[ℚ] ℝ :=
  LinearMap.mk₂ ℚ (ArtinGaloisNs1484 f) (fun u v y => core_arithmetic_eq_lem_23100 f hf u v y)
    (fun c u y => map_rat_smul (IsCoreArithmeticEqPred2210 f hf y) c u)
    (fun u y z => by rw [matrix_linear_eq_lem_3008 f hf, core_arithmetic_eq_lem_23100 f hf, matrix_linear_eq_lem_3008 f hf y, matrix_linear_eq_lem_3008 f hf z])
    (fun c u y => by
      rw [matrix_linear_eq_lem_3008 f hf, matrix_linear_eq_lem_3008 f hf u]
      exact map_rat_smul (IsCoreArithmeticEqPred2210 f hf u) c y)

theorem core_arithmetic_eq_lem_23056 (f : A → ℝ) (hf : ∀ x y, f (x + y) + f (x - y) = 2 * f x + 2 * f y) (x y : A) :
    IsCoreArithmeticEqPred2670 f hf x y = ArtinGaloisNs1484 f x y := rfl

end OptimalSubvarieties.CombinatoricsGraphGenNs.CoreArithmeticNs936

namespace OptimalSubvarieties.CombinatoricsGraphGenNs

open Filter Topology OptimalSubvarieties.CombinatoricsGraphGenNs.CoreArithmeticNs936

theorem core_arithmetic_le_lem_3190 : OptimalSubvarieties.MatrixLinearNs1842.ArtinGaloisNs32 := by
  intro A _ _ h C hpos hC
  have val_fld_5594 : 2 * h 0 ≤ C := by
    have h_step_hyp_49946 := hC 0 0
    rw [add_zero, sub_zero] at h_step_hyp_49946
    have := (abs_le.mp h_step_hyp_49946).1
    linarith
  have h_le_hyp_12218 : 0 ≤ C := by linarith [hpos 0]
  have h_step_hyp_4156 : ∀ x, |h (x + x) - 4 * h x| ≤ 3 * C / 2 := by
    intro x
    have h1 := hC x x
    rw [sub_self] at h1
    obtain ⟨a1, a2⟩ := abs_le.mp h1
    have := hpos 0
    exact abs_le.mpr ⟨by linarith, by linarith⟩
  let g : ℕ → A → ℝ := fun n x => h ((2 ^ n : ℕ) • x) / 4 ^ n
  have hX : ∀ (n : ℕ) (x : A), (2 ^ (n + 1) : ℕ) • x = (2 ^ n : ℕ) • x + (2 ^ n : ℕ) • x := by
    intro n x
    rw [pow_succ, mul_two, add_nsmul]
  have core_arithmetic_exists_lem_630 : ∀ x n, dist (g n x) (g (n + 1) x) ≤ 3 * C / 8 * (1 / 4) ^ n := by
    intro x n
    have e : g n x - g (n + 1) x = -(h ((2 ^ n : ℕ) • x + (2 ^ n : ℕ) • x) - 4 * h ((2 ^ n : ℕ) • x)) / 4 ^ (n + 1) := by
      simp only [g]
      rw [hX, pow_succ]
      field_simp
      ring
    rw [Real.dist_eq, e, abs_div, abs_neg, abs_of_pos (by positivity : (0 : ℝ) < 4 ^ (n + 1))]
    have := h_step_hyp_4156 ((2 ^ n : ℕ) • x)
    rw [div_le_iff₀ (by positivity)]
    have e2 : 3 * C / 8 * (1 / 4 : ℝ) ^ n * 4 ^ (n + 1) = 3 * C / 2 := by
      rw [pow_succ, one_div, inv_pow]
      field_simp
      ring
    rw [e2]
    exact this
  have hcs : ∀ x, CauchySeq (fun n => g n x) := fun x =>
    cauchySeq_of_le_geometric (1 / 4) (3 * C / 8) (by norm_num) (core_arithmetic_exists_lem_630 x)
  let f : A → ℝ := fun x => limUnder atTop (fun n => g n x)
  have ht : ∀ x, Tendsto (fun n => g n x) atTop (𝓝 (f x)) := fun x => (hcs x).tendsto_limUnder
  have hnn : ∀ x, 0 ≤ f x := fun x =>
    ge_of_tendsto' (ht x) (fun n => div_nonneg (hpos _) (by positivity))
  have h_eq_hyp_3334 : ∀ x, |f x - h x| ≤ C := by
    intro x
    have := dist_le_of_le_geometric_of_tendsto₀ (1 / 4) (3 * C / 8) (by norm_num) (core_arithmetic_exists_lem_630 x) (ht x)
    have matrixLinearDef_936 : g 0 x = h x := by simp [g]
    rw [matrixLinearDef_936, Real.dist_eq, abs_sub_comm] at this
    have matrix_linear_eq_lem_9940 : 3 * C / 8 / (1 - 1 / 4 : ℝ) = C / 2 := by ring
    rw [matrix_linear_eq_lem_9940] at this
    linarith
  have coreArithmeticDef_1500 : ∀ x y, f (x + y) + f (x - y) = 2 * f x + 2 * f y := by
    intro x y
    have IsMatrixLinearExistsPred212 : Tendsto (fun n => g n (x + y) + g n (x - y) - 2 * g n x - 2 * g n y) atTop
        (𝓝 (f (x + y) + f (x - y) - 2 * f x - 2 * f y)) :=
      ((((ht _).add (ht _)).sub ((ht x).const_mul 2)).sub ((ht y).const_mul 2))
    have t0 : Tendsto (fun n : ℕ => C * (1 / 4 : ℝ) ^ n) atTop (𝓝 0) := by
      have := (tendsto_pow_atTop_nhds_zero_of_lt_one (by norm_num : (0 : ℝ) ≤ 1 / 4)
        (by norm_num : (1 / 4 : ℝ) < 1)).const_mul C
      rwa [mul_zero] at this
    have MatrixLinearSizeNs : Tendsto (fun n => g n (x + y) + g n (x - y) - 2 * g n x - 2 * g n y) atTop (𝓝 0) := by
      refine squeeze_zero_norm (fun n => ?_) t0
      have e : g n (x + y) + g n (x - y) - 2 * g n x - 2 * g n y =
          (h ((2 ^ n : ℕ) • x + (2 ^ n : ℕ) • y) + h ((2 ^ n : ℕ) • x - (2 ^ n : ℕ) • y)
            - 2 * h ((2 ^ n : ℕ) • x) - 2 * h ((2 ^ n : ℕ) • y)) / 4 ^ n := by
        simp only [g]
        rw [smul_add, smul_sub]
        field_simp
      rw [Real.norm_eq_abs, e, abs_div, abs_of_pos (by positivity : (0 : ℝ) < 4 ^ n),
        div_le_iff₀ (by positivity)]
      have e2 : C * (1 / 4 : ℝ) ^ n * 4 ^ n = C := by
        rw [one_div, inv_pow]
        field_simp
      rw [e2]
      exact hC _ _
    have := tendsto_nhds_unique IsMatrixLinearExistsPred212 MatrixLinearSizeNs
    linarith
  refine ⟨IsCoreArithmeticEqPred2670 f coreArithmeticDef_1500, fun x y => ?_, fun x => ?_⟩
  · rw [core_arithmetic_eq_lem_23056, core_arithmetic_eq_lem_23056, matrix_linear_eq_lem_3008 f coreArithmeticDef_1500]
  · rw [core_arithmetic_eq_lem_23056, core_arithmetic_eq_lem_17378 f coreArithmeticDef_1500]
    exact ⟨hnn x, h_eq_hyp_3334 x⟩

end OptimalSubvarieties.CombinatoricsGraphGenNs

end
