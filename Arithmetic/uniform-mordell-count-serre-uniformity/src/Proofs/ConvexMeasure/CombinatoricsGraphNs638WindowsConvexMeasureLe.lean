module

public import Proofs.ConvexMeasure.HeightsPrimeExistsPred2

@[expose] public section

open MeasureTheory
open scoped NNReal BigOperators
noncomputable section

namespace PlacedTensorLiouville.Heights.CombinatoricsGraphNs638
open CoreArithmeticNs3666 MatrixLinearNs370

section Windows
variable {η x : ℝ}

theorem convex_measure_le_lem_4258 (hη : η < 1 / 4) (hx : 0 < x) : 0 < lo η x := mul_pos hx (by linarith)

theorem convex_measure_le_lem_3348 (hη : 0 < η) (hx : 0 < x) : lo η x ≤ polynomial_rings_prop_lem_12 η x := mul_le_mul_of_nonneg_left (by linarith) hx.le

theorem log_exp_le_lem_174 (hη : 0 < η) (val_fld_128 : η < 1 / 4) : 0 ≤ absDef_16 η :=
  Real.log_nonneg ((one_le_div (by linarith)).2 (by linarith))

theorem exp_le_lem_554 (hη : 0 < η) (val_fld_128 : η < 1 / 4) : Real.exp (absDef_16 η) ≤ 1 + η := by
  rw [absDef_16, Real.exp_log (div_pos (by linarith) (by linarith)), div_le_iff₀ (by linarith)]
  nlinarith

theorem convex_measure_le_lem_4110 (hη : 0 < η) (val_fld_128 : η < 1 / 4) : absDef_16 η ≤ 1 := by
  linarith [Real.add_one_le_exp (absDef_16 η), exp_le_lem_554 hη val_fld_128]

theorem convex_measure_le_lem_1408 (hη : 0 < η) (val_fld_128 : η < 1 / 4) (hx : 0 < x) :
    polynomial_rings_prop_lem_12 η x - lo η x ≤ (1 + η) * lo η x * absDef_16 η := by
  have hl := convex_measure_le_lem_4258 val_fld_128 hx
  have hw := log_exp_le_lem_174 hη val_fld_128
  have ratio : polynomial_rings_prop_lem_12 η x = lo η x * Real.exp (absDef_16 η) := by
    rw [absDef_16, Real.exp_log (div_pos (by linarith) (by linarith)), lo, polynomial_rings_prop_lem_12, mul_assoc,
      mul_div_cancel₀ _ (by linarith)]
  have conv : Real.exp (absDef_16 η) - 1 ≤ Real.exp (absDef_16 η) * absDef_16 η := by
    have h := mul_le_mul_of_nonneg_left (Real.add_one_le_exp (-absDef_16 η)) (Real.exp_pos (absDef_16 η)).le
    rw [← Real.exp_add, add_neg_cancel, Real.exp_zero] at h
    linarith
  have := mul_le_mul_of_nonneg_right (exp_le_lem_554 hη val_fld_128) hw
  rw [ratio]
  nlinarith
end Windows

theorem integral_le_of_integrable_lem_12 {L : Type*} [CoreArithmeticExtendNs4 L] (x : FilteredRingGrading L) (A : ℝ≥0)
    (int : Integrable (fun t : ℝ => t ^ (2 * 2)) x.schemes_curves_eq_lem_2) :
    (A * dist x (x.convex_measure_le_lem_8 A)) ^ 2 ≤ ∫ t, t ^ (2 * 2) ∂x.schemes_curves_eq_lem_2 := by
  rw [mul_pow, FilteredRingGrading.measurable_abs_integral_le_lem_2, ← integral_const_mul]
  refine integral_mono_of_nonneg (ae_of_all _ fun t => by positivity) int (ae_of_all _ fun t => ?_)
  have hA : (0 : ℝ) ≤ A := A.2
  have h : A * max (|t| - A) 0 ≤ t ^ 2 := by
    rw [← sq_abs]
    rcases le_total (|t| - A) 0 with h | h
    · rw [max_eq_right h, mul_zero]
      positivity
    · rw [max_eq_left h]
      nlinarith [abs_nonneg t]
  have h0 : 0 ≤ A * max (|t| - A) 0 := by positivity
  dsimp only
  rw [← mul_pow, pow_mul]
  exact pow_le_pow_left₀ h0 h 2

variable {n : ℕ} {η : ℝ} {Λ : Finset ℝ} {σ : Type}

def MatrixLinearNs2798 (η : ℝ) (Λ : Finset ℝ) (a : σ × Fin n → ℝ≥0) (q : σ × Λ × Fin n) : ℝ≥0 :=
  a (q.1, q.2.2) * (lo η q.2.1).toNNReal

theorem convex_measure_eq_lem_1654 (a b : σ × Fin n → ℝ≥0) : MatrixLinearNs2798 η Λ (a + b) = MatrixLinearNs2798 η Λ a + MatrixLinearNs2798 η Λ b :=
  funext fun _ => add_mul _ _ _

theorem convex_measure_eq_lem_1178 (t : ℝ≥0) (a : σ × Fin n → ℝ≥0) : MatrixLinearNs2798 η Λ (t • a) = t • MatrixLinearNs2798 η Λ a :=
  funext fun _ => mul_assoc _ _ _

theorem convex_measure_eq_lem_3064 (a : σ × Fin n → ℝ≥0) (α : σ) (l : Λ) (m : ℕ) :
    core_arithmetic_eq_of_matrix_lem_476 (fun j => MatrixLinearNs2798 η Λ a (α, l, j)) m = core_arithmetic_eq_of_matrix_lem_476 (fun j => a (α, j)) m * (lo η l).toNNReal := by
  simp only [core_arithmetic_eq_of_matrix_lem_476, MatrixLinearNs2798, Finset.sum_mul, ite_mul, zero_mul]

theorem sum_le_lem_178 (hη : η < 1 / 4) (hl : ∀ x ∈ Λ, 0 < x) (l : Λ) : ((lo η l).toNNReal : ℝ) = lo η l :=
  Real.coe_toNNReal _ (convex_measure_le_lem_4258 hη (hl l l.2)).le

theorem sum_le_lem_918 {l : ℝ≥0} (hη : 0 < η) (hl : ∀ x ∈ Λ, 0 < x ∧ polynomial_rings_prop_lem_12 η x ≤ l) (a : σ × Fin n → ℝ≥0) (α : σ)
    (x : Λ) : ∑ j, MatrixLinearNs2798 η Λ a (α, x, j) ≤ l * ∑ j, a (α, j) := by
  have : (lo η x).toNNReal ≤ l := Real.toNNReal_le_iff_le_coe.2 ((convex_measure_le_lem_3348 hη (hl x x.2).1).trans (hl x x.2).2)
  simp only [MatrixLinearNs2798, ← Finset.sum_mul]
  rw [mul_comm]
  exact mul_le_mul_left this _

theorem sum_mem_lem_1312 [Fintype σ] [DecidableEq σ] (hη : η < 1 / 4) (hl : ∀ x ∈ Λ, 0 < x) (a b : σ × Fin n → ℝ≥0) :
    ∑ α, ∑ l : Λ, ∑ j : Fin n, ∑ j' : Fin n,
      (MatrixLinearNs2798 η Λ a (α, l, j) * MatrixLinearNs2798 η Λ b (α, l, j') : ℝ) * (min (j : ℕ) j' + 1) * absDef_16 η =
    ∑ x, ∑ y, (a x : ℝ) * matrixMatrixDef_4 σ n (∑ x ∈ Λ, lo η x ^ 2 * absDef_16 η) x y * b y := by
  simp only [Fintype.sum_prod_type, matrixMatrixDef_4, mul_ite, ite_mul, mul_zero, zero_mul]
  refine Finset.sum_congr rfl fun α _ => ?_
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun j _ => ?_
  rw [Finset.sum_comm, Finset.sum_comm (s := Finset.univ (α := σ))]
  refine Finset.sum_congr rfl fun j' _ => ?_
  rw [Finset.sum_ite_eq, ite_eq_left (Finset.mem_univ _), ← Finset.sum_coe_sort Λ, Finset.mul_sum, Finset.mul_sum,
    Finset.sum_mul]
  refine Finset.sum_congr rfl fun l _ => ?_
  simp only [MatrixLinearNs2798, NNReal.coe_mul, sum_le_lem_178 hη hl]
  ring

theorem sum_mem_lem_190 (hη : η < 1 / 4) (hl : ∀ x ∈ Λ, 0 < x) (a : Unit × Fin n → ℝ≥0) :
    ∑ l : Λ, ∑ j : Fin n, (MatrixLinearNs2798 η Λ a ((), l, j) : ℝ) * (j + 1) * absDef_16 η =
      mass_2 n (∑ x ∈ Λ, lo η x * absDef_16 η) fun j => a ((), j) := by
  rw [Finset.sum_comm, mass_2]
  refine Finset.sum_congr rfl fun j _ => ?_
  rw [← Finset.sum_coe_sort Λ, Finset.mul_sum]
  refine Finset.sum_congr rfl fun l _ => ?_
  simp only [MatrixLinearNs2798, NNReal.coe_mul, sum_le_lem_178 hη hl]
  ring

variable {p : ℕ} [Fact p.Prime] [NeZero p] {W : MatrixLinearNs370.primeZmodDef_40 p}

theorem convex_measure_eq_of_zmod_lem_128 [Fintype σ] (𝒥 : MatrixLinearNs370.ConvexMeasureNs280 W n η Λ) (E : σ → towerBound → ZMod (p ^ n)) (a : σ × Fin n → ℝ≥0) :
    absDef_114 𝒥 E a = 𝒥.comb E (MatrixLinearNs2798 η Λ a) := rfl

theorem convex_measure_prop_lem_1608 (𝒥 : MatrixLinearNs370.ConvexMeasureNs280 W n η Λ) (l : ℝ≥0) (hη : 0 < η ∧ η < 1 / 4) (hl : ∀ x ∈ Λ, 0 < x ∧ polynomial_rings_prop_lem_12 η x ≤ l) :
    ZmodZmodStruct (absDef_114 𝒥) (∑ x ∈ Λ, lo η x ^ 2 * absDef_16 η) (∑ x ∈ Λ, lo η x * absDef_16 η) l where
  add E a b hE := by rw [convex_measure_eq_of_zmod_lem_128, convex_measure_eq_lem_1654, 𝒥.combinatorics_graph_eq_lem_6112 E _ _ hE]; rfl
  smul E t a hE := by rw [convex_measure_eq_of_zmod_lem_128, convex_measure_eq_lem_1178, 𝒥.convex_measure_eq_of_zmod_lem_578 E _ _ hE]; rfl
  gram E a b hE := (𝒥.gram E _ _ hE).trans (sum_mem_lem_1312 hη.2 (fun x hx => (hl x hx).1) a b)
  sub E i a hE h := 𝒥.sub E i _ hE fun q hq => by rw [h (q.1, q.2.2) hq, zero_mul]
  zmod_eq_lem_226 E a g hE := 𝒥.zmod_eq_lem_226 E _ g hE
  wittSubspaceDef_454 E a α γ β χ coeff_ne_zero_of_val_lem hβ hE h := by
    obtain ⟨β, rfl⟩ := hβ
    have := 𝒥.wittSubspaceDef_454 E (MatrixLinearNs2798 η Λ a) α γ β χ 0 coeff_ne_zero_of_val_lem hE fun x m => by
      have := mul_le_mul_left (h m) (lo η x).toNNReal
      rwa [← convex_measure_eq_lem_3064, ← convex_measure_eq_lem_3064] at this
    simpa [convex_measure_eq_of_zmod_lem_128] using this
  zmod_fld_2 E Z f a hE IsConvexMeasureExistsPred82 h := 𝒥.zmod_fld_2 E Z f _ l hE IsConvexMeasureExistsPred82 fun x =>
    (sum_le_lem_918 hη.1 hl a () x).trans (mul_le_of_le_one_right' h)
  mod E E' a hE h_exp_le_hyp_114 := 𝒥.coprime_prod_exists_lem E E' (MatrixLinearNs2798 η Λ a) _ hE h_exp_le_hyp_114 (sum_le_lem_918 hη.1 hl a ())
  zmod_fld E Z a hE IsConvexMeasureExistsPred82 := by
    rw [convexMeasureDef_462, one_smul]
    exact (𝒥.zmod_fld_4 E Z _ hE IsConvexMeasureExistsPred82).trans (sum_mem_lem_190 hη.2 (fun x hx => (hl x hx).1) a)
  matrix_linear_mem_lem_128 E a hE := 𝒥.matrix_linear_mem_lem_128 E _ hE
  prod E Z a b y y' hE IsConvexMeasureExistsPred82 hy hy' := 𝒥.prod E Z _ _ y y' hE IsConvexMeasureExistsPred82 hy hy'
  mean E a hE := 𝒥.mean E _ hE
  tail E a A hE := by
    obtain ⟨int, bound⟩ := 𝒥.moment E (MatrixLinearNs2798 η Λ a) 2 hE
    refine (integral_le_of_integrable_lem_12 _ A int).trans (bound.trans_eq ?_)
    norm_num [convex_measure_eq_of_zmod_lem_128, Nat.doubleFactorial]

end PlacedTensorLiouville.Heights.CombinatoricsGraphNs638
