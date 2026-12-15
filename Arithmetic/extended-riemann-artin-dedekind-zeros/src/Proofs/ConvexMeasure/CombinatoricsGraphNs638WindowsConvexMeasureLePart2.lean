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

theorem convex_measure_le_lem_4258 (hη : η < 1 / 4) (hx : 0 < x) : 0 < lo η x := by unfold lo; nlinarith

theorem convex_measure_le_lem_3348 (hη : 0 < η) (hx : 0 < x) : lo η x ≤ polynomial_rings_prop_lem_12 η x := by unfold lo polynomial_rings_prop_lem_12; nlinarith

theorem log_exp_le_lem_174 (hη : 0 < η) (val_fld_128 : η < 1 / 4) : 0 ≤ absDef_16 η := by unfold absDef_16; exact Real.log_nonneg ((le_div_iff₀ (by linarith)).2 (by linarith))

theorem exp_le_lem_554 (hη : 0 < η) (val_fld_128 : η < 1 / 4) : Real.exp (absDef_16 η) ≤ 1 + η := by
  unfold absDef_16; rw [Real.exp_log (div_pos (by linarith) (by linarith)), div_le_iff₀ (by linarith)]; nlinarith

theorem convex_measure_le_lem_4110 (hη : 0 < η) (val_fld_128 : η < 1 / 4) : absDef_16 η ≤ 1 := by linarith [Real.add_one_le_exp (absDef_16 η), exp_le_lem_554 hη val_fld_128]

theorem convex_measure_le_lem_1408 (hη : 0 < η) (val_fld_128 : η < 1 / 4) (hx : 0 < x) :
    polynomial_rings_prop_lem_12 η x - lo η x ≤ (1 + η) * lo η x * absDef_16 η := by
  have hlo := convex_measure_le_lem_4258 val_fld_128 hx
  have hw := log_exp_le_lem_174 hη val_fld_128
  have hr : polynomial_rings_prop_lem_12 η x = lo η x * Real.exp (absDef_16 η) := by
    unfold lo polynomial_rings_prop_lem_12 absDef_16
    rw [Real.exp_log (div_pos (by linarith) (by linarith))]; field_simp
    exact (div_self (show (0 : ℝ) < 4 - η by linarith).ne').symm
  have he := Real.exp_pos (absDef_16 η)
  have h := mul_le_mul_of_nonneg_left (Real.add_one_le_exp (-absDef_16 η)) he.le
  rw [Real.exp_neg, mul_inv_cancel₀ he.ne'] at h
  have key : Real.exp (absDef_16 η) - 1 ≤ Real.exp (absDef_16 η) * absDef_16 η := by nlinarith
  rw [hr]; nlinarith [mul_le_mul_of_nonneg_left key hlo.le,
    mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_right (exp_le_lem_554 hη val_fld_128) hw) hlo.le]
end Windows

theorem integral_le_of_integrable_lem_12 {L : Type*} [CoreArithmeticExtendNs4 L] (x : FilteredRingGrading L) (A : ℝ≥0)
    (int : Integrable (fun t : ℝ => t ^ (2 * 2)) x.schemes_curves_eq_lem_2) :
    (A * dist x (x.convex_measure_le_lem_8 A)) ^ 2 ≤ ∫ t, t ^ (2 * 2) ∂x.schemes_curves_eq_lem_2 := by
  rw [mul_pow, FilteredRingGrading.measurable_abs_integral_le_lem_2, ← integral_const_mul]
  refine integral_mono_of_nonneg (ae_of_all _ fun t => by positivity) int (ae_of_all _ fun t => ?_)
  show (A : ℝ) ^ 2 * max (|t| - A) 0 ^ 2 ≤ t ^ (2 * 2)
  have key : (A : ℝ) * max (|t| - A) 0 ≤ |t| ^ 2 := by
    rcases le_total (|t| - (A : ℝ)) 0 with h | h
    · rw [max_eq_right h, mul_zero]; positivity
    · rw [max_eq_left h]; nlinarith [abs_nonneg t]
  have := pow_le_pow_left₀ (mul_nonneg A.2 (le_max_right _ _)) key 2
  rw [show t ^ (2 * 2) = (|t| ^ 2) ^ 2 by rw [sq_abs]; ring, ← mul_pow]; exact this

variable {n : ℕ} {η : ℝ} {Λ : Finset ℝ} {σ : Type}

def MatrixLinearNs2798 (η : ℝ) (Λ : Finset ℝ) (a : σ × Fin n → ℝ≥0) (q : σ × Λ × Fin n) : ℝ≥0 :=
  a (q.1, q.2.2) * (lo η q.2.1).toNNReal

theorem convex_measure_eq_lem_1654 (a b : σ × Fin n → ℝ≥0) : MatrixLinearNs2798 η Λ (a + b) = MatrixLinearNs2798 η Λ a + MatrixLinearNs2798 η Λ b := by
  funext q; simp only [MatrixLinearNs2798, Pi.add_apply, add_mul]

theorem convex_measure_eq_lem_1178 (t : ℝ≥0) (a : σ × Fin n → ℝ≥0) : MatrixLinearNs2798 η Λ (t • a) = t • MatrixLinearNs2798 η Λ a := by
  funext q; simp only [MatrixLinearNs2798, Pi.smul_apply, smul_eq_mul, mul_assoc]

theorem convex_measure_eq_lem_3064 (a : σ × Fin n → ℝ≥0) (α : σ) (l : Λ) (m : ℕ) :
    core_arithmetic_eq_of_matrix_lem_476 (fun j => MatrixLinearNs2798 η Λ a (α, l, j)) m = core_arithmetic_eq_of_matrix_lem_476 (fun j => a (α, j)) m * (lo η l).toNNReal := by
  unfold core_arithmetic_eq_of_matrix_lem_476 MatrixLinearNs2798; rw [Finset.sum_mul]
  exact Finset.sum_congr rfl fun j _ => by split_ifs <;> simp

theorem sum_le_lem_178 (hη : η < 1 / 4) (hl : ∀ x ∈ Λ, 0 < x) (l : Λ) : ((lo η l).toNNReal : ℝ) = lo η l := by
  rw [Real.coe_toNNReal]; exact (convex_measure_le_lem_4258 hη (hl _ l.2)).le

theorem sum_le_lem_918 {l : ℝ≥0} (hη : 0 < η) (hl : ∀ x ∈ Λ, 0 < x ∧ polynomial_rings_prop_lem_12 η x ≤ l) (a : σ × Fin n → ℝ≥0) (α : σ)
    (x : Λ) : ∑ j, MatrixLinearNs2798 η Λ a (α, x, j) ≤ l * ∑ j, a (α, j) := by
  have hlo : (lo η x).toNNReal ≤ l :=
    Real.toNNReal_le_iff_le_coe.2 ((convex_measure_le_lem_3348 hη (hl x x.2).1).trans (hl x x.2).2)
  simp only [MatrixLinearNs2798, ← Finset.sum_mul, mul_comm l]
  exact mul_le_mul_of_nonneg_left hlo (by positivity)

theorem sum_mem_lem_1312 [Fintype σ] [DecidableEq σ] (hη : η < 1 / 4) (hl : ∀ x ∈ Λ, 0 < x) (a b : σ × Fin n → ℝ≥0) :
    ∑ α, ∑ l : Λ, ∑ j : Fin n, ∑ j' : Fin n,
      (MatrixLinearNs2798 η Λ a (α, l, j) * MatrixLinearNs2798 η Λ b (α, l, j') : ℝ) * (min (j : ℕ) j' + 1) * absDef_16 η =
    ∑ x, ∑ y, (a x : ℝ) * matrixMatrixDef_4 σ n (∑ x ∈ Λ, lo η x ^ 2 * absDef_16 η) x y * b y := by
  conv_rhs =>
    simp only [Fintype.sum_prod_type, matrixMatrixDef_4, mul_ite, ite_mul, mul_zero, zero_mul, Finset.sum_ite_irrel,
      Finset.sum_const_zero, Finset.sum_ite_eq, Finset.mem_univ, ite_true]
    rw [← Finset.sum_coe_sort Λ]
    simp only [Finset.mul_sum, Finset.sum_mul]
  refine Finset.sum_congr rfl fun α _ => ?_
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun j _ => ?_
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun j' _ => Finset.sum_congr rfl fun l _ => ?_
  simp only [MatrixLinearNs2798, NNReal.coe_mul, sum_le_lem_178 hη hl]; push_cast; ring

theorem sum_mem_lem_190 (hη : η < 1 / 4) (hl : ∀ x ∈ Λ, 0 < x) (a : Unit × Fin n → ℝ≥0) :
    ∑ l : Λ, ∑ j : Fin n, (MatrixLinearNs2798 η Λ a ((), l, j) : ℝ) * (j + 1) * absDef_16 η =
      mass_2 n (∑ x ∈ Λ, lo η x * absDef_16 η) fun j => a ((), j) := by
  unfold mass_2; rw [← Finset.sum_coe_sort Λ]; simp only [Finset.mul_sum]; rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun j _ => Finset.sum_congr rfl fun l _ => ?_
  simp only [MatrixLinearNs2798, NNReal.coe_mul, sum_le_lem_178 hη hl]; ring

variable {p : ℕ} [Fact p.Prime] [NeZero p] {W : MatrixLinearNs370.primeZmodDef_40 p}

theorem convex_measure_eq_of_zmod_lem_128 [Fintype σ] (𝒥 : MatrixLinearNs370.ConvexMeasureNs280 W n η Λ) (E : σ → towerBound → ZMod (p ^ n)) (a : σ × Fin n → ℝ≥0) :
    absDef_114 𝒥 E a = 𝒥.comb E (MatrixLinearNs2798 η Λ a) := rfl

theorem convex_measure_prop_lem_1608 (𝒥 : MatrixLinearNs370.ConvexMeasureNs280 W n η Λ) (l : ℝ≥0) (hη : 0 < η ∧ η < 1 / 4) (hl : ∀ x ∈ Λ, 0 < x ∧ polynomial_rings_prop_lem_12 η x ≤ l) :
    ZmodZmodStruct (absDef_114 𝒥) (∑ x ∈ Λ, lo η x ^ 2 * absDef_16 η) (∑ x ∈ Λ, lo η x * absDef_16 η) l where
  add E a b hE := by simp only [convex_measure_eq_of_zmod_lem_128, convex_measure_eq_lem_1654]; exact 𝒥.combinatorics_graph_eq_lem_6112 E _ _ hE
  smul E t a hE := by simp only [convex_measure_eq_of_zmod_lem_128, convex_measure_eq_lem_1178]; exact 𝒥.convex_measure_eq_of_zmod_lem_578 E t _ hE
  gram E a b hE := (𝒥.gram E (MatrixLinearNs2798 η Λ a) (MatrixLinearNs2798 η Λ b) hE).trans
    (sum_mem_lem_1312 hη.2 (fun x hx => (hl x hx).1) a b)
  sub E i a hE h := by
    rw [convex_measure_eq_of_zmod_lem_128, convex_measure_eq_of_zmod_lem_128]
    exact 𝒥.sub E i (MatrixLinearNs2798 η Λ a) hE fun q hq => by simp [MatrixLinearNs2798, h (q.1, q.2.2) hq]
  zmod_eq_lem_226 E a g hE := 𝒥.zmod_eq_lem_226 E (MatrixLinearNs2798 η Λ a) g hE
  wittSubspaceDef_454 E a α γ β χ coeff_ne_zero_of_val_lem hβ hE h := by
    rcases hβ with ⟨u, rfl⟩
    have key : ∀ (x : Λ) (m : ℕ),
        core_arithmetic_eq_of_matrix_lem_476 (fun j => MatrixLinearNs2798 η Λ a (α, x, j)) m ≤ core_arithmetic_eq_of_matrix_lem_476 (fun j => MatrixLinearNs2798 η Λ a (γ, x, j)) m := fun x m => by
      rw [convex_measure_eq_lem_3064, convex_measure_eq_lem_3064]; exact mul_le_mul_of_nonneg_right (h m) (by positivity)
    simpa [convex_measure_eq_of_zmod_lem_128] using 𝒥.wittSubspaceDef_454 E (MatrixLinearNs2798 η Λ a) α γ u χ 0 coeff_ne_zero_of_val_lem hE key
  zmod_fld_2 E Z f a hE IsConvexMeasureExistsPred82 h := by
    refine 𝒥.zmod_fld_2 E Z f (MatrixLinearNs2798 η Λ a) l hE IsConvexMeasureExistsPred82 fun x => ?_
    exact (sum_le_lem_918 hη.1 hl a () x).trans (by simpa using mul_le_mul_of_nonneg_left h (by positivity))
  mod E E' a hE h_exp_le_hyp_114 := 𝒥.coprime_prod_exists_lem E E' (MatrixLinearNs2798 η Λ a) (l * ∑ j, a ((), j)) hE h_exp_le_hyp_114 (sum_le_lem_918 hη.1 hl a ())
  zmod_fld E Z a hE IsConvexMeasureExistsPred82 := by
    simp only [convexMeasureDef_462, one_smul]
    exact (𝒥.zmod_fld_4 E Z (MatrixLinearNs2798 η Λ a) hE IsConvexMeasureExistsPred82).trans (sum_mem_lem_190 hη.2 (fun x hx => (hl x hx).1) a)
  matrix_linear_mem_lem_128 E a hE := 𝒥.matrix_linear_mem_lem_128 E (MatrixLinearNs2798 η Λ a) hE
  prod E Z a b y y' hE IsConvexMeasureExistsPred82 hy hy' := 𝒥.prod E Z (MatrixLinearNs2798 η Λ a) (MatrixLinearNs2798 η Λ b) y y' hE IsConvexMeasureExistsPred82 hy hy'
  mean E a hE := 𝒥.mean E (MatrixLinearNs2798 η Λ a) hE
  tail E a A hE := by
    obtain ⟨hint, hle⟩ := 𝒥.moment E (MatrixLinearNs2798 η Λ a) 2 hE
    refine (integral_le_of_integrable_lem_12 _ A hint).trans (hle.trans (le_of_eq ?_))
    norm_num [convex_measure_eq_of_zmod_lem_128, Nat.doubleFactorial]

end PlacedTensorLiouville.Heights.CombinatoricsGraphNs638
