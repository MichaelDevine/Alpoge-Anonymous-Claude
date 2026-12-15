module
public import Proofs.MatrixLinear.CoreArithmeticEntriesNsMatrixLinearMemPart2
public import Proofs.ConvexMeasure.MatrixLinearNs370CoreArithmeticNs3906Part2
public import Proofs.ConvexMeasure.MatrixLinearNs370SplitSumExists22Part2

@[expose] public section

open Polynomial Matrix
noncomputable section
namespace PlacedTensorLiouville.MatrixLinearNs370.CoreArithmeticEntriesNs
variable {K : Type} [Field K] {k : ℕ} {b : Fin k → K} {l : Fin k → OnePoint K} {n : Fin k → ℕ}

section Entries
variable {A : Type} [CommRing A] (g g' : SpecialLinearGroup (Fin 2) A) (t : Aˣ)
theorem matrix_eq_lem_2122 (i j : Fin 2) : (g * g') i j = g i 0 * g' 0 j + g i 1 * g' 1 j := by
  simp [Matrix.mul_apply, Fin.sum_univ_two]
theorem core_arithmetic_eq_lem_22528 : g⁻¹ 0 0 = g 1 1 ∧ g⁻¹ 0 1 = -g 0 1 ∧ g⁻¹ 1 0 = -g 1 0 ∧ g⁻¹ 1 1 = g 0 0 := by
  simp [adjugate_fin_two]
theorem core_arithmetic_eq_lem_10370 (j : Fin 2) :
    ((detDef_24 t)⁻¹ * g) 0 j = t * g 0 j ∧ ((detDef_24 t)⁻¹ * g) 1 j = (t⁻¹ : Aˣ) * g 1 j := by
  obtain ⟨h₀, h₁, h₂, h₃⟩ := core_arithmetic_eq_lem_22528 (detDef_24 t)
  rw [matrix_eq_lem_2122, matrix_eq_lem_2122, h₀, h₁, h₂, h₃]
  simp [detDef_24]
theorem core_arithmetic_eq_lem_7922 (i : Fin 2) :
    (g * (detDef_24 t)⁻¹) i 0 = t * g i 0 ∧ (g * (detDef_24 t)⁻¹) i 1 = (t⁻¹ : Aˣ) * g i 1 := by
  obtain ⟨h₀, h₁, h₂, h₃⟩ := core_arithmetic_eq_lem_22528 (detDef_24 t)
  rw [matrix_eq_lem_2122, matrix_eq_lem_2122, h₀, h₁, h₂, h₃]
  simp [detDef_24, mul_comm]
end Entries

theorem core_arithmetic_dvd_lem_4 : prodZmodDef_2 n Finset.univ (fun v => (b v : OnePoint K)) = prodDef_20 b n * prodDef_20 b n := by
  rw [prodZmodDef_2, prodDef_20, ← Finset.prod_mul_distrib]
  exact Finset.prod_congr rfl fun v _ => by rw [← pow_add, ← two_mul]; rfl

theorem core_arithmetic_dvd_lem_134 {D : ℕ} {x y : K[X]} (h : IsNatDegEqZeroPred n Finset.univ (fun v => (b v : OnePoint K)) l D x y) (v : Fin k) :
    (X - C (b v)) ^ (2 * n v) ∣ C ((detDef_18 (l v))⁻¹ 1 0) * x + C ((detDef_18 (l v))⁻¹ 1 1) * y := by
  obtain ⟨-, -, h⟩ := h
  have key : (X - C (b v)) ^ (2 * n v) ∣ convexMeasureDef_430 (l v) x y := by
    rcases h v (Finset.mem_univ v) with h | h
    · rw [h]; exact dvd_zero _
    · exact (pow_dvd_pow _ h).trans (pow_rootMultiplicity_dvd _ _)
  obtain ⟨-, -, h₁₀, h₁₁⟩ := core_arithmetic_eq_lem_22528 (detDef_18 (l v))
  rw [h₁₀, h₁₁]
  generalize l v = s at key
  induction s using OnePoint.rec with
  | infty =>
    convert key.neg_right using 1
    rw [show detDef_18 (OnePoint.infty : OnePoint K) 1 0 = 1 from rfl,
      show detDef_18 (OnePoint.infty : OnePoint K) 0 0 = 0 from rfl]
    simp [convexMeasureDef_430]
  | coe w =>
    convert key using 1
    rw [show detDef_18 (w : OnePoint K) 1 0 = w from rfl, show detDef_18 (w : OnePoint K) 0 0 = 1 from rfl]
    simp [convexMeasureDef_430]
    ring

private theorem val_ne_zero_lem_78 {c : K} {r : RatFunc K} (p : K[X]) {q : K[X]} (hq : q.eval c ≠ 0)
    (h : r * matrix_linear_eq_of_mvpoly_poly_lem_274 q = matrix_linear_eq_of_mvpoly_poly_lem_274 p) : r ∈ CoreArithmeticNs16 (c : OnePoint K) := by
  rw [eq_div_of_mul_eq (artin_galois_iff_lem_594 fun e => hq (by simp [e])) h]
  exact core_arithmetic_mem_lem_34 p hq

theorem core_arithmetic_prop_of_inj_lem_40 (hb : Function.Injective b) (g : SpecialLinearGroup (Fin 2) (RatFunc K)) {D : Fin 2 → ℕ}
    {x y : Fin 2 → K[X]} (h : ∀ j, IsNatDegEqZeroPred n Finset.univ (fun v => (b v : OnePoint K)) l (D j) (x j) (y j))
    (h₀ : ∀ j, g 0 j = matrix_linear_eq_of_mvpoly_poly_lem_274 (x j) / matrix_linear_eq_of_mvpoly_poly_lem_274 (prodDef_20 b n)) (h₁ : ∀ j, g 1 j = matrix_linear_eq_of_mvpoly_poly_lem_274 (y j) / matrix_linear_eq_of_mvpoly_poly_lem_274 (prodDef_20 b n)) (v : Fin k) :
    IsMatrixLinearMemPred32 (b v : OnePoint K) ((IsAbelianHeightsLePred24 (detDef_18 (l v)) * detDef_24 (matrixLinearDef_558 (b v) (n v)))⁻¹ * g) := by
  obtain ⟨q, hq, hP⟩ := core_arithmetic_ne_zero_of_inj_lem_4 n hb v
  have polynomial_rings_eq_lem_1442 : matrix_linear_eq_of_mvpoly_poly_lem_274 q ≠ 0 := artin_galois_iff_lem_594 fun e => hq (by simp [e])
  have hP' : matrix_linear_eq_of_mvpoly_poly_lem_274 (prodDef_20 b n) = threeSiteGhzOrWittVar (b v) ^ n v * matrix_linear_eq_of_mvpoly_poly_lem_274 q := by rw [hP, map_mul, map_pow, core_arithmetic_ne_zero_lem_144]
  have row : ∀ i j, ((IsAbelianHeightsLePred24 (detDef_18 (l v)))⁻¹ * g) i j =
      matrix_linear_eq_of_mvpoly_poly_lem_274 (C ((detDef_18 (l v))⁻¹ i 0) * x j + C ((detDef_18 (l v))⁻¹ i 1) * y j) /
        matrix_linear_eq_of_mvpoly_poly_lem_274 (prodDef_20 b n) := fun i j => by
    rw [matrix_eq_lem_2122, h₀, h₁]
    fin_cases i <;> simp [adjugate_fin_two, RatFunc.algebraMap_C, RatFunc.algebraMap_eq_C] <;> ring
  rw [IsMatrixLinearMemPred32, _root_.mul_inv_rev, Fin.forall_fin_two]
  refine ⟨fun j => ?_, fun j => ?_⟩
  · refine val_ne_zero_lem_78 (C ((detDef_18 (l v))⁻¹ 0 0) * x j + C ((detDef_18 (l v))⁻¹ 0 1) * y j) hq ?_
    rw [mul_assoc, (core_arithmetic_eq_lem_10370 _ _ j).1, row, hP']
    simp only [matrixLinearDef_558, Units.val_mk0]
    field_simp [core_arithmetic_ne_zero_lem_172]
  · obtain ⟨r, hr⟩ := core_arithmetic_dvd_lem_134 (h j) v
    refine val_ne_zero_lem_78 r hq ?_
    rw [mul_assoc, (core_arithmetic_eq_lem_10370 _ _ j).2, row, hP', hr, map_mul, map_pow, core_arithmetic_ne_zero_lem_144]
    simp only [matrixLinearDef_558, Units.val_inv_eq_inv_val, Units.val_mk0]
    field_simp [core_arithmetic_ne_zero_lem_172]
    ring

theorem core_arithmetic_exists_of_inj_sum_lem_2 (hb : Function.Injective b) {G : ℕ} {x y x' y' : K[X]} (hG : G ≤ ∑ v, n v)
    (h : IsNatDegEqZeroPred n Finset.univ (fun v => (b v : OnePoint K)) l (∑ v, n v - G) x y)
    (h' : IsNatDegEqZeroPred n Finset.univ (fun v => (b v : OnePoint K)) l (∑ v, n v + G) x' y')
    (hd : x * y' - y * x' = prodZmodDef_2 n Finset.univ fun v => (b v : OnePoint K)) :
    ∃ g, CoreArithmeticNs3616 b (fun v => detDef_18 (l v)) n G g ∧ g 0 0 = matrix_linear_eq_of_mvpoly_poly_lem_274 x / matrix_linear_eq_of_mvpoly_poly_lem_274 (prodDef_20 b n) ∧ g 1 0 = matrix_linear_eq_of_mvpoly_poly_lem_274 y / matrix_linear_eq_of_mvpoly_poly_lem_274 (prodDef_20 b n) := by
  have hP := artin_galois_iff_lem_594 (nat_deg_sum_ne_zero_lem_4 b n)
  have diff_det_eq_of_matrix_lem_6 : matrix_linear_eq_of_mvpoly_poly_lem_274 x * matrix_linear_eq_of_mvpoly_poly_lem_274 y' - matrix_linear_eq_of_mvpoly_poly_lem_274 x' * matrix_linear_eq_of_mvpoly_poly_lem_274 y = matrix_linear_eq_of_mvpoly_poly_lem_274 (prodDef_20 b n) * matrix_linear_eq_of_mvpoly_poly_lem_274 (prodDef_20 b n) := by
    rw [← map_mul matrix_linear_eq_of_mvpoly_poly_lem_274 (prodDef_20 b n), ← core_arithmetic_dvd_lem_4, ← hd]
    simp only [map_sub, map_mul]
    ring
  let g : SpecialLinearGroup (Fin 2) (RatFunc K) :=
    ⟨!![matrix_linear_eq_of_mvpoly_poly_lem_274 x / matrix_linear_eq_of_mvpoly_poly_lem_274 (prodDef_20 b n), matrix_linear_eq_of_mvpoly_poly_lem_274 x' / matrix_linear_eq_of_mvpoly_poly_lem_274 (prodDef_20 b n);
      matrix_linear_eq_of_mvpoly_poly_lem_274 y / matrix_linear_eq_of_mvpoly_poly_lem_274 (prodDef_20 b n), matrix_linear_eq_of_mvpoly_poly_lem_274 y' / matrix_linear_eq_of_mvpoly_poly_lem_274 (prodDef_20 b n)], by
        rw [det_fin_two_of, div_mul_div_comm, div_mul_div_comm, ← sub_div, diff_det_eq_of_matrix_lem_6,
          div_self (mul_ne_zero hP hP)]⟩
  have h₀ : ∀ j, g 0 j = matrix_linear_eq_of_mvpoly_poly_lem_274 (![x, x'] j) / matrix_linear_eq_of_mvpoly_poly_lem_274 (prodDef_20 b n) := fun j => by fin_cases j <;> rfl
  have h₁ : ∀ j, g 1 j = matrix_linear_eq_of_mvpoly_poly_lem_274 (![y, y'] j) / matrix_linear_eq_of_mvpoly_poly_lem_274 (prodDef_20 b n) := fun j => by fin_cases j <;> rfl
  have hs : ∀ j, IsNatDegEqZeroPred n Finset.univ (fun v => (b v : OnePoint K)) l
      (![∑ v, n v - G, ∑ v, n v + G] j)
      (![x, x'] j) (![y, y'] j) := fun j => by fin_cases j <;> assumption
  have hN := nat_deg_sum_ne_zero_lem b n
  obtain ⟨hx, hy, -⟩ := h
  obtain ⟨hx', hy', -⟩ := h'
  refine ⟨g, ⟨fun v => ⟨_, core_arithmetic_prop_of_inj_lem_40 hb g hs h₀ h₁ v, (mul_inv_cancel_left _ _).symm⟩,
    fun s hs i j => ?_,
    ⟨g * (detDef_24 (matrixLinearDef_1072 K G))⁻¹, ?_, (inv_mul_cancel_right _ _).symm⟩⟩, rfl, rfl⟩
  · fin_cases i <;> fin_cases j <;> exact core_arithmetic_mem_lem_34 _ (inj_exists_lem_26 n hs)
  · simp only [IsMatrixLinearMemPred32, Fin.forall_fin_two, core_arithmetic_eq_lem_7922, h₀, h₁, matrixLinearDef_1072, Units.val_inv_eq_inv_val,
      Units.val_mk0, ← zpow_natCast, ← _root_.zpow_neg]
    refine ⟨⟨?_, ?_⟩, ?_, ?_⟩ <;> exact core_arithmetic_mem_of_nat_deg_lem_6 _ (nat_deg_sum_ne_zero_lem_4 b n) (by simp; omega)

theorem coprime_eq_lem {x y : K[X]} (h : x ≠ 0 ∨ y ≠ 0) :
    ∃ f f' : K[X], IsCoprime f f' ∧ f * y = f' * x := by
  classical
  refine ⟨x / gcd x y, y / gcd x y, isCoprime_div_gcd_div_gcd_of_gcd_ne_zero ?_, ?_⟩
  · rw [Ne, gcd_eq_zero_iff]; tauto
  rw [mul_comm (x / _), mul_comm (y / _), ← EuclideanDomain.mul_div_assoc _ (gcd_dvd_left x y),
    ← EuclideanDomain.mul_div_assoc _ (gcd_dvd_right x y), mul_comm]

theorem factor_zeros_in_closed_ball {g : SpecialLinearGroup (Fin 2) (RatFunc K)} {f f' : K[X]} (hf : IsCoprime f f')
    (h : matrix_linear_eq_of_mvpoly_poly_lem_274 f * g 1 0 = matrix_linear_eq_of_mvpoly_poly_lem_274 f' * g 0 0) (s : K) :
    ∃ (t : (RatFunc K)ˣ) (β : RatFunc K) (g₀ : SpecialLinearGroup (Fin 2) K), g₀ 0 0 = f.eval s ∧ g₀ 1 0 = f'.eval s ∧
      ∀ i j, IsSubmoduleNeZeroPred4 (s : OnePoint K) ((g * (detDef_24 t * detDef_8 β)) i j) ∧
        g₀ i j = RatFunc.eval (RingHom.id K) s ((g * (detDef_24 t * detDef_8 β)) i j) := by
  obtain ⟨a, c, hac⟩ := hf
  have h_le_hyp_14182 : matrix_linear_eq_of_mvpoly_poly_lem_274 a * matrix_linear_eq_of_mvpoly_poly_lem_274 f + matrix_linear_eq_of_mvpoly_poly_lem_274 c * matrix_linear_eq_of_mvpoly_poly_lem_274 f' = 1 := by simpa using congrArg matrix_linear_eq_of_mvpoly_poly_lem_274 hac
  have diff_det_eq_of_matrix_lem_6 : g 0 0 * g 1 1 - g 0 1 * g 1 0 = 1 := by
    rw [← det_fin_two]; exact g.det_coe
  obtain ⟨ℓ, hℓ⟩ : ∃ ℓ, ℓ = matrix_linear_eq_of_mvpoly_poly_lem_274 a * g 0 0 + matrix_linear_eq_of_mvpoly_poly_lem_274 c * g 1 0 := ⟨_, rfl⟩
  have e₀ : g 0 0 = matrix_linear_eq_of_mvpoly_poly_lem_274 f * ℓ := by linear_combination (-g 0 0) * h_le_hyp_14182 - matrix_linear_eq_of_mvpoly_poly_lem_274 c * h - matrix_linear_eq_of_mvpoly_poly_lem_274 f * hℓ
  have e₁ : g 1 0 = matrix_linear_eq_of_mvpoly_poly_lem_274 f' * ℓ := by linear_combination (-g 1 0) * h_le_hyp_14182 + matrix_linear_eq_of_mvpoly_poly_lem_274 a * h - matrix_linear_eq_of_mvpoly_poly_lem_274 f' * hℓ
  have h_step_hyp_7750 : ℓ ≠ 0 := fun h0 => by simp [e₀, e₁, h0] at diff_det_eq_of_matrix_lem_6
  have hinv : ℓ⁻¹ * ℓ = 1 := inv_mul_cancel₀ h_step_hyp_7750
  obtain ⟨β, hβ⟩ : ∃ β, β = -ℓ * (matrix_linear_eq_of_mvpoly_poly_lem_274 a * g 0 1 + matrix_linear_eq_of_mvpoly_poly_lem_274 c * g 1 1) := ⟨_, rfl⟩
  have hM : ∀ i j, (g * (detDef_24 (Units.mk0 ℓ h_step_hyp_7750) * detDef_8 β)) i j = matrix_linear_eq_of_mvpoly_poly_lem_274 (!![f, -c; f', a] i j) := by
    simp only [Fin.forall_fin_two, matrix_eq_lem_2122]
    refine ⟨⟨?_, ?_⟩, ?_, ?_⟩ <;> simp [detDef_24, detDef_8]
    · linear_combination ℓ⁻¹ * e₀ + matrix_linear_eq_of_mvpoly_poly_lem_274 f * hinv
    · linear_combination (-(g 0 0) * (matrix_linear_eq_of_mvpoly_poly_lem_274 a * g 0 1 + matrix_linear_eq_of_mvpoly_poly_lem_274 c * g 1 1)) * hinv - matrix_linear_eq_of_mvpoly_poly_lem_274 c * diff_det_eq_of_matrix_lem_6
        + g 0 1 * hℓ + g 0 0 * ℓ⁻¹ * hβ
    · linear_combination ℓ⁻¹ * e₁ + matrix_linear_eq_of_mvpoly_poly_lem_274 f' * hinv
    · linear_combination (-(g 1 0) * (matrix_linear_eq_of_mvpoly_poly_lem_274 a * g 0 1 + matrix_linear_eq_of_mvpoly_poly_lem_274 c * g 1 1)) * hinv + matrix_linear_eq_of_mvpoly_poly_lem_274 a * diff_det_eq_of_matrix_lem_6
        + g 1 1 * hℓ + g 1 0 * ℓ⁻¹ * hβ
  have hs := congrArg (eval s) hac
  simp only [eval_add, eval_mul, eval_one] at hs
  refine ⟨Units.mk0 ℓ h_step_hyp_7750, β, ⟨!![f.eval s, -c.eval s; f'.eval s, a.eval s], by
    rw [det_fin_two_of]; linear_combination hs⟩, rfl, rfl, fun i j => ?_⟩
  rw [hM]
  refine ⟨core_arithmetic_iff_lem_306.1 (core_arithmetic_mem_lem_1258 s _), ?_⟩
  rw [RatFunc.eval_algebraMap]
  fin_cases i <;> fin_cases j <;> simp

end PlacedTensorLiouville.MatrixLinearNs370.CoreArithmeticEntriesNs
