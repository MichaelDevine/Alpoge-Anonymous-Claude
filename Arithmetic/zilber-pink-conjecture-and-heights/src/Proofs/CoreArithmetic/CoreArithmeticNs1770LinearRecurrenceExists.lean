import Proofs.ComplexAnalytic.CMatrixAbsExists
import Proofs.MatrixLinear.MNormLePred22
import Proofs.CombinatoricsGraph.PCombinatoricsGraphNePart2
import Proofs.CoreArithmetic.PNatDegExists

set_option autoImplicit false
noncomputable section
namespace ArtinGaloisNs298.C.CoreArithmeticNs1770
open MatrixLinearNs2372 Matrix Complex MatrixLinearNs2372.CoreArithmeticNs4000 CoreArithmeticNs1418.P
open MatrixLinearNs2372.MatrixLinearNs1428 (complexAnalyticDef_90 sym ArtinGaloisNs2080)
open CoreArithmeticNs1418.P.M (IsNormLePred22 sumDef_606 core_arithmetic_eq_lem_218 norm_le_lem_1066 sum_eq_lem_1492 exp_norm_exists_lem_6)
open Fin (last)
variable {g : ℕ}

def linear_recurrence_exists_of_matrix_lem_4 {α : Type} (n : Fin g → α) (k : α) : Fin (g + 1) → α := Fin.snoc (α := fun _ => α) n k
theorem core_arithmetic_eq_lem_17240 {α : Type} (n : Fin g → α) (k : α) : linear_recurrence_exists_of_matrix_lem_4 n k (last g) = k := Fin.snoc_last ..
theorem core_arithmetic_eq_lem_19988 {α : Type} (n : Fin g → α) (k : α) (i : Fin g) : linear_recurrence_exists_of_matrix_lem_4 n k i.castSucc = n i := Fin.snoc_castSucc ..

theorem core_arithmetic_eq_lem_15534 (artin_galois_eq_lem_6632 : CoreArithmeticNs2176) (τ : complexAnalyticDef_90 g) (z : MatrixLinearNs774 g) (w : ℂ) (u : MatrixLinearNs774 (g + 1)) : u ⬝ᵥ sym (mvpoly_poly_le_of_submodule_lem τ z w) *ᵥ u =
    (fun i => u i.castSucc) ⬝ᵥ sym τ *ᵥ (fun i => u i.castSucc) + 2 * u (last g) * ((fun i => u i.castSucc) ⬝ᵥ z) +
      u (last g) ^ 2 * w := by
  obtain ⟨e1, e2⟩ := (artin_galois_eq_lem_6632 g τ z w 0).1
  have linear_recurrence_eq_lem_486 : ∑ i, u i.castSucc * (z i * u (last g)) = u (last g) * ∑ i, u i.castSucc * z i := by
    rw [Finset.mul_sum]; exact Finset.sum_congr rfl fun _ _ => by ring
  have linear_recurrence_eq_lem_500 : ∑ i, z i * u i.castSucc = ∑ i, u i.castSucc * z i := Finset.sum_congr rfl fun _ _ => mul_comm _ _
  simp only [dotProduct, mulVec, Fin.sum_univ_castSucc, e1, e2, mul_add, Finset.sum_add_distrib]
  rw [linear_recurrence_eq_lem_486, linear_recurrence_eq_lem_500]; ring

theorem core_arithmetic_eq_lem_13392 (Λ : ℕ) (a : Fin g → ℝ) {b b' : Fin g → ℝ} {w : MatrixLinearNs774 g}
    (h : ∀ j, 2 * Real.pi * I * b' j = 2 * Real.pi * I * b j + w j) (F : MatrixLinearNs774 g → ℂ) (v : complexAnalyticDef_90 g) :
    matrix_linear_le_lem_2338 Λ a b' F v = matrix_linear_le_lem_2338 Λ a b (fun u => F u * complexAnalyticDef_58 w u) v := by
  rw [sum_eq_lem_1492, sum_eq_lem_1492]
  refine tsum_congr fun n => ?_
  generalize IsNormLePred22 (sumDef_606 Λ a n) = u
  rw [mul_assoc (F u) (complexAnalyticDef_58 w u), complexAnalyticDef_58, ex, ex, ← exp_add]
  congr 3
  simp only [dotProduct, Finset.mul_sum, ← Finset.sum_add_distrib]
  exact Finset.sum_congr rfl fun j _ => by linear_combination u j * h j

def combinatoricsGraphDef_306 (Λ : ℕ) (k : ℤ) (n : Fin (g + 1) → ℤ) : ℕ := ((Λ : ℤ) ^ 2 * (n (last g) ^ 2 - k ^ 2)).toNat
def PolynomialRingsNs8 (Λ : ℕ) (A B : Fin (g + 1) → ℝ) (G : MatrixLinearNs774 (g + 1) → ℂ) (k : ℤ) (p : complexAnalyticDef_90 (g + 1) × ℂ) : ℂ :=
  ∑' n, G (IsNormLePred22 (sumDef_606 Λ A n)) * ex (IsNormLePred22 (sumDef_606 Λ A n) ⬝ᵥ IsNormLePred22 B) * exp (core_arithmetic_eq_lem_218 (IsNormLePred22 (sumDef_606 Λ A n)) p.1) * p.2 ^ combinatoricsGraphDef_306 Λ k n

section
variable (artin_galois_eq_lem_6632 : CoreArithmeticNs2176) {Λ : ℕ} {A : Fin (g + 1) → ℝ} (hA : A (last g) = 0)
include hA
theorem exp_lt_lem_46 (n : Fin (g + 1) → ℤ) : IsNormLePred22 (sumDef_606 Λ A n) (last g) = Λ * n (last g) := by simp [IsNormLePred22, sumDef_606, hA]
include artin_galois_eq_lem_6632
theorem term {k : ℤ} {n : Fin (g + 1) → ℤ} (h : n (last g) = k ∨ k ^ 2 < n (last g) ^ 2) (τ : complexAnalyticDef_90 g) (z : MatrixLinearNs774 g) (w : ℂ) (l : ℝ) :
    exp (core_arithmetic_eq_lem_218 (IsNormLePred22 (sumDef_606 Λ A n)) (mvpoly_poly_le_of_submodule_lem τ z w)) * (Real.exp (-(Real.pi * l)) : ℂ) ^ combinatoricsGraphDef_306 Λ k n =
      Real.exp (Real.pi * l * (Λ * k) ^ 2) * exp (core_arithmetic_eq_lem_218 (IsNormLePred22 (sumDef_606 Λ A n)) (mvpoly_poly_le_of_submodule_lem τ z (w + l * I))) := by
  have e : ((combinatoricsGraphDef_306 Λ k n : ℕ) : ℤ) = (Λ : ℤ) ^ 2 * (n (last g) ^ 2 - k ^ 2) :=
    Int.toNat_of_nonneg (mul_nonneg (sq_nonneg _) (sub_nonneg.2 (h.elim (fun e => by rw [e]) le_of_lt)))
  have e' : ((combinatoricsGraphDef_306 Λ k n : ℕ) : ℂ) = (Λ : ℂ) ^ 2 * (n (last g) ^ 2 - k ^ 2) := by exact_mod_cast e
  rw [ofReal_exp, ofReal_exp, ← exp_nat_mul, ← exp_add, ← exp_add, norm_le_lem_1066, norm_le_lem_1066, core_arithmetic_eq_lem_15534 artin_galois_eq_lem_6632, core_arithmetic_eq_lem_15534 artin_galois_eq_lem_6632, exp_lt_lem_46 hA, e']
  congr 1
  generalize (fun i : Fin g => IsNormLePred22 (sumDef_606 Λ A n) i.castSucc) = u
  push_cast
  linear_combination (-(Real.pi * l * Λ ^ 2 * n (last g) ^ 2) : ℂ) * I_sq
variable (B : Fin (g + 1) → ℝ) {G : MatrixLinearNs774 (g + 1) → ℂ} {k : ℤ}
  (hG : ∀ n, G (IsNormLePred22 (sumDef_606 Λ A n)) ≠ 0 → n (last g) = k ∨ k ^ 2 < n (last g) ^ 2) (τ : complexAnalyticDef_90 g) (z : MatrixLinearNs774 g) (w : ℂ)
include hG
theorem polynomial_rings_le_of_mvpoly_poly_lem_112 (l : ℝ) : PolynomialRingsNs8 Λ A B G k (mvpoly_poly_le_of_submodule_lem τ z w, Real.exp (-(Real.pi * l))) =
    Real.exp (Real.pi * l * (Λ * k) ^ 2) * matrix_linear_le_lem_2338 Λ A B G (mvpoly_poly_le_of_submodule_lem τ z (w + l * I)) := by
  rw [PolynomialRingsNs8, sum_eq_lem_1492, ← tsum_mul_left]
  refine tsum_congr fun n => ?_
  by_cases h : G (IsNormLePred22 (sumDef_606 Λ A n)) = 0
  · simp only [h, zero_mul, mul_zero]
  · rw [mul_assoc, term artin_galois_eq_lem_6632 hA (hG n h), mul_left_comm]
theorem core_arithmetic_prop_lem_982 (qs : CoreArithmeticNs2106) (hΛ : 0 < Λ) (t : ConvexMeasureDynNs G) {l : ℝ} (core_arithmetic_eq_lem_15176 : mvpoly_poly_le_of_submodule_lem τ z (w + l * I) ∈ ArtinGaloisNs2080 (g + 1)) :
    ContDiffAt ℂ 1 (PolynomialRingsNs8 Λ A B G k) (mvpoly_poly_le_of_submodule_lem τ z w, 0) := by
  obtain ⟨r, hr, s⟩ := exp_norm_exists_lem_6 A B hΛ t core_arithmetic_eq_lem_15176
  refine qs _ _ _ _ _ _ r _ hr (Real.exp_pos (-(Real.pi * l)))
    ((s.mul_left (Real.exp (Real.pi * l * (Λ * k) ^ 2))).congr fun n => ?_)
  by_cases h : G (IsNormLePred22 (sumDef_606 Λ A n)) = 0
  · simp only [h, zero_mul, mul_zero, norm_zero]
  · have e := congrArg norm (term artin_galois_eq_lem_6632 (Λ := Λ) hA (hG n h) τ z w l)
    rw [norm_mul, norm_mul, norm_pow, norm_exp, norm_exp, norm_real, norm_real, Real.norm_of_nonneg (Real.exp_pos _).le,
      Real.norm_of_nonneg (Real.exp_pos _).le] at e
    rw [Real.exp_add, Real.exp_add]
    linear_combination (-(‖G (IsNormLePred22 (sumDef_606 Λ A n)) * ex (IsNormLePred22 (sumDef_606 Λ A n) ⬝ᵥ IsNormLePred22 B)‖ * Real.exp (r * ‖core_arithmetic_eq_lem_218 (IsNormLePred22 (sumDef_606 Λ A n))‖))) * e
theorem mvpoly_poly_le_lem_204 (hΛ : 0 < Λ) (hB : B (last g) = 0) {a b : Fin g → ℝ} (ha : ∀ i, A i.castSucc = a i)
    (hb : ∀ i, B i.castSucc = b i) {F : MatrixLinearNs774 g → ℂ} (hF : ∀ u : MatrixLinearNs774 (g + 1), u (last g) = Λ * k → G u = F fun i => u i.castSucc) :
    PolynomialRingsNs8 Λ A B G k (mvpoly_poly_le_of_submodule_lem τ z w, 0) =
      ex ((Λ * k) ^ 2 * w / 2) * matrix_linear_le_lem_2338 Λ a b (fun u => F u * complexAnalyticDef_58 ((2 * Real.pi * I * (Λ * k)) • z) u) τ := by
  have inj : Function.Injective fun n : Fin g → ℤ => linear_recurrence_exists_of_matrix_lem_4 n k := fun n n' h => funext fun i => by
    simpa only [core_arithmetic_eq_lem_19988] using congrFun h i.castSucc
  rw [PolynomialRingsNs8, sum_eq_lem_1492, ← tsum_mul_left]
  refine (inj.tsum_eq fun n hn => ?_).symm.trans (tsum_congr fun n => ?_)
  · have h1 := left_ne_zero_of_mul (left_ne_zero_of_mul (left_ne_zero_of_mul hn))
    have h2 := right_ne_zero_of_mul hn
    refine (hG n h1).elim (fun e => ⟨fun i => n i.castSucc, funext fun i => ?_⟩) fun e => (h2 (zero_pow ?_)).elim
    · induction i using Fin.lastCases <;> simp only [core_arithmetic_eq_lem_17240, core_arithmetic_eq_lem_19988, e]
    · exact fun e' => (mul_pos (by positivity) (sub_pos.2 e)).not_ge (Int.toNat_eq_zero.1 e')
  · have e1 : IsNormLePred22 (sumDef_606 Λ A (linear_recurrence_exists_of_matrix_lem_4 n k)) (last g) = Λ * k := by rw [exp_lt_lem_46 hA, core_arithmetic_eq_lem_17240]
    have e2 : (fun i : Fin g => IsNormLePred22 (sumDef_606 Λ A (linear_recurrence_exists_of_matrix_lem_4 n k)) i.castSucc) = IsNormLePred22 (sumDef_606 Λ a n) := funext fun i => by
      simp only [IsNormLePred22, sumDef_606, ha, core_arithmetic_eq_lem_19988]
    have matrix_linear_eq_lem_9940 : IsNormLePred22 (sumDef_606 Λ A (linear_recurrence_exists_of_matrix_lem_4 n k)) ⬝ᵥ IsNormLePred22 B = IsNormLePred22 (sumDef_606 Λ a n) ⬝ᵥ IsNormLePred22 b := by
      rw [← e2]
      simp only [dotProduct, Fin.sum_univ_castSucc, IsNormLePred22, hB,          hb, ofReal_zero, mul_zero, add_zero]
    have matrix_linear_eq_lem_662 : combinatoricsGraphDef_306 Λ k (linear_recurrence_exists_of_matrix_lem_4 n k) = 0 := by rw [combinatoricsGraphDef_306, core_arithmetic_eq_lem_17240, sub_self, mul_zero, Int.toNat_zero]
    beta_reduce
    rw [matrix_linear_eq_lem_662, pow_zero, mul_one, hF _ e1, matrix_linear_eq_lem_9940, norm_le_lem_1066, core_arithmetic_eq_lem_15534    artin_galois_eq_lem_6632, e1, e2, norm_le_lem_1066, complexAnalyticDef_58, dotProduct_smul, smul_eq_mul]
    generalize IsNormLePred22 (sumDef_606 Λ a n) = u
    have matrix_linear_eq_lem_8308 : exp (Real.pi * I * (u ⬝ᵥ sym τ *ᵥ u + 2 * (Λ           * k) * (u ⬝ᵥ z) + (Λ * k) ^ 2 * w)) = ex ((Λ * k) ^ 2 * w / 2) *
        exp (2 * Real.pi * I * (Λ * k) * (u ⬝ᵥ z)) * exp (Real.pi         * I * (u ⬝ᵥ sym τ *ᵥ u)) := by
      rw [ex, ← exp_add, ← exp_add]; congr 1; ring
    rw [matrix_linear_eq_lem_8308]; ring
end

theorem core_arithmetic_eq_lem_18228 (core_arithmetic_iff_lem_726 : IsConvexLtPred) (i : Option (Fin g)) : ConvexMeasureDynNs (mvpolyPolySumDef_62 i) := by
  cases i
  exacts [combinatorics_graph_eq_lem_4928 core_arithmetic_iff_lem_726 1, combinatorics_graph_eq_lem_370 core_arithmetic_iff_lem_726 _]
theorem matrix_linear_eq_lem_9498 (i : Option (Fin g)) (u : MatrixLinearNs774 (g + 1)) : mvpolyPolySumDef_62 (i.map Fin.castSucc) u = mvpolyPolySumDef_62 i fun i => u i.castSucc := by
  cases i <;> rfl
theorem abelian_heights_eq_lem_3072 {M K : ℕ} (h : 2 * K < M) {m : ℤ} (d : (M : ℤ) ∣ m - K) : m = K ∨ (K : ℤ) ^ 2 < m ^ 2 := by
  refine (eq_or_ne (m - K) 0).imp sub_eq_zero.1 fun e => sq_lt_sq.2 ?_
  have := Int.le_of_dvd (abs_pos.2 e) ((dvd_abs _ _).2 d)
  have := abs_sub m K
  rw [Nat.abs_cast] at *
  omega

theorem core_arithmetic_lt_lem_688 (qs : CoreArithmeticNs2106) (artin_galois_eq_lem_6632 : CoreArithmeticNs2176) (core_arithmetic_iff_lem_726 : IsConvexLtPred) (sum_eq_lem_1098 : IsDetNeZeroPred8) : CoreArithmeticNs1770 := by
  intro g M K hM hK a
  have M0 : 0 < M := by omega
  have MatrixLinearNs328 : (M : ℂ) ≠ 0 := Nat.cast_ne_zero.2 M0.ne'
  have M2 : 0 < M / 2 := by have := Nat.le_of_dvd M0 hM.2; omega
  have hg : MatrixLinearNs1324 g M := ⟨(CoreArithmeticNs1418.abs_le_lem_1406 3 (by omega)).trans hM.1, hM.2⟩
  let D : Fin M → MatrixLinearNs1568 (g + 1) M := fun β => Sum.elim (linear_recurrence_exists_of_matrix_lem_4 (fun j => a.1 (.inl j)) β) (linear_recurrence_exists_of_matrix_lem_4 (fun j => a.1 (.inr j)) ⟨0, M0⟩)
  let A : Fin (g + 1) → ℝ := fun j => -(((linear_recurrence_exists_of_matrix_lem_4 (fun j => a.1 (.inr j)) ⟨0, M0⟩ j : Fin M) : ℕ) : ℝ) / M
  let B : Fin (g + 1) → ℝ := fun j => (((linear_recurrence_exists_of_matrix_lem_4 (fun j => a.1 (.inl j)) ⟨0, M0⟩ j : Fin M) : ℕ) : ℝ) / M
  let W : Fin M → MatrixLinearNs774 (g + 1) := fun β => Pi.single (last g) (2 * Real.pi * I * ((β : ℕ) / M))
  let y : Fin M → ℂ := fun β => ex (-(K * ((β : ℕ) / M))) / M
  let F : MatrixLinearNs774 (g + 1) → ℂ := fun u => mvpolyPolySumDef_62 (a.2.1.map Fin.castSucc) u * mvpolyPolySumDef_62 (a.2.2.map Fin.castSucc) u * complexAnalyticDef_58 0 u
  let G : MatrixLinearNs774 (g + 1) → ℂ := fun u => ∑ β, y β * (F u * complexAnalyticDef_58 (W β) u)
  have artinGaloisDef_74 : ∀ β, ConvexMeasureDynNs fun u => F u * complexAnalyticDef_58 (W β) u := fun β =>
    combinatorics_graph_eq_lem_4396 core_arithmetic_iff_lem_726 (combinatorics_graph_eq_lem_4396 core_arithmetic_iff_lem_726 (combinatorics_graph_eq_lem_4396 core_arithmetic_iff_lem_726 (core_arithmetic_eq_lem_18228 core_arithmetic_iff_lem_726 _) (core_arithmetic_eq_lem_18228 core_arithmetic_iff_lem_726 _)) (combinatorics_graph_eq_lem_3748 core_arithmetic_iff_lem_726 _)) (combinatorics_graph_eq_lem_3748 core_arithmetic_iff_lem_726 _)
  have tendstoDef_4 : ConvexMeasureDynNs G := sum_mem_lem_1500 core_arithmetic_iff_lem_726 _ fun β => combinatorics_graph_eq_lem_4396 core_arithmetic_iff_lem_726 (combinatorics_graph_eq_lem_4928 core_arithmetic_iff_lem_726 _) (artinGaloisDef_74 β)
  have hA : A (last g) = 0 := by simp only [A, core_arithmetic_eq_lem_17240, Nat.cast_zero, neg_zero, zero_div]
  have hB : B (last g) = 0 := by simp only [B, core_arithmetic_eq_lem_17240, Nat.cast_zero, zero_div]
  have hT : ∀ β, ∃ p, ∀ v, sumDef_210 M (D β) F v = ex p * matrix_linear_le_lem_2338 1 A B (fun u => F u * complexAnalyticDef_58 (W β) u) v := fun β =>
    ⟨_, fun v => congrArg _ (core_arithmetic_eq_lem_13392 1 A (fun j => by
      induction j using Fin.lastCases
      · simp [D, B, W, core_arithmetic_eq_lem_17240]
      · simp [D, B, W, core_arithmetic_eq_lem_19988]) F v)⟩
  choose p hp using hT
  let a₀ : Fin g → ℝ := fun j => -((a.1 (.inr j) : ℕ) : ℝ) / M
  let b₀ : Fin g → ℝ := fun j => ((a.1 (.inl j) : ℕ) : ℝ) / M
  have ha : ∀ i, A i.castSucc = a₀ i := fun i => by simp only [A, a₀, core_arithmetic_eq_lem_19988]
  have hb : ∀ i, B i.castSucc = b₀ i := fun i => by simp only [B, b₀, core_arithmetic_eq_lem_19988]
  obtain ⟨κ, hκ⟩ : ∃ κ, ∀ F v, sumDef_210 M a.1 F v = κ * matrix_linear_le_lem_2338 1 a₀ b₀ F v := ⟨_, fun _ _ => rfl⟩
  obtain ⟨c, -, hc⟩ := sum_eq_lem_34 (κ := CoreArithmeticNs2062 (g + 1) M) (fun β => (D β, a.2.1.map Fin.castSucc, a.2.2.map Fin.castSucc))
    fun β => κ * y β * ex (-p β)
  have ch : ∀ (u : MatrixLinearNs774 (g + 1)) (m : ℤ), u (last g) = (1 : ℕ) * m →
      G u = F u * ((∑ β : Fin M, ex ((m - K : ℤ) * ((β : ℕ) / M))) / M) := fun u m h => by
    rw [Finset.sum_div, Finset.mul_sum]
    refine Finset.sum_congr rfl fun β _ => ?_
    simp only [y, W, complexAnalyticDef_58, ex, dotProduct_single, h]
    rw [mul_left_comm, div_mul_eq_mul_div, ← exp_add]
    congr 3
    push_cast; ring
  have hG : ∀ n, G (IsNormLePred22 (sumDef_606 1 A n)) ≠ 0 → n (last g) = K ∨ (K : ℤ) ^ 2 < n (last g) ^ 2 := fun n h =>
    abelian_heights_eq_lem_3072 hK (by_contra fun d => h (by rw [ch _ _ (exp_lt_lem_46 hA n), combinatorics_graph_ne_zero_of_sum_lem_6 M0 d, zero_div, mul_zero]))
  have hF : ∀ u : MatrixLinearNs774 (g + 1), u (last g) = (1 : ℕ) * (K : ℤ) →
      G u = (fun u => mvpolyPolySumDef_62 a.2.1 u * mvpolyPolySumDef_62 a.2.2 u) fun i => u i.castSucc := fun u h => by
    rw [ch u K h]
    simp [F, matrix_linear_eq_lem_9498, complexAnalyticDef_58, torus_fourier_ne_zero_lem, M0.ne']
  have h0 : ∀ {g} (v : complexAnalyticDef_90 g), MatrixLinearNs2180 M v = matrix_linear_le_lem_2338 (M / 2) 0 0 1 v := fun v => by
    rw [CoreArithmeticNs1418.P.MatrixLinearNs2180, CoreArithmeticNs1748]; congr 1 <;> funext j <;> simp
  have h_ne_zero_hyp_1506 : ∀ n, (1 : MatrixLinearNs774 (g + 1) → ℂ) (IsNormLePred22 (sumDef_606 (M / 2) 0 n)) ≠ 0 → n (last g) = 0 ∨ (0 : ℤ) ^ 2 < n (last g) ^ 2 :=
    fun n _ => (eq_or_ne _ 0).imp_right fun e => by rw [zero_pow two_ne_zero]; positivity
  refine ⟨fun q => κ * PolynomialRingsNs8 1 A B G K (q.1, q.2) / PolynomialRingsNs8 (M / 2) 0 0 1 0 (q.1, q.2), c, fun τ z w => ⟨?_, fun l hl => ?_⟩⟩
  · rintro hτ ⟨l, hl⟩
    have d0 : PolynomialRingsNs8 (M / 2) 0 0 1 0 (mvpoly_poly_le_of_submodule_lem τ z w, 0) = MatrixLinearNs2180 M τ := by
      rw [mvpoly_poly_le_lem_204 artin_galois_eq_lem_6632 rfl 0 h_ne_zero_hyp_1506 τ z w M2 rfl (a := 0) (b := 0) (fun _ => rfl) (fun _ => rfl) (F := 1) fun _ _ => rfl, h0]
      simp only [Int.cast_zero, mul_zero, zero_smul, zero_pow two_ne_zero, zero_mul, zero_div, torus_fourier_ne_zero_lem, one_mul, complexAnalyticDef_58,
        dotProduct_zero, exp_zero, mul_one]
    have cd : ContDiffAt ℂ 1 (fun q => κ * PolynomialRingsNs8 1 A B G K q / PolynomialRingsNs8 (M / 2) 0 0 1 0 q) (mvpoly_poly_le_of_submodule_lem τ z w, 0) :=
      (contDiffAt_const.mul (core_arithmetic_prop_lem_982 artin_galois_eq_lem_6632 hA B hG τ z w qs one_pos tendstoDef_4 hl)).div
        (core_arithmetic_prop_lem_982 artin_galois_eq_lem_6632 rfl 0 h_ne_zero_hyp_1506 τ z w qs M2 (combinatorics_graph_eq_lem_4232 core_arithmetic_iff_lem_726) hl) (d0 ▸ core_arithmetic_ne_zero_lem_236 sum_eq_lem_1098 hg hτ 0)
    refine ⟨ContDiffAt.comp (f := fun q : complexAnalyticDef_90 (g + 1) × ℝ => (q.1, (q.2 : ℂ))) (mvpoly_poly_le_of_submodule_lem τ z w, 0) (cd.restrict_scalars ℝ)
      (contDiff_fst.prodMk (ofRealCLM.contDiff.comp contDiff_snd)).contDiffAt, ?_⟩
    simp only [ofReal_zero]
    rw [d0, mvpoly_poly_le_lem_204 artin_galois_eq_lem_6632 hA B hG τ z w one_pos hB ha hb (F := fun u => mvpolyPolySumDef_62 a.2.1 u * mvpolyPolySumDef_62 a.2.2 u) hF, mvpolyPolyDef_182, hκ]
    simp only [Nat.cast_one, one_mul, Int.cast_natCast]
    ring
  · beta_reduce
    rw [polynomial_rings_le_of_mvpoly_poly_lem_112 artin_galois_eq_lem_6632 hA B hG, polynomial_rings_le_of_mvpoly_poly_lem_112 artin_galois_eq_lem_6632 rfl 0 h_ne_zero_hyp_1506, ← h0, hc,
      CombinatoricsGraphNs120.core_arithmetic_prop_lem_8 core_arithmetic_iff_lem_726 ((core_arithmetic_iff_lem_726 (g + 1)).2.2.2.2.2.2.1 1 A B one_pos) hl Finset.univ y artinGaloisDef_74]
    simp only [Int.cast_zero, mul_zero, zero_pow two_ne_zero, Real.exp_zero, ofReal_one, Nat.cast_one, one_mul,
      Int.cast_natCast, Finset.mul_sum, Finset.sum_div]
    refine Finset.sum_congr rfl fun β _ => ?_
    have e : ex (-p β) * ex (p β) = 1 := by rw [← artin_galois_eq_lem_10166, neg_add_cancel, torus_fourier_ne_zero_lem]
    rw [mvpolyPolyDef_182, show sumDef_210 M _ _ _ = _ from hp β _]
    linear_combination (-(Real.exp (Real.pi * l * K ^ 2) * κ * y β *
      matrix_linear_le_lem_2338 1 A B (fun u => F u * complexAnalyticDef_58 (W β) u) (mvpoly_poly_le_of_submodule_lem τ z (w + l * I)) / MatrixLinearNs2180 M (mvpoly_poly_le_of_submodule_lem τ z (w + l * I))) : ℂ) * e

end ArtinGaloisNs298.C.CoreArithmeticNs1770
