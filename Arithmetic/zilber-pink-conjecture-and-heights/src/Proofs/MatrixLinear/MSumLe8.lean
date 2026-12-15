import Proofs.ConvexMeasure.CoreArithmeticNs3740CoreArithmeticNs42
import Proofs.MatrixLinear.LMatrixLinearNs1762

set_option autoImplicit false
noncomputable section
namespace PureShimura.CoreArithmeticNs3740.M
open Matrix Finset
variable {n : ℕ}

def sum_le_lem_8 (A : CoreArithmeticNs1920 n ℝ) : ℝ := ∑ i, ∑ j, |A i j|
theorem supp_coeff_le_of_mvpoly_poly_lem_104 (A B : CoreArithmeticNs1920 n ℝ) : sum_le_lem_8 (A * B) ≤ sum_le_lem_8 A * sum_le_lem_8 B := by
  rw [sum_le_lem_8, sum_le_lem_8, sum_mul]
  refine sum_le_sum fun i _ => (sum_le_sum fun j _ => abs_sum_le_sum_abs (fun k => A i k * B k j) univ).trans ?_
  rw [sum_comm, sum_mul]
  refine sum_le_sum fun k _ => ?_
  simp only [abs_mul, ← mul_sum]
  exact mul_le_mul_of_nonneg_left (single_le_sum (f := fun k => ∑ j, |B k j|) (fun _ _ => by positivity) (mem_univ k)) (abs_nonneg _)
theorem sqrt_norm_sum_le_lem (v : IsPolynomialRingsEqPred490 n ℝ) (i : Fin n) : v i ^ 2 ≤ v ⬝ᵥ v :=
  (sq (v i)).trans_le (single_le_sum (f := fun k => v k * v k) (fun _ _ => mul_self_nonneg _) (mem_univ i))
theorem matrix_linear_le_lem_2396 (A : CoreArithmeticNs1920 n ℝ) (v : IsPolynomialRingsEqPred490 n ℝ) : (A *ᵥ v) ⬝ᵥ (A *ᵥ v) ≤ sum_le_lem_8 A ^ 2 * (v ⬝ᵥ v) := by
  have p : 0 ≤ v ⬝ᵥ v := sum_nonneg fun _ _ => mul_self_nonneg _
  refine le_trans ?_ (mul_le_mul_of_nonneg_right (sum_sq_le_sq_sum_of_nonneg fun _ _ => by positivity) p)
  rw [sum_mul]
  refine sum_le_sum fun i _ => (sq ((A *ᵥ v) i)).ge.trans ((sum_mul_sq_le_sq_mul_sq univ (A i) v).trans (mul_le_mul ?_ (by simp [sq, dotProduct]) (by positivity)
    (by positivity)))
  simpa only [sq_abs] using sum_sq_le_sq_sum_of_nonneg (s := univ) (f := fun j => |A i j|) fun _ _ => abs_nonneg _
theorem witt_subspace_le_of_coeff_nat_deg_lem {A : CoreArithmeticNs1920 n ℝ} {η : ℝ} (h : ∀ i j, |A i j| ≤ η) : sum_le_lem_8 A ≤ n ^ 2 * η :=
  (sum_le_sum fun i _ => sum_le_sum fun j _ => h i j).trans_eq (by simp; ring)
def CoreArithmeticNs112 (Q : CoreArithmeticNs1920 n ℝ) (R : ℝ) (A : CoreArithmeticNs1920 n ℝ) : Prop := ∀ v, (A *ᵥ v) ⬝ᵥ Q *ᵥ A *ᵥ v ≤ R ^ 2 * (v ⬝ᵥ Q *ᵥ v)
structure MatrixLinearNs1586 (Q : CoreArithmeticNs1920 n ℝ) (N : CoreArithmeticNs1920 n ℝ → ℝ) : Prop where
  matrix_linear_le_lem_368 : Continuous N
  z : N 0 = 0
  nn : ∀ A, 0 ≤ N A
  sub : ∀ A B, N (A - B) ≤ N A + N B
  mul : ∀ A B, N (A * B) ≤ N A * N B
  op : ∀ A, CoreArithmeticNs112 Q (N A) A
  cell : ∀ M R : ℕ, 0 < M → ∃ (s : Finset (Fin n → Fin n → ℤ)) (f : CoreArithmeticNs1920 n ℝ → _), s.card = ((2 * (M * R) + 1) ^ n) ^ n ∧
    (∀ A, CoreArithmeticNs112 Q R A → f A ∈ s ∧ N A ≤ n ^ 2 * R) ∧ ∀ A B, f A = f B → N (A - B) ≤ n ^ 2 * (M : ℝ)⁻¹
theorem matrix_linear_exists_lem_718 {Q : CoreArithmeticNs1920 n ℝ} (h : Q.PosDef) : ∃ N, MatrixLinearNs1586 Q N := by
  obtain ⟨P, P', i, e⟩ : ∃ P P' : CoreArithmeticNs1920 n ℝ, P' * P = 1 ∧ ∀ v, v ⬝ᵥ Q *ᵥ v = (P *ᵥ v) ⬝ᵥ (P *ᵥ v) := by
    obtain ⟨P, P', -, e, rfl, -⟩ := L.matrix_exists_lem_154 h (T := 1) (by simp)
    exact ⟨P', P, e, fun v => by rw [← mulVec_mulVec, dotProduct_mulVec v, vecMul_transpose]⟩
  refine ⟨fun A => sum_le_lem_8 (P * A * P'), by unfold sum_le_lem_8; fun_prop, by simp [sum_le_lem_8], fun A => by unfold sum_le_lem_8; positivity, fun A B => ?_, fun A B => ?_,
    fun A v => ?_, fun M R M0 => ⟨Fintype.piFinset fun _ => Fintype.piFinset fun _ => Icc (-(M * R : ℕ)) (M * R : ℕ),
      fun A i j => ⌊M * (P * A * P') i j⌋, ?_, fun A a => ?_, fun A B e => witt_subspace_le_of_coeff_nat_deg_lem fun p q => ?_⟩⟩
  · simp only [sum_le_lem_8, mul_sub, sub_mul, Matrix.sub_apply, ← sum_add_distrib]
    exact sum_le_sum fun _ _ => sum_le_sum fun _ _ => abs_sub _ _
  · exact (congrArg sum_le_lem_8 (by simp only [mul_assoc, ← mul_assoc P' P, i, one_mul])).trans_le (supp_coeff_le_of_mvpoly_poly_lem_104 (P * A * P') (P * B * P'))
  · have := matrix_linear_le_lem_2396 (P * A * P') (P *ᵥ v)
    rwa [mulVec_mulVec, mul_assoc, i, mul_one, ← mulVec_mulVec, ← e, ← e] at this
  · simp only [Fintype.card_piFinset, prod_const, card_univ, Fintype.card_fin, Int.card_Icc]
    congr 2; omega
  · have b : ∀ p q, |(P * A * P') p q| ≤ R := fun p q => abs_le_of_sq_le_sq (by
      have := a (P' *ᵥ Pi.single q 1)
      rw [e, e, mulVec_mulVec, mulVec_mulVec, mulVec_mulVec, mul_eq_one_comm.1 i] at this
      have := (sqrt_norm_sum_le_lem _ p).trans this
      rw [mulVec_single_one, one_mulVec, single_dotProduct, Pi.single_eq_same, mul_one, mul_one] at this
      exact this) (Nat.cast_nonneg R)
    refine ⟨Fintype.mem_piFinset.2 fun p => Fintype.mem_piFinset.2 fun q => ?_, witt_subspace_le_of_coeff_nat_deg_lem b⟩
    have := abs_le.1 ((abs_mul _ _).trans_le (mul_le_mul (Nat.abs_cast M).le (b p q) (abs_nonneg _) (Nat.cast_nonneg M)))
    exact mem_Icc.2 ⟨Int.le_floor.2 (by exact_mod_cast this.1), Int.floor_le_iff.2 (by push_cast; linarith [this.2])⟩
  · have := (Int.abs_sub_lt_one_of_floor_eq_floor (congrFun₂ e p q)).le
    rw [← mul_sub, abs_mul, Nat.abs_cast, ← le_div_iff₀' (by positivity), one_div] at this
    simpa only [mul_sub, sub_mul, Matrix.sub_apply] using this
theorem MatrixLinearNs1586.sum_ne_zero_of_abs_lem {Q N} (h : MatrixLinearNs1586 (n := n) Q N) {w x : CoreArithmeticNs1920 n ℝ} {δ : ℝ} (d : δ ≤ 1 / 2) (a : N (x - 1) < δ) (b : N (w * x - 1) < δ) :
    N (w - 1) ≤ 4 * δ := by
  have e := h.sub (w * x - 1 - (x - 1)) ((w - 1) * (x - 1))
  rw [show w * x - 1 - (x - 1) - (w - 1) * (x - 1) = w - 1 by noncomm_ring] at e
  nlinarith [h.sub (w * x - 1) (x - 1), h.mul (w - 1) (x - 1), h.nn (w - 1)]

end PureShimura.CoreArithmeticNs3740.M
