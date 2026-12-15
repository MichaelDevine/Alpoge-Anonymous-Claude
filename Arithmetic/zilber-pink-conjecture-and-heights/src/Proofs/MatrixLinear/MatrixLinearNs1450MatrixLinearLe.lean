import Proofs.PolynomialRings.PureShimuraBoundsArtinGaloisNs818
import Proofs.CoreArithmetic.KSumEq62
import Proofs.MatrixLinear.MatrixLinearNs1450PolynomialRings2
import Proofs.MatrixLinear.ZMatrixCardAbs

set_option autoImplicit false
noncomputable section
namespace PureShimura.MatrixLinearNs806.MatrixLinearNs1450
open Matrix PureShimura.L PureShimura.PolynomialRingsNs280
open MatrixLinearNs790 (matrixMatrixDef_106)
open PureShimuraBounds (A ContainsSpecialLinear)
variable {n R c : ℕ}

theorem matrix_linear_le_lem_2194 (x : ℕ) : CoreArithmeticNs1418.E 1 x ≤ A 1 x := by
  have t : ∀ k, CoreArithmeticNs1418.absDef_436 k x ≤ ack 4 (x + k) := fun k => by
    induction k with
    | zero => exact (lt_ack_right 4 x).le
    | succ k ih =>
      have : 2 ^ CoreArithmeticNs1418.absDef_436 k x ≤ 2 ^ ack 4 (x + k) := Nat.pow_le_pow_right two_pos ih
      have := Nat.two_pow_pos (ack 4 (x + k))
      rw [← add_assoc, ack_succ_succ, ack_three, pow_add]
      change 2 ^ CoreArithmeticNs1418.absDef_436 k x ≤ 2 ^ ack 4 (x + k) * 8 - 3
      omega
  exact (t x).trans ((ack_mono_right 4 (by rw [ack_two]; omega)).trans (ack_ack_lt_ack_max_add_two 4 2 x).le)
theorem matrix_linear_le_lem_2364 (b : ContainsSpecialLinear R) : ContainsSpecialLinear (A 1 R) := le_trans b (lt_ack_right 6 R).le
theorem matrix_linear_le_lem_2292 (b : ContainsSpecialLinear R) : (PureShimuraBounds.K.sum_eq_lem_62 0 (matrix_linear_le_lem_2364 b)).convex_measure_le_lem_54 99 ≤ A 9 R := by
  have t : ∀ x j, (ack 4)^[j] x ≤ ack 5 (x + j) := fun x j => by
    induction j with
    | zero => exact (lt_ack_right 5 x).le
    | succ j ih => rw [Function.iterate_succ_apply', ← add_assoc, ack_succ_succ]; exact ack_mono_right 4 ih
  have u : ∀ x, ContainsSpecialLinear x → ack 5 (x + 99) ≤ ack 6 (ack 6 x) := fun x h => ack_le_ack (by omega)
    (le_trans (by rw [ack_two]; unfold ContainsSpecialLinear at h; omega) (ack_le_ack (by omega : 2 ≤ 6) (le_refl x)))
  exact ((t _ 99).trans (u _ (matrix_linear_le_lem_2364 b))).trans
    (Function.monotone_iterate_of_id_le (fun x => (lt_ack_right 6 x).le) (by omega : 3 ≤ 9) R)
theorem poly_abs_le_lem_4 (p : Polynomial ℕ) (x : ℕ) : p.eval x + 1 ≤ (x + 2) ^ p.eval 2 := by
  induction p using Polynomial.induction_on' with
  | add p q hp hq =>
    rw [Polynomial.eval_add, Polynomial.eval_add, pow_add]
    exact le_trans (by nlinarith [Nat.zero_le (p.eval x * q.eval x)]) (Nat.mul_le_mul hp hq)
  | monomial k a =>
    have h : 1 + x ^ k ≤ (x + 2) ^ 2 ^ k := by
      have := Nat.pow_le_pow_left (Nat.le_add_right x 2) k
      have := Nat.pow_pos (n := k) (by omega : 0 < x + 2)
      refine le_trans ?_ (Nat.pow_le_pow_right (by omega) (Nat.lt_two_pow_self (n := k)))
      rw [pow_succ, mul_add]
      omega
    rw [Polynomial.eval_monomial, Polynomial.eval_monomial, pow_mul', add_comm]
    exact le_trans (by exact_mod_cast one_add_mul_le_pow (a := ((x ^ k : ℕ) : ℤ)) (by omega) a) (Nat.pow_le_pow_left h a)
def MatrixLinearNs650 (n c : ℕ) : Prop := ∀ (W : MatrixLinearNs1520 n) X, CutOutInWeight W X → MatrixLinearNs1724 W ((X + 2) ^ c)
theorem matrix_linear_exists_lem_272 (g : ContainsSpecialLinear R) (l : n ≤ R) : ∃ c ≤ A 1 R, MatrixLinearNs650 n c := by
  obtain ⟨c, lc, H⟩ := MatrixLinearNs790.Z.matrix_linear_eq_lem_3956 (Fin n) R g ((Fintype.card_fin n).trans_le l)
  refine ⟨c, lc.trans (matrix_linear_le_lem_2194 R), fun W X ⟨S, b, e⟩ x hx => ?_⟩
  have t : ∀ (A : CoreArithmeticNs1920 n ℚ) s, (A * diagonal s).trace = A.diag ⬝ᵥ s := fun A s => by simp [trace, dotProduct]
  have := (H (Submodule.span ℚ ((fun s => diagonal (submoduleDef_248 s)) '' S)) X X.cast_nonneg (Submodule.span_mono (by
    rintro _ ⟨s, m, rfl⟩
    refine ⟨Submodule.subset_span ⟨s, m, rfl⟩, diagonal s, (diagonal_map Int.cast_zero).symm, fun i j => ?_⟩
    rw [diagonal_apply]
    split_ifs
    · exact_mod_cast b s m i
    · simp))).1 (show diagonal x ∈ MatrixLinearNs790.core_arithmetic_eq_of_tendsto_lem _ from fun _ => MatrixLinearNs790.Z.matrix_linear_eq_zero_of_submodule_matrix_lem_6 (by
      rintro _ ⟨s, m, rfl⟩
      rw [t, diag_diagonal]
      exact (e x).1 hx s m))
  rw [← diag_diagonal x]
  refine Submodule.mem_comap.1 ((Submodule.span_le (p := Submodule.comap (diagLinearMap _ ℚ ℚ) _)).2 ?_ this)
  rintro _ ⟨m, z, rfl, b'⟩
  exact Submodule.subset_span ⟨(e _).2 fun s k => (t (matrixMatrixDef_106 z) (submoduleDef_248 s)).symm.trans (m _ (Submodule.subset_span ⟨s, k, rfl⟩)), z.diag, rfl,
    fun i => by exact_mod_cast b' i i⟩
theorem MatrixLinearNs650.core_arithmetic_prop_lem_2 (H : MatrixLinearNs650 n c) (V : MatrixLinearNs1520 n) (X : ℕ) (h : MatrixLinearNs1724 V X) : CutOutInWeight V ((X + 2) ^ c) := by
  have m : ∀ w, w ∈ ⨅ x ∈ V, sum_eq_lem_42 x ↔ ∀ x ∈ V, x ⬝ᵥ w = 0 := fun w => by simp only [Submodule.mem_iInf]; rfl
  have := H _ X ⟨{a | submoduleDef_248 a ∈ V ∧ ∀ i, |a i| ≤ X}, fun _ => And.right, fun w => (m w).trans
    ⟨fun k s q => (dotProduct_comm _ _).trans (k _ q.1), fun k x q => (dotProduct_comm _ _).trans
      (propIndicator (W := sum_eq_lem_42 w) h (fun a p b => k a ⟨p, b⟩) q)⟩⟩
  refine ⟨{a | (submoduleDef_248 a ∈ ⨅ x ∈ V, sum_eq_lem_42 x) ∧ ∀ i, |a i| ≤ ((X + 2) ^ c : ℕ)}, fun _ => And.right,
    fun x => ⟨fun q s k => (m _).1 k.1 x q, fun k => by_contra fun q => ?_⟩⟩
  obtain ⟨f, f1, f2⟩ := Submodule.exists_dual_map_eq_bot_of_notMem q inferInstance
  have e : ∀ y, y ⬝ᵥ (fun i => f fun j => if i = j then 1 else 0) = f y := fun y => (f.pi_apply_eq_sum_univ y).symm
  exact f1 ((e x).symm.trans (propIndicator (W := sum_eq_lem_42 x) this (fun a p b => k a ⟨p, b⟩)
    ((m _).2 fun y q => (e y).trans (f2.le (Submodule.mem_map_of_mem q)))))

variable {D : PolynomialRingsNs280} (s : PureShimuraBounds.ConvexMeasurePermNs D.L R)
include s
theorem matrix_abs_le_lem_36 (a : IsPolynomialRingsEqPred490 D.n ℤ) (X : ℕ) (b : ∀ i, |a i| ≤ X) (i j) : |ad D.L ℤ a i j| ≤ (D.n * (X * R) : ℕ) := by
  rw [ad, Matrix.sum_apply]
  exact IsMvpolyPolyCardExistsPred10 b fun l => s.2 l i j
theorem abs_le_lem_1894 (i j) : |matrix_linear_mem_lem_2370 D.L ℤ i j| ≤ (D.n * (D.n * (R * R) * 1) : ℕ) := by
  have := IsMvpolyPolyCardExistsPred10 (f := fun k => ∑ l, D.L.c i k l * D.L.c j l k) (g := fun _ => 1) (b := 1) (fun k => IsMvpolyPolyCardExistsPred10 (s.2 i k) fun l => s.2 j l k) fun _ => le_rfl
  simp only [mul_one] at this ⊢
  exact this

end PureShimura.MatrixLinearNs806.MatrixLinearNs1450
