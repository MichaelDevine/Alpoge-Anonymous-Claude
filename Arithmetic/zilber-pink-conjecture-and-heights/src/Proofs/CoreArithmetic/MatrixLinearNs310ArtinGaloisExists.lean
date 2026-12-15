import Proofs.MatrixLinear.MatrixLinearNs310ArtinGaloisStruct252
import Proofs.ConvexMeasure.PolynomialRingsNs2220ConvexMeasure14
import Proofs.MatrixLinear.MatrixLinearNs1634MatrixMatrix250
import Proofs.PolynomialRings.PolynomialRingsNs274TensorPower

set_option autoImplicit false
noncomputable section
namespace PureShimuraBounds.MatrixLinearNs310
open Matrix PureShimura PureShimura.CoreArithmeticNs3740 PolynomialRingsNs274

theorem artin_galois_exists_lem_670 : CoreArithmeticNs1770 := fun e _ Ψ b h d => PolynomialRingsNs2220.artin_galois_exists_lem_670 e d Ψ b h
theorem det_le_of_matrix_lem_4 : IsMatrixLePred32 := fun _ _ _ _ _ _ _ _ hQ hA r MatrixLinearNs2180 hT hu _ h => MatrixLinearNs1634.det_le_of_matrix_lem_4 hQ hA r MatrixLinearNs2180 hT hu h
theorem mvpoly_poly_deriv_eq_lem_24 : FinrankSubmoduleStruct2 := fun n Q K ρ ε v hQ hK b abelianHeightsDef_526 r1 h p hp q hq => by
  obtain ⟨T, U, o, c, s, l⟩ := MatrixLinearNs1634.SchemesCurvesNs32 hQ abelianHeightsDef_526 r1
  obtain ⟨i, -, m⟩ := c p (b p hp)
  have e0 : 0 ≤ ε := (norm_nonneg _).trans (h p hp p hp (s i p m p m))
  exact (PolynomialRingsNs2220.log_card_sum_le_lem hK T U o (fun x u => c x (b x u)) e0 (fun i _ x u y w => h y w.1 x u.1 (s i y w.2 x u.2)) q hq p hp).trans
    (mul_le_mul_of_nonneg_right l e0)

theorem polynomial_rings_le_lem_660 {k R : ℕ} (h : 4 * k ≤ R) : tensorPower^[k] R ≤ A 1 R := (abs_le_of_mono_lem_12 h).trans (ack_mono_left R (by norm_num : 4 ≤ 6))
theorem MatrixLinearNs298.mono {n R R' : ℕ} {K : Type} [CommRing K] {T : CoreArithmeticNs1920 n K} (h : MatrixLinearNs298 R T) (l : R ≤ R') : MatrixLinearNs298 R' T :=
  h.imp fun _ h => ⟨h.1, h.2.1.trans l, fun i => (h.2.2.1 i).trans (Nat.cast_le.2 l), h.2.2.2⟩
theorem core_arithmetic_prop_of_abs_lem_10 {n R S : ℕ} (T : CoreArithmeticNs1920 n ℚ) (b : PureShimuraBounds.ContainsSpecialLinear R) (l : n ≤ S) (s : S ≤ tensorPower (tensorPower R)) (witt_subspace_eq_lem_2272 : 3 ≤ S)
    (h : ∀ i j, (T i j).den ≤ S ∧ |(T i j).num| ≤ S) : MatrixLinearNs298 (A 1 R) T := by
  have a : 3 * S ≤ tensorPower (tensorPower S) := (tensor_liouville_le_lem_8 witt_subspace_eq_lem_2272 le_rfl).trans (matrix_linear_exists_lem_1464 _)
  obtain ⟨P, p0, d, c, e⟩ := MatrixLinearNs1634.coeff_nat_deg_ne_zero_of_matrix_lem (M := tensorPower (tensorPower S)) T l (by omega) h (tensor_liouville_le_lem_8 (tensor_liouville_le_lem_8 le_rfl le_rfl) (polynomial_rings_le_lem_838 S)) (by omega)
  have core_arithmetic_le_lem_5312 := polynomial_rings_le_lem_660 (k := 5) (R := R) (le_trans (by norm_num) b)
  simp only [Function.iterate_succ_apply', Function.iterate_zero_apply] at core_arithmetic_le_lem_5312
  refine MatrixLinearNs298.mono ⟨P, p0, d.trans (le_trans (by omega) (matrix_linear_exists_lem_1464 _)), fun i => (c i).trans (Nat.cast_le.2 (artin_galois_le_of_nat_deg_lem (by omega) (by omega))), ?_⟩
    ((submodule_abs_le_lem_32 (submodule_abs_le_lem_32 (submodule_abs_le_lem_32 s))).trans core_arithmetic_le_lem_5312)
  exact (Polynomial.aeval_def _ _).trans ((congrArg (fun f => P.eval₂ f T) (RingHom.eq_intCast' _)).trans e)
theorem coeff_nat_deg_ne_zero_of_matrix_lem : IsAbsLePred160 := fun _ _ T b l h => core_arithmetic_prop_of_abs_lem_10 T b l ((matrix_linear_exists_lem_1464 _).trans (matrix_linear_exists_lem_1464 _)) (le_trans (by norm_num) b) h

theorem ht {R : ℕ} {a x y : ℚ} (a1 : a.den = 1) (a2 : |a| ≤ 1) (r : 1 ≤ R) (hx : x.den ≤ R ∧ |x.num| ≤ R) (hy : y.den ≤ R ∧ |y.num| ≤ R) :
    (a + x + (a + y)).den ≤ 4 * R * (R * R) ∧ |(a + x + (a + y)).num| ≤ (4 * R * (R * R) : ℕ) := by
  have e : ∀ q : ℚ, ((|q.num| : ℤ) : ℚ) = |q| * q.den := fun q => by
    rw [Int.cast_abs, ← Rat.mul_den_eq_num, abs_mul, Nat.abs_cast]
  have f : ∀ q : ℚ, |q.num| ≤ R → |q| ≤ R := fun q h => (le_mul_of_one_le_right (abs_nonneg q) (Nat.one_le_cast.2 q.den_pos)).trans
    ((e q).ge.trans (by exact_mod_cast h))
  have d := (Rat.add_den_dvd _ _).trans (mul_dvd_mul (Rat.add_den_dvd a x) (Rat.add_den_dvd a y))
  rw [a1, one_mul, one_mul] at d
  replace d := (Nat.le_of_dvd (Nat.mul_pos x.den_pos y.den_pos) d).trans (Nat.mul_le_mul hx.1 hy.1)
  refine ⟨d.trans (Nat.le_mul_of_pos_left _ (by omega)), Int.cast_le (R := ℚ).1 ?_⟩
  have r' : (1 : ℚ) ≤ R := Nat.one_le_cast.2 r
  rw [e]
  push_cast
  refine mul_le_mul ?_ (by exact_mod_cast d) (Nat.cast_nonneg _) (by positivity)
  linarith [abs_add_le (a + x) (a + y), abs_add_le a x, abs_add_le a y, f x hx.2, f y hy.2]
theorem core_arithmetic_prop_of_abs_lem_46 {n R : ℕ} (t : Fin 2 → CoreArithmeticNs1920 n ℚ) (b : PureShimuraBounds.ContainsSpecialLinear R) (l : n ≤ R) (h : ∀ k i j, (t k i j).den ≤ R ∧ |(t k i j).num| ≤ R) :
    MatrixLinearNs298 (A 1 R) (1 + t 0 + (1 + t 1)) := by
  have r : 4 ≤ R := le_trans (by norm_num) b
  have u : 4 * R ≤ 4 * R * (R * R) := Nat.le_mul_of_pos_right _ (Nat.mul_pos (by omega) (by omega))
  refine core_arithmetic_prop_of_abs_lem_10 (S := 4 * R * (R * R)) _ b (by omega) (tensor_liouville_le_lem_8 (tensor_liouville_le_lem_8 r le_rfl) (tensor_liouville_le_lem_8 le_rfl le_rfl)) (by omega) fun i j =>
    ht (a := (1 : CoreArithmeticNs1920 n ℚ) i j) ?_ ?_ (by omega) (h 0 i j) (h 1 i j) <;> rw [one_apply] <;> split_ifs <;> simp

theorem exp_mono_le_lem_2 (k : ℕ) : Monotone (X k) := Real.exp_monotone.iterate k
theorem exp_abs_le_lem_10 (k R : ℕ) : X k R ≤ (tensorPower^[k] R : ℕ) := by
  induction k with
  | zero => exact le_rfl
  | succ k ih =>
    rw [X, Function.iterate_succ_apply', Function.iterate_succ_apply']
    refine (Real.exp_le_exp.2 ih).trans ?_
    generalize tensorPower^[k] R = m
    have : 3 ^ m ≤ tensorPower m := by
      cases m with
      | zero => simp [tensorPower]
      | succ m => exact artin_galois_le_of_nat_deg_lem (by omega) (by omega)
    rw [← Real.exp_one_pow]
    exact (pow_le_pow_left₀ (Real.exp_pos 1).le Real.exp_one_lt_three.le m).trans (by exact_mod_cast this)
theorem core_arithmetic_le_lem_6684 {k R : ℕ} (h : 4 * k ≤ R) : X k R ≤ (A 1 R : ℕ) := (exp_abs_le_lem_10 k R).trans (Nat.cast_le.2 (polynomial_rings_le_lem_660 h))
theorem CoreArithmeticNs2696.mono {b b' : ℝ} {D : PolynomialRingsNs280} {y t P} (h : CoreArithmeticNs2696 b D y t P) (matrix_linear_eq_lem_4104 : 0 ≤ b) (l : b ≤ b') : CoreArithmeticNs2696 b' D y t P := fun W w k => by
  obtain ⟨v, a, c, d, x, e, f, g⟩ := h W w k
  exact ⟨v, a, c, d, x, e, f, fun z m => (g z m).trans (mul_le_mul_of_nonneg_right l
    (not_lt.1 fun o => by nlinarith [g z m]))⟩

end PureShimuraBounds.MatrixLinearNs310
