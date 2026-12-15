import Proofs.CoreArithmetic.PolynomialRingsNs736MatrixLe198
import Proofs.CoreArithmetic.PolynomialRingsNs1000ExpNormLe
import Proofs.PolynomialRings.CoreArithmeticNs3500CoreArithmeticExists
import Proofs.CoreArithmetic.PMatrixLinearLe

set_option autoImplicit false
set_option pp.maxSteps 150
noncomputable section
namespace PureShimuraBounds.PolynomialRingsNs736.ComplexAnalyticNs52
open PureShimura PureShimura.Z Matrix
open CombinatoricsGraphNs1064 (matrixMatrixDef_4)
open H (matrix_linear_eq_lem_120)
variable {F : ℕ → ℕ} {S : WittSubspaceNs1120} {D : PolynomialRingsNs280} {C : D.LinearRecurrenceNs6} {R a b c d e k : ℕ} {x y : IsPolynomialRingsEqPred490 D.n ℝ}

def AbelianHeightsNs16 (a b : ℕ) : Prop := 9 ≤ a ∧ 4 * a + 4 ≤ b ∧ a * (a * a) ≤ b ∧ (a * (1 + a)) ^ a ≤ b ∧ a * a ^ a ≤ b
theorem matrix_linear_mem_lem_2158 (h : 9 ≤ a) : AbelianHeightsNs16 a (PolynomialRingsNs274.tensorPower^[2] a) := by
  have l1 : PolynomialRingsNs274.tensorPower a ≤ PolynomialRingsNs274.tensorPower^[2] a := PolynomialRingsNs274.matrix_linear_exists_lem_1464 _
  have sqrtNormIntegralDef := PolynomialRingsNs274.sqrt_norm_sum_le_lem a
  refine ⟨h, le_trans (le_trans (by nlinarith only) sqrtNormIntegralDef) l1, le_trans ((pow_three a).ge.trans (PolynomialRingsNs274.artin_galois_le_of_nat_deg_lem (Nat.le_add_right _ _)
    (Nat.add_le_add_right (le_trans (by decide) h) 2))) l1, PolynomialRingsNs274.artin_galois_le_of_nat_deg_lem (x := PolynomialRingsNs274.tensorPower a) (le_trans (le_trans (by nlinarith only) sqrtNormIntegralDef)
      (Nat.le_add_right _ _)) ((PolynomialRingsNs274.matrix_linear_exists_lem_1464 a).trans (Nat.le_add_right _ _)), le_trans ((pow_succ' a a).ge.trans
        (PolynomialRingsNs274.artin_galois_le_of_nat_deg_lem (Nat.le_add_right _ _) (Nat.le_succ _))) l1⟩
theorem AbelianHeightsNs16.up (h : AbelianHeightsNs16 a b) (l : b ≤ c) : AbelianHeightsNs16 a c := ⟨h.1, h.2.1.trans l, h.2.2.1.trans l, h.2.2.2.1.trans l, h.2.2.2.2.trans l⟩
theorem matrix_linear_le_lem_32 (g : PolynomialRingsNs712 F) (s : ArtinGaloisNs818 D R) (j : ℕ) : AbelianHeightsNs16 (F^[j] R) (F^[j + 1] R) :=
  have B := (core_arithmetic_le_lem_846 g s j).1
  (matrix_linear_mem_lem_2158 (le_trans (by decide) B)).up ((PolynomialRingsNs274.mvpoly_poly_le_lem_174 B).trans (artin_galois_le_lem_1066 g R))
theorem matrix_linear_le_of_mvpoly_poly_lem_2 (g : PolynomialRingsNs712 F) (matrix_linear_exists_lem_470 : PureShimuraBounds.IsArtinGaloisExistsPred504 F) (matrix_linear_eq_lem_2250 : complexAnalyticDef_10 F) : MatrixLinearNs698 (IsCombinatoricsGraphLePred60 F) := fun D R b s l y m =>
  let ⟨γ, p, q⟩ := (matrix_linear_exists_lem_470 D R s).1 y m; ⟨γ, p, matrix_linear_eq_lem_2250 D _ b (core_arithmetic_le_lem_846 g s 1) (artin_galois_le_lem_1132 (j := 2) g l) _ q⟩
theorem core_arithmetic_eq_lem_1490 (g : PolynomialRingsNs712 F) (matrix_linear_eq_lem_2250 : complexAnalyticDef_10 F) (cn : MatrixLinearNs826 F) : complexAnalyticDef_124 (IsCombinatoricsGraphLePred60 F) := fun D R b s l y m γ p => by
  obtain ⟨a, q, r⟩ := matrix_linear_eq_lem_2250 D R _ s le_rfl y m
  have := (cn D _ b (core_arithmetic_le_lem_846 g s 1) (artin_galois_le_lem_1132 (j := 2) g l) a q).sys _ (CombinatoricsGraphNs1064.P.polynomial_rings_mem_lem_578 p (CoreArithmeticNs3500.polynomial_rings_mem_lem_506 r)) γ⁻¹
    (CoreArithmeticNs3500.polynomial_rings_eq_lem_90 (M := 1) (inv_mem (Subgroup.subset_closure ⟨p, fun _ _ => by simp⟩)))
  rw [← CombinatoricsGraphNs1064.P.core_arithmetic_eq_lem_24950, inv_mul_cancel, CombinatoricsGraphNs1064.P.core_arithmetic_eq_lem_248] at this
  exact this r
theorem core_arithmetic_eq_lem_21164 (h : AbelianHeightsNs16 a b) (up : IsExpNormExistsPred20 a C) : IsExpNormExistsPred8 b C := fun y m Y IsPolynomialRingsExistsPred146 e => by
  obtain ⟨γ, p, -, -, -, q⟩ := up y m
  have a1 : (9 : ℝ) ≤ a := by exact_mod_cast h.1
  have := (e.trans q).trans (mul_le_mul_of_nonneg_right ((le_add_of_nonneg_right zero_le_one).trans (Real.add_one_le_exp _)) (Real.exp_pos _).le)
  rw [← Real.exp_add, Real.exp_le_exp] at this
  refine ⟨γ, p, ((div_le_iff₀' (by positivity)).1 (show _ / (a : ℝ) ≤ a + Y by linarith)).trans (le_trans ?_
    (mul_le_mul_of_nonneg_right (Nat.cast_le.2 h.2.2.1) (by positivity)))⟩
  push_cast
  rw [mul_assoc]
  have : (1 : ℝ) ≤ a * a := by nlinarith
  exact mul_le_mul_of_nonneg_left (by nlinarith) (by positivity)
theorem artin_galois_le_lem_818 (g : PolynomialRingsNs712 F) (up : TensorLiouvilleNs96 F S) : IsExpNormAbsExistsPred2 (IsCombinatoricsGraphLePred60 F) S := fun D R _ s l => core_arithmetic_eq_lem_21164 ((matrix_linear_le_lem_32 g s 1).up (artin_galois_le_lem_1132 g l)) (up D R _ s le_rfl)
theorem card_lt_lem_36 (MatrixLinearNs2466 : R ≤ a) (h1 : AbelianHeightsNs16 a c) (h2 : AbelianHeightsNs16 d e) (ad : a ≤ d) (h3 : AbelianHeightsNs16 e k) (h4 : AbelianHeightsNs16 k b) (up : IsExpNormExistsPred20 a C) (lo : IsExpNormLePred2 a C) (cn : IsComplexAnalyticEqPred214 D c d) :
    IsComplexAnalyticExistsPred64 R b C := by
  obtain ⟨a1, a2, a3, -⟩ := h1
  obtain ⟨-, d1, -, -, d2⟩ := h2
  obtain ⟨-, e1, e2, -⟩ := h3
  obtain ⟨linear_recurrence_eq_lem_476, linear_recurrence_eq_lem_486, -, -, linear_recurrence_eq_lem_500⟩ := h4
  refine ⟨d.factorial, (d.factorial_le_pow.trans (Nat.le_mul_of_pos_left _ (by omega))).trans (d2.trans (by omega)), d.factorial_pos,
    fun m l y hy => ?_⟩
  obtain ⟨γ, p, u, q, r, t⟩ := up y hy
  obtain ⟨α, i, w⟩ := (cn u (artin_galois_exists_lem_44 q (by omega))).matrix_linear_eq_lem_3254
  refine ⟨α * submoduleDef_162 γ, PolynomialRingsNs1000.det_eq_lem_318 ⟨i.1, fun j j' => let ⟨_, z, _, z', h_step_hyp_54474⟩ := i.2 j j'; Nat.dvd_factorial (α j j').den_pos (K.MatrixLinearNs2644.den z z' h_step_hyp_54474)⟩
    (CoreArithmeticNs3500.polynomial_rings_eq_lem_90 p), t.trans ?_⟩
  rw [PolynomialRingsNs1000.core_arithmetic_mem_lem_614]
  have coreArithmeticDef_352 : a * Real.exp k ≤ b := by
    rw [← Real.exp_one_pow]
    exact (mul_le_mul (Nat.cast_le.2 (show a ≤ k by omega)) (pow_le_pow_left₀ (Real.exp_pos 1).le (Real.exp_one_lt_d9.le.trans
      (le_trans (by norm_num) (Nat.cast_le.2 linear_recurrence_eq_lem_476))) k) (by positivity) k.cast_nonneg).trans (by exact_mod_cast linear_recurrence_eq_lem_500)
  refine le_trans ?_ (mul_le_mul coreArithmeticDef_352 (pow_le_pow_left₀ (Real.exp_pos _).le (lo _ (i.1.2.2.2 _ (CoreArithmeticNs3500.polynomial_rings_mem_lem_506 r))) m) (by positivity) b.cast_nonneg)
  rw [mul_assoc, ← Real.exp_nat_mul, ← Real.exp_add]
  refine mul_le_mul_of_nonneg_left (Real.exp_le_exp.2 ?_) a.cast_nonneg
  have v1 := mul_le_mul_of_nonneg_left (w _ r) (by positivity : (0 : ℝ) ≤ m * a)
  have v2 : (m : ℝ) * (a * (1 + d)) ≤ k := by
    exact_mod_cast (Nat.mul_le_mul (show m ≤ e by omega) (Nat.mul_le_mul (show a ≤ e by omega) (show 1 + d ≤ e by omega))).trans e2
  have v3 : (m : ℝ) * a * (‖arithmeticAction γ y‖ / c) ≤ ‖arithmeticAction γ y‖ / a := by
    rw [← mul_div_assoc, div_le_div_iff₀ (Nat.cast_pos.2 (by omega)) (Nat.cast_pos.2 (by omega)), mul_right_comm, mul_comm, mul_assoc]
    exact mul_le_mul_of_nonneg_left (by exact_mod_cast (Nat.mul_le_mul_right _ (l.trans MatrixLinearNs2466)).trans a3) (norm_nonneg _)
  change _ ≤ k + m * -(a * (1 + ‖matrix_linear_eq_lem_120 D α (arithmeticAction γ y)‖))
  linarith
theorem matrix_linear_eq_of_finrank_lem (g : PolynomialRingsNs712 F) (up : TensorLiouvilleNs96 F S) (lo : IsFinrankExistsPred28 F S) (cn : MatrixLinearNs826 F) : IsIdealTotDegLtPred (IsCombinatoricsGraphLePred60 F) S := fun D R _ s l =>
  card_lt_lem_36 (J.abs_le_of_mono_lem_12 g zero_le_one R) (matrix_linear_le_lem_32 g s 1) (matrix_linear_le_lem_32 g s 3) (J.abs_le_of_mono_lem_12 g (by omega) R) (matrix_linear_le_lem_32 g s 4) ((matrix_linear_le_lem_32 g s 5).up (artin_galois_le_lem_1132 g l)) (up D R _ s le_rfl)
    (lo D R _ s le_rfl) (cn.at g s 2 3)
variable (cn : CombinatoricsGraphNs1064.IsDiffAbsExistsPred)
include cn
theorem mono_le_lem_54 (m : y ∈ D.X) : ‖C.θ 3 y‖ ^ 2 * matrixMatrixDef_4 D y ^ k ≤ ‖C.θ 3 y‖ ^ 2 :=
  let ⟨_, _, g, _⟩ := (cn D).2.2.2.2; mul_le_of_le_one_right (sq_nonneg _) (pow_le_one₀ (g y m).1.le (g y m).2.1)
theorem norm_eq_lem_282 (f : ∀ i, D.ArtinGaloisNs1316 3 k (C.θ 3 · i)) {γ : matrixLinearDef_768 D.n} (p : γ ∈ D.core_arithmetic_eq_of_matrix_lem_476 3) (m : y ∈ D.X) :
    ‖C.θ 3 (arithmeticAction γ y)‖ ^ 2 * matrixMatrixDef_4 D (arithmeticAction γ y) ^ k = ‖C.θ 3 y‖ ^ 2 * matrixMatrixDef_4 D y ^ k := by
  rw [show C.θ 3 (arithmeticAction γ y) = D.detDef_26 (CombinatoricsGraphNs1064.IsAbsPropPred2 D γ) y ^ k • C.θ 3 y from funext fun i => (f i).2 γ p y m, ← (CombinatoricsGraphNs1064.P.schemesCurvesDef_654 cn (CoreArithmeticNs3500.polynomial_rings_eq_lem_90 p) m).2.2,
    norm_smul, norm_pow]
  ring
theorem core_arithmetic_eq_lem_15354 (MatrixLinearNs2466 : R ≤ a) (h1 : AbelianHeightsNs16 a c) (h2 : AbelianHeightsNs16 c d) (h3 : AbelianHeightsNs16 d b) (up : IsExpNormExistsPred20 a C) (nu : IsNormLePred50 a C) : IsNormExistsPred38 R b C := fun k f y m => by
  obtain ⟨γ, p, -, -, -, q⟩ := up y m
  obtain ⟨a1, a2, a3, -⟩ := h1
  obtain ⟨-, c2, matrix_linear_eq_lem_12938, -⟩ := h2
  have m' := CombinatoricsGraphNs1064.P.polynomial_rings_mem_lem_578 (CoreArithmeticNs3500.polynomial_rings_eq_lem_90 p) m
  refine ⟨γ, p, ?_⟩
  rw [← norm_eq_lem_282 cn f p m]
  have matrixLinearDef_936 : 0 ≤ matrixMatrixDef_4 D (arithmeticAction γ y) := norm_nonneg _
  have v1 := (mono_le_lem_54 (C := C) (k := k) cn m').trans ((pow_le_pow_left₀ (norm_nonneg _) (nu _ m').1 2).trans ((sq _).trans_le (artin_galois_eq_lem_318 le_rfl)))
  generalize arithmeticAction γ y = z at *
  have v2 : (1 + ‖z‖) * (1 + ‖C.θ 3 z‖ ^ 2 * matrixMatrixDef_4 D z ^ k) ≤ mvpoly_poly_coeff_ne_zero_lem (2 + (a + a)) z := by
    refine le_trans ?_ ((mul_le_mul_of_nonneg_right (norm_le_lem_900 one_le_two) norm_le_lem_444.le).trans (artin_galois_eq_lem_318 le_rfl))
    rw [mul_comm (_ : ℝ) (1 + ‖z‖), mul_assoc]
    exact mul_le_mul_of_nonneg_left (by push_cast; linarith [core_arithmetic_le_lem_1252 (b := a + a) (y := z)]) (by positivity)
  have a0 : (1 : ℝ) ≤ a := Nat.one_le_cast.2 (by omega)
  have c0 : (1 : ℝ) ≤ c := Nat.one_le_cast.2 (by omega)
  have v3 : 1 + ‖z‖ ≤ a * c * Real.exp (‖z‖ / (a * c)) := le_trans (by rw [mul_add, mul_div_cancel₀ _ (by positivity)]; nlinarith)
    (mul_le_mul_of_nonneg_left (Real.add_one_le_exp _) (by positivity))
  refine (mul_le_mul q ((pow_le_pow_left₀ (by positivity) v2 R).trans ((norm_le_lem_62 (b := c) (le_trans (by nlinarith) a3)).trans
    (pow_le_pow_left₀ (by positivity) (mul_le_mul_of_nonneg_left v3 c.cast_nonneg) c))) (by positivity) (by positivity)).trans ?_
  rw [← mul_assoc (c : ℝ), mul_pow, ← Real.exp_nat_mul, mul_mul_mul_comm, ← Real.exp_add,
    show -(‖z‖ / a) + c * (‖z‖ / (a * c)) = 0 by field_simp; ring, Real.exp_zero, mul_one]
  exact_mod_cast (Nat.mul_le_mul (show a ≤ d by omega) ((Nat.pow_le_pow_left ((Nat.mul_le_mul_left c (Nat.mul_le_mul_right c
    (show a ≤ c by omega))).trans matrix_linear_eq_lem_12938) c).trans (Nat.pow_le_pow_right (by omega) (show c ≤ d by omega)))).trans h3.2.2.2.2
theorem polynomial_rings_eq_lem_184 (g : PolynomialRingsNs712 F) (up : TensorLiouvilleNs96 F S) (nu : IsDetNormEqPred F S) : complexAnalyticDef_18 (IsCombinatoricsGraphLePred60 F) S := fun D R _ s l =>
  core_arithmetic_eq_lem_15354 cn (J.abs_le_of_mono_lem_12 g zero_le_one R) (matrix_linear_le_lem_32 g s 1) (matrix_linear_le_lem_32 g s 2) ((matrix_linear_le_lem_32 g s 3).up (artin_galois_le_lem_1132 g l)) (up D R _ s le_rfl) (nu D R _ s le_rfl)
omit cn in
theorem core_arithmetic_prop_lem_3530 (bs : MatrixLinearNs826.ComplexAnalyticNs18 3 k (C.θ 3)) (matrixLinearDef_800 : k ≤ a) (h1 : AbelianHeightsNs16 a c) (h2 : AbelianHeightsNs16 c d) (h3 : AbelianHeightsNs16 d e) (polynomial_rings_eq_lem_2330 : IsNormLePred26 D a c) (hk : IsNormLePred46 c d C)
    (co : IsNormAbsLePred8 D c) (m : x ∈ IsCoreArithmeticEqPred2670 D a) (n : y ∈ D.X) : ‖C.θ 3 y‖ ^ 2 ≤ e * (‖C.θ 3 x‖ ^ 2 * matrixMatrixDef_4 D x ^ k) * mvpoly_poly_coeff_ne_zero_lem c y ^ 2 := by
  obtain ⟨a1, a2, -⟩ := h1
  obtain ⟨-, c2, -, matrix_linear_eq_lem_12938, -⟩ := h2
  have matrixLinearDef_936 : ∀ x, 0 ≤ matrixMatrixDef_4 D x := fun _ => norm_nonneg _
  have w : 0 ≤ ‖C.θ 3 x‖ ^ 2 * matrixMatrixDef_4 D x ^ k := mul_nonneg (sq_nonneg _) (pow_nonneg (matrixLinearDef_936 x) k)
  rw [← Real.sq_sqrt (mul_nonneg e.cast_nonneg w), ← mul_pow]
  refine pow_le_pow_left₀ (norm_nonneg _) ((pi_norm_le_iff_of_nonneg (mul_nonneg (Real.sqrt_nonneg _) norm_le_lem_444.le)).2 fun i =>
    polynomial_rings_eq_lem_2330 k matrixLinearDef_800 _ _ (bs.2.2.1 i) x m (fun α p q => (norm_le_pi_norm _ i).trans (Real.le_sqrt_of_sq_le ?_)) y n) 2
  have v1 := hk α p k (by omega) bs x m.1
  have v2 := (co.1 _ (p.1.2.2.2 x m.1)).2.1
  have v3 : ‖matrix_linear_eq_lem_120 D α x‖ ≤ c := (norm_le_insert' _ x).trans ((add_le_add m.2 (q.trans (div_le_one_of_le₀ (Nat.one_le_cast.2 (by omega))
    a.cast_nonneg))).trans (by exact_mod_cast (show a + 1 ≤ c by omega)))
  have matrix_linear_le_lem_1238 := one_le_pow₀ (n := k) (v2.trans (mul_le_mul_of_nonneg_right (artin_galois_le_lem_3524 v3 matrix_linear_eq_lem_12938) (matrixLinearDef_936 _)))
  refine (le_mul_of_one_le_right (sq_nonneg _) matrix_linear_le_lem_1238).trans ?_
  rw [mul_pow, mul_left_comm]
  refine (mul_le_mul_of_nonneg_left v1 (by positivity)).trans ((mul_assoc _ _ _).ge.trans (mul_le_mul_of_nonneg_right ?_ w))
  exact_mod_cast (mul_comm _ _).trans_le ((Nat.mul_le_mul_left d (Nat.pow_le_pow_right (by omega) (show k ≤ d by omega))).trans h3.2.2.2.2)
theorem core_arithmetic_prop_of_norm_lem_18 {r : ℕ → ℕ} (h : ∀ j, AbelianHeightsNs16 (r j) (r (j + 1))) (l : r 10 ≤ b) (nm : MatrixLinearNs1586 C 3 (r 1)) (hk : ∀ j, IsNormLePred46 (r j) (r (j + 1)) C)
    (polynomial_rings_eq_lem_2330 : IsNormLePred26 D (r 5) (r 6)) (matrix_linear_eq_lem_2250 : IsComplexAnalyticExistsPred58 D (r 1)) (c1 : ∀ j, IsComplexAnalyticEqPred214 D (r j) (r (j + 1))) (co : IsNormAbsLePred8 D (r 6)) (sumDef_200 : ‖D.y₀‖ ≤ r 5) :
    IsNormLePred50 b C := fun y m => by
  obtain ⟨k, linear_recurrence_eq_lem_486, bs⟩ := nm.bs
  have o : ∀ j, 4 * r j + 4 ≤ r (j + 1) := fun j => (h j).2.1
  have matrix_linear_le_lem_2040 : 4 * r 1 + 4 ≤ r 2 := o 1
  have polynomial_rings_le_lem_1078 : 4 * r 2 + 4 ≤ r 3 := o 2
  have core_arithmetic_le_lem_1400 : 4 * r 3 + 4 ≤ r 4 := o 3
  have core_arithmetic_le_lem_2942 : 4 * r 4 + 4 ≤ r 5 := o 4
  have core_arithmetic_le_lem_1704 : 4 * r 5 + 4 ≤ r 6 := o 5
  have core_arithmetic_le_lem_6436 : 4 * r 6 + 4 ≤ r 7 := o 6
  have core_arithmetic_le_lem_3714 : 4 * r 7 + 4 ≤ r 8 := o 7
  have core_arithmetic_le_lem_4550 : 4 * r 8 + 4 ≤ r 9 := o 8
  have core_arithmetic_le_lem_5488 : 4 * r 9 + 4 ≤ r 10 := o 9
  have s : ∀ x ∈ IsCoreArithmeticEqPred2670 D (r 5), ∀ y ∈ D.X, _ ≤ (r 8 : ℝ) * _ * _ := fun x p y q => core_arithmetic_prop_lem_3530 bs (by omega) (h 5) (h 6) (h 7) polynomial_rings_eq_lem_2330 (hk 6) co p q
  have w : ∀ x, 0 ≤ ‖C.θ 3 x‖ ^ 2 * matrixMatrixDef_4 D x ^ k := fun x => mul_nonneg (sq_nonneg _) (pow_nonneg (norm_nonneg _) k)
  have ind : ∀ j : ℕ, ∀ y ∈ D.X, ‖y‖ ≤ 2 ^ j * r 5 → 1 ≤ r 9 * (r 5 ^ j * (‖C.θ 3 y‖ ^ 2 * matrixMatrixDef_4 D y ^ k)) := fun j => by
    induction j with
    | zero =>
      intro y m q
      have := s y ⟨m, by simpa using q⟩ _ CombinatoricsGraphNs1064.P.mvpoly_poly_coeff_le_lem_62
      rw [nm.sc, one_pow, mul_right_comm] at this
      rw [pow_zero, one_mul]
      refine this.trans (mul_le_mul_of_nonneg_right ((mul_le_mul_of_nonneg_left (pow_le_pow_left₀ norm_le_lem_444.le (artin_galois_le_lem_3524 (b := r 8)
        (sumDef_200.trans (Nat.cast_le.2 (show r 5 ≤ r 6 by omega))) ((h 6).2.2.2.1.trans (show r 7 ≤ r 8 by omega))) 2) (Nat.cast_nonneg _)).trans ?_) (w y))
      rw [sq]
      exact_mod_cast (h 8).2.2.1
    | succ j ih =>
      intro y m q
      obtain ⟨γ, p, u, t, v⟩ := matrix_linear_eq_lem_2250 y m
      obtain ⟨α, i, z⟩ := (c1 3 u (artin_galois_exists_lem_44 t (by omega))).matrix_linear_eq_lem_3254
      have v1 : ‖arithmeticAction γ y‖ / r 3 ≤ (1 + ‖y‖) / 4 := by
        rw [div_le_div_iff₀ (Nat.cast_pos.2 (by omega)) four_pos]
        refine (mul_le_mul_of_nonneg_right ((c1 1 u t).sys y m γ (CoreArithmeticNs3500.polynomial_rings_eq_lem_90 p) v) zero_le_four).trans ?_
        rw [mul_right_comm, mul_comm]
        exact mul_le_mul_of_nonneg_left (by exact_mod_cast (show r 2 * 4 ≤ r 3 by omega)) (by positivity)
      have v2 : (4 : ℝ) * r 4 + 4 ≤ 2 ^ j * r 5 := le_trans (by exact_mod_cast core_arithmetic_le_lem_2942) (le_mul_of_one_le_left (Nat.cast_nonneg _) (one_le_pow₀ one_le_two))
      have v3 : ‖matrix_linear_eq_lem_120 D α (arithmeticAction γ y)‖ ≤ r 4 + _ := z _ v
      have matrix_linear_le_lem_1238 : (0 : ℝ) ≤ r 4 := Nat.cast_nonneg _
      rw [pow_succ, mul_right_comm] at q
      refine (ih (matrix_linear_eq_lem_120 D α (arithmeticAction γ y)) (i.1.2.2.2 _ (CoreArithmeticNs3500.polynomial_rings_mem_lem_506 v)) (by linarith)).trans (mul_le_mul_of_nonneg_left ?_ (Nat.cast_nonneg _))
      rw [pow_succ _ j, mul_assoc, ← norm_eq_lem_282 cn bs.2.2.1 p m]
      exact mul_le_mul_of_nonneg_left (hk 4 α i k (by omega) bs _ (CoreArithmeticNs3500.polynomial_rings_mem_lem_506 v)) (pow_nonneg (Nat.cast_nonneg _) j)
  refine ⟨le_trans (le_of_sq_le_sq ((s _ ⟨CombinatoricsGraphNs1064.P.mvpoly_poly_coeff_le_lem_62, sumDef_200⟩ y m).trans ?_) (mul_pos norm_le_lem_444 norm_le_lem_444).le) (artin_galois_eq_lem_318 (a := r 8) (a' := r 6) (by omega)), ?_⟩
  · rw [mul_pow]
    refine mul_le_mul_of_nonneg_right ((mul_le_of_le_one_right (Nat.cast_nonneg _) ((mono_le_lem_54 cn CombinatoricsGraphNs1064.P.mvpoly_poly_coeff_le_lem_62).trans_eq (by rw [nm.sc, one_pow]))).trans
      ((core_arithmetic_le_lem_3840 (by omega)).trans (le_self_pow₀ core_arithmetic_le_lem_1252 two_ne_zero))) (sq_nonneg _)
  obtain ⟨j, mvpolyPolyDef_950, core_arithmetic_eq_lem_9840⟩ := exists_nat_pow_near (CombinatoricsGraphNs1064.P.matrix_linear_le_lem_14 y) one_lt_two
  have v1 : (r 5 : ℝ) ^ j ≤ mvpoly_poly_coeff_ne_zero_lem (r 5) y := (pow_le_pow_left₀ (Nat.cast_nonneg _) (by exact_mod_cast (r 5).lt_two_pow_self.le) j).trans
    ((pow_right_comm 2 (r 5) j).trans_le (pow_le_pow_left₀ (by positivity) (mvpolyPolyDef_950.trans (le_mul_of_one_le_left (zero_le_one.trans (CombinatoricsGraphNs1064.P.matrix_linear_le_lem_14 y))
      (Nat.one_le_cast.2 (by omega)))) _))
  have v2 := (ind j y m ((le_add_of_nonneg_left zero_le_one).trans (core_arithmetic_eq_lem_9840.le.trans ((pow_succ _ _).trans_le (mul_le_mul_of_nonneg_left
    (by exact_mod_cast (show 2 ≤ r 5 by omega)) (by positivity)))))).trans (mul_le_mul (core_arithmetic_le_lem_3840 (y := y) (by omega))
      (mul_le_mul v1 (mono_le_lem_54 cn m) (w y) norm_le_lem_444.le) (mul_nonneg (pow_nonneg (Nat.cast_nonneg _) j) (w y)) norm_le_lem_444.le)
  refine le_of_sq_le_sq ((one_pow 2).trans_le (v2.trans ?_)) (mul_nonneg norm_le_lem_444.le (norm_nonneg _))
  rw [← mul_assoc, mul_pow]
  exact mul_le_mul_of_nonneg_right ((artin_galois_eq_lem_318 (by omega)).trans (le_self_pow₀ core_arithmetic_le_lem_1252 two_ne_zero)) (sq_nonneg _)
theorem nu_2 (g : PolynomialRingsNs712 F) (nm : ExplicitInequalities F S) (hk : IsMatrixLinearExistsPred430 F S) (polynomial_rings_eq_lem_2330 : IsExpNormExistsPred6 F) (matrix_linear_eq_lem_2250 : MatrixLinearNs698 F) (c1 : MatrixLinearNs826 F) (co : IsDiffAbsExistsPred F) (sz : IsAbsNeZeroPred26 F) : IsDetNormEqPred (IsCombinatoricsGraphLePred60 F) S :=
  fun D R _ s l => core_arithmetic_prop_of_norm_lem_18 cn (r := fun j => F^[j] R) (matrix_linear_le_lem_32 g s) (artin_galois_le_lem_1132 g l) (nm.nm D 3 R s ⟨three_pos, dvd_rfl, le_trans (by decide) s.1⟩)
    (fun j => ComplexAnalyticNs36.at hk g s j (j + 1)) (polynomial_rings_eq_lem_2330.at g s 5 6) (matrix_linear_eq_lem_2250 D R _ s le_rfl) (fun j => c1.at g s j (j + 1)) (co.at g s 0 6) (sz.at g s 0 5).2.1
end PureShimuraBounds.PolynomialRingsNs736.ComplexAnalyticNs52
