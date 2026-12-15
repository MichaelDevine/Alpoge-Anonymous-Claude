import Proofs.CoreArithmetic.ArtinGaloisNs1316MatrixLinearEq
import Proofs.ComplexAnalytic.PolynomialRingsNs120ContInjCard
import Proofs.ComplexAnalytic.ComplexAnalyticNs104CoreArithmeticEq

set_option autoImplicit false
noncomputable section
namespace PureShimuraBounds.PolynomialRingsNs120.ArtinGaloisNs1316
open PureShimura PureShimura.L Matrix Complex Filter Topology Metric
open PureShimura.ComplexAnalyticNs6 (matrix_linear_eq_lem_128)
open PureShimura.ComplexAnalyticNs6.ComplexAnalyticNs104 (core_arithmetic_mem_lem_1202)
variable {D : PolynomialRingsNs280} (K : MatrixLinearNs826.CoreArithmeticNs812 D) {M b r : ℕ} (k : ℕ) (θ : IsPolynomialRingsEqPred490 D.n ℝ → V r) (J : Fin (K.N + 1) → Fin r)

def CoreArithmeticNs2910 : IsPolynomialRingsEqPred490 D.n ℝ → ℂ := MatrixLinearNs806.deriv_dvd_lem K.toComplexAnalyticNs30 fun i x => θ x (J i)
def mvpolyPolyIdealDef_138 (y : IsPolynomialRingsEqPred490 D.n ℝ) : V (r + 1) := Fin.cons (θ y (J 0) ^ (k * (K.N + 1) + 1) / CoreArithmeticNs2910 K θ J y ^ k) fun i => θ y i / θ y (J 0)
def coreArithmeticDef_20 (y : IsPolynomialRingsEqPred490 D.n ℝ) : ℂ := θ y (J 0) * CoreArithmeticNs2910 K θ J y ^ k
def coeff_abs_eq_zero_lem (i : Fin K.N) (v : Fin K.N → ℂ) : ℂ := θ (K.pt v) (J i.succ) / θ (K.pt v) (J 0)
def matrixDef_400 (b : ℕ) (y : IsPolynomialRingsEqPred490 D.n ℝ) : ℝ := b * (1 + (‖y‖ + ‖mvpolyPolyIdealDef_138 K k θ J y‖))
theorem ConvexMeasureGenNs.pow {N m e : ℕ} {s : AbelianHeightsNs16 N} {F : (Fin N → ℂ) → ℂ} (a : ConvexMeasureGenNs s m e F) (j : ℕ) : ConvexMeasureGenNs s m (e + j) fun v => F v ^ j := by
  simpa using ConvexMeasureGenNs.sum_prod_mem_of_mvpoly_poly_lem (Finset.range j) a.1 fun _ => a
theorem euclid_norm_eq_lem_8 {k N b : ℕ} (h : 1 ≤ b) (coreArithmeticDef_352 : k ≤ b) (n : N ≤ b) : k * (N + 1) + 3 ≤ 2 ^ (3 * b) ∧ N + N + N * N + b ≤ 2 ^ (3 * b) ∧
    (b + 2) * b ≤ 2 ^ (3 * b) := by
  have a : (b + 1) ^ 3 ≤ 2 ^ (3 * b) := by rw [mul_comm, pow_mul]; exact Nat.pow_le_pow_left Nat.lt_two_pow_self 3
  have c := Nat.mul_le_mul coreArithmeticDef_352 (Nat.add_le_add_right n 1)
  have d := Nat.mul_le_mul n n
  have e : (b + 1) ^ 3 = b * b * b + 3 * (b * b) + 3 * b + 1 := by ring
  rw [mul_add b] at c
  rw [add_mul]
  omega
theorem exp_le_lem_612 : K.N ≤ D.n := by
  have := rank_mul_le_left K.A K.B
  rw [K.matrixLinearDef_184.1, rank_one, Fintype.card_fin] at this
  exact this.trans (rank_le_width _)
variable {k θ}
theorem prime_val_lt_lem_2 (finrankDef_12 : ComplexAnalyticNs6.ArtinGaloisStruct8) (hb : 16 ≤ b) (n : D.n ≤ b) (mvpoly_poly_eq_zero_of_prime_val_lem : IsPolynomialRingsEqPred380 D K b) (coreArithmeticDef_352 : k + 1 ≤ b) (polynomial_rings_iff_lem_218 : ∀ i, (θ · i) ∈ D.IsNormAbsExistsPred8)
    (matrix_linear_mem_lem_2754 : CoreArithmeticNs2910 K θ J ∈ D.IsNormAbsExistsPred8) (nu : ∀ y ∈ D.X, ‖θ y‖ ≤ tensorPower b ‖y‖ ∧ 1 ≤ tensorPower b ‖y‖ * ‖θ y‖) : ∃ s : AbelianHeightsNs16 K.N, s.b = b + 1 ∧
      (∀ F, F ∈ s.𝓗 ↔ (fun y => F (K.cd y)) ∈ D.IsNormAbsExistsPred8) ∧ s.U = {v ∈ K.Ω | coreArithmeticDef_20 K (k + 1) θ J (K.pt v) ≠ 0} ∧ s.Z = s.U ∧
      (∀ v, s.h v = coreArithmeticDef_20 K (k + 1) θ J (K.pt v) ∧ s.X v = (matrixDef_400 K (k + 1) θ J b (K.pt v) ^ (b + 1)) ^ 2 ^ (3 * b + 3)) ∧
      (∀ p, ConvexMeasureGenNs s 3 0 (· p)) ∧ (∀ i, ConvexMeasureGenNs s 3 2 (coeff_abs_eq_zero_lem K θ J i)) ∧ (∀ v ∈ s.U, (matrix_linear_eq_lem_128 (coeff_abs_eq_zero_lem K θ J) v).det ≠ 0) ∧
        ConvexMeasureGenNs s 3 (4 * s.b) fun v => (matrix_linear_eq_lem_128 (coeff_abs_eq_zero_lem K θ J) v).det⁻¹ := by
  obtain ⟨𝓗, h1, h2, h3, h4⟩ := finrankDef_12 D K.toComplexAnalyticNs30
  have N := (exp_le_lem_612 K).trans n
  have mem : ∀ f ∈ D.IsNormAbsExistsPred8, (fun v => f (K.pt v)) ∈ 𝓗 := fun f m => (h1 _).2 (core_arithmetic_mem_lem_1202 m fun y hy => by rw [(K.bij.2 y hy).2.1])
  have matrix_linear_eq_lem_6810 : ∀ F ∈ 𝓗, AnalyticOnNhd ℂ F K.Ω := fun F m => ((h4 _).1 ((h1 F).1 m).1).congr K.op.1 fun v core_arithmetic_eq_lem_15176 => by
    show F _ = F _; rw [(K.bij.1 v core_arithmetic_eq_lem_15176).2]
  have h_step_hyp_24770 : (16 : ℝ) ≤ b := by exact_mod_cast hb
  have x1 : ∀ y, (b : ℝ) ≤ matrixDef_400 K (k + 1) θ J b y ∧ b * (1 + ‖y‖) ≤ matrixDef_400 K (k + 1) θ J b y ∧ ‖mvpolyPolyIdealDef_138 K (k + 1) θ J y‖ ≤ matrixDef_400 K (k + 1) θ J b y :=
    fun y => by
      have := norm_nonneg y; have := norm_nonneg (mvpolyPolyIdealDef_138 K (k + 1) θ J y)
      exact ⟨by rw [matrixDef_400]; nlinarith, by rw [matrixDef_400]; nlinarith, by rw [matrixDef_400]; nlinarith⟩
  have core_arithmetic_le_lem_5742 : ∀ y, tensorPower b ‖y‖ * matrixDef_400 K (k + 1) θ J b y ≤ matrixDef_400 K (k + 1) θ J b y ^ (b + 1) ∧ (b : ℝ) ≤ tensorPower b ‖y‖ := fun y => by
    have := norm_nonneg y
    exact ⟨by rw [pow_succ]; exact mul_le_mul_of_nonneg_right (pow_le_pow_left₀ (by positivity) (x1 y).2.1 _) (by linarith [(x1 y).1]),
      le_trans (by nlinarith) (le_self_pow₀ (by nlinarith) (by omega))⟩
  have core_arithmetic_le_lem_5916 : ∀ y, 3 * tensorPower b ‖y‖ ≤ matrixDef_400 K (k + 1) θ J b y ^ (b + 1) := fun y => by nlinarith [(x1 y).1, (core_arithmetic_le_lem_5742 y).1, (core_arithmetic_le_lem_5742 y).2]
  have matrixLinearDef_486 : ∀ p ∈ K.Ω, ∀ v ∈ closedBall p (3 / matrixDef_400 K (k + 1) θ J b (K.pt p) ^ (b + 1)),
      v ∈ K.Ω ∧ ‖K.pt v - K.pt p‖ ≤ 1 ∧ ‖v‖ ≤ b + 1 := fun p z v core_arithmetic_eq_lem_15176 => by
    obtain ⟨g1, g2⟩ := mvpoly_poly_eq_zero_of_prime_val_lem.matrixLinearDef_486 _ (K.bij.1 p z).1
    rw [(K.bij.1 p z).2] at g1 g2
    have := (core_arithmetic_le_lem_5742 (K.pt p)).2
    have d : dist v p ≤ (tensorPower b ‖K.pt p‖)⁻¹ := le_trans core_arithmetic_eq_lem_15176 (by
      rw [inv_eq_one_div, div_le_div_iff₀ (by linarith [core_arithmetic_le_lem_5916 (K.pt p)]) (by linarith), one_mul]; exact core_arithmetic_le_lem_5916 _)
    exact ⟨(g2 v d).1, (g2 v d).2, norm_le_of_mem_closedBall (d.trans (inv_le_one_of_one_le₀ (by linarith))) |>.trans (by linarith)⟩
  let s : AbelianHeightsNs16 K.N := ⟨𝓗, K.Ω, {v ∈ K.Ω | coreArithmeticDef_20 K (k + 1) θ J (K.pt v) ≠ 0}, 1, fun v => matrixDef_400 K (k + 1) θ J b (K.pt v) ^ (b + 1), b + 1,
    K.op.1, matrix_linear_eq_lem_6810, h2, ⟨one_mem _, fun _ _ => one_ne_zero⟩, by omega, fun p z => ⟨by
      push_cast; linarith [core_arithmetic_le_lem_5916 (K.pt p), (core_arithmetic_le_lem_5742 (K.pt p)).2], fun v core_arithmetic_eq_lem_15176 => (matrixLinearDef_486 p z.1 v core_arithmetic_eq_lem_15176).1⟩⟩
  have T : ∀ i, ConvexMeasureGenNs s 3 1 fun v => θ (K.pt v) i := fun i => .convexMeasureDef_16 (mem _ (polynomial_rings_iff_lem_218 i)) fun p z v core_arithmetic_eq_lem_15176 => by
    obtain ⟨a1, a2, -⟩ := matrixLinearDef_486 p z.1 v core_arithmetic_eq_lem_15176
    obtain ⟨c1, c2, -⟩ := x1 (K.pt p)
    have := norm_le_insert' (K.pt v) (K.pt p)
    refine (norm_le_pi_norm _ i).trans ((nu _ (K.bij.1 v a1).1).1.trans ((pow_le_pow_left₀ (by positivity)
      (show _ ≤ matrixDef_400 K (k + 1) θ J b (K.pt p) ^ 2 by nlinarith) b).trans ?_))
    rw [← pow_mul]
    exact (pow_le_pow_right₀ (by linarith) (by omega)).trans_eq (pow_mul _ (b + 1) 2)
  have co : ∀ q, ConvexMeasureGenNs s 3 0 (· q) := fun q => .convexMeasureDef_16 (h3 q) fun p z v core_arithmetic_eq_lem_15176 => by
    rw [pow_zero, pow_one]
    exact (norm_le_pi_norm _ q).trans ((matrixLinearDef_486 p z.1 v core_arithmetic_eq_lem_15176).2.2.trans (by exact_mod_cast (s.matrixLinearDef_486 p z).1))
  have core_arithmetic_eq_lem_15206 : ∀ v ∈ K.Ω, CoreArithmeticNs2910 K θ J (K.pt v) = (of fun i => Fin.cons (θ (K.pt v) (J i)) fun p =>
      fderiv ℂ (fun w => θ (K.pt w) (J i)) v (Pi.single p 1) : Matrix (Fin (K.N + 1)) (Fin (K.N + 1)) ℂ).det := fun v core_arithmetic_eq_lem_15176 => by
    rw [CoreArithmeticNs2910, MatrixLinearNs806.deriv_dvd_lem, (K.bij.1 v core_arithmetic_eq_lem_15176).2]
  have W : ConvexMeasureGenNs s 1 (b + 5) fun v => CoreArithmeticNs2910 K θ J (K.pt v) := ((CombinatoricsGraphNs366.det (m := 2) (e := 2) (fun i => Fin.cases ((T (J i)).mono (by omega)
    one_le_two) fun p => (T (J i)).deriv_sum_eq_of_coeff_lem p) (by omega) ((Fintype.card_fin _).trans_le (Nat.succ_le_succ N))).congr core_arithmetic_eq_lem_15206).mono one_le_two
      (by show 2 + (b + 1) + 2 ≤ _; omega)
  have T1 := fun i => (T i).mono (m' := 1) (e' := 3 * b) (by omega) (by omega)
  have a : ConvexMeasureGenNs s 1 (3 * b) fun v => coreArithmeticDef_20 K (k + 1) θ J (K.pt v) :=
    (((T (J 0)).mono (by omega) le_rfl).mul (W.pow (k + 1))).mono le_rfl (by omega)
  have hF : (fun v => coreArithmeticDef_20 K (k + 1) θ J (K.pt v)) ∈ 𝓗 := mul_mem (mem _ (polynomial_rings_iff_lem_218 (J 0))) (pow_mem (mem _ matrix_linear_mem_lem_2754) (k + 1))
  have lo : ∀ p ∈ s.Z, 1 ≤ s.X p ^ 2 ^ (3 * b) * ‖coreArithmeticDef_20 K (k + 1) θ J (K.pt p)‖ := fun p z => by
    have X := PolynomialRingsNs1210 z
    have n0 := left_ne_zero_of_mul z.2
    have n1 := right_ne_zero_of_mul z.2
    obtain ⟨c1, -, matrix_linear_eq_lem_12938⟩ := x1 (K.pt p)
    obtain ⟨d1, d2⟩ := core_arithmetic_le_lem_5742 (K.pt p)
    have t : ‖θ (K.pt p)‖ ≤ matrixDef_400 K (k + 1) θ J b (K.pt p) * ‖θ (K.pt p) (J 0)‖ := (pi_norm_le_iff_of_nonneg (mul_nonneg (by linarith)
      (norm_nonneg _))).2 fun i => by
        rw [← div_le_iff₀ (norm_pos_iff.2 n0), ← norm_div]; exact (norm_le_pi_norm (mvpolyPolyIdealDef_138 K (k + 1) θ J (K.pt p)) i.succ).trans matrix_linear_eq_lem_12938
    have t1 : 1 ≤ s.X p * ‖θ (K.pt p) (J 0)‖ := (nu _ (K.bij.1 p z.1).1).2.trans ((mul_le_mul_of_nonneg_left t (by linarith)).trans
      ((mul_assoc _ _ _).symm.trans_le (mul_le_mul_of_nonneg_right d1 (norm_nonneg _))))
    have w : ‖mvpolyPolyIdealDef_138 K (k + 1) θ J (K.pt p) 0‖ ≤ s.X p := (norm_le_pi_norm _ 0).trans (matrix_linear_eq_lem_12938.trans (le_trans (by nlinarith) d1))
    have e : θ (K.pt p) (J 0) ^ ((k + 1) * (K.N + 1) + 1 + 1) = mvpolyPolyIdealDef_138 K (k + 1) θ J (K.pt p) 0 * coreArithmeticDef_20 K (k + 1) θ J (K.pt p) := by
      rw [mvpolyPolyIdealDef_138, Fin.cons_zero, coreArithmeticDef_20, mul_left_comm, div_mul_cancel₀ _ n1, pow_succ']
    have u := one_le_pow₀ (n := (k + 1) * (K.N + 1) + 1 + 1) t1
    rw [mul_pow, ← norm_pow, e, norm_mul, ← mul_assoc] at u
    refine u.trans (mul_le_mul_of_nonneg_right ((mul_le_mul_of_nonneg_left w (by positivity)).trans ?_) (norm_nonneg _))
    rw [← pow_succ]
    exact pow_le_pow_right₀ (by linarith) (euclid_norm_eq_lem_8 (by omega) coreArithmeticDef_352 N).1
  have MatrixLinearNs352 := fun i => core_arithmetic_prop_lem_3048 hF a lo (mem _ (polynomial_rings_iff_lem_218 i)) (T1 i)
  have CoreArithmeticNs3740 := core_arithmetic_prop_lem_3048 hF a lo (mem _ matrix_linear_mem_lem_2754) (W.mono le_rfl (by omega))
  have MatrixLinearNs1676 := core_arithmetic_prop_lem_3048 hF a lo (pow_mem (mem _ matrix_linear_mem_lem_2754) (k + 1)) ((W.pow (k + 1)).mono le_rfl (by omega))
  have hi := core_arithmetic_iff_lem_874 hF a lo
  have sum_eq_lem_1946 : ∀ v ∈ (core_arithmetic_eq_lem_236 hF a lo).U, CoreArithmeticNs2910 K θ J (K.pt v) = θ (K.pt v) (J 0) ^ (K.N + 1) * (matrix_linear_eq_lem_128 (coeff_abs_eq_zero_lem K θ J) v).det := fun v core_arithmetic_eq_lem_15176 =>
    (core_arithmetic_eq_lem_15206 v core_arithmetic_eq_lem_15176.1).trans (ComplexAnalyticNs6.det_deriv_eq_lem_4 (matrix_linear_eq_lem_6810 _ (mem _ (polynomial_rings_iff_lem_218 (J 0))) v core_arithmetic_eq_lem_15176.1) (fun i => matrix_linear_eq_lem_6810 _ (mem _ (polynomial_rings_iff_lem_218 (J i.succ))) v core_arithmetic_eq_lem_15176.1)
      (left_ne_zero_of_mul core_arithmetic_eq_lem_15176.2) rfl fun _ => rfl)
  have nz : ∀ v ∈ (core_arithmetic_eq_lem_236 hF a lo).U, θ (K.pt v) (J 0) ≠ 0 ∧ CoreArithmeticNs2910 K θ J (K.pt v) ≠ 0 := fun v core_arithmetic_eq_lem_15176 =>
    ⟨left_ne_zero_of_mul core_arithmetic_eq_lem_15176.2, ne_zero_pow k.succ_ne_zero (right_ne_zero_of_mul core_arithmetic_eq_lem_15176.2)⟩
  refine ⟨core_arithmetic_eq_lem_236 hF a lo, rfl, h1, rfl, rfl, fun _ => ⟨rfl, rfl⟩, fun q => core_arithmetic_prop_lem_3048 hF a lo (h3 q) ((co q).mono (by omega) (by omega)),
    fun i => (((MatrixLinearNs352 (J i.succ)).mul MatrixLinearNs1676).mul hi).congr fun v core_arithmetic_eq_lem_15176 => ?_, fun v core_arithmetic_eq_lem_15176 => right_ne_zero_of_mul (sum_eq_lem_1946 v core_arithmetic_eq_lem_15176 ▸ (nz v core_arithmetic_eq_lem_15176).2),
    (((((MatrixLinearNs352 (J 0)).pow (K.N + 2)).mul (CoreArithmeticNs3740.pow k)).mul hi).mono le_rfl (by show _ ≤ 4 * (b + 1); omega)).congr fun v core_arithmetic_eq_lem_15176 => ?_⟩
  · obtain ⟨n0, n1⟩ := nz v core_arithmetic_eq_lem_15176
    simp only [coeff_abs_eq_zero_lem, coreArithmeticDef_20, Pi.pow_apply]; field_simp
  · obtain ⟨n0, n1⟩ := nz v core_arithmetic_eq_lem_15176
    have := sum_eq_lem_1946 v core_arithmetic_eq_lem_15176
    refine inv_eq_of_mul_eq_one_right ?_
    simp only [coreArithmeticDef_20]; field_simp
    rw [pow_succ (CoreArithmeticNs2910 K θ J _), this]; ring

end PureShimuraBounds.PolynomialRingsNs120.ArtinGaloisNs1316
