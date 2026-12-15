import Proofs.MatrixLinear.CoreArithmeticNs3740CardIff18
import Proofs.PolynomialRings.PComplexAnalytic134
import Proofs.CombinatoricsGraph.PSumEq18
import Proofs.CoreArithmetic.CoreArithmeticNs322PolynomialRingsRing

set_option autoImplicit false
noncomputable section
namespace PureShimura.CoreArithmeticNs3740.J
open Matrix Complex Filter Topology Metric MatrixLinearNs642.B PureShimura.CombinatoricsGraphNs1064 PureShimura.CombinatoricsGraphNs1064.P PureShimura.MatrixLinearNs806.Ab PureShimura.ArtinGaloisNs2080.P
open PureShimura.W (matrix_eq_lem_36 deriv_eq_zero_lem Int)
open PureShimura.ComplexAnalyticNs6 (ComplexAnalyticNs30)
open PureShimura.MatrixLinearNs806.ComplexAnalyticNs158 (idealSubmoduleDef)
open PureShimura.N.CoreArithmeticNs322 (coreArithmeticDef_1116)
open MvPolynomial (eval aeval)

section
variable {X : Type} {ν : X → ℝ} {a b n : ℕ} {φ ψ : X → ℂ} {A B : X → CoreArithmeticNs1920 n ℂ}
def PolynomialRingsNs1180 (ν : X → ℝ) (a : ℕ) (φ : X → ℂ) : Prop := ∃ C : ℝ, 0 ≤ C ∧ ∀ x, ‖φ x‖ ≤ C * (1 + |ν x|) ^ a
theorem PolynomialRingsNs1180.const (z : ℂ) : PolynomialRingsNs1180 ν a fun _ => z :=
  ⟨‖z‖, norm_nonneg z, fun _ => le_mul_of_one_le_right (norm_nonneg z) (one_le_pow₀ (by simp))⟩
theorem PolynomialRingsNs1180.add : PolynomialRingsNs1180 ν a φ → PolynomialRingsNs1180 ν a ψ → PolynomialRingsNs1180 ν a fun x => φ x + ψ x
  | ⟨C, p, h⟩, ⟨C', p', h'⟩ => ⟨C + C', add_nonneg p p', fun x => (norm_add_le_of_le (h x) (h' x)).trans_eq (add_mul _ _ _).symm⟩
theorem PolynomialRingsNs1180.mul : PolynomialRingsNs1180 ν a φ → PolynomialRingsNs1180 ν b ψ → PolynomialRingsNs1180 ν (a + b) fun x => φ x * ψ x
  | ⟨C, p, h⟩, ⟨C', p', h'⟩ => ⟨C * C', mul_nonneg p p', fun x => (norm_mul_le_of_le (h x) (h' x)).trans_eq (by ring)⟩
theorem PolynomialRingsNs1180.core_arithmetic_prop_lem_8 {ι : Type} {f : ι → X → ℂ} (h : ∀ i, PolynomialRingsNs1180 ν a (f i)) (s : Finset ι) : PolynomialRingsNs1180 ν a fun x => ∑ i ∈ s, f i x :=
  Finset.sum_fn s f ▸ Finset.sum_induction f _ (fun _ _ => PolynomialRingsNs1180.add) (PolynomialRingsNs1180.const 0) fun i _ => h i
theorem PolynomialRingsNs1180.sum_prod_mem_of_mvpoly_poly_lem {ι : Type} {f : ι → X → ℂ} (h : ∀ i, PolynomialRingsNs1180 ν a (f i)) (s : Finset ι) : PolynomialRingsNs1180 ν (s.card * a) fun x => ∏ i ∈ s, f i x := by
  classical
  induction s using Finset.induction_on with
  | empty => exact PolynomialRingsNs1180.const 1
  | insert i s hi ih => simp only [Finset.prod_insert hi, Finset.card_insert_of_notMem hi, add_one_mul, mul_comm (f i _)]
                        exact ih.mul (h i)
def PolynomialRingsNs1444 (ν : X → ℝ) (a : ℕ) (A : X → CoreArithmeticNs1920 n ℂ) : Prop := ∀ i j, PolynomialRingsNs1180 ν a fun x => A x i j
theorem PolynomialRingsNs1444.const (M : CoreArithmeticNs1920 n ℂ) : PolynomialRingsNs1444 ν a fun _ => M := fun _ _ => PolynomialRingsNs1180.const _
theorem PolynomialRingsNs1444.add (h : PolynomialRingsNs1444 ν a A) (k : PolynomialRingsNs1444 ν a B) : PolynomialRingsNs1444 ν a fun x => A x + B x := fun i j => (h i j).add (k i j)
theorem PolynomialRingsNs1444.mul (h : PolynomialRingsNs1444 ν a A) (k : PolynomialRingsNs1444 ν b B) : PolynomialRingsNs1444 ν (a + b) fun x => A x * B x :=
  fun i j => PolynomialRingsNs1180.core_arithmetic_prop_lem_8 (fun l => (h i l).mul (k l j)) _
theorem PolynomialRingsNs1444.smul (h : PolynomialRingsNs1444 ν a A) (b : ℕ) (z : ℂ) : PolynomialRingsNs1444 ν (b + a) fun x => z • A x := fun i j => (PolynomialRingsNs1180.const z).mul (h i j)
theorem PolynomialRingsNs1444.det (h : PolynomialRingsNs1444 ν a A) : PolynomialRingsNs1180 ν (0 + n * a) fun x => (A x).det := by
  simp only [det_apply']
  exact PolynomialRingsNs1180.core_arithmetic_prop_lem_8 (fun σ => (PolynomialRingsNs1180.const _).mul (by simpa using PolynomialRingsNs1180.sum_prod_mem_of_mvpoly_poly_lem (fun i => h (σ i) i) Finset.univ)) _
variable {D : PolynomialRingsNs280} {v : X → IsPolynomialRingsEqPred490 D.n ℂ} (h : ∀ i, PolynomialRingsNs1180 ν a fun x => v x i)
include h
theorem PolynomialRingsNs1444.ad : PolynomialRingsNs1444 ν a fun x => ad D.L ℂ (v x) := fun p q => by
  simp only [PureShimura.ad, Matrix.sum_apply, Matrix.smul_apply, smul_eq_mul]
  exact PolynomialRingsNs1180.core_arithmetic_prop_lem_8 (fun i => (h i).mul (PolynomialRingsNs1180.const (a := 0) _)) _
theorem PolynomialRingsNs1444.e2 : PolynomialRingsNs1444 ν (a + a) fun x => D.e2 (v x) := by
  have := ((PolynomialRingsNs1444.const 1).add ((PolynomialRingsNs1444.ad h).smul a 1)).add (zero_add (a + a) ▸ ((PolynomialRingsNs1444.ad h).mul (PolynomialRingsNs1444.ad h)).smul 0 2⁻¹)
  simp only [one_smul, ← sq] at this
  exact this
end

def IsCoreArithmeticLtPred76 : Prop := ∀ (D : PolynomialRingsNs280) (a : D.MatrixLinearNs1498), ∃ C : ℝ, ∀ y ∈ D.X, ∀ γ, IsMatrixLinearEqPred634 D.L D.y₀ γ → arithmeticAction γ y ∈ a.set →
  ‖arithmeticAction γ y‖ ≤ C * (1 + ‖y‖)
theorem sqrt_norm_sum_le_lem {g g' : ℝ} {j : ℂ} (a : 0 < g) (b : g ≤ 1) (c : g' ≤ 1) (e : g' * ‖j‖ ^ 2 = g) : g ≤ ‖j‖ :=
  abs_le_of_sq_le_sq' (by nlinarith [sq_nonneg ‖j‖]) (norm_nonneg j) |>.2
variable {D : PolynomialRingsNs280} {M k : ℕ} {f : IsPolynomialRingsEqPred490 D.n ℝ → ℂ} {y : IsPolynomialRingsEqPred490 D.n ℝ}
theorem core_arithmetic_eq_lem_6734 (ch : N.PolynomialRingsMapsNs) (artinGaloisDef_260 : N.IsArtinGaloisExistsPred448) : ∃ C : ℝ, 0 ≤ C ∧ ∀ y ∈ D.X, 1 ≤ matrixMatrixDef_4 D y * (C * (1 + ‖y‖) ^ (D.n * 2)) := by
  have o : PolynomialRingsNs1444 (fun y : IsPolynomialRingsEqPred490 D.n ℝ => ‖y‖) 1 D.artinGaloisDef_152 := PolynomialRingsNs1444.ad fun i => ⟨1, zero_le_one, fun y => by
    simpa [mvpoly_poly_eq_lem_10] using (norm_le_pi_norm y i).trans (le_add_of_nonneg_left zero_le_one)⟩
  have a : PolynomialRingsNs1444 (fun y : IsPolynomialRingsEqPred490 D.n ℝ => ‖y‖) 2 D.mvpoly_poly_coeff_ne_zero_lem := by
    have := (((o.smul 1 I).add (o.mul o)).smul 0 2⁻¹).smul 0 (-1)
    simp only [neg_smul, one_smul, ← sq] at this
    exact this
  obtain ⟨C, p, h⟩ := ((((PolynomialRingsNs1444.const (a := 0) (D.mvpoly_poly_coeff_ne_zero_lem D.y₀)).mul a).mul (PolynomialRingsNs1444.const (a := 0) (D.mvpoly_poly_coeff_ne_zero_lem D.y₀))).add
    (PolynomialRingsNs1444.const (1 - D.mvpoly_poly_coeff_ne_zero_lem D.y₀))).det
  simp only [abs_norm, zero_add, add_zero] at h
  exact ⟨C, p, fun y m => (det_norm_eq_lem_18 ch artinGaloisDef_260 m).ge.trans (mul_le_mul_of_nonneg_left (h y) (norm_nonneg _))⟩
theorem norm_exists_lem_110 (cn : IsDiffAbsExistsPred) : ∃ C : ℝ, 0 ≤ C ∧ ∀ Z, ∀ x ∈ D.X, ‖D.detDef_26 (D.e2 Z) x‖ ≤ C * (1 + ‖Z‖) ^ (D.n * 2) := by
  obtain ⟨C₀, _, c0, -⟩ := (cn D).2.2.2.2
  have a : PolynomialRingsNs1444 (fun q : IsPolynomialRingsEqPred490 D.n ℂ × D.X => ‖q.1‖) (1 + 1) fun q => D.e2 q.1 := PolynomialRingsNs1444.e2 fun i => ⟨1, zero_le_one, fun q => by
    simpa using (norm_le_pi_norm q.1 i).trans (le_add_of_nonneg_left zero_le_one)⟩
  have b : PolynomialRingsNs1444 (fun q : IsPolynomialRingsEqPred490 D.n ℂ × D.X => ‖q.1‖) (0 + 0) fun q => D.e2 (D.co D.y₀ q.2) := PolynomialRingsNs1444.e2 fun i => ⟨|C₀|, abs_nonneg _,
    fun q => (norm_le_pi_norm _ i).trans ((c0 _ q.2.2).2.2.2.2.trans (by simpa using le_abs_self C₀))⟩
  obtain ⟨C, p, h⟩ := (((((PolynomialRingsNs1444.const (a := 0) (D.mvpoly_poly_coeff_ne_zero_lem D.y₀)).mul a).mul b).mul (PolynomialRingsNs1444.const (a := 0) (D.mvpoly_poly_coeff_ne_zero_lem D.y₀))).add
    (PolynomialRingsNs1444.const (1 - D.mvpoly_poly_coeff_ne_zero_lem D.y₀))).det
  simp only [abs_norm, zero_add, add_zero, Nat.reduceAdd] at h
  exact ⟨C, p, fun Z x m => h (Z, ⟨x, m⟩)⟩
theorem matrix_linear_frequently_lem_8 (ch : N.PolynomialRingsMapsNs) (cn : IsDiffAbsExistsPred) (coreArithmeticDef_1672 : IsAnalyticCompactExpExistsPred) (p : 0 < M) (h : D.ArtinGaloisNs1316 M k f) (a : D.MatrixLinearNs1498) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ y ∈ a.set, ‖f y‖ ≤ C * (1 + ‖y‖) ^ (D.n * 2 * k) := by
  obtain ⟨η, val_fld_3528, O, -, o', -, H⟩ := coreArithmeticDef_1672 D M a a.K p a.matrix_linear_exists_lem_198.1 a.matrix_linear_exists_lem_198.2
  obtain ⟨Θ, a1, a2, -⟩ := H k f h
  obtain ⟨C, hC⟩ := ((isCompact_closedBall _ 1).prod (a.matrix_linear_exists_lem_198.1.image_of_continuousOn (((ch D).1 _ mvpoly_poly_coeff_le_lem_62).1.mono a.matrix_linear_exists_lem_198.2))
    ).exists_bound_of_continuousOn (a1.continuousOn.mono (Set.prod_mono (FinitelyGeneratedOfDegree.core_arithmetic_prop_lem_12 p val_fld_3528) o'))
  obtain ⟨B, hB⟩ := a.IsMvpolyPolyCardExistsPred10
  obtain ⟨C₂, p₂, g2⟩ := norm_exists_lem_110 (D := D) cn
  refine ⟨|C| * (C₂ * (2 * |B| + 2) ^ (D.n * 2)) ^ k, by positivity, fun y ⟨t, t0, x, hx, tr⟩ => ?_⟩
  have z : ∀ j, 0 ≤ (I * t j).im := fun j => by simp [t0 j]
  have b : ‖a.sumDef_266 fun j => I * t j‖ ≤ 2 * (|B| + ‖y‖) := (pi_norm_le_iff_of_nonneg (by positivity)).2 fun l => by
    have mvpoly_poly_eq_lem_1986 := (norm_le_pi_norm _ l).trans ((congrArg norm (add_sub_cancel_left y _).symm).trans_le
      (norm_sub_le_of_le (hB t t0 x hx _ tr) le_rfl))
    rw [show (a.sumDef_266 fun j => I * t j) l = 2 * I * ((∑ j, (t j / 2) • fun i => (a.N j i : ℝ)) l : ℝ) by
      simp only [PolynomialRingsNs280.MatrixLinearNs1498.sumDef_266, Finset.sum_apply, Pi.smul_apply, smul_eq_mul, ofReal_sum, Finset.mul_sum]
      exact Finset.sum_congr rfl fun j _ => by push_cast; ring, norm_mul, norm_mul, norm_I, norm_real, Complex.norm_two]
    linarith [le_abs_self B]
  have n1 := (hC (_, D.co D.y₀ x) ⟨FinitelyGeneratedOfDegree.submodule_le_lem_132 p z, x, hx, rfl⟩).trans (le_abs_self C)
  have polynomial_rings_not_lem_24 := (g2 _ x (a.matrix_linear_exists_lem_198.2 hx)).trans (mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (by positivity)
    (show 1 + ‖a.sumDef_266 fun j => I * t j‖ ≤ (2 * |B| + 2) * (1 + ‖y‖) by nlinarith [abs_nonneg B, norm_nonneg y]) _) p₂)
  rw [← a2 x (a.matrix_linear_exists_lem_198.2 hx) (o' ⟨x, hx, rfl⟩) _ _ (fun j => (neg_lt_zero.2 val_fld_3528).trans_le (z j)) tr, norm_mul, norm_pow]
  refine (mul_le_mul n1 (pow_le_pow_left₀ (norm_nonneg _) polynomial_rings_not_lem_24 k) (by positivity) (abs_nonneg C)).trans_eq ?_
  generalize 2 * |B| + 2 = u, 1 + ‖y‖ = v
  ring
theorem submodule_mem_lem_284 (ch : N.PolynomialRingsMapsNs) (artinGaloisDef_260 : N.IsArtinGaloisExistsPred448) (cn : IsDiffAbsExistsPred) (coreArithmeticDef_1672 : IsAnalyticCompactExpExistsPred) (IsNormLePred22 : FinitelyGeneratedOfDegree.IsCoreArithmeticExistsPred302) (IsMatrixSumEqPred2 : IsCoreArithmeticLtPred76) (p : 0 < M) (d : 3 ∣ M) (h : D.ArtinGaloisNs1316 M k f) :
    ∃ C : ℝ, ∀ y ∈ D.X, ‖f y‖ ≤ C * (1 + ‖y‖) ^ (4 * D.n * k) := by
  obtain ⟨C₀, _, c0, -⟩ := (cn D).2.2.2.2
  obtain ⟨C₁, p₁, g1⟩ := core_arithmetic_eq_lem_6734 (D := D) ch artinGaloisDef_260
  obtain ⟨𝒞, f1, f2, -⟩ := IsNormLePred22 D M p d
  choose C C0 hC using matrix_linear_frequently_lem_8 ch cn coreArithmeticDef_1672 p h
  choose S hS using IsMatrixSumEqPred2 D
  obtain ⟨C', hC'⟩ := (f1.image fun a => C a * (1 + S a) ^ (D.n * 2 * k)).bddAbove
  refine ⟨C' * C₁ ^ k, fun y m => ?_⟩
  obtain ⟨γ, i, a, ha, q⟩ := f2 y m
  have g := ComplexAnalyticNs6.WittSubspaceNs1056.combinatorics_graph_le_lem_676 i
  have b : ‖f (arithmeticAction γ y)‖ ≤ C' * (1 + ‖y‖) ^ (D.n * 2 * k) := (hC a _ q).trans (le_trans (by
    beta_reduce
    rw [mul_assoc (C a), ← mul_pow]
    exact mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (by positivity) (by linarith [hS a y m γ g q, matrix_linear_le_lem_14 y]) _) (C0 a))
      (mul_le_mul_of_nonneg_right (hC' ⟨a, ha, rfl⟩) (by positivity)))
  have artin_galois_eq_lem_1364 := (g1 y m).trans (mul_le_mul_of_nonneg_right (sqrt_norm_sum_le_lem (c0 y m).1 (c0 y m).2.1 (c0 _ (polynomial_rings_mem_lem_578 g m)).2.1 (schemesCurvesDef_654 cn g m).2.2)
    (by positivity))
  rw [h.2 γ i y m, norm_mul, norm_pow, ← IsAbsPropPred2] at b
  refine (le_mul_of_one_le_left (norm_nonneg _) (one_le_pow₀ artin_galois_eq_lem_1364 (n := k))).trans ?_
  rw [mul_pow, mul_right_comm]
  exact (mul_le_mul_of_nonneg_right b (by positivity)).trans_eq (by ring)

variable (c : ComplexAnalyticNs30 D) (hc : Lie.IsFinrankClosedConvexExistsPred) (ce : Lie.CoreArithmeticNs1244)
theorem deriv_eq_lem_210 (h : D.ComplexAnalyticNs154 f) (hy : y ∈ D.X) (w : Fin c.N → ℂ) : matrix_eq_lem_36 D (c.B *ᵥ w) f y = fderiv ℂ (fun v => f (c.pt v)) (c.cd y) w := by
  obtain ⟨m, -, e⟩ := c.bij.2 y hy
  rw [← (((polynomial_rings_iff_lem_422 c).1 h).differentiableAt (c.op.1.mem_nhds m)).lineDeriv_eq_fderiv]
  refine EventuallyEq.deriv_eq (((Continuous.tendsto' (f := fun s : ℂ => c.cd y + s • w) (by fun_prop) 0 _ (by simp)).eventually
    (c.op.1.eventually_mem m)).mono fun s q => congrArg f ?_)
  rw [← e, ← mulVec_smul, ← mulVec_add, ← ComplexAnalyticNs6.MatrixLinearNs984.matrix_linear_eq_lem_13114 c q]
  exact Set.InjOn.leftInvOn_invFunOn (fun a p b q r => by
    rw [← (c.bij.2 a p).2.1, c.op.2.2.2.1 ((c.bij.2 a p).2.2.trans (r.trans (c.bij.2 b q).2.2.symm)), (c.bij.2 b q).2.1])
      (c.bij.1 _ q).1
variable (y) in
def artinGaloisDef_26 : Set (Fin c.N → ℂ) := (c.cd y + ·) ⁻¹' c.Ω
variable (y) in
def mvpoly_poly_le_of_submodule_lem (f : IsPolynomialRingsEqPred490 D.n ℝ → ℂ) (z : Fin c.N → ℂ) : ℂ := f (c.pt (c.cd y + z))
variable (y) in
def convexMeasureDef_662 (G : (Fin c.N → ℂ) → ℂ) (x : IsPolynomialRingsEqPred490 D.n ℝ) : ℂ := G (c.cd x - c.cd y)
theorem convex_mem_lem_2 (hy : y ∈ D.X) : IsOpen (artinGaloisDef_26 y c) ∧ Convex ℝ (artinGaloisDef_26 y c) ∧ Bornology.IsBounded (artinGaloisDef_26 y c) ∧ 0 ∈ artinGaloisDef_26 y c :=
  ⟨c.op.1.preimage (by fun_prop), c.op.2.1.translate_preimage_right _,
    (isometry_add_left _).antilipschitz.isBounded_preimage c.op.2.2.1, show c.cd y + 0 ∈ c.Ω by rw [add_zero]; exact (c.bij.2 y hy).1⟩
theorem polynomial_rings_mem_lem_408 {x : IsPolynomialRingsEqPred490 D.n ℝ} (hx : x ∈ D.X) : c.cd x - c.cd y ∈ artinGaloisDef_26 y c ∧ mvpoly_poly_le_of_submodule_lem y c f (c.cd x - c.cd y) = f x := by
  rw [artinGaloisDef_26, mvpoly_poly_le_of_submodule_lem, Set.mem_preimage, add_sub_cancel, (c.bij.2 x hx).2.1]; exact ⟨(c.bij.2 x hx).1, rfl⟩
theorem deriv_eq_lem_272 {G : (Fin c.N → ℂ) → ℂ} {z} (h : z ∈ artinGaloisDef_26 y c) : mvpoly_poly_le_of_submodule_lem y c (convexMeasureDef_662 y c G) z = G z := by
  rw [mvpoly_poly_le_of_submodule_lem, convexMeasureDef_662, (c.bij.1 _ h).2, add_sub_cancel_left]
theorem artin_galois_eq_lem_1962 (f : IsPolynomialRingsEqPred490 D.n ℝ → ℂ) : fderiv ℂ (mvpoly_poly_le_of_submodule_lem y c f) 0 = fderiv ℂ (fun v => f (c.pt v)) (c.cd y) :=
  (fderiv_comp_add_left (f := fun v => f (c.pt v)) (c.cd y)).trans (by rw [add_zero])
theorem diff_on_diff_eq_lem_40 (h : D.ComplexAnalyticNs154 f) : DifferentiableOn ℂ (mvpoly_poly_le_of_submodule_lem y c f) (artinGaloisDef_26 y c) := ((polynomial_rings_iff_lem_422 c).1 h).comp (by fun_prop) fun _ h => h
theorem polynomial_rings_eq_of_diff_on_diff_lem {G : (Fin c.N → ℂ) → ℂ} (h : DifferentiableOn ℂ G (artinGaloisDef_26 y c)) : D.ComplexAnalyticNs154 (convexMeasureDef_662 y c G) := (polynomial_rings_iff_lem_422 c).2
  ((h.comp (f := (· - c.cd y)) (by fun_prop) fun v m => show c.cd y + (v - c.cd y) ∈ c.Ω by rwa [add_sub_cancel]).congr
    fun v m => by rw [convexMeasureDef_662, (c.bij.1 v m).2]; rfl)
theorem val_iff_lem_414 (mvpolyPolyDef_182 : ComplexAnalyticNs6.ArtinGaloisStruct8) (hy : y ∈ D.X) {G : (Fin c.N → ℂ) → ℂ} (h : DifferentiableOn ℂ G (artinGaloisDef_26 y c)) : AnalyticAt ℂ G 0 := by
  obtain ⟨-, -, -, -, m⟩ := mvpolyPolyDef_182 D c
  exact (((m _).1 (polynomial_rings_eq_of_diff_on_diff_lem c h) _ (convex_mem_lem_2 c hy).2.2.2).comp (f := (c.cd y + ·)) (analyticAt_const.add analyticAt_id)).congr
    (((convex_mem_lem_2 c hy).1.eventually_mem (convex_mem_lem_2 c hy).2.2.2).mono fun _ => deriv_eq_lem_272 c)
include hc ce
theorem polynomial_rings_eq_of_norm_lem_10 (hy : y ∈ D.X) (h : D.ComplexAnalyticNs154 f) {C : ℝ} {a : ℕ} (b : ∀ x ∈ D.X, ‖f x‖ ≤ C * (1 + ‖x‖) ^ a) : PolynomialRingsNs712 (artinGaloisDef_26 y c) a (mvpoly_poly_le_of_submodule_lem y c f) := by
  obtain ⟨C₁, C0, h1⟩ := ComplexAnalyticNs6.MatrixLinearNs984.up D.mem (hc _ D.L D.y₀ D.mem).2.2.1
  obtain ⟨R, MatrixLinearNs1918, hR⟩ := c.op.2.2.1.exists_pos_norm_le
  obtain ⟨S, hS⟩ := (convex_mem_lem_2 c hy).2.2.1.isCompact_closure.exists_bound_of_continuousOn (continuous_infDist_pt (artinGaloisDef_26 y c)ᶜ).continuousOn
  refine ⟨diff_on_diff_eq_lem_40 c h, |C| * (S + C₁ * (R + S)) ^ a, fun z m => ?_⟩
  have s1 := (le_abs_self _).trans (hS z (subset_closure m))
  have s0 : 0 ≤ infDist z (artinGaloisDef_26 y c)ᶜ := infDist_nonneg
  have s2 := ball_infDist_subset_compl (x := z) (s := (artinGaloisDef_26 y c)ᶜ)
  generalize infDist z (artinGaloisDef_26 y c)ᶜ = r at *
  refine (mul_le_mul_of_nonneg_right ((b _ (c.bij.1 _ m).1).trans (mul_le_mul_of_nonneg_right (le_abs_self C) (by positivity)))
    (by positivity)).trans ?_
  rw [mul_assoc, ← mul_pow, add_mul, one_mul]
  refine mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (by positivity) (add_le_add s1 ?_) a) (abs_nonneg C)
  rcases s0.eq_or_lt with rfl | p
  · rw [mul_zero]; positivity
  have q : 0 < R + S := by linarith
  have := h1 _ (ComplexAnalyticNs6.MatrixLinearNs984.artinGaloisDef_26 c hc ce m).1 (r / (R + S)) (by positivity) ((div_le_one q).2 (by linarith)) (by
    rw [← map_smul, ← mulVec_smul, add_smul, one_smul, add_assoc]
    refine (ComplexAnalyticNs6.MatrixLinearNs984.artinGaloisDef_26 c hc ce (not_not.1 (s2 ?_))).1
    rw [mem_ball_iff_norm, add_sub_cancel_left, norm_smul, Real.norm_of_nonneg (by positivity), div_mul_eq_mul_div, div_lt_iff₀ q]
    exact mul_lt_mul_of_pos_left ((hR _ m).trans_lt (by linarith)) p)
  rwa [(ComplexAnalyticNs6.MatrixLinearNs984.artinGaloisDef_26 c hc ce m).2, ← div_le_iff₀ q, mul_comm, ← div_mul_eq_mul_div]
omit hc ce in
theorem matrix_abs_exists_lem_12 (hy : y ∈ D.X) (matrix_linear_exists_lem_470 : ∃ δ : ℝ, 0 < δ ∧ δ ≤ 1 ∧ ∀ v ∈ c.Ω, ball v (δ / (1 + ‖c.pt v‖)) ⊆ c.Ω) {G} {a : ℕ}
    (h : PolynomialRingsNs712 (artinGaloisDef_26 y c) a G) : ∃ C : ℝ, ∀ x ∈ D.X, ‖convexMeasureDef_662 y c G x‖ ≤ C * (1 + ‖x‖) ^ a := by
  obtain ⟨g, C, hC⟩ := h
  rcases (artinGaloisDef_26 y c)ᶜ.eq_empty_or_nonempty with e | e
  · obtain ⟨S, hS⟩ := (isCompact_of_isClosed_isBounded (isOpen_compl_iff.1 (e ▸ isOpen_empty))
      (convex_mem_lem_2 c hy).2.2.1).exists_bound_of_continuousOn g.continuousOn
    exact ⟨|S|, fun x m => ((hS _ (polynomial_rings_mem_lem_408 c (f := 0) m).1).trans (le_abs_self S)).trans
      (le_mul_of_one_le_right (abs_nonneg S) (one_le_pow₀ (matrix_linear_le_lem_14 x)))⟩
  obtain ⟨δ, δ0, -, hδ⟩ := matrix_linear_exists_lem_470
  refine ⟨C / δ ^ a, fun x m => ?_⟩
  have := (mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (by positivity) ((le_infDist e (r := δ / (1 + ‖x‖))).2 fun u q => not_lt.1
    fun l => q (hδ _ (c.bij.2 x m).1 (by
      rwa [(c.bij.2 x m).2.1, mem_ball', dist_eq_norm, ← sub_sub, ← dist_eq_norm]))) a) (norm_nonneg _)).trans
        (hC _ (polynomial_rings_mem_lem_408 c (f := 0) m).1)
  rw [div_pow, ← mul_div_assoc, div_le_iff₀ (by positivity), ← le_div_iff₀ (by positivity)] at this
  exact this.trans_eq (by ring)

end PureShimura.CoreArithmeticNs3740.J
