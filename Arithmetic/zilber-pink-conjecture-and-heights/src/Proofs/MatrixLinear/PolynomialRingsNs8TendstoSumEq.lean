import Proofs.MatrixLinear.SMvpolyPolyMvpoly
import Proofs.CoreArithmetic.MixedShimuraCoreArithmeticStruct268
import Proofs.PolynomialRings.PolynomialRingsNs1144LinearRecurrenceIff

set_option autoImplicit false
set_option linter.unusedSectionVars false
noncomputable section
namespace MixedShimura.PolynomialRingsNs8
open Matrix Complex PureShimura PureShimura.L MixedShimura.S Set Filter Topology
open OptimalSubvarieties (complexAnalyticDef_42 matrixMatrixDef_14)

theorem tendsto_sum_eq_of_norm_lem {ι : Type} {z : ι → ℂ} (hz : Summable fun i => ‖z i‖) (b : ∀ i, ‖z i‖ ≤ 1) :
    (∀ j N, Summable fun i => z i ^ (j + 1) * ((1 + z i) / 2) ^ N) ∧ Tendsto (fun N => ∑' i, z i ^ (0 + 1) * ((1 + z i) / 2) ^ N)
      atTop (𝓝 (∑' i, ((if z i = 1 then 1 else 0 : ℝ) : ℂ))) := by
  have c : ∀ i, z i ≠ 1 → ‖(1 + z i) / 2‖ < 1 := fun i e => by
    have := norm_combo_lt_of_ne (norm_one (α := ℂ)).le (b i) e.symm one_half_pos one_half_pos (add_halves 1)
    rwa [show (1 + z i) / 2 = (1 / 2 : ℝ) • (1 : ℂ) + (1 / 2 : ℝ) • z i by simp; ring]
  have k : ∀ j N i, ‖z i ^ (j + 1) * ((1 + z i) / 2) ^ N‖ ≤ ‖z i‖ := fun j N i => by
    rw [norm_mul, norm_pow, norm_pow, pow_succ', mul_assoc]
    refine mul_le_of_le_one_right (norm_nonneg _) (mul_le_one₀ (pow_le_one₀ (norm_nonneg _) (b i)) (by positivity)
      (pow_le_one₀ (norm_nonneg _) ?_))
    by_cases e : z i = 1
    · simp [e]
    · exact (c i e).le
  refine ⟨fun j N => hz.of_norm_bounded (k j N), tendsto_tsum_of_dominated_convergence hz (fun i => ?_) (.of_forall (k 0))⟩
  split_ifs with e
  · simp [e]
  · simpa using (tendsto_pow_atTop_nhds_zero_of_norm_lt_one (c i e)).const_mul (z i)
theorem norm_abs_sum_eq_zero_lem_2 {ι : Type} {z : ι → ℝ} (hz : Summable z) {r : ℝ} (h : 0 < r) : {i | r ≤ z i}.Finite :=
  Set.Finite.subset (hz.tendsto_cofinite_zero.eventually_lt_const h) fun i (u : r ≤ z i) (v : z i < r) => v.not_ge u
theorem matrix_linear_eq_zero_of_norm_sum_lem {ι κ : Type} {z : ι → ℂ} {z' : κ → ℂ} (hz : Summable fun i => ‖z i‖) (hz' : Summable fun i => ‖z' i‖)
    (h : ∀ j, ∑' i, z i ^ (j + 1) = ∑' i, z' i ^ (j + 1)) (i : ι) (hi : ∀ k, ‖z' k‖ < ‖z i‖) : z i = 0 := by_contra fun c => by
  obtain ⟨m, m1, log_sum_prod_exists_lem⟩ := exists_max_image _ (fun i => ‖z i‖) (norm_abs_sum_eq_zero_lem_2 hz (norm_pos_iff.2 c)) ⟨i, le_refl ‖z i‖⟩
  have p := (norm_pos_iff.2 c).trans_le m1
  have s : ∀ {ι : Type} {w : ι → ℂ}, (Summable fun i => ‖w i‖) → Summable fun i => ‖w i / z m‖ := fun u => by
    simpa only [norm_div] using u.div_const _
  have b : ∀ k, ‖z' k / z m‖ < 1 := fun k => by rw [norm_div, div_lt_one p]; exact (hi k).trans_le m1
  obtain ⟨a1, a2⟩ := tendsto_sum_eq_of_norm_lem (s hz) fun k => by
    rw [norm_div, div_le_one p]; exact (le_total ‖z i‖ ‖z k‖).elim (log_sum_prod_exists_lem k) fun u => u.trans m1
  obtain ⟨mvpoly_poly_eq_lem_1986, polynomial_rings_eq_lem_4406⟩ := tendsto_sum_eq_of_norm_lem (s hz') fun k => (b k).le
  have e : ∀ N j, ∑' i, (z i / z m) ^ (j + 1) * ((1 + z i / z m) / 2) ^ N = ∑' i, (z' i / z m) ^ (j + 1) * ((1 + z' i / z m) / 2) ^ N := by
    intro N
    induction N with
    | zero => intro j; simp only [pow_zero, mul_one, div_pow, tsum_div_const, h]
    | succ N ih =>
      intro j
      have r : ∀ x : ℂ, x ^ (j + 1) * ((1 + x) / 2) ^ (N + 1) = (x ^ (j + 1) * ((1 + x) / 2) ^ N + x ^ (j + 1 + 1) * ((1 + x) / 2) ^ N) / 2 :=
        fun x => by ring
      simp only [r, tsum_div_const, (a1 j N).tsum_add (a1 (j + 1) N), (mvpoly_poly_eq_lem_1986 j N).tsum_add (mvpoly_poly_eq_lem_1986 (j + 1) N), ih]
  have := tendsto_nhds_unique (a2.congr fun N => e N 0) polynomial_rings_eq_lem_4406
  rw [tsum_congr fun k => congrArg ofReal (if_neg fun q : z' k / z m = 1 => (b k).ne (by rw [q, norm_one])), ← ofReal_tsum, ← ofReal_tsum,
    tsum_zero, ofReal_inj] at this
  refine (Summable.tsum_pos ((s hz).of_nonneg_of_le (fun _ => by positivity) fun k => ?_) (fun _ => by positivity) m ?_).ne' this
  · split_ifs with q
    · rw [q, norm_one]
    · exact norm_nonneg _
  · rw [if_pos (div_self (norm_pos_iff.1 p))]; exact one_pos
theorem sum_le_of_card_lem_18 {H : Type} [Group H] (Γ : Subgroup H) {T : Set H} (hT : T.Finite) :
    ∃ M : ℕ, 0 < M ∧ ∀ ν : H, (∀ j : ℕ, ∃ t ∈ T, t⁻¹ * ν ^ j ∈ Γ) → ν ^ M ∈ Γ := by
  refine ⟨hT.toFinset.card.factorial, Nat.factorial_pos _, fun ν h => ?_⟩
  choose t t1 t2 using h
  obtain ⟨i, u, j, v, ne, e⟩ := Finset.exists_ne_map_eq_of_card_lt_of_maps_to (s := Finset.range (hT.toFinset.card + 1))
    (t := hT.toFinset) (by simp) (f := t) fun j _ => hT.mem_toFinset.2 (t1 j)
  wlog l : i < j generalizing i j
  · exact this j v i u ne.symm e.symm (by omega)
  obtain ⟨c, hc⟩ := Nat.dvd_factorial (Nat.sub_pos_of_lt l) (show j - i ≤ hT.toFinset.card by have := Finset.mem_range.1 v; omega)
  rw [hc, pow_mul]
  refine pow_mem ?_ c
  have := mul_mem (inv_mem (t2 i)) (t2 j)
  rwa [e, _root_.mul_inv_rev, inv_inv, mul_assoc, mul_inv_cancel_left, ← Nat.add_sub_cancel' l.le, pow_add, inv_mul_cancel_left] at this

variable {n : ℕ} {D : SchemesCurvesNs262 n} {μ₀ μ μ' : IsPolynomialRingsEqPred490 n ℂ}
theorem tensor_liouville_eq_lem_242 (x y : ℂ) : complexAnalyticDef_42 (x + y) = complexAnalyticDef_42 x * complexAnalyticDef_42 y := by rw [complexAnalyticDef_42, mul_add, exp_add]; rfl
theorem tensor_liouville_ne_zero_lem_10 (x : ℂ) : complexAnalyticDef_42 x ≠ 0 := exp_ne_zero _
theorem exp_norm_eq_lem_12 (x : ℂ) : ‖complexAnalyticDef_42 x‖ = Real.exp (-(2 * Real.pi * x.im)) := by simp [complexAnalyticDef_42, norm_exp]
theorem matrix_linear_eq_lem_1232 (χ χ' : IsPolynomialRingsEqPred490 n ℚ) : matrix_det_eq_lem_2 ℂ (χ + χ') = matrix_det_eq_lem_2 ℂ χ + matrix_det_eq_lem_2 ℂ χ' := funext fun _ => Rat.cast_add _ _
section
variable {R : Type} [Field R] [CharZero R] {s s' : IsPolynomialRingsEqPred490 n R}
def nu_2 (D : SchemesCurvesNs262 n) (s : IsPolynomialRingsEqPred490 n R) : CoreArithmeticNs1920 n R := 1 + ad D.L R s
theorem abs_le_lem_986 (h : s ∈ G D R 2) (v : IsPolynomialRingsEqPred490 n R) : ad D.L R s *ᵥ v ∈ G D R 2 := by
  rw [← matrix_linear_exists_lem_22 (D := D) v, mulVec_add, mulVec_add, matrix_linear_eq_zero_lem_260 h (prod_eq_lem_6 v), matrix_linear_eq_zero_lem_1064 h (log_sum_prod_exists_lem v), add_zero, add_zero]; exact matrix_linear_eq_zero_lem_640 h (matrix_abs_lt_lem_2 v)
theorem matrix_linear_eq_zero_lem_1014 (h : s ∈ G D R 2) (h' : s' ∈ G D R 2) : ad D.L R s * ad D.L R s' = 0 :=
  matrix_eq_lem_776 fun v => by rw [← mulVec_mulVec, matrix_linear_eq_zero_lem_1064 h (abs_le_lem_986 h' v), zero_mulVec]
theorem val_mem_lem_20 (h : s ∈ G D R 2) (h' : s' ∈ G D R 2) : nu_2 D s * nu_2 D s' = nu_2 D (s + s') := by
  simp only [nu_2, matrix_linear_eq_lem_7480, mul_add, add_mul, matrix_linear_eq_zero_lem_1014 h h', one_mul, mul_one, add_zero, add_assoc]
theorem matrix_linear_mem_lem_1738 : nu_2 D (0 : IsPolynomialRingsEqPred490 n R) = 1 := by rw [nu_2, sum_eq_zero_lem_176, add_zero]
theorem core_arithmetic_eq_lem_12408 (h : s ∈ G D R 2) : nu_2 D s * nu_2 D (-s) = 1 := by rw [val_mem_lem_20 h (neg_mem h), add_neg_cancel, matrix_linear_mem_lem_1738]
theorem det_ne_zero_lem_62 (h : s ∈ G D R 2) : (nu_2 D s).det ≠ 0 := (isUnit_det_of_right_inverse (core_arithmetic_eq_lem_12408 h)).ne_zero
theorem matrix_linear_eq_lem_2722 (h : s ∈ G D R 2) : MatrixLinearNs2814 D.L (nu_2 D s) := fun x => by
  rw [nu_2, add_mulVec, one_mulVec, matrix_linear_eq_lem_7480, add_mul (ad D.L R x), mul_add (ad D.L R (_ *ᵥ _)), matrix_linear_eq_zero_lem_1014 (abs_le_lem_986 h x) h, matrix_linear_eq_lem_4996]
  noncomm_ring
end
theorem matrix_eq_lem_156 (a b : CoreArithmeticNs1920 n ℝ) : matrixMatrixDef_14 (a * b) = matrixMatrixDef_14 a * matrixMatrixDef_14 b := Matrix.map_mul (f := ofRealHom)
theorem matrix_eq_lem_608 : matrixMatrixDef_14 (1 : CoreArithmeticNs1920 n ℝ) = 1 := Matrix.map_one _ ofReal_zero ofReal_one
theorem matrix_eq_lem_2578 (s : IsPolynomialRingsEqPred490 n ℝ) : matrixMatrixDef_14 (nu_2 D s) = nu_2 D (mvpoly_poly_eq_lem_10 s) := by
  rw [nu_2, nu_2, matrix_eq_lem_400, ← matrix_eq_lem_608]; exact Matrix.map_add _ ofReal_add _ _
theorem matrix_eq_lem_1366 (γ : matrixLinearDef_768 n) : matrixMatrixDef_14 (artinGaloisDef_1108 ℝ γ) = artinGaloisDef_1108 ℂ γ := Matrix.ext fun _ _ => ofReal_intCast _
theorem matrix_iff_lem_172 (x : IsPolynomialRingsEqPred490 n ℂ) : x = mvpoly_poly_eq_lem_10 (re ∘ x) + I • mvpoly_poly_eq_lem_10 (im ∘ x) := funext fun i => by simp [mvpoly_poly_eq_lem_10, mul_comm I]
theorem core_arithmetic_eq_of_matrix_lem_304 {m : ℕ} {L : MatrixMatrixSumStruct m} {a : CoreArithmeticNs1920 m ℝ} (h : MatrixLinearNs2814 L a) : MatrixLinearNs2814 L (matrixMatrixDef_14 a) := fun x => by
  have e : ∀ u, matrixMatrixDef_14 a * ad L ℂ (mvpoly_poly_eq_lem_10 u) = ad L ℂ (matrixMatrixDef_14 a *ᵥ mvpoly_poly_eq_lem_10 u) * matrixMatrixDef_14 a := fun u => by
    rw [matrixMatrixDef_14, ← matrix_linear_eq_of_matrix_lem_1158, matrix_eq_lem_400, matrix_eq_lem_400]; exact (matrix_eq_lem_156 _ _).symm.trans ((congrArg matrixMatrixDef_14 (h u)).trans (matrix_eq_lem_156 _ _))
  rw [matrix_iff_lem_172 x, mulVec_add, mulVec_smul, matrix_linear_eq_lem_7480, matrix_linear_eq_lem_7480, matrix_linear_eq_zero_lem_1314, matrix_linear_eq_zero_lem_1314, mul_add, add_mul, mul_smul_comm, smul_mul_assoc, e, e]
theorem matrix_linear_mem_lem_418 {k : ℕ} {v : IsPolynomialRingsEqPred490 n ℝ} (h : v ∈ G D ℝ k) : mvpoly_poly_eq_lem_10 v ∈ G D ℂ k := matrix_linear_mem_lem_1398 ofRealHom h
variable {a b : CoreArithmeticNs1920 n ℝ} {s : IsPolynomialRingsEqPred490 n ℂ} {B B₀ : MatrixLinearNs718 D μ₀} {g : CoreArithmeticNs1920 (matrixLinearDef_510 D μ₀) ℂ}
theorem matrix_linear_mem_lem_2210 (h : IsMatrixLinearEqPred634 D μ₀ a) (u : s ∈ G D ℂ 2) : matrixMatrixDef_14 a *ᵥ s = s := by
  rw [← (polynomial_rings_exists_lem_626 u).2.2, mulVec_mulVec, ← matrix_mem_lem_158 ofRealHom]
  exact congrArg (· *ᵥ s) ((matrix_eq_lem_156 _ _).symm.trans (congrArg matrixMatrixDef_14 (matrix_eq_lem_776 fun v => by rw [← mulVec_mulVec, h.2.2.1 _ (log_sum_prod_exists_lem v)])))
theorem det_ne_zero_lem_128 (h : IsMatrixLinearEqPred634 D μ₀ a) (u : s ∈ G D ℂ 2) : matrixMatrixDef_14 a * nu_2 D s = nu_2 D s * matrixMatrixDef_14 a := by
  rw [nu_2, mul_add, add_mul, core_arithmetic_eq_of_matrix_lem_304 h.2.1, matrix_linear_mem_lem_2210 h u, mul_one, one_mul]
theorem det_ne_zero_lem_180 (h : IsMatrixLinearEqPred634 D μ₀ a) : (matrixMatrixDef_14 a).det ≠ 0 := (ofRealHom.map_det a).symm.trans_ne (ofReal_ne_zero.2 h.1)
theorem matrix_linear_mem_lem_2130 (h : IsMatrixLinearEqPred634 D μ₀ a) (u : μ ∈ matrix_linear_prop_of_mvpoly_poly_lem_2 D μ₀) : matrixMatrixDef_14 a *ᵥ μ ∈ matrix_linear_prop_of_mvpoly_poly_lem_2 D μ₀ := h.2.2.2.le ⟨μ, u, rfl⟩
def matrix_linear_eq_lem_120 (h : CoreArithmeticNs1920 n ℂ) (B : MatrixLinearNs718 D μ₀) : MatrixLinearNs718 D μ₀ := (hᵀ * of B :)
def coreArithmeticDef_2634 (B : MatrixLinearNs718 D μ₀) (g : CoreArithmeticNs1920 (matrixLinearDef_510 D μ₀) ℂ) : MatrixLinearNs718 D μ₀ := (of B * g :)
def mvpolyPolyDef_48 (D : SchemesCurvesNs262 n) (μ₀ : IsPolynomialRingsEqPred490 n ℂ) : Set (MatrixLinearNs718 D μ₀) := {B | ∃ μ, IsFrame D μ₀ μ B}
def matrix_linear_le_lem_4 (a : CoreArithmeticNs1920 n ℝ) : ℝ := 1 + ∑ i, ∑ j, |a i j|
theorem submodule_eq_lem_418 (h h' : CoreArithmeticNs1920 n ℂ) : matrix_linear_eq_lem_120 h' (matrix_linear_eq_lem_120 h B) = matrix_linear_eq_lem_120 (h * h') B :=
  show h'ᵀ * (hᵀ * of B) = (h * h')ᵀ * of B by rw [transpose_mul, Matrix.mul_assoc]
theorem submodule_eq_lem_66 : matrix_linear_eq_lem_120 1 B = B := show (1 : CoreArithmeticNs1920 n ℂ)ᵀ * of B = of B by rw [transpose_one, Matrix.one_mul]
theorem matrix_det_ne_zero_lem_82 (h : CoreArithmeticNs1920 n ℂ) : matrix_linear_eq_lem_120 h (coreArithmeticDef_2634 B g) = coreArithmeticDef_2634 (matrix_linear_eq_lem_120 h B) g := (Matrix.mul_assoc hᵀ (of B) g).symm
theorem matrix_det_ne_zero_lem_24 {h : CoreArithmeticNs1920 n ℂ} (m : MatrixLinearNs2814 D.L h) (d : h.det ≠ 0) (u : μ ∈ matrix_linear_prop_of_mvpoly_poly_lem_2 D μ₀) (f : IsFrame D μ₀ (h *ᵥ μ) B) : IsFrame D μ₀ μ (matrix_linear_eq_lem_120 h B) :=
  ⟨u, show _ * (hᵀ * of B) = -(hᵀ * of B) by
    rw [← Matrix.mul_assoc, ← transpose_mul, m, transpose_mul, Matrix.mul_assoc, f.2.1, Matrix.mul_neg],
    (rank_mul_eq_right_of_isUnit_det hᵀ (of B) (by rw [det_transpose]; exact d.isUnit)).trans f.2.2⟩
theorem matrix_det_exists_lem_30 (d : g.det ≠ 0) (f : IsFrame D μ₀ μ B) : IsFrame D μ₀ μ (coreArithmeticDef_2634 B g) :=
  ⟨f.1, show _ * (of B * g) = -(of B * g) by rw [← Matrix.mul_assoc, f.2.1, Matrix.neg_mul],
    (rank_mul_eq_left_of_isUnit_det g (of B) d.isUnit).trans f.2.2⟩
theorem matrix_linear_mem_lem_1144 (h : IsMatrixLinearEqPred634 D μ₀ a) (f : IsFrame D μ₀ μ B) : ∃ μ', μ = matrixMatrixDef_14 a *ᵥ μ' ∧ IsFrame D μ₀ μ' (matrix_linear_eq_lem_120 (matrixMatrixDef_14 a) B) := by
  obtain ⟨μ', u, rfl⟩ := h.2.2.2.ge f.1
  exact ⟨μ', rfl, matrix_det_ne_zero_lem_24 (core_arithmetic_eq_of_matrix_lem_304 h.2.1) (det_ne_zero_lem_180 h) u f⟩
theorem matrix_linear_mem_lem_1334 (h : IsMatrixLinearEqPred634 D μ₀ a) (f : B ∈ mvpolyPolyDef_48 D μ₀) : matrix_linear_eq_lem_120 (matrixMatrixDef_14 a) B ∈ mvpolyPolyDef_48 D μ₀ := let ⟨_, f⟩ := f; (matrix_linear_mem_lem_1144 h f).imp fun _ u => u.2
theorem matrix_linear_eq_lem_4970 (B : MatrixLinearNs718 D μ₀) (i j) : AnalyticAt ℂ (fun x : MatrixLinearNs718 D μ₀ => x i j) B :=
  analyticAt_pi_iff.1 (analyticAt_pi_iff.1 (analyticAt_id (𝕜 := ℂ) (z := B)) i) j
theorem matrix_linear_eq_of_matrix_lem_658 (h : CoreArithmeticNs1920 n ℂ) (B : MatrixLinearNs718 D μ₀) : AnalyticAt ℂ (matrix_linear_eq_lem_120 h) B := AnalyticAt.pi fun i => AnalyticAt.pi fun j =>
  show AnalyticAt ℂ (fun x : MatrixLinearNs718 D μ₀ => ∑ k, h k i * x k j) B from Finset.analyticAt_fun_sum _ fun k _ => analyticAt_const.mul (matrix_linear_eq_lem_4970 B k j)
theorem abs_le_lem_1016 (a : CoreArithmeticNs1920 n ℝ) : 1 ≤ matrix_linear_le_lem_4 a := le_add_of_nonneg_right (by positivity)
theorem core_arithmetic_le_lem_4752 (a : CoreArithmeticNs1920 n ℝ) (i j) : |a i j| ≤ matrix_linear_le_lem_4 a := by
  have := (Finset.single_le_sum (f := fun j => |a i j|) (fun _ _ => abs_nonneg _) (Finset.mem_univ j)).trans
    (Finset.single_le_sum (f := fun i => ∑ j, |a i j|) (fun _ _ => by positivity) (Finset.mem_univ i))
  rw [matrix_linear_le_lem_4]; linarith
theorem core_arithmetic_le_lem_6694 (a b : CoreArithmeticNs1920 n ℝ) : matrix_linear_le_lem_4 (a * b) ≤ matrix_linear_le_lem_4 a * matrix_linear_le_lem_4 b := by
  have : ∑ i, ∑ j, |(a * b) i j| ≤ (∑ i, ∑ k, |a i k|) * ∑ k, ∑ j, |b k j| := by
    simp only [Finset.sum_mul, mul_apply]
    refine Finset.sum_le_sum fun i _ => (Finset.sum_le_sum fun j _ => Finset.abs_sum_le_sum_abs _ _).trans ?_
    rw [Finset.sum_comm]
    refine Finset.sum_le_sum fun k _ => ?_
    simp only [abs_mul, ← Finset.mul_sum]
    exact mul_le_mul_of_nonneg_left (Finset.single_le_sum (f := fun k => ∑ j, |b k j|) (fun _ _ => by positivity) (Finset.mem_univ k))
      (abs_nonneg _)
  have p := abs_le_lem_1016 a
  have q := abs_le_lem_1016 b
  simp only [matrix_linear_le_lem_4] at *
  nlinarith

structure CoreArithmeticStepNs2 (D : SchemesCurvesNs262 n) (μ₀ : IsPolynomialRingsEqPred490 n ℂ) (k : ℕ) (χ : IsPolynomialRingsEqPred490 n ℚ) (f : MatrixLinearNs718 D μ₀ → ℂ) : Prop where
  holo : AnalyticOn ℂ f (mvpolyPolyDef_48 D μ₀)
  wt : ∀ B ∈ mvpolyPolyDef_48 D μ₀, ∀ g, g.det ≠ 0 → f (coreArithmeticDef_2634 B g) * g.det ^ k = f B
  index : ∀ s ∈ G D ℂ 2, ∀ B ∈ mvpolyPolyDef_48 D μ₀, f (matrix_linear_eq_lem_120 (nu_2 D s) B) = complexAnalyticDef_42 (matrix_det_eq_lem_2 ℂ χ ⬝ᵥ s) * f B
variable {k k' : ℕ} {χ χ' : IsPolynomialRingsEqPred490 n ℚ} {f f' : MatrixLinearNs718 D μ₀ → ℂ} {Γ : Subgroup (matrixLinearDef_768 n)}
theorem matrix_linear_eq_lem_4790 (h : NormMatrixDetStruct D μ₀ k χ f) : CoreArithmeticStepNs2 D μ₀ k χ f := ⟨h.holo, fun B ⟨μ, u⟩ => h.wt μ B u, fun s v B ⟨μ, u⟩ => h.index s v μ B u⟩
theorem matrix_linear_eq_lem_13388 (h : IsForm D μ₀ Γ k χ f) : NormMatrixDetStruct D μ₀ k χ f :=
  ⟨h.holo, h.wt, h.index, fun μ B u => (h.bdd μ B u).imp fun _ v => ⟨0, fun a w => by simpa using v a w⟩⟩
theorem CoreArithmeticStepNs2.c (z : ℂ) : CoreArithmeticStepNs2 D μ₀ 0 0 fun _ => z := ⟨analyticOn_const, fun _ _ _ _ => by simp, fun _ _ _ _ => by simp [matrix_det_eq_lem_2, complexAnalyticDef_42, dotProduct]⟩
theorem CoreArithmeticStepNs2.mul (h : CoreArithmeticStepNs2 D μ₀ k χ f) (h' : CoreArithmeticStepNs2 D μ₀ k' χ' f') : CoreArithmeticStepNs2 D μ₀ (k + k') (χ + χ') (f * f') :=
  ⟨h.holo.mul h'.holo, fun B u g v => by rw [Pi.mul_apply, Pi.mul_apply, ← h.wt B u g v, ← h'.wt B u g v]; ring, fun s v B u => by
    rw [Pi.mul_apply, Pi.mul_apply, h.index s v B u, h'.index s v B u, matrix_linear_eq_lem_1232, add_dotProduct, tensor_liouville_eq_lem_242]; ring⟩
theorem matrix_linear_eq_lem_11064 (h : IsForm D μ₀ Γ k χ f) (h' : IsForm D μ₀ Γ k χ f') (c c' : ℂ) : IsForm D μ₀ Γ k χ (c • f + c' • f') := by
  refine ⟨(analyticOn_const.mul h.holo).add (analyticOn_const.mul h'.holo), fun μ B u g v => ?_, fun γ v μ B u => ?_, fun s v μ B u => ?_,
    fun μ B u => ?_⟩
  · show (c * f _ + c' * f' _) * _ = c * f B + c' * f' B
    rw [← h.wt μ B u g v, ← h'.wt μ B u g v]; ring
  · exact congrArg₂ (c * · + c' * ·) (h.inv γ v μ B u) (h'.inv γ v μ B u)
  · show c * f _ + c' * f' _ = _ * (c * f B + c' * f' B)
    rw [h.index s v μ B u, h'.index s v μ B u]; ring
  · obtain ⟨C, p⟩ := h.bdd μ B u
    obtain ⟨C', p'⟩ := h'.bdd μ B u
    refine ⟨‖c‖ * C + ‖c'‖ * C', fun a w => (norm_add_le (c * f _) (c' * f' _)).trans ?_⟩
    rw [norm_mul, norm_mul]
    exact add_le_add (mul_le_mul_of_nonneg_left (p a w) (norm_nonneg _)) (mul_le_mul_of_nonneg_left (p' a w) (norm_nonneg _))
def CoreArithmeticNs3388 (D : SchemesCurvesNs262 n) (χ χ' : IsPolynomialRingsEqPred490 n ℚ) : Prop := ∀ x ∈ D.u, χ ⬝ᵥ x = χ' ⬝ᵥ x
theorem submodule_mem_lem_122 (u : s ∈ OptimalSubvarieties.submoduleDef_192 ℂ (D.u : Set (IsPolynomialRingsEqPred490 n ℚ))) : s ∈ G D ℂ 2 :=
  Submodule.span_le.2 (forall_mem_image.2 fun _ v => matrix_linear_mem_lem_1398 (Rat.castHom ℂ) (D.low v)) u
theorem matrix_linear_mem_lem_2164 (χ x : IsPolynomialRingsEqPred490 n ℚ) : matrix_det_eq_lem_2 ℂ χ ⬝ᵥ matrix_det_eq_lem_2 ℂ x = ((χ ⬝ᵥ x : ℚ) : ℂ) := by simp [matrix_det_eq_lem_2, dotProduct]
theorem CoreArithmeticNs3388.c (h : CoreArithmeticNs3388 D χ χ') (u : s ∈ OptimalSubvarieties.submoduleDef_192 ℂ (D.u : Set (IsPolynomialRingsEqPred490 n ℚ))) : matrix_det_eq_lem_2 ℂ χ ⬝ᵥ s = matrix_det_eq_lem_2 ℂ χ' ⬝ᵥ s :=
  LinearMap.eqOn_span' (f := dotProductBilin ℂ ℂ (matrix_det_eq_lem_2 ℂ χ)) (g := dotProductBilin ℂ ℂ (matrix_det_eq_lem_2 ℂ χ'))
    (forall_mem_image.2 fun x v => (matrix_linear_mem_lem_2164 χ x).trans ((congrArg _ (h x v)).trans (matrix_linear_mem_lem_2164 χ' x).symm)) u
def MatrixLinearNs20 (D : SchemesCurvesNs262 n) (μ₀ : IsPolynomialRingsEqPred490 n ℂ) (Γ : Subgroup (matrixLinearDef_768 n)) (k : ℕ) (χ : IsPolynomialRingsEqPred490 n ℚ) : Submodule ℂ (MatrixLinearNs718 D μ₀ → ℂ) :=
  Submodule.span ℂ {F | ∃ χ', IsForm D μ₀ Γ k χ' F ∧ CoreArithmeticNs3388 D χ' χ}
structure CoreArithmeticNs2664 (D : SchemesCurvesNs262 n) (μ₀ : IsPolynomialRingsEqPred490 n ℂ) : Prop where
  grp : ∀ a b, IsMatrixLinearEqPred634 D μ₀ a → IsMatrixLinearEqPred634 D μ₀ b → IsMatrixLinearEqPred634 D μ₀ (a * b) ∧ IsMatrixLinearEqPred634 D μ₀ a⁻¹
  prop_fld_1964 : ∀ μ ∈ matrix_linear_prop_of_mvpoly_poly_lem_2 D μ₀, ∀ s ∈ G D ℂ 2, nu_2 D s *ᵥ μ ∈ matrix_linear_prop_of_mvpoly_poly_lem_2 D μ₀
  ex : ∀ μ ∈ matrix_linear_prop_of_mvpoly_poly_lem_2 D μ₀, ∃ B, IsFrame D μ₀ μ B
  two : ∀ μ B B', IsFrame D μ₀ μ B → IsFrame D μ₀ μ B' → ∃ g, g.det ≠ 0 ∧ B' = coreArithmeticDef_2634 B g
variable (c : CoreArithmeticNs2664 D μ₀)
include c
theorem CoreArithmeticNs2664.matrix_linear_mem_lem_1902 (u : s ∈ G D ℂ 2) (f : IsFrame D μ₀ μ B) : IsFrame D μ₀ (nu_2 D (-s) *ᵥ μ) (matrix_linear_eq_lem_120 (nu_2 D s) B) :=
  matrix_det_ne_zero_lem_24 (matrix_linear_eq_lem_2722 u) (det_ne_zero_lem_62 u) (c.prop_fld_1964 μ f.1 _ (neg_mem u)) (by rwa [mulVec_mulVec, core_arithmetic_eq_lem_12408 u, one_mulVec])
theorem CoreArithmeticNs2664.polynomial_rings_eq_lem_90 {s : IsPolynomialRingsEqPred490 n ℝ} (u : s ∈ G D ℝ 2) : IsMatrixLinearEqPred634 D μ₀ (nu_2 D s) := by
  refine ⟨det_ne_zero_lem_62 u, matrix_linear_eq_lem_2722 u, fun t v => by rw [nu_2, add_mulVec, one_mulVec, matrix_linear_eq_zero_lem_1064 u v, add_zero], ?_⟩
  rw [show (nu_2 D s).map ofReal = _ from matrix_eq_lem_2578 s]
  exact Subset.antisymm (image_subset_iff.2 fun μ m => c.prop_fld_1964 μ m _ (matrix_linear_mem_lem_418 u)) fun μ m =>
    ⟨_, c.prop_fld_1964 μ m _ (neg_mem (matrix_linear_mem_lem_418 u)), by simp only [mulVec_mulVec, core_arithmetic_eq_lem_12408 (matrix_linear_mem_lem_418 u), one_mulVec]⟩
theorem CoreArithmeticNs2664.forms {F} (h : F ∈ MatrixLinearNs20 D μ₀ Γ k χ) : ∃ Φ ∈ forms D μ₀ Γ, ∀ μ B, IsFrame D μ₀ μ B → (Φ μ = 0 ↔ F B = 0) := by
  classical
  obtain ⟨s, f, p, rfl⟩ : ∃ (s : Finset (IsPolynomialRingsEqPred490 n ℚ)) (f : IsPolynomialRingsEqPred490 n ℚ → MatrixLinearNs718 D μ₀ → ℂ), (∀ χ' ∈ s, IsForm D μ₀ Γ k χ' (f χ') ∧ CoreArithmeticNs3388 D χ' χ) ∧
      F = ∑ χ' ∈ s, f χ' := by
    induction h using Submodule.span_induction with
    | mem F h => exact h.elim fun χ' u => ⟨{χ'}, fun _ => F, by simpa using u, by simp⟩
    | zero => exact ⟨∅, 0, by simp, by simp⟩
    | smul z F _ h =>
      obtain ⟨s, f, p, rfl⟩ := h
      exact ⟨s, fun χ => z • f χ, fun χ u => ⟨by simpa using matrix_linear_eq_lem_11064 (p χ u).1 (p χ u).1 z 0, (p χ u).2⟩, Finset.smul_sum⟩
    | add F F' _ _ h h' =>
      obtain ⟨s, f, p, rfl⟩ := h
      obtain ⟨s', f', p', rfl⟩ := h'
      refine ⟨s ∪ s', fun χ => (if χ ∈ s then f χ else 0) + if χ ∈ s' then f' χ else 0, fun χ u => ?_, by
        simp [Finset.sum_add_distrib]⟩
      by_cases v : χ ∈ s <;> by_cases v' : χ ∈ s' <;> simp only [v, v', if_true, if_false, add_zero, zero_add]
      · exact ⟨by simpa using matrix_linear_eq_lem_11064 (p χ v).1 (p' χ v').1 1 1, (p χ v).2⟩
      · exact p χ v
      · exact p' χ v'
      · exact ((Finset.mem_union.1 u).elim v v').elim
  have q : ∀ μ B, IsFrame D μ₀ μ B → ((if ∀ B, IsFrame D μ₀ μ B → ∑ χ ∈ s, f χ B = 0 then 0 else 1 : ℂ) = 0 ↔ ∑ χ ∈ s, f χ B = 0) :=
    fun μ B u => ⟨fun e => by_contra fun z => by rw [if_neg fun y => z (y B u)] at e; exact one_ne_zero e, fun e => if_pos fun B' u' => by
      obtain ⟨g, d, rfl⟩ := c.two μ B' B u' u
      rw [← Finset.sum_congr rfl fun χ v => (p χ v).1.wt μ B' u' g d, ← Finset.sum_mul]
      exact mul_eq_zero_of_left e _⟩
  exact ⟨_, ⟨k, s, f, fun χ u => ⟨(p χ u).1, fun χ' u' x v => ((p χ u).2 x v).trans ((p χ' u').2 x v).symm⟩, q⟩,
    fun μ B u => (q μ B u).trans (by rw [Finset.sum_apply])⟩
theorem CoreArithmeticNs2664.IsAbsExistsPred14 (A : SchemesCurvesGaloisNs D μ₀ Γ) {W} (h : MatrixLinearNs2372.F.Closed2 (matrix_linear_prop_of_mvpoly_poly_lem_2 D μ₀) (MixedShimura.forms D μ₀ Γ) W) : OptimalSubvarieties.IsAbsExistsPred14 (Eqv D Γ) W = W := by
  obtain ⟨T, t, rfl⟩ := h
  refine Subset.antisymm ?_ fun μ u => ⟨μ, u, 1, one_mem _, 0, zero_mem _, by
    rw [show (1 : matrixLinearDef_768 n).1.map _ = _ from matrix_eq_lem_1670, sum_eq_zero_lem_176, add_zero, one_mul, one_mulVec]⟩
  rintro _ ⟨μ, u, γ, v, s, w, rfl⟩
  have a : IsMatrixLinearEqPred634 D μ₀ (artinGaloisDef_1108 ℝ γ) := A.1 γ v
  have m := c.prop_fld_1964 μ u.1 s (submodule_mem_lem_122 w)
  have m' := matrix_linear_mem_lem_2130 a m
  rw [← mulVec_mulVec, show γ.1.map _ = _ from (matrix_eq_lem_1366 γ).symm]
  refine ⟨m', fun F y => ?_⟩
  obtain ⟨k, σ, f, p, q⟩ := t y
  obtain ⟨B, z⟩ := c.ex _ m'
  have matrix_linear_mem_lem_1776 := matrix_det_ne_zero_lem_24 (core_arithmetic_eq_of_matrix_lem_304 a.2.1) (det_ne_zero_lem_180 a) m z
  have := (q μ _ (matrix_det_ne_zero_lem_24 (matrix_linear_eq_lem_2722 (submodule_mem_lem_122 w)) (det_ne_zero_lem_62 (submodule_mem_lem_122 w)) u.1 matrix_linear_mem_lem_1776)).1 (u.2 F y)
  refine (q _ B z).2 ?_
  obtain rfl | ⟨χ₁, o⟩ := σ.eq_empty_or_nonempty
  · rfl
  rw [Finset.sum_congr rfl (g := fun χ => complexAnalyticDef_42 (matrix_det_eq_lem_2 ℂ χ₁ ⬝ᵥ s) * f χ B) fun χ o' => by
    rw [(matrix_linear_eq_lem_4790 (matrix_linear_eq_lem_13388 (p χ o').1)).index s (submodule_mem_lem_122 w) _ ⟨_, matrix_linear_mem_lem_1776⟩, CoreArithmeticNs3388.c ((p χ o').2 χ₁ o) w, matrix_eq_lem_1366]
    exact congrArg _ ((p χ o').1.inv γ v _ B z), ← Finset.mul_sum] at this
  exact (mul_eq_zero.1 this).resolve_left (tensor_liouville_ne_zero_lem_10 _)
omit c in
theorem matrix_linear_ne_zero_lem_160 (h : ∀ s ∈ OptimalSubvarieties.submoduleDef_192 ℂ (D.u : Set (IsPolynomialRingsEqPred490 n ℚ)), complexAnalyticDef_42 (matrix_det_eq_lem_2 ℂ χ ⬝ᵥ s) = complexAnalyticDef_42 (matrix_det_eq_lem_2 ℂ χ' ⬝ᵥ s)) : CoreArithmeticNs3388 D χ χ' :=
  fun x w => by_contra fun ne => by
    have d : ((χ ⬝ᵥ x : ℚ) : ℂ) - (χ' ⬝ᵥ x : ℚ) ≠ 0 := sub_ne_zero.2 (Rat.cast_injective.ne ne)
    have := h ((2 * (((χ ⬝ᵥ x : ℚ) : ℂ) - (χ' ⬝ᵥ x : ℚ)))⁻¹ • matrix_det_eq_lem_2 ℂ x) (Submodule.smul_mem _ _ (Submodule.subset_span ⟨x, w, rfl⟩))
    rw [dotProduct_smul, dotProduct_smul, matrix_linear_mem_lem_2164, matrix_linear_mem_lem_2164, complexAnalyticDef_42, complexAnalyticDef_42, ← div_eq_one_iff_eq (exp_ne_zero _), ← exp_sub, ← mul_sub,
      ← smul_sub, smul_eq_mul, mul_inv, inv_mul_cancel_right₀ d, show 2 * Real.pi * I * 2⁻¹ = Real.pi * I by ring, exp_pi_mul_I] at this
    norm_num at this
theorem CoreArithmeticNs2664.split {W : Set (IsPolynomialRingsEqPred490 n ℂ)} (w : W ⊆ matrix_linear_prop_of_mvpoly_poly_lem_2 D μ₀) (e : OptimalSubvarieties.IsAbsExistsPred14 (Eqv D Γ) W = W) {σ : Finset (IsPolynomialRingsEqPred490 n ℚ)} {f : IsPolynomialRingsEqPred490 n ℚ → MatrixLinearNs718 D μ₀ → ℂ}
    (p : ∀ χ ∈ σ, IsForm D μ₀ Γ k χ (f χ)) (y : IsFrame D μ₀ μ B) (polynomial_rings_eq_lem_4406 : ∑ χ ∈ σ, f χ B ≠ 0)
    (polynomial_rings_eq_lem_3516 : ∀ μ ∈ W, ∀ B, IsFrame D μ₀ μ B → ∑ χ ∈ σ, f χ B = 0) : ∃ Φ ∈ MixedShimura.forms D μ₀ Γ, Φ μ ≠ 0 ∧ ∀ μ ∈ W, Φ μ = 0 := by
  classical
  obtain ⟨ψ, hψ⟩ : ∃ ψ : IsPolynomialRingsEqPred490 n ℚ → Multiplicative (OptimalSubvarieties.submoduleDef_192 ℂ (D.u : Set (IsPolynomialRingsEqPred490 n ℚ))) →* ℂ, ∀ χ s, ψ χ s = complexAnalyticDef_42 (matrix_det_eq_lem_2 ℂ χ ⬝ᵥ s.toAdd.1) :=
    ⟨fun χ => ⟨⟨fun s => complexAnalyticDef_42 (matrix_det_eq_lem_2 ℂ χ ⬝ᵥ s.toAdd.1), by simp [complexAnalyticDef_42]⟩, fun s t => by simp [tensor_liouville_eq_lem_242]⟩, fun _ _ => rfl⟩
  have matrix_linear_le_lem_2338 := fun φ : IsPolynomialRingsEqPred490 n ℚ → ℂ => Finset.sum_fiberwise_of_maps_to (fun χ o => Finset.mem_image_of_mem ψ o : ∀ χ ∈ σ, ψ χ ∈ σ.image ψ) φ
  rw [← matrix_linear_le_lem_2338] at polynomial_rings_eq_lem_4406
  obtain ⟨j, o, ne⟩ := Finset.exists_ne_zero_of_sum_ne_zero polynomial_rings_eq_lem_4406
  obtain ⟨χ₁, -, rfl⟩ := Finset.mem_image.1 o
  obtain ⟨Φ, a1, a2⟩ := c.forms (Γ := Γ) (k := k) (χ := χ₁) (F := ∑ χ ∈ σ with ψ χ = ψ χ₁, f χ) (sum_mem fun χ v =>
    Submodule.subset_span ⟨χ, p χ (Finset.mem_filter.1 v).1, matrix_linear_ne_zero_lem_160 fun s u => (hψ χ (.ofAdd ⟨s, u⟩)).symm.trans (by
      rw [(Finset.mem_filter.1 v).2, hψ]; rfl)⟩)
  refine ⟨Φ, a1, mt (a2 μ B y).1 (by rwa [Finset.sum_apply]), fun μ' u' => ?_⟩
  obtain ⟨B', y'⟩ := c.ex μ' (w u')
  rw [a2 μ' B' y', Finset.sum_apply]
  refine linearIndependent_iff'.1 (linearIndependent_monoidHom _ ℂ) _ (fun j => ∑ χ ∈ σ with ψ χ = j, f χ B') (funext fun s => ?_) _ o
  have := polynomial_rings_eq_lem_3516 _ (e.le ⟨μ', u', 1, one_mem _, _, neg_mem s.toAdd.2, by
    rw [show (1 : matrixLinearDef_768 n).1.map _ = _ from matrix_eq_lem_1670, one_mul, nu_2]⟩) _ (c.matrix_linear_mem_lem_1902 (submodule_mem_lem_122 s.toAdd.2) y')
  rw [← matrix_linear_le_lem_2338] at this
  rw [Finset.sum_apply]
  refine Eq.trans (Finset.sum_congr rfl fun j _ => ?_) this
  rw [Pi.smul_apply, smul_eq_mul, Finset.sum_mul]
  refine Finset.sum_congr rfl fun χ v => ?_
  rw [← (Finset.mem_filter.1 v).2, mul_comm, hψ]
  exact ((p χ (Finset.mem_filter.1 v).1).index _ (submodule_mem_lem_122 s.toAdd.2) _ _ y').symm
theorem CoreArithmeticNs2664.artin_galois_prop_of_prime_lem_46 (A : SchemesCurvesGaloisNs D μ₀ Γ) (W) : MatrixLinearNs2372.F.Closed2 (matrix_linear_prop_of_mvpoly_poly_lem_2 D μ₀) (MixedShimura.forms D μ₀ Γ) W ↔
    MatrixLinearNs2372.F.Closed2 (matrix_linear_prop_of_mvpoly_poly_lem_2 D μ₀) (MixedShimura.forms D.IsWittSubspaceLePred2 μ₀ Γ) W ∧ OptimalSubvarieties.IsAbsExistsPred14 (Eqv D Γ) W = W := by
  refine ⟨fun h => ⟨h.imp fun T t => ⟨fun F y => ?_, t.2⟩, c.IsAbsExistsPred14 A h⟩, fun ⟨h, e⟩ => CoreArithmeticNs192.PolynomialRingsNs1144.linear_recurrence_iff_lem_94.2 ⟨(CoreArithmeticNs192.PolynomialRingsNs1144.linear_recurrence_iff_lem_94.1 h).1, fun μ u z => ?_⟩⟩
  · obtain ⟨k, σ, f, p, q⟩ := t.1 y
    exact ⟨k, σ, f, fun χ o => ⟨⟨(p χ o).1.1, (p χ o).1.2, (p χ o).1.3, (p χ o).1.4, (p χ o).1.5⟩, fun _ _ x v => by
      rw [(Submodule.mem_bot _).1 v, dotProduct_zero, dotProduct_zero]⟩, q⟩
  obtain ⟨F, ⟨k, σ, f, p, q⟩, polynomial_rings_eq_lem_4406, polynomial_rings_eq_lem_3516⟩ := (CoreArithmeticNs192.PolynomialRingsNs1144.linear_recurrence_iff_lem_94.1 h).2 μ u z
  obtain ⟨B, y⟩ := c.ex μ u
  exact c.split (k := k) (σ := σ) (f := f) (CoreArithmeticNs192.PolynomialRingsNs1144.linear_recurrence_iff_lem_94.1 h).1 e (fun χ o => ⟨(p χ o).1.1, (p χ o).1.2, (p χ o).1.3, (p χ o).1.4, (p χ o).1.5⟩) y
    (mt (q μ B y).2 polynomial_rings_eq_lem_4406) fun μ v B y => (q μ B y).1 (polynomial_rings_eq_lem_3516 μ v)
end MixedShimura.PolynomialRingsNs8
