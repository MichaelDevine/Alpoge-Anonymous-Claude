import Proofs.ArtinGalois.ALinearRecurrenceNs94
import Proofs.CoreArithmetic.LDerivEqCont
import Proofs.CoreArithmetic.LPolyCoeffNat
import Proofs.MatrixLinear.LMatrixMatrix250

set_option autoImplicit false
set_option maxSynthPendingDepth 3
noncomputable section
namespace PureShimura.LT.A
open Matrix PureShimura.L PureShimura.Lie Complex Filter Topology
open NormedSpace (exp)
variable {n r : ℕ} {L : MatrixMatrixSumStruct n} {E : IntermediateField ℚ ℂ} {A : Matrix (Fin r) (Fin r) ℤ}

open scoped Matrix.Norms.Operator in
theorem matrix_linear_eq_lem_11282 {M : CoreArithmeticNs1920 n ℝ} {v : IsPolynomialRingsEqPred490 n ℝ} {a : ℝ} (h : M *ᵥ v = a • v) : exp M *ᵥ v = Real.exp a • v := by
  have p : ∀ s : ℕ, M ^ s *ᵥ v = a ^ s • v := fun s => by
    induction s with
    | zero => simp
    | succ s k => rw [pow_succ, ← mulVec_mulVec, h, mulVec_smul, k, smul_smul, pow_succ']
  have b := (NormedSpace.exp_series_hasSum_exp' (𝕂 := ℝ) M).map (mulVec.addMonoidHomLeft v)
    (continuous_id.matrix_mulVec continuous_const)
  rw [Real.exp_eq_exp_ℝ]
  refine b.unique ?_
  convert (NormedSpace.exp_series_hasSum_exp' (𝕂 := ℝ) a).smul_const v using 2 with s
  show (_ • M ^ s) *ᵥ v = _
  rw [smul_mulVec, p, smul_assoc]

theorem matrix_linear_prop_of_surj_lem_4 {y u k w : IsPolynomialRingsEqPred490 n ℝ} {c μ : ℝ} (h : y ∈ matrix_linear_nonempty_lem_12 L) (a1 : ad L ℝ y *ᵥ k = 0) (a2 : ad L ℝ u *ᵥ k = w)
    (a3 : ad L ℝ u *ᵥ w = (4 * c) • k) (polynomial_rings_le_lem_1128 : ad L ℝ u *ᵥ y = μ • w) (polynomial_rings_le_lem_1056 : ad L ℝ y *ᵥ ad L ℝ y *ᵥ w = -w) (linear_recurrence_eq_lem_476 : k ≠ 0)
    (c0 : c ≠ 0) : 0 < c ∧ ∀ p q : ℝ, 0 < p → p ^ 2 - 4 * c * q ^ 2 = 1 → y + μ • ((p - 1) • k + q • w) ∈ matrix_linear_prop_of_mvpoly_poly_lem_2 L y := by
  have c1 : 0 < c := by
    have mvpoly_poly_eq_lem_1986 := (matrix_linear_eq_lem_5762 h).dotProduct_mulVec_pos linear_recurrence_eq_lem_476
    have polynomial_rings_eq_lem_4406 := (matrix_linear_eq_lem_5762 h).posSemidef.dotProduct_mulVec_nonneg w
    have polynomial_rings_eq_lem_3516 := matrix_eq_lem_1636 (L := L) u k w
    rw [star_trivial, PureShimura.L.matrixMatrixDef_250, neg_mulVec, ← mulVec_mulVec, dotProduct_neg] at mvpoly_poly_eq_lem_1986 polynomial_rings_eq_lem_4406
    rw [show matrixDef_210 L y *ᵥ w = -w from matrix_linear_iff_lem_1210.2 polynomial_rings_le_lem_1056, mulVec_neg, dotProduct_neg, neg_neg] at polynomial_rings_eq_lem_4406
    rw [matrixDef_210, add_mulVec, smul_mulVec, pow_two, ← mulVec_mulVec, a1, mulVec_zero, smul_zero, add_zero, one_mulVec] at mvpoly_poly_eq_lem_1986
    rw [a2, a3, mulVec_smul, dotProduct_smul, smul_eq_mul] at polynomial_rings_eq_lem_3516
    exact c0.symm.lt_of_le (by_contra fun z => by nlinarith [not_le.1 z])
  refine ⟨c1, fun p q p0 e => ?_⟩
  obtain ⟨a, a0, ha⟩ : ∃ a : ℝ, a ≠ 0 ∧ 4 * c = a * a :=
    ⟨_, (Real.sqrt_pos.2 (by positivity)).ne', (Real.mul_self_sqrt (by positivity)).symm⟩
  rw [ha] at a3 e
  have ρ : 0 < p + a * q := by_contra fun z => by nlinarith [not_lt.1 z]
  have d := cont_mem_lem_18 ((Real.log (p + a * q) / a) • u) (mem_connectedComponentIn h : y ∈ matrix_linear_prop_of_mvpoly_poly_lem_2 L y)
  have f : ∀ (b : ℝ) v, ad L ℝ u *ᵥ v = (b * a) • v →
      exp (ad L ℝ ((Real.log (p + a * q) / a) • u)) *ᵥ v = Real.exp (b * Real.log (p + a * q)) • v := fun b v s =>
    matrix_linear_eq_lem_11282 (by rw [matrix_linear_eq_zero_lem_1314, smul_mulVec, s, smul_smul]; congr 1; field_simp)
  have linear_recurrence_eq_lem_96 := f 0 (y - μ • k) (by rw [mulVec_sub, mulVec_smul, a2, polynomial_rings_le_lem_1128]; simp)
  have f1 := f 1 (a • k + w) (by rw [mulVec_add, mulVec_smul, a2, a3]; module)
  have f2 := f (-1) (a • k - w) (by rw [mulVec_sub, mulVec_smul, a2, a3]; module)
  rw [zero_mul, Real.exp_zero, mulVec_sub, mulVec_smul] at linear_recurrence_eq_lem_96
  rw [one_mul, Real.exp_log ρ, mulVec_add, mulVec_smul] at f1
  rw [neg_one_mul, Real.exp_neg, Real.exp_log ρ, mulVec_sub, mulVec_smul,
    inv_eq_of_mul_eq_one_right (show (p + a * q) * (p - a * q) = 1 by linear_combination e)] at f2
  convert d using 1
  refine smul_right_injective _ a0 ?_
  beta_reduce
  linear_combination (norm := module) -(a • linear_recurrence_eq_lem_96) - (μ / 2) • f1 - (μ / 2) • f2

theorem core_arithmetic_eq_lem_14982 (x y : IsPolynomialRingsEqPred490 n ℝ) : mvpoly_poly_eq_lem_10 (x + y) = mvpoly_poly_eq_lem_10 x + mvpoly_poly_eq_lem_10 y := funext fun _ => ofReal_add _ _
theorem matrix_linear_eq_zero_lem_1172 (x : IsPolynomialRingsEqPred490 n ℝ) : mvpoly_poly_eq_lem_10 (-x) = -mvpoly_poly_eq_lem_10 x := funext fun _ => ofReal_neg _
theorem submodule_iff_lem_148 (a : ℝ) (x : IsPolynomialRingsEqPred490 n ℝ) : mvpoly_poly_eq_lem_10 (a • x) = (a : ℂ) • mvpoly_poly_eq_lem_10 x := funext fun _ => ofReal_mul _ _
theorem core_arithmetic_prop_lem_2390 {y : IsPolynomialRingsEqPred490 n ℝ} {e f h : IsPolynomialRingsEqPred490 n ℂ} {c : ℝ} {μ : ℤ} (hy : y ∈ matrix_linear_nonempty_lem_12 L) (coreArithmeticDef_570 : B L e f = h) (he : B L h e = (2 : ℂ) • e)
    (hf : B L h f = -(2 : ℂ) • f) (polynomial_rings_eq_lem_2330 : S val_lt_lem_128 e = (c : ℂ) • f) (sh : S val_lt_lem_128 h = -h) (ye : B L (mvpoly_poly_eq_lem_10 y) e = (I * μ) • e)
    (core_arithmetic_prop_lem_288 : B L (mvpoly_poly_eq_lem_10 y) f = -(I * μ) • f) (h0 : h ≠ 0) (c0 : c ≠ 0) (m0 : μ ≠ 0) : (μ : ℂ) ^ 2 = 1 ∧ 0 < c ∧ ∀ p q : ℝ, 0 < p →
      p ^ 2 - 4 * c * q ^ 2 = 1 → ∃ y' ∈ matrix_linear_prop_of_mvpoly_poly_lem_2 L y, mvpoly_poly_eq_lem_10 y' = mvpoly_poly_eq_lem_10 y + (μ * I / 2) • ((p - 1 : ℂ) • h - (2 * q : ℂ) • (e - (c : ℂ) • f)) := by
  have sf : S val_lt_lem_128 ((c : ℂ) • f) = e := by rw [← polynomial_rings_eq_lem_2330, artin_galois_eq_lem_6038]
  have m1 : (μ : ℂ) ^ 2 = 1 := by
    have := congrArg (· *ᵥ e) (matrix_linear_eq_lem_2648 hy)
    simp only [pow_three, ← mulVec_mulVec, neg_mulVec, ← artin_galois_eq_lem_5694, ye, map_smul, smul_smul, ← neg_smul] at this
    have := smul_left_injective ℂ (fun z : e = 0 => h0 (by rw [← coreArithmeticDef_570, z]; simp)) this
    exact mul_left_cancel₀ (mul_ne_zero I_ne_zero (Int.cast_ne_zero.2 m0)) (by linear_combination -this + I * μ ^ 3 * I_sq)
  obtain ⟨u, hu⟩ := log_le_lem (x := e + (c : ℂ) • f) (by rw [map_add, polynomial_rings_eq_lem_2330, sf, add_comm])
  obtain ⟨k, hk⟩ := log_le_lem (x := I • h) (by rw [artin_galois_eq_lem_8172, sh, poly_ideal_mem_lem_2]; simp)
  obtain ⟨w, hw⟩ := log_le_lem (x := (-2 * I) • (e - (c : ℂ) • f)) (by rw [artin_galois_eq_lem_8172, map_sub, polynomial_rings_eq_lem_2330, sf, poly_ideal_mem_lem_2]; simp; module)
  have matrix_det_deriv_eq_lem_18 : B L f e = -h := by rw [det_sum_eq_of_matrix_lem, coreArithmeticDef_570]
  have artin_galois_eq_lem_8148 := (det_sum_eq_of_matrix_lem e h).trans (congrArg _ he)
  have sum_exists_lem_330 := (det_sum_eq_of_matrix_lem f h).trans (congrArg _ hf)
  have mvpolyPolyMvpolyDef_202 := (det_sum_eq_of_matrix_lem e _).trans (congrArg _ ye)
  have polynomial_rings_eq_lem_7266 := (det_sum_eq_of_matrix_lem f _).trans (congrArg _ core_arithmetic_prop_lem_288)
  have yh : B L (mvpoly_poly_eq_lem_10 y) h = 0 := by rw [← coreArithmeticDef_570, IsDerivExistsPred14, ye, core_arithmetic_prop_lem_288]; simp
  have := matrix_linear_prop_of_surj_lem_4 (u := u) (k := k) (w := w) (c := c) (μ := μ / 2) hy (inj_ne_zero_lem_10 ?_) (inj_ne_zero_lem_10 ?_) (inj_ne_zero_lem_10 ?_) (inj_ne_zero_lem_10 ?_) (inj_ne_zero_lem_10 ?_)
    (fun z => smul_ne_zero I_ne_zero h0 (by rw [← hk, z]; rfl)) c0
  · refine ⟨m1, this.1, fun p q a b => ⟨_, this.2 p q a b, ?_⟩⟩
    simp only [core_arithmetic_eq_lem_14982, submodule_iff_lem_148, hk, hw]
    push_cast; module
  all_goals simp only [inj_eq_lem_266, submodule_iff_lem_148, matrix_linear_eq_zero_lem_1172, hu, hk, hw, map_add, map_sub, map_smul, LinearMap.add_apply, LinearMap.smul_apply, coreArithmeticDef_570, matrix_det_deriv_eq_lem_18,
    artin_galois_eq_lem_8148, sum_exists_lem_330, mvpolyPolyMvpolyDef_202, polynomial_rings_eq_lem_7266, ye, core_arithmetic_prop_lem_288, yh, deriv_mem_lem_10]
  · rw [smul_zero]; rfl
  · module
  · push_cast; module
  · push_cast; module
  · have : (I * μ) ^ 2 = -1 := by rw [mul_pow, m1, I_sq, mul_one]
    linear_combination (norm := module) this • ((-2 * I) • (e - (c : ℂ) • f))

variable (L) in
def X (w : IsPolynomialRingsEqPred490 n ℂ) : IsPolynomialRingsEqPred490 n ℂ →ₗ[ℂ] IsPolynomialRingsEqPred490 n ℂ := LinearMap.id + B L w + (2 : ℂ)⁻¹ • B L w ∘ₗ B L w
variable (L) in
def ArtinGaloisNs2240 (w : IsPolynomialRingsEqPred490 n ℂ) : Prop := ∀ v, B L w (B L w (B L w v)) = 0
section
variable {w z v : IsPolynomialRingsEqPred490 n ℂ}
theorem sum_eq_lem_60 (w v : IsPolynomialRingsEqPred490 n ℂ) : X L w v = v + B L w v + (2 : ℂ)⁻¹ • B L w (B L w v) := rfl
theorem artin_galois_eq_lem_10124 (N : ArtinGaloisNs2240 L w) (u v : IsPolynomialRingsEqPred490 n ℂ) : X L w (B L u v) = B L (X L w u) (X L w v) := by
  have d := IsDerivExistsPred14 (L := L) w
  simp only [sum_eq_lem_60]
  unfold ArtinGaloisNs2240 at N
  generalize B L w = D at *
  have a := N (B L u v)
  simp only [d, map_add] at a
  simp only [N, map_zero, LinearMap.zero_apply] at a
  have b := congrArg D a
  simp only [d, map_add, N, map_zero, LinearMap.zero_apply] at b
  simp only [d, map_add, map_smul, LinearMap.add_apply, LinearMap.smul_apply]
  linear_combination (norm := module) -((6 : ℂ)⁻¹ • a) - (24 : ℂ)⁻¹ • b
theorem artin_galois_eq_lem_10 (N : ArtinGaloisNs2240 L w) (v : IsPolynomialRingsEqPred490 n ℂ) : X L w (X L (-w) v) = v := by
  simp only [sum_eq_lem_60, map_add, map_neg, map_smul, LinearMap.neg_apply, N v, N (B L w v), map_zero]
  module
theorem mvpoly_poly_abs_eq_lem_34 (σ : LinearRecurrenceNs94) (w v : IsPolynomialRingsEqPred490 n ℂ) : S σ (X L w v) = X L (S σ w) (S σ v) := by
  simp only [sum_eq_lem_60, map_add, artin_galois_eq_lem_8172, matrix_eq_lem_1498, map_inv₀, map_ofNat]
theorem artin_galois_eq_lem_4146 (h : B L z w = 0) (v : IsPolynomialRingsEqPred490 n ℂ) : B L z (X L w v) = X L w (B L z v) := by
  have : ∀ v, B L z (B L w v) = B L w (B L z v) := fun v => by rw [IsDerivExistsPred14, h]; simp
  simp only [sum_eq_lem_60, map_add, map_smul, this]
theorem mvpoly_poly_mem_lem_184 {W : Submodule ℂ (IsPolynomialRingsEqPred490 n ℂ)} (s : Lie.Sub L W) (a : w ∈ W) (b : v ∈ W) : X L w v ∈ W :=
  add_mem (add_mem b (s _ a _ b)) (W.smul_mem _ (s _ a _ (s _ a _ b)))
theorem artin_galois_eq_lem_8636 (a : ArtinGaloisNs846 E w) (b : ArtinGaloisNs846 E v) : ArtinGaloisNs846 E (X L w v) :=
  (b.add (a.matrix_linear_le_of_matrix_lem_2 b)).add ((a.matrix_linear_le_of_matrix_lem_2 (a.matrix_linear_le_of_matrix_lem_2 b)).smul (inv_mem (ofNat_mem E 2)))
theorem ArtinGaloisNs2240.smul (N : ArtinGaloisNs2240 L w) (c : ℂ) : ArtinGaloisNs2240 L (c • w) := fun v => by simp only [map_smul, LinearMap.smul_apply, N v, smul_zero]
theorem ArtinGaloisNs2240.val_lt_lem_128 (N : ArtinGaloisNs2240 L w) (σ : LinearRecurrenceNs94) : ArtinGaloisNs2240 L (S σ w) := fun v => by rw [← artin_galois_eq_lem_2548 σ v, ← matrix_eq_lem_1498, ← matrix_eq_lem_1498, ← matrix_eq_lem_1498, N, map_zero]
theorem matrix_linear_eq_zero_lem_726 {y : IsPolynomialRingsEqPred490 n ℝ} (h : y ∈ matrix_linear_nonempty_lem_12 L) (e : B L (mvpoly_poly_eq_lem_10 y) w = -I • w) : ArtinGaloisNs2240 L w := fun v => by
  have k := core_arithmetic_eq_lem_17396 (L := L) (mvpoly_poly_eq_lem_10 y) w
  rw [show IsPolyCoeffNatDegNeZeroPred L (mvpoly_poly_eq_lem_10 y) *ᵥ w = w by rw [IsPolyCoeffNatDegNeZeroPred, smul_mulVec, ← artin_galois_eq_lem_5694, e, smul_smul]; simp] at k
  have c := core_arithmetic_eq_lem_23454 h
  unfold CoreArithmeticNs158 at c
  have := (sum_le_lem_4 (H := -IsPolyCoeffNatDegNeZeroPred L (mvpoly_poly_eq_lem_10 y)) (W := ad L ℂ w) (by linear_combination (norm := noncomm_ring) -c)
    (by linear_combination (norm := noncomm_ring) k)).2.2
  rw [artin_galois_eq_lem_5694, artin_galois_eq_lem_5694, artin_galois_eq_lem_5694, mulVec_mulVec, mulVec_mulVec, ← pow_three', this, zero_mulVec]
end

section
variable {e f h v : IsPolynomialRingsEqPred490 n ℂ} {c x l : ℂ} (coreArithmeticDef_570 : B L e f = h) (hf : B L h f = -(2 : ℂ) • f) (hl : l * (1 - c * x ^ 2) = 1)
include coreArithmeticDef_570 hf hl
theorem artin_galois_eq_lem_6348 (N : ArtinGaloisNs2240 L f) {m : ℂ} (ev : B L e v = 0) (core_arithmetic_eq_lem_15176 : B L h v = m • v) :
    ∃ t : ℂ, X L (x • e) (X L ((x * l * c) • f) v) = t • X L ((c * x) • f) (X L ((x * l) • e) v) := by
  have w : ∀ (a : ℂ) u, B L h u = a • u → B L h (B L f u) = (a - 2) • B L f u := fun a u k => by
    rw [IsDerivExistsPred14, hf, k, map_smul, map_smul, LinearMap.smul_apply]; module
  have s1 : B L e (B L f v) = m • v := by rw [IsDerivExistsPred14, coreArithmeticDef_570, core_arithmetic_eq_lem_15176, ev, map_zero, add_zero]
  have s2 : B L e (B L f (B L f v)) = (2 * m - 2) • B L f v := by rw [IsDerivExistsPred14, coreArithmeticDef_570, w _ _ core_arithmetic_eq_lem_15176, s1, map_smul]; module
  have witt_subspace_eq_lem_2272 : (3 * (m - 2)) • B L f (B L f v) = 0 := by
    rw [← map_zero (B L e), ← N v, IsDerivExistsPred14 e, coreArithmeticDef_570, w _ _ (w _ _ core_arithmetic_eq_lem_15176), s2, map_smul]; module
  simp only [sum_eq_lem_60, map_add, map_smul, LinearMap.smul_apply, ev, s1, s2, map_zero, smul_zero, add_zero]
  by_cases a : m = 2
  · exact ⟨l ^ 2, by subst a; match_scalars <;> grind⟩
  have matrix_linear_ne_zero_lem_38 := (smul_eq_zero.1 witt_subspace_eq_lem_2272).resolve_left (mul_ne_zero three_ne_zero (sub_ne_zero.2 a))
  rw [matrix_linear_ne_zero_lem_38, map_zero] at s2
  by_cases b : m = 1
  · exact ⟨l, by subst b; rw [matrix_linear_ne_zero_lem_38]; match_scalars <;> grind⟩
  have matrix_linear_mem_lem_1776 := (smul_eq_zero.1 s2.symm).resolve_left fun k => b (by linear_combination k / 2)
  rw [matrix_linear_mem_lem_1776, map_zero] at s1
  exact ⟨1, by simp only [matrix_linear_mem_lem_1776, ← s1, map_zero, smul_zero, add_zero, one_smul]⟩
theorem core_arithmetic_eq_of_matrix_lem_356 (he : B L h e = (2 : ℂ) • e) :
    X L (x • e) (X L ((x * l * c) • f) f) = (1 - c * x ^ 2) ^ 2 • X L ((c * x) • f) (X L ((x * l) • e) f) ∧
    X L ((c * x) • f) (X L ((x * l) • e) h) = (2 * l - 1) • h - (2 * (x * l)) • (e - c • f) := by
  have matrix_det_deriv_eq_lem_18 : B L f e = -h := by rw [det_sum_eq_of_matrix_lem, coreArithmeticDef_570]
  have artin_galois_eq_lem_8148 := (det_sum_eq_of_matrix_lem e h).trans (congrArg _ he)
  have sum_exists_lem_330 := (det_sum_eq_of_matrix_lem f h).trans (congrArg _ hf)
  simp only [sum_eq_lem_60, map_add, map_neg, map_smul, LinearMap.smul_apply, coreArithmeticDef_570, matrix_det_deriv_eq_lem_18, artin_galois_eq_lem_8148, sum_exists_lem_330, deriv_mem_lem_10, map_zero, smul_zero, add_zero, neg_zero]
  constructor <;> match_scalars <;> grind
end

theorem polynomial_rings_eq_lem_1626 {t : ℝ} {p : ℝ → Prop} (h : ∀ᶠ x in 𝓝 t, p x) : ∃ q : ℚ, (q : ℝ) ≠ t ∧ p q := by
  obtain ⟨a, b, ⟨c, d⟩, e⟩ := mem_nhds_iff_exists_Ioo_subset.1 h
  obtain ⟨q, witt_subspace_eq_lem_336, core_arithmetic_exists_lem_182⟩ := exists_rat_btwn d
  exact ⟨q, witt_subspace_eq_lem_336.ne', e ⟨c.trans witt_subspace_eq_lem_336, core_arithmetic_exists_lem_182⟩⟩
theorem artin_galois_exists_lem_670 {ι : Type} (T : Finset ι) (t κ : ι → ℝ) {t₀ inf_place_fld_8 : ℝ} (k : 0 < inf_place_fld_8) : ∃ s q : ℚ, 1 < inf_place_fld_8 * (s / (t₀ - q)) ^ 2 ∧
    ∀ σ ∈ T, t σ ≠ t₀ → |κ σ * (s / (t σ - q)) ^ 2| < 1 := by
  obtain ⟨s, s0, hs⟩ := polynomial_rings_eq_lem_1626 (t := 0) (p := fun s => ∀ σ ∈ T, t σ ≠ t₀ → |κ σ| * s ^ 2 < (t σ - t₀) ^ 2)
    ((eventually_all_finset T).2 fun σ _ => eventually_imp_distrib_left.2 fun d => ContinuousAt.eventually_lt (by fun_prop)
      continuousAt_const (by simpa using sq_pos_of_ne_zero (sub_ne_zero.2 d)))
  have a : ∀ᶠ q in 𝓝 t₀, (t₀ - q) ^ 2 < inf_place_fld_8 * s ^ 2 := ContinuousAt.eventually_lt (by fun_prop) continuousAt_const
    (by simpa using mul_pos k (sq_pos_of_ne_zero s0))
  have b : ∀ᶠ q in 𝓝 t₀, ∀ σ ∈ T, t σ ≠ t₀ → |κ σ| * s ^ 2 < (t σ - q) ^ 2 := (eventually_all_finset T).2 fun σ m =>
    eventually_imp_distrib_left.2 fun d => ContinuousAt.eventually_lt continuousAt_const (by fun_prop) (hs σ m d)
  obtain ⟨q, q0, h1, h2⟩ := polynomial_rings_eq_lem_1626 (a.and b)
  refine ⟨s, q, ?_, fun σ m d => ?_⟩
  · rwa [div_pow, ← mul_div_assoc, one_lt_div (sq_pos_of_ne_zero (sub_ne_zero.2 q0.symm))]
  · rw [abs_mul, abs_sq, div_pow, ← mul_div_assoc]
    exact (div_lt_one (lt_of_le_of_lt (by positivity) (h2 σ m d))).2 (h2 σ m d)

end PureShimura.LT.A
