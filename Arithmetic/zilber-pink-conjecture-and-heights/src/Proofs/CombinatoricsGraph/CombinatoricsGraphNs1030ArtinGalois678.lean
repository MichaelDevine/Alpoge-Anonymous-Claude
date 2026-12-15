import Proofs.MatrixLinear.MatrixLinearNs310ArtinGaloisStruct252
import Proofs.MatrixLinear.EMatrixLinearEqPart4
import Proofs.MatrixLinear.CoreArithmeticNs3368MatrixLinearLe
import Proofs.MatrixLinear.CoreArithmeticNs3740MatrixEq1308

set_option autoImplicit false
noncomputable section
namespace PureShimuraBounds.MatrixLinearNs310.CombinatoricsGraphNs1030
open Matrix Complex Metric PureShimura PureShimura.L PureShimura.CoreArithmeticNs3740 PureShimura.CoreArithmeticNs3368
variable {n j : ℕ} {L : MatrixMatrixSumStruct n} {x y b : IsPolynomialRingsEqPred490 n ℝ} {N : Seminorm ℝ (IsPolynomialRingsEqPred490 n ℝ)} (m : MatrixLinearNs1586 L y N) (h : y ∈ matrix_linear_nonempty_lem_12 L)
include m h
theorem artinGaloisDef_678 (k : b ∈ matrixLinearDef_486 L y) {r : ℝ} (l : N (absDef_232 L y b - y) ≤ r) (l' : N b ≤ r) {u : IsPolynomialRingsEqPred490 n ℝ} (o : N u ≤ 1) :
    N ((matrixDef_210 L y * matrixDef_210 L (absDef_232 L y b)) *ᵥ u - u + (4 : ℝ) • ad L ℝ b *ᵥ u) ≤ 6 * r ^ 2 := by
  have mvpoly_poly_eq_lem_1152 : ∀ w, N (matrixDef_210 L y *ᵥ w) ≤ N w := fun w => core_arithmetic_le_lem_4928 (by rw [m.sq, m.sq, ideal_eq_lem_78, ideal_eq_lem_78, coeff_abs_eq_zero_lem h, matrix_linear_eq_lem_2948])
  have e := eq_add_of_sub_eq (core_arithmetic_eq_lem_20642 k)
  obtain ⟨d, hd⟩ : ∃ d, absDef_232 L y b = y + d := ⟨absDef_232 L y b - y, by simp⟩
  rw [hd, add_sub_cancel_left] at e l
  have abelianHeightsDef_526 := (apply_nonneg N d).trans l
  have e0 : N (ad L ℝ b *ᵥ d) ≤ r ^ 2 := (m.matrix_linear_le_of_matrix_lem_2 b d).trans ((mul_le_mul l' l (apply_nonneg N d) abelianHeightsDef_526).trans_eq (sq r).symm)
  generalize ad L ℝ b *ᵥ d = f at e e0
  have h0 : ∀ w, ad L ℝ d *ᵥ w = (2 : ℝ) • (ad L ℝ b *ᵥ ad L ℝ y *ᵥ w - ad L ℝ y *ᵥ ad L ℝ b *ᵥ w) + ad L ℝ f *ᵥ w := fun w => by
    simp only [e, matrix_linear_eq_lem_7480, matrix_linear_eq_zero_lem_1314, matrix_linear_eq_lem_4996, add_mulVec, smul_mulVec, sub_mulVec, mulVec_mulVec]
  have h1 := congrArg (ad L ℝ y *ᵥ ·) (h0 u)
  have h2 := h0 (ad L ℝ y *ᵥ u)
  have matrix_linear_eq_lem_6810 := congrArg (· *ᵥ u) (k.1.norm_sum_le_lem h)
  have e1 : matrixDef_210 L (y + d) *ᵥ u = matrixDef_210 L y *ᵥ u - (4 : ℝ) • matrixDef_210 L y *ᵥ ad L ℝ b *ᵥ u +
      (2 : ℝ) • (ad L ℝ y *ᵥ ad L ℝ f *ᵥ u + ad L ℝ f *ᵥ ad L ℝ y *ᵥ u + ad L ℝ d *ᵥ ad L ℝ d *ᵥ u) := by
    simp only [matrixDef_210, matrix_linear_eq_lem_7480, pow_two, add_mulVec, one_mulVec, smul_mulVec, neg_mulVec, ← mulVec_mulVec, mulVec_add, mulVec_smul,
      mulVec_sub] at matrix_linear_eq_lem_6810 h1 ⊢
    linear_combination (norm := module) (2 : ℝ) • h1 + (2 : ℝ) • h2 + (2 : ℝ) • matrix_linear_eq_lem_6810
  rw [hd, ← mulVec_mulVec, e1, mulVec_add, mulVec_sub, mulVec_smul, coeff_abs_eq_zero_lem h, coeff_abs_eq_zero_lem h, show ∀ a b c : IsPolynomialRingsEqPred490 n ℝ, a - b + c - a + b = c from
    fun a b c => by abel]
  refine (mvpoly_poly_eq_lem_1152 _).trans ?_
  have p : ∀ {v w : IsPolynomialRingsEqPred490 n ℝ} {s t : ℝ}, N v ≤ s → N w ≤ t → N (ad L ℝ v *ᵥ w) ≤ s * t := fun a c =>
    (m.matrix_linear_le_of_matrix_lem_2 _ _).trans (mul_le_mul a c (apply_nonneg _ _) ((apply_nonneg _ _).trans a))
  rw [map_smul_eq_mul, Real.norm_two]
  linarith [(map_add_le_add N _ _).trans (add_le_add ((map_add_le_add N _ _).trans (add_le_add ((m.J _).trans (p e0 o))
    (p e0 ((m.J u).trans o)))) (p l (p l o)))]
theorem matrix_linear_eq_lem_1060 (hx : x ∈ matrix_linear_nonempty_lem_12 L) (l : N (x - y) ≤ 1) : ((16 : ℝ) • matrixMatrixDef_250 L y - matrixMatrixDef_250 L x).PosSemidef :=
  .of_dotProduct_mulVec_nonneg (((matrix_linear_eq_lem_5762 h).smul (by norm_num : (0 : ℝ) < 16)).1.sub (matrix_linear_eq_lem_5762 hx).1) fun z => by
    rw [sub_mulVec, smul_mulVec, dotProduct_sub, dotProduct_smul, sub_nonneg, star_trivial, ← m.sq]
    exact (m.val_mem_lem x z).trans (mul_le_mul_of_nonneg_right ((pow_le_pow_left₀ (by positivity) (by linarith : _ ≤ (2 : ℝ)) 4).trans
      (by norm_num)) (sq_nonneg _))
theorem combinatorics_graph_le_of_matrix_lem (submoduleDef_162 : IsMatrixLePred32) (hx : x ∈ matrix_linear_nonempty_lem_12 L) (l : N (x - y) ≤ 1) {B : Matrix (Fin n) (Fin j) ℝ} (r : B.rank = j) {δ : ℝ} {u : IsPolynomialRingsEqPred490 j ℝ}
    (o : N (B *ᵥ u) ≤ 1) (d0 : 0 ≤ δ) (k : ∀ z, 16 ^ 2 * δ ≤ N ((matrixDef_210 L y * matrixDef_210 L x) *ᵥ B *ᵥ u - B *ᵥ z) ^ 2) :
    (1 + δ) * tac_step_4 (matrixMatrixDef_250 L y) B ^ 2 ≤ tac_step_4 (matrixMatrixDef_250 L x) B * tac_step_4 (matrixMatrixDef_250 L (matrixDef_210 L y *ᵥ x)) B := by
  have i : (matrixDef_210 L y * matrixDef_210 L x)⁻¹ = matrixDef_210 L x * matrixDef_210 L y := inv_eq_right_inv (by
    rw [mul_assoc, ← mul_assoc (matrixDef_210 L x), matrix_linear_eq_lem_4560 hx.1, one_mul, matrix_linear_eq_lem_4560 h.1])
  have a : matrixMatrixDef_250 L y * (matrixDef_210 L y * matrixDef_210 L x) = matrixMatrixDef_250 L x := by rw [matrixMatrixDef_250, matrixMatrixDef_250, neg_mul, mul_assoc, ← mul_assoc (matrixDef_210 L y), matrix_linear_eq_lem_4560 h.1, one_mul]
  have a' : matrixMatrixDef_250 L y * (matrixDef_210 L x * matrixDef_210 L y) = matrixMatrixDef_250 L (matrixDef_210 L y *ᵥ x) := by
    rw [matrixMatrixDef_250, matrixMatrixDef_250, (matrix_linear_eq_lem_8440 h.1).matrixDef_210 (matrix_linear_eq_lem_4560 h.1), neg_mul, mul_assoc, mul_assoc]
  have := submoduleDef_162 n j (matrixMatrixDef_250 L y) (matrixDef_210 L y * matrixDef_210 L x) B 16 δ u (matrix_linear_eq_lem_5762 h) (a ▸ matrix_linear_eq_lem_5762 hx) r (by norm_num) (a ▸ matrix_linear_eq_lem_1060 m h hx l)
    ((m.sq _).ge.trans (pow_le_one₀ (apply_nonneg _ _) o)) d0 fun z => (k z).trans_eq (m.sq _)
  rwa [i, a, a'] at this
omit m h
theorem matrix_linear_mem_of_mvpoly_poly_lem_134 {R : ℝ} (l : 8192 ≤ R) : R ^ 100 ≤ X 2 R := by
  have a := Real.quadratic_le_exp_of_nonneg (x := R) (by linarith)
  refine (pow_le_pow_left₀ (by linarith) (by nlinarith : R ≤ Real.exp R) 100).trans ?_
  rw [← Real.exp_nat_mul]
  exact Real.exp_le_exp.2 (by push_cast; nlinarith)

theorem matrix_linear_eq_lem_3254 : IsConvexMeasureEqPred200 := fun _ submoduleDef_162 D t P R c d β χ core_arithmetic_le_lem_4224 hI id ir matrixDef_284 derivDef_48 ch => by
  have h := D.mem
  obtain ⟨N, m⟩ := core_arithmetic_exists_lem_162 h
  have e : ∀ v, euclid_norm_eq_lem_8 D D.y₀ v = N v ^ 2 := fun v => (m.sq v).symm
  have CoreArithmeticNs1822 : (8192 : ℝ) ≤ R := by exact_mod_cast core_arithmetic_le_lem_4224.1
  replace matrixDef_284 : (c : ℝ) ≤ R := Nat.cast_le.2 matrixDef_284
  replace derivDef_48 : (d : ℝ) ≤ R := Nat.cast_le.2 derivDef_48
  have nR : (D.n : ℝ) ≤ R := Nat.cast_le.2 core_arithmetic_le_lem_4224.2.1
  have d0 : (0 : ℝ) ≤ d := d.cast_nonneg
  generalize (R : ℝ) = ϱ at ir CoreArithmeticNs1822 matrixDef_284 derivDef_48 nR
  have abs_lt_lem_418 := matrix_linear_mem_of_mvpoly_poly_lem_134 CoreArithmeticNs1822
  obtain ⟨r, abelianHeightsDef_526, hr⟩ : ∃ r : ℝ, 0 < r ∧ ϱ ^ 3 * r = 1 := ⟨(ϱ ^ 3)⁻¹, by positivity, mul_inv_cancel₀ (by positivity)⟩
  have r1 : 8192 * (ϱ * (ϱ * r)) ≤ 1 := by nlinarith [mul_pos (show 0 < ϱ * ϱ by positivity) abelianHeightsDef_526]
  have r2 : 8192 * (ϱ * r) ≤ ϱ * (ϱ * r) := mul_le_mul_of_nonneg_right CoreArithmeticNs1822 (by positivity)
  have matrix_linear_le_lem_238 : 8192 * r ≤ ϱ * r := mul_le_mul_of_nonneg_right CoreArithmeticNs1822 abelianHeightsDef_526.le
  have IsMvpolyPolyCoeffEventuallyPred : ∀ i, r ^ i ≤ 1 := fun i => pow_le_one₀ abelianHeightsDef_526.le (by linarith)
  let ρ : (Fin d → ℂ) →ₗ[ℝ] IsPolynomialRingsEqPred490 D.n ℝ := reLm.compLeft _ ∘ₗ β.toLinearMap.restrictScalars ℝ
  have hb : ∀ a ∈ ball 0 1, ρ a ∈ matrixLinearDef_486 D.L D.y₀ ∧ χ a = absDef_232 D.L D.y₀ (ρ a) ∧ N (χ a - D.y₀) ≤ ‖a‖ ∧ ‖a‖ ≤ ϱ * N (ρ a) := fun a o => by
    obtain ⟨b, k, f⟩ := (closed_eq_lem_2 h).1.le (ch.pt a o).1.1
    have t := (ch.pt a o).2.1
    rw [← f, matrix_linear_eq_lem_3852 h k] at t
    obtain rfl : ρ a = b := (congrArg (fun v i => re (v i)) t.symm).trans (matrix_linear_mem_lem_1394 _ b)
    obtain ⟨u, w⟩ := (ch.pt 0 (mem_ball_self one_pos)).2.2 a o
    rw [ch.combinatorics_graph_eq_lem_462.1, derivDef_10, e, zero_sub, norm_neg] at u w
    have w' := core_arithmetic_le_lem_4928 w
    refine ⟨k, f.symm, w', core_arithmetic_le_lem_4928 (u.trans ?_)⟩
    have a1 := map_add_le_add N ((2 : ℝ) • ad D.L ℝ (ρ a) *ᵥ D.y₀) (ad D.L ℝ (ρ a) *ᵥ (absDef_232 D.L D.y₀ (ρ a) - D.y₀))
    rw [← eq_add_of_sub_eq (core_arithmetic_eq_lem_20642 k), map_smul_eq_mul, Real.norm_two, (m.pp _ k.1).1, f] at a1
    have a2 := (m.matrix_linear_le_of_matrix_lem_2 (ρ a) _).trans (mul_le_of_le_one_right (apply_nonneg _ _) (w'.trans (mem_ball_zero_iff.1 o).le))
    have a3 := mul_le_mul matrixDef_284 (pow_le_pow_left₀ (apply_nonneg _ _) (show N (χ a - D.y₀) ≤ 3 * N (ρ a) by linarith) 2) (sq_nonneg _)
      (by linarith)
    nlinarith [mul_nonneg (show 0 ≤ ϱ * (ϱ - 9) by nlinarith) (sq_nonneg (N (ρ a)))]
  have hn : ∀ a, ‖a‖ ≤ ϱ * N (ρ a) := fun a => by
    rcases (norm_nonneg a).eq_or_lt with z | z
    · rw [← z]; positivity
    have i : 0 < (2 * ‖a‖)⁻¹ := by positivity
    have := (hb ((2 * ‖a‖)⁻¹ • a) (by
      rw [mem_ball_zero_iff, norm_smul, Real.norm_of_nonneg i.le, inv_mul_lt_iff₀ (by positivity)]; linarith)).2.2.2
    rw [map_smul, map_smul_eq_mul, norm_smul, Real.norm_of_nonneg i.le, mul_left_comm] at this
    exact le_of_mul_le_mul_left this i
  have q0 : 0 < 2 * (4 * (d : ℝ) + 1) := by positivity
  have witt_subspace_eq_lem_336 : 1 ≤ 2 * (4 * (d : ℝ) + 1) := by linarith
  have core_arithmetic_exists_lem_182 : (r ^ 6) ^ 4 / (2 * (4 * d + 1)) ^ 2 ≤ (r ^ 6) ^ 3 / (2 * (4 * d + 1)) :=
    div_le_div₀ (by positivity) (pow_le_pow_of_le_one (by positivity) (IsMvpolyPolyCoeffEventuallyPred 6) (by norm_num)) q0 (by nlinarith)
  have matrix_linear_ne_zero_lem_334 : (r ^ 6) ^ 3 / (2 * (4 * d + 1)) ≤ 1 := (div_le_one q0).2 ((pow_le_one₀ (by positivity) (IsMvpolyPolyCoeffEventuallyPred 6)).trans witt_subspace_eq_lem_336)
  have core_arithmetic_exists_lem_1208 : 1 ≤ X 2 ϱ * ((r ^ 6) ^ 4 / (2 * (4 * d + 1)) ^ 2) := by
    refine le_trans ?_ (mul_le_mul_of_nonneg_right abs_lt_lem_418 (by positivity))
    rw [← mul_div_assoc, one_le_div (by positivity), show ϱ ^ 100 * (r ^ 6) ^ 4 = (ϱ ^ 14) ^ 2 * (ϱ ^ 3 * r) ^ 24 by ring, hr, one_pow,
      mul_one]
    exact pow_le_pow_left₀ q0.le (le_trans (by nlinarith) (pow_le_pow_right₀ (by linarith) (by norm_num : 2 ≤ 14))) 2
  refine ⟨r, _, _, abelianHeightsDef_526, by linarith, core_arithmetic_exists_lem_1208.trans (mul_le_mul_of_nonneg_left core_arithmetic_exists_lem_182 (le_trans (by positivity) abs_lt_lem_418)), matrix_linear_ne_zero_lem_334, core_arithmetic_exists_lem_1208, core_arithmetic_exists_lem_182.trans matrix_linear_ne_zero_lem_334,
    fun ζ hζ j B rk iso ⟨A, hA⟩ ne => ?_⟩
  have nm : ∀ (i : Fin d) (k : ℕ), ‖(Pi.single i (I ^ k * ζ) : Fin d → ℂ)‖ = r := fun i k => by
    rw [Pi.norm_single, norm_mul, norm_pow, norm_I, hζ, one_pow, one_mul]
  have ms : ∀ (i : Fin d) (k : ℕ), Pi.single i (I ^ k * ζ) ∈ ball (0 : Fin d → ℂ) 1 := fun i k => by
    rw [mem_ball_zero_iff, nm]; linarith
  have polynomialRingsDef_452 := fun a o => matrix_linear_mem_lem_2604 (ch.pt a o).1.1
  have matrixLinearDef_936 : 0 < tac_step_4 (matrixMatrixDef_250 D.L D.y₀) B := (E.matrix_linear_eq_of_matrix_lem_312 (matrix_linear_eq_lem_5762 h) rk).det_pos
  have gp : ∀ a ∈ ball 0 1, 0 < tac_step_4 (matrixMatrixDef_250 D.L (χ a)) B / tac_step_4 (matrixMatrixDef_250 D.L D.y₀) B := fun a o =>
    div_pos (E.matrix_linear_eq_of_matrix_lem_312 (matrix_linear_eq_lem_5762 (polynomialRingsDef_452 a o)) rk).det_pos matrixLinearDef_936
  have l1 : ∀ a ∈ ball 0 1, N (χ a - D.y₀) ≤ 1 := fun a o => (hb a o).2.2.1.trans (mem_ball_zero_iff.1 o).le
  have matrix_linear_eq_lem_8260 : ∀ a ∈ ball (0 : Fin d → ℂ) 1, -a ∈ ball 0 1 := fun a o => by simpa using o
  let ℓ := fun a => Real.log (tac_step_4 (matrixMatrixDef_250 D.L (χ a)) B / tac_step_4 (matrixMatrixDef_250 D.L D.y₀) B)
  have pr : ∀ a ∈ ball 0 1, ∀ (δ : ℝ) u, N (B *ᵥ u) ≤ 1 → 0 ≤ δ →
      (∀ z, 16 ^ 2 * δ ≤ N ((matrixDef_210 D.L D.y₀ * matrixDef_210 D.L (χ a)) *ᵥ B *ᵥ u - B *ᵥ z) ^ 2) → Real.log (1 + δ) ≤ ℓ a + ℓ (-a) :=
    fun a o δ u u1 δ0 k => by
      rw [show ℓ a + ℓ (-a) = _ from (Real.log_mul (gp a o).ne' (gp _ (matrix_linear_eq_lem_8260 a o)).ne').symm, div_mul_div_comm, ← sq, ch.matrix_linear_eq_lem_3368 a o]
      exact Real.log_le_log (by linarith) ((le_div_iff₀ (by positivity)).2 (combinatorics_graph_le_of_matrix_lem m h submoduleDef_162 (polynomialRingsDef_452 a o) (l1 a o) rk u1 δ0 k))
  have p0 : ∀ a ∈ ball 0 1, 0 ≤ ℓ a + ℓ (-a) := fun a o => by simpa using pr a o 0 0 (by simp) le_rfl fun z => by simp
  have up : ∀ a ∈ ball 0 1, ℓ a ≤ 16 * ϱ := fun a o => by
    refine (Real.log_le_log (gp a o) ((div_le_iff₀ matrixLinearDef_936).2 (matrix_linear_le_of_matrix_inj_lem (matrix_linear_eq_lem_5762 (polynomialRingsDef_452 a o)) (matrix_linear_eq_lem_1060 m h (polynomialRingsDef_452 a o) (l1 a o)) B (inj_eq_of_matrix_lem_4 B rk)))).trans ?_
    rw [Real.log_pow, mul_comm]
    exact mul_le_mul (by linarith [Real.log_le_sub_one_of_pos (show (0 : ℝ) < 16 by norm_num)])
      ((Nat.cast_le.2 (rk.ge.trans (rank_le_height B))).trans nR) (by positivity) (by norm_num)
  have s2 : ∀ p : Fin d × Fin 4, r ^ 6 * |ℓ (Pi.single p.1 (I ^ p.2.1 * ζ))| ≤ 1 := fun p => by
    have a := ms p.1 p.2
    have : r ^ 6 ≤ r := by rw [pow_succ]; exact mul_le_of_le_one_left abelianHeightsDef_526.le (IsMvpolyPolyCoeffEventuallyPred 5)
    linarith [mul_le_mul this (abs_le.2 ⟨by linarith [p0 _ a, up _ (matrix_linear_eq_lem_8260 _ a)], up _ a⟩) (abs_nonneg _) abelianHeightsDef_526.le]
  have s1 : r ^ 6 ≤ ∑ p : Fin d × Fin 4, ℓ (Pi.single p.1 (I ^ p.2.1 * ζ)) := not_lt.1 fun lt => by
    have e2 : ∀ (i : Fin d) (k : ℕ), (Pi.single i (I ^ (k + 2) * ζ) : Fin d → ℂ) = -Pi.single i (I ^ k * ζ) := fun i k => by
      rw [← Pi.single_neg, pow_add, I_sq, mul_neg_one, neg_mul]
    have matrix_linear_le_lem_2338 : ∑ i, (ℓ (Pi.single i (I ^ 0 * ζ)) + ℓ (-Pi.single i (I ^ 0 * ζ)) + (ℓ (Pi.single i (I ^ 1 * ζ)) +
        ℓ (-Pi.single i (I ^ 1 * ζ)))) < r ^ 6 := lt_of_eq_of_lt (by
      rw [Fintype.sum_prod_type]
      exact Finset.sum_congr rfl fun i _ => by rw [Fin.sum_univ_four, ← e2, ← e2, add_add_add_comm, ← add_assoc]; rfl) lt
    obtain ⟨v, mv, f, v1, _, ⟨w, rfl⟩, x1, log_eventually_lem_8⟩ := ir (LinearMap.range (P * B).mulVecLin)
      (fun z => ne (mulVec_injective (funext fun u => (z.le ⟨u, rfl⟩).trans (zero_mulVec u).symm))) (by
        rintro _ ⟨u, rfl⟩
        rw [mulVecLin_apply]
        exact ⟨by rw [mulVec_mulVec, ← Matrix.mul_assoc, id.2.1], by rw [hA, ← mulVec_mulVec, matrix_linear_eq_of_matrix_lem_778, iso, zero_mulVec, dotProduct_zero]⟩)
    have tensorPower : P *ᵥ (P * B) *ᵥ w = (P * B) *ᵥ w := by rw [mulVec_mulVec, ← Matrix.mul_assoc, id.2.1]
    replace log_eventually_lem_8 := fun z => log_eventually_lem_8 _ ⟨z, rfl⟩
    simp only [mulVecLin_apply] at x1 log_eventually_lem_8
    obtain ⟨u, hu⟩ : ∃ u, (P * B) *ᵥ w = B *ᵥ u := ⟨A *ᵥ w, by rw [hA, mulVec_mulVec]⟩
    rw [hu] at x1 log_eventually_lem_8 tensorPower
    rw [e] at x1 v1
    replace x1 : N (B *ᵥ u) ≤ 1 := core_arithmetic_le_lem_4928 (x1.trans_eq (one_pow 2).symm)
    replace v1 : N v ≤ 1 := core_arithmetic_le_lem_4928 (v1.trans_eq (one_pow 2).symm)
    let ArtinGaloisNs2082 := fun a (ε : ℝ) => ∃ z, N (ad D.L ℝ (ρ a) *ᵥ B *ᵥ u - B *ᵥ z) ≤ ε
    have abs_le_lem_986 : ∀ a a' ε ε', ArtinGaloisNs2082 a ε → ArtinGaloisNs2082 a' ε' → ArtinGaloisNs2082 (a + a') (ε + ε') := fun a a' ε ε' ⟨z, k⟩ ⟨z', k'⟩ => ⟨z + z', by
      rw [map_add, matrix_linear_eq_lem_7480, add_mulVec, mulVec_add, add_sub_add_comm]
      exact (map_add_le_add N _ _).trans (add_le_add k k')⟩
    have one : ∀ i k (s : ℝ), |s| * r ≤ ϱ → ℓ (Pi.single i (I ^ k * ζ)) + ℓ (-Pi.single i (I ^ k * ζ)) < r ^ 6 →
        ArtinGaloisNs2082 (s • Pi.single i (I ^ k * ζ)) (2 * (ϱ * r)) := fun i k s hs lo => by
      obtain ⟨linear_recurrence_eq_lem_486, linear_recurrence_eq_lem_500, linear_recurrence_eq_lem_320, -⟩ := hb _ (ms i k)
      have matrixLinearDef_900 : r ^ 6 ≤ Real.log (1 + r ^ 5) := le_trans (by
        rw [le_div_iff₀ (by positivity), pow_succ]
        nlinarith [mul_le_mul_of_nonneg_left (show r * (r ^ 5 + 2) ≤ 2 by nlinarith [IsMvpolyPolyCoeffEventuallyPred 5]) (pow_pos abelianHeightsDef_526 5).le])
        (Real.le_log_one_add_of_nonneg (pow_pos abelianHeightsDef_526 5).le)
      obtain ⟨z, hz⟩ := not_forall.1 (mt (pr _ (ms i k) _ u x1 (pow_pos abelianHeightsDef_526 5).le) (lo.trans_le matrixLinearDef_900).not_ge)
      replace hz := core_arithmetic_le_lem_4928 (b := r ^ 2) ((not_le.1 hz).le.trans (by nlinarith [pow_pos abelianHeightsDef_526 4]))
      rw [nm, linear_recurrence_eq_lem_500] at linear_recurrence_eq_lem_320
      have a := artinGaloisDef_678 m h linear_recurrence_eq_lem_486 linear_recurrence_eq_lem_320 ((m.IsMvpolyPolyCardExistsPred10 h linear_recurrence_eq_lem_486).2.trans linear_recurrence_eq_lem_320) x1
      rw [linear_recurrence_eq_lem_500] at hz
      have a' := (map_sub_le_add N _ _).trans (add_le_add a hz)
      refine ⟨(s / 4) • (u - z), le_trans (le_of_eq ?_) ((mul_le_mul_of_nonneg_left a' (show 0 ≤ |s| / 4 by positivity)).trans
        (by nlinarith [mul_le_mul_of_nonneg_right hs abelianHeightsDef_526.le]))⟩
      rw [show |s| / 4 = ‖s / 4‖ by simp, ← map_smul_eq_mul, map_smul, matrix_linear_eq_zero_lem_1314, smul_mulVec, mulVec_smul, mulVec_sub]
      congr 1
      module
    obtain ⟨a, matrix_linear_eq_lem_13958⟩ := (ch.IsMatrixLinearLePred72 (Lie.IsMvpolyPolyMvpolyLePred2 D.L D.y₀ v)).2 ⟨matrix_linear_eq_lem_5052 (matrix_linear_eq_lem_12942 ((matrix_linear_iff_lem_1196 h).1 mv)), by
      rw [Lie.IsMvpolyPolyMvpolyLePred2, mulVec_add, mulVec_smul, ← matrix_linear_eq_of_matrix_lem_1158, ← matrix_linear_eq_of_matrix_lem_1158, f, Lie.matrix_linear_le_of_matrix_lem_2, MatrixLinearNs2814.matrix_linear_le_of_matrix_lem_2 hI.1.1.2, f, hI.2.2.1]⟩
    obtain rfl : ρ a = v := (congrArg (fun v i => re (v i)) matrix_linear_eq_lem_13958).trans (matrix_linear_mem_lem_1394 _ v)
    have al : ∀ s : Finset (Fin d), ArtinGaloisNs2082 (∑ i ∈ s, Pi.single i (a i)) (∑ i ∈ s, (2 * (ϱ * r) + 2 * (ϱ * r))) := fun s => by
      induction s using Finset.induction_on with
      | empty => exact ⟨0, by simp [sum_eq_zero_lem_176]⟩
      | insert i s k ih =>
        rw [Finset.sum_insert k, Finset.sum_insert k]
        refine abs_le_lem_986 _ _ _ _ ?_ ih
        have s := (Finset.single_le_sum (fun i _ => add_nonneg (p0 _ (ms i 0)) (p0 _ (ms i 1))) (Finset.mem_univ i)).trans_lt matrix_linear_le_lem_2338
        have z0 : ζ ≠ 0 := norm_ne_zero_iff.1 (hζ.trans_ne abelianHeightsDef_526.ne')
        have b : ‖a i / ζ‖ * r ≤ ϱ := by
          rw [norm_div, hζ, div_mul_cancel₀ _ abelianHeightsDef_526.ne']
          exact (norm_le_pi_norm a i).trans ((hn a).trans (mul_le_of_le_one_right (by linarith) v1))
        rw [show a i = (a i / ζ).re • (I ^ 0 * ζ) + (a i / ζ).im • (I ^ 1 * ζ) by
          rw [real_smul, real_smul, pow_zero, pow_one, one_mul, ← mul_assoc, ← add_mul, re_add_im, div_mul_cancel₀ _ z0],
          Pi.single_add, Pi.single_smul', Pi.single_smul']
        exact abs_le_lem_986 _ _ _ _ (one i 0 _ ((mul_le_mul_of_nonneg_right (abs_re_le_norm _) abelianHeightsDef_526.le).trans b) (by linarith [p0 _ (ms i 1)]))
          (one i 1 _ ((mul_le_mul_of_nonneg_right (abs_im_le_norm _) abelianHeightsDef_526.le).trans b) (by linarith [p0 _ (ms i 0)]))
    obtain ⟨z, hz⟩ := al Finset.univ
    rw [Finset.univ_sum_single, Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul] at hz
    have k := MatrixLinearNs1676.MatrixLinearNs1370.matrix_linear_le_lem_1596 hI.2.2.2 (fun x => (id.2.2 x).symm) id.2.1 (ad D.L ℝ (ρ a) *ᵥ B *ᵥ u - B *ᵥ z)
    rw [mulVec_sub, mulVec_mulVec _ P, id.2.2, ← mulVec_mulVec, tensorPower, mulVec_mulVec z] at k
    have k' := (log_eventually_lem_8 z).trans (mul_le_mul_of_nonneg_left (k.trans ((e _).trans_le (pow_le_pow_left₀ (apply_nonneg _ _)
      (hz.trans (mul_le_mul_of_nonneg_right derivDef_48 (by positivity))) 2))) (by linarith))
    have : ϱ * (ϱ * (2 * (ϱ * r) + 2 * (ϱ * r))) ^ 2 = 16 * (ϱ * (ϱ * r)) * (ϱ ^ 3 * r) := by ring
    rw [this, hr] at k'
    linarith
  refine ⟨Nat.pos_of_ne_zero (by rintro rfl; simp at s1; linarith [pow_pos abelianHeightsDef_526 6]), le_of_eq_of_le ?_ (mul_le_mul_of_nonneg_right
    (E.abelian_heights_le_lem_14 (pow_pos abelianHeightsDef_526 6) (IsMvpolyPolyCoeffEventuallyPred 6) (by simp [mul_comm]) s1 s2) (Real.rpow_nonneg matrixLinearDef_936.le _))⟩
  rw [Finset.sum_mul]
  refine Finset.sum_congr rfl fun p _ => ?_
  have u := gp _ (ms p.1 p.2)
  exact (congrArg (· ^ _) (div_mul_cancel₀ _ matrixLinearDef_936.ne').symm).trans ((Real.mul_rpow u.le matrixLinearDef_936.le).trans
    (congrArg (· * _) (Real.rpow_def_of_pos u _)))

end PureShimuraBounds.MatrixLinearNs310.CombinatoricsGraphNs1030
