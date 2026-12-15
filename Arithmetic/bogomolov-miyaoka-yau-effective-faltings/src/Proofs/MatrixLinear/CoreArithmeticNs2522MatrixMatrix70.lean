import Proofs.CoreArithmetic.CoreArithmeticNs2522Matrix804Part2
import Proofs.CombinatoricsGraph.CoreArithmeticNs2522CombinatoricsGraphEqPart4

namespace CoreArithmeticNs2522

open Arithmetic2.AbelianHeights Matrix

variable {g : ℕ}

noncomputable def matrixMatrixDef_70 (Z : Matrix (Fin g) (Fin g) ℂ) (p : matrixDef_580 g) : ℂ :=
  Z p.1.1 p.1.2 / if p.1.1 = p.1.2 then 2 else 1

noncomputable def matrixMatrixDef_130 (A : Matrix (Fin g) (Fin g) ℂ) :
    Matrix (matrixDef_580 g) (matrixDef_580 g) ℂ :=
  of fun q p => matrixMatrixDef_70 (A * matrixDef_632 p * Aᵀ) q

private theorem matrix_eq_lem_2384 (p : matrixDef_580 g) : (matrixDef_632 p).IsSymm := by
  simp [matrixDef_632, Matrix.IsSymm, add_comm]

private theorem combinatorics_graph_eq_lem_416 (p q : matrixDef_580 g) :
    matrixMatrixDef_70 (matrixDef_632 p) q = if p = q then 1 else 0 := by
  obtain ⟨⟨i, j⟩, h : i ≤ j⟩ := p
  obtain ⟨⟨k, l⟩, h' : k ≤ l⟩ := q
  simp only [matrixMatrixDef_70, matrixDef_632, Matrix.add_apply, single_apply, Subtype.mk.injEq,
    Prod.mk.injEq]
  split_ifs <;> first | omega | norm_num

private theorem sum_eq_of_matrix_lem_46 {Z : Matrix (Fin g) (Fin g) ℂ} (h : Z.IsSymm) :
    ∑ p, matrixMatrixDef_70 Z p • matrixDef_632 p = Z := by
  have key : ∀ q : matrixDef_580 g,
    (∑ p, matrixMatrixDef_70 Z p • matrixDef_632 p) q.1.1 q.1.2 = Z q.1.1 q.1.2 :=
    fun q => by
      have h0 : (if q.1.1 = q.1.2 then 2 else 1 : ℂ) ≠ 0 := by split_ifs <;> norm_num
      rw [← div_left_inj' h0, Matrix.sum_apply, Finset.sum_div]
      simp only [Matrix.smul_apply, smul_eq_mul, mul_div_assoc]
      change ∑ p, matrixMatrixDef_70 Z p * matrixMatrixDef_70 (matrixDef_632 p) q = matrixMatrixDef_70 Z
        q
      simp [combinatorics_graph_eq_lem_416]
  ext i j
  rcases le_total i j with k | k
  · exact key ⟨(i, j), k⟩
  · rw [← h.apply i j, ← key ⟨(j, i), k⟩, Matrix.sum_apply, Matrix.sum_apply]
    exact Finset.sum_congr rfl fun p _ =>
      congrArg (matrixMatrixDef_70 Z p * ·) ((matrix_eq_lem_2384 p).apply j i)

private theorem sum_eq_of_matrix_lem_198 (A : Matrix (Fin g) (Fin g) ℂ) (p : matrixDef_580 g) :
    ∑ q, matrixMatrixDef_130 A q p • matrixDef_632 q = A * matrixDef_632 p * Aᵀ :=
  sum_eq_of_matrix_lem_46 (by simp [Matrix.IsSymm, (matrix_eq_lem_2384 p).eq, Matrix.mul_assoc])

private theorem combinatorics_graph_eq_of_matrix_lem_110 (A B : Matrix (Fin g) (Fin g) ℂ) :
    matrixMatrixDef_130 (A * B) = matrixMatrixDef_130 A * matrixMatrixDef_130 B := by
  ext q p
  have : A * B * matrixDef_632 p * (A * B)ᵀ = A * (B * matrixDef_632 p * Bᵀ) * Aᵀ := by
    simp [Matrix.mul_assoc]
  rw [matrixMatrixDef_130, of_apply, this, ← sum_eq_of_matrix_lem_198, Matrix.mul_sum, Matrix.sum_mul,
    matrixMatrixDef_70,
    Matrix.sum_apply, Finset.sum_div, mul_apply]
  refine Finset.sum_congr rfl fun r _ => ?_
  rw [Matrix.mul_smul, Matrix.smul_mul, Matrix.smul_apply, smul_eq_mul, mul_div_assoc, mul_comm]
  rfl

private theorem combinatorics_graph_eq_lem_6104 (d : Fin g → ℂ) :
    matrixMatrixDef_130 (diagonal d) = diagonal fun p => d p.1.1 * d p.1.2 := by
  ext q p
  have : matrixMatrixDef_130 (diagonal d) q p = d q.1.1 * d q.1.2 * matrixMatrixDef_70
    (matrixDef_632 p) q := by
    simp only [matrixMatrixDef_130, of_apply, matrixMatrixDef_70, diagonal_transpose, mul_diagonal,
      diagonal_mul]
    ring
  simp [this, combinatorics_graph_eq_lem_416, diagonal_apply, eq_comm]

private theorem prod_eq_lem_80 (d : Fin g → ℂ) :
    ∏ p : matrixDef_580 g, d p.1.1 * d p.1.2 = (∏ i, d i) ^ (g + 1) := by
  have h (f : Fin g × Fin g → ℂ) :
    ∏ p : matrixDef_580 g, f p.1 = ∏ i, ∏ j, if i ≤ j then f (i, j) else 1 := by
    rw [← Fintype.prod_prod_type' fun i j => if i ≤ j then f (i, j) else 1, ← Finset.prod_filter]
    exact (Finset.prod_subtype _ (by simp) f).symm
  rw [Finset.prod_mul_distrib, h fun p => d p.1, h fun p => d p.2,
    Finset.prod_comm (f := fun i j => ite (i ≤ j) (d j) 1), ← Finset.prod_mul_distrib,
      ← Finset.prod_pow]
  refine Finset.prod_congr rfl fun i _ => ?_
  have k (j : Fin g) :
    ((if i ≤ j then d i else 1) * if j ≤ i then d i else 1) = d i * if i = j then d i else 1 := by
    split_ifs <;> first | omega | simp
  rw [← Finset.prod_mul_distrib, Finset.prod_congr rfl fun j _ => k j, Finset.prod_mul_distrib]
  simp [pow_succ]

theorem det_eq_of_matrix_lem_224 (A : Matrix (Fin g) (Fin g) ℂ) :
    (matrixMatrixDef_130 A).det = A.det ^ (g + 1) := by
  have hd (d : Fin g → ℂ) : (matrixMatrixDef_130 (diagonal d)).det = (diagonal d).det ^ (g + 1) := by
    rw [combinatorics_graph_eq_lem_6104, det_diagonal, det_diagonal, prod_eq_lem_80]
  have hm (A B : Matrix (Fin g) (Fin g) ℂ) :
      (matrixMatrixDef_130 (A * B)).det = (matrixMatrixDef_130 A).det * (matrixMatrixDef_130 B).det := by
    rw [combinatorics_graph_eq_of_matrix_lem_110, det_mul]
  refine diagonal_transvection_induction (fun A => (matrixMatrixDef_130 A).det = A.det ^ (g + 1)) A
    (fun d _ => hd d)
    (fun t => ?_) fun A B hA hB => by rw [hm, hA, hB, det_mul, mul_pow]
  obtain ⟨i, j, h, c⟩ := t
  have e : diagonal (Function.update 1 i 2) * transvection i j c =
      transvection i j c * transvection i j c * diagonal (Function.update 1 i 2) := by
    rw [transvection_mul_transvection_same _ _ h]
    ext k l
    simp only [diagonal_mul, mul_diagonal, transvection, Matrix.add_apply, Matrix.one_apply,
      single_apply,
      Function.update_apply, Pi.one_apply]
    split_ifs <;> first | omega | ring
  have h₁ := hm (transvection i j c) (transvection i j (-c))
  rw [transvection_mul_transvection_same _ _ h, add_neg_cancel, transvection_zero, ← diagonal_one,
    hd] at h₁
  have h₂ : (matrixMatrixDef_130 (transvection i j c)).det ≠ 0 :=
    left_ne_zero_of_mul (h₁.symm.trans_ne (by simp))
  have h₃ : (matrixMatrixDef_130 (diagonal (Function.update 1 i 2))).det ≠ 0 := by
    rw [hd, det_diagonal]
    exact pow_ne_zero _ (Finset.prod_ne_zero_iff.2 fun k _ => by
      rw [Function.update_apply]; split_ifs <;> simp)
  have h₄ := congrArg (fun A => (matrixMatrixDef_130 A).det) e
  simp only [hm] at h₄
  rw [mul_comm, mul_left_inj' h₃, left_eq_mul₀ h₂] at h₄
  rw [TransvectionStruct.toMatrix_mk, h₄, det_transvection_of_ne _ _ h, one_pow]

theorem card_eq_lem_556 (g : ℕ) : Fintype.card (matrixDef_580 g) = g * (g + 1) / 2 := by
  have h := prod_eq_lem_80 (g := g) fun _ => 2
  simp only [Finset.prod_const, Finset.card_univ, Fintype.card_fin, ← sq, ← pow_mul] at h
  have h' : 2 * Fintype.card (matrixDef_580 g) = g * (g + 1) :=
    Nat.pow_right_injective le_rfl (by exact_mod_cast h)
  omega

private theorem combinatorics_graph_eq_lem_616 (u : Fin g → ℂ) (p : matrixDef_580 g) :
    u ⬝ᵥ matrixDef_632 p *ᵥ u = 2 * (u p.1.1 * u p.1.2) := by
  simp only [matrixDef_632, add_mulVec, single_mulVec, dotProduct_add, one_mul]
  change u ⬝ᵥ Pi.single _ _ + u ⬝ᵥ Pi.single _ _ = _
  rw [dotProduct_single, dotProduct_single]
  ring

theorem combinatorics_graph_prop_of_matrix_det_lem_4 (A : Matrix (Fin g) (Fin g) ℂ) :
    ∃ B : Matrix (matrixDef_580 g) (matrixDef_580 g) ℂ,
    B.det = A.det ^ (g + 1) ∧ ∀ (u : Fin g → ℂ) (p : matrixDef_580 g),
      (u ᵥ* A) p.1.1 * (u ᵥ* A) p.1.2 = ∑ q : matrixDef_580 g, u q.1.1 * u q.1.2 * B q p := by
  refine ⟨_, det_eq_of_matrix_lem_224 A, fun u p => mul_left_cancel₀ two_ne_zero ?_⟩
  rw [← combinatorics_graph_eq_lem_616, ← dotProduct_mulVec, ← mulVec_transpose, mulVec_mulVec,
    mulVec_mulVec,
    ← sum_eq_of_matrix_lem_198, sum_mulVec, dotProduct_sum, Finset.mul_sum]
  refine Finset.sum_congr rfl fun q _ => ?_
  rw [smul_mulVec, dotProduct_smul, combinatorics_graph_eq_lem_616, smul_eq_mul]
  ring

end CoreArithmeticNs2522

section

open ExplicitBounds.TorusFourierNs22
namespace CoreArithmeticNs2522

open Matrix Complex Arithmetic2.AbelianHeights

section
variable {ν : Type} [Fintype ν] [DecidableEq ν] {Ω W : Matrix ν ν ℂ} {T : CoreArithmeticNs194 ν} {κ : ℂ}
    {A : Matrix ν ν ℂ}

omit [DecidableEq ν] in
theorem matrix_linear_eq_lem_12612 (h : Ω.IsSymm) (c a : MatrixStruct42 ν) (l : ν → ℤ) :
    wittSubspaceDef_304 (wittSubspaceDef_82 c a) * term Ω (a + c) l =
    wittSubspaceDef_304 (matrixDef_856 a.1 ⬝ᵥ matrixDef_640 Ω a) *
      (wittSubspaceDef_304 (2 * (IsIdealCardAbsExistsPred c l ⬝ᵥ matrixDef_640 Ω a)) * term Ω c l) := by
  have e₁ : IsIdealCardAbsExistsPred (a + c) l = matrixDef_856 a.1 + IsIdealCardAbsExistsPred c l :=
    funext fun i => by simp [IsIdealCardAbsExistsPred, matrixDef_856]; ring
  have e₂ : ∀ b : MatrixStruct42 ν,
    (fun i => 2 * (l i : ℂ) + b.1 i) = 2 • IsIdealCardAbsExistsPred b l - matrixDef_856 b.1 := fun b =>
    funext fun i => by simp [IsIdealCardAbsExistsPred, matrixDef_856]; ring
  rw [term, term, e₂, e₂, e₁]
  simp only [← matrix_linear_eq_lem_13108, wittSubspaceDef_82, matrixDef_640, ofReal_sub, ← matrix_linear_eq_lem_8152,
    Prod.fst_add, Prod.snd_add, matrix_linear_eq_lem_12696, mulVec_add,
    add_dotProduct, dotProduct_add, two_smul, sub_dotProduct,
      matrix_linear_eq_of_matrix_lem_204 h (matrixDef_856 a.1) (IsIdealCardAbsExistsPred c l),
    dotProduct_comm (matrixDef_856 c.2)]
  congr 1
  ring

theorem has_deriv_sum_eq_lem_6 (h : (Ω.map im).PosDef) (c : MatrixStruct42 ν) (z : ν → ℂ) (j : ν) :
    HasDerivAt (fun s : ℂ => ∑' l,
      wittSubspaceDef_304 (s * (2 * (IsIdealCardAbsExistsPred c l ⬝ᵥ z))) * (IsIdealCardAbsExistsPred c l j * term Ω c l))
      (Real.pi * I * ∑' l, 2 * (IsIdealCardAbsExistsPred c l ⬝ᵥ z) * (IsIdealCardAbsExistsPred c l j * term Ω c l)) 0 := by
  obtain ⟨ε, hε, K, hK⟩ := exp_norm_le_of_matrix_lem_8 h c (Real.pi * (2 * ‖z‖) + 1)
  refine has_deriv_sum_eq_of_norm_lem_2 one_pos ((exp_abs_sum_eq_lem_6.mul_left K).mul_left
    (Real.exp ((Real.pi * (2 * ‖z‖) + 1) * ∑ i, |c.1 i|))) fun l s hs => ?_
  refine le_trans ?_ (mul_le_mul_of_nonneg_left (hK Ω (fun _ _ => by
    simpa using hε.le) l) (Real.exp_pos _).le)
  have h1 (i) : ‖IsIdealCardAbsExistsPred c l i‖ ≤ |c.1 i| + |(l i : ℝ)| :=
    (norm_add_le _ _).trans (by simp [add_comm])
  have h2 : ‖IsIdealCardAbsExistsPred c l ⬝ᵥ z‖ ≤ ‖z‖ * ∑ i, (|c.1 i| + |(l i : ℝ)|) := by
    rw [Finset.mul_sum]
    refine (norm_sum_le _ _).trans (Finset.sum_le_sum fun i _ => ?_)
    rw [norm_mul, mul_comm]
    exact mul_le_mul (norm_le_pi_norm z i) (h1 i) (norm_nonneg _) (norm_nonneg _)
  have h3 := Finset.single_le_sum (f := fun i => |c.1 i| + |(l i : ℝ)|) (fun _ _ => by
    positivity) (Finset.mem_univ j)
  rw [norm_mul, norm_mul, ← mul_assoc (Real.exp _), ← Real.exp_add, diff_exp_norm_eq_lem, ← mul_add,
    ← Finset.sum_add_distrib,
    add_mul, one_mul, Real.exp_add, ← mul_assoc (Real.exp _), mul_assoc Real.pi, ← mul_neg]
  gcongr
  · refine (neg_le_abs _).trans ((abs_im_le_norm _).trans ?_)
    rw [norm_mul, norm_mul, mul_assoc, Complex.norm_two]
    exact (mul_le_of_le_one_left (by positivity) (mem_ball_zero_iff.1 hs).le).trans (by gcongr)
  · linarith [h1 j, Real.add_one_le_exp (∑ i, (|c.1 i| + |(l i : ℝ)|))]

theorem has_deriv_sum_eq_lem_10 (h : ComplexAnalyticNs12 Ω) (c a : MatrixStruct42 ν) (j : ν) :
    HasDerivAt (fun t : ℝ => wittSubspaceDef_304 (wittSubspaceDef_82 c (t • a)) * matrixSumMatrixDef_26 Ω (t • a + c) (some j))
      (a.1 j * matrixDef_518 Ω c + Real.pi * I * ∑' l,
        2 * (IsIdealCardAbsExistsPred c l ⬝ᵥ matrixDef_640 Ω a) * (IsIdealCardAbsExistsPred c l j * term Ω c l)) 0 := by
  have h1 : HasDerivAt (fun s : ℂ => wittSubspaceDef_304 (s * s * (matrixDef_856 a.1 ⬝ᵥ matrixDef_640 Ω a))) 0
    0 := by
    simpa [wittSubspaceDef_304] using ((((hasDerivAt_id' (0 : ℂ)).mul (hasDerivAt_id' 0)).mul_const
      (matrixDef_856 a.1 ⬝ᵥ matrixDef_640 Ω a)).const_mul
      (Real.pi * I)).cexp
  have h2 := ((((hasDerivAt_id' (0 : ℝ)).mul_const (a.1 j)).ofReal_comp).mul
    (has_deriv_eq_lem_10 h c a)).add
    (HasDerivAt.comp_ofReal (z := 0) (h1.mul (has_deriv_sum_eq_lem_6 h.2 c (matrixDef_640 Ω a) j)))
  convert h2 using 1
  · funext t
    have h3 := ((norm_eq_lem_266 h.2 (t • a + c) (some j)).of_norm.hasSum.sub
      ((norm_eq_lem_266 h.2 (t • a + c) none).of_norm.hasSum.mul_left
        ((t * a.1 j : ℝ) : ℂ))).mul_left
        (wittSubspaceDef_304 (wittSubspaceDef_82 c (t • a)))
    rw [← sum_eq_lem_1990, ← sum_eq_lem_1990, witt_subspace_eq_lem_2744 h.1] at h3
    rw [Pi.add_apply, Pi.mul_apply, Pi.mul_apply, complex_analytic_prop_lem_48, ofReal_one, one_mul,
      mul_left_comm, ← sub_eq_iff_eq_add',
      ← mul_sub, ← h3.tsum_eq, ← tsum_mul_left]
    refine tsum_congr fun l => ?_
    have h4 := matrix_linear_eq_lem_12612 h.1 c (t • a) l
    simp only [matrix_linear_eq_lem_10492, Prod.smul_fst, matrix_linear_eq_lem_13950, smul_dotProduct, dotProduct_smul,
      smul_eq_mul,
      mul_left_comm 2 (t : ℂ), ← mul_assoc (t : ℂ) t] at h4
    simp only [Option.elim, IsIdealCardAbsExistsPred, Prod.fst_add, Prod.smul_fst, Pi.add_apply, Pi.smul_apply,
      smul_eq_mul, ofReal_add]
    linear_combination ((l j : ℂ) + c.1 j) * h4
  · simp [wittSubspaceDef_304, complex_analytic_prop_lem_48, wittSubspaceDef_82]

theorem CoreArithmeticNs194.MatrixLinearNs1850.sum_eq_lem_260 (h : T.MatrixLinearNs1850 Ω W κ) (h_step_hyp_61992 : ComplexAnalyticNs12 Ω)
    (hW : ComplexAnalyticNs12 W)
    (hA : ∀ a, matrixDef_640 W (T.map a) = A *ᵥ matrixDef_640 Ω a) (c : MatrixStruct42 ν) (j : ν) :
      matrixSumMatrixDef_26 Ω c (some j) =
      κ * wittSubspaceDef_304 (wittSubspaceDef_82 (core_arithmetic_eq_lem_118 2 T.det_eq_lem_278) (T.map c)) * ∑ i,
        matrixSumMatrixDef_26 W (T.map c + core_arithmetic_eq_lem_118 2 T.det_eq_lem_278) (some i) * A i j := by
  obtain ⟨P, hP⟩ := h_step_hyp_61992.complex_analytic_eq_lem_676
  obtain ⟨a, ha⟩ := P.surjective (Pi.single j 1)
  have h1 := has_deriv_eq_lem_10 h_step_hyp_61992 c a
  simp only [h.combinatorics_graph_eq_lem_2470 c, map_smul] at h1
  have h2 := h1.unique ((has_deriv_eq_lem_10 hW (T.map c + core_arithmetic_eq_lem_118 2 T.det_eq_lem_278)
    (T.map a)).const_mul _)
  rw [hA, ← hP, ha, dotProduct_single_one, mul_left_comm, mul_right_inj' two_pi_I_ne_zero] at h2
  simp [h2, dotProduct]

theorem CoreArithmeticNs194.MatrixLinearNs1850.sum_exists_lem_174 (h : T.MatrixLinearNs1850 Ω W κ) (h_step_hyp_61992 : ComplexAnalyticNs12 Ω)
    (hW : ComplexAnalyticNs12 W)
    (hA : ∀ a, matrixDef_640 W (T.map a) = A *ᵥ matrixDef_640 Ω a) (j k : ν) :
      ∃ δ, ∀ c d, d = T.map c + core_arithmetic_eq_lem_118 2 T.det_eq_lem_278 →
      ∑' l, IsIdealCardAbsExistsPred c l j * IsIdealCardAbsExistsPred c l k * term Ω c l = κ * wittSubspaceDef_304
        (wittSubspaceDef_82 (core_arithmetic_eq_lem_118 2 T.det_eq_lem_278) (T.map c)) *
        (matrixDef_518 W d * δ + ∑' l, (IsIdealCardAbsExistsPred d l ᵥ* A) j * (IsIdealCardAbsExistsPred d l ᵥ* A) k * term W d l) := by
  obtain ⟨P, hP⟩ := h_step_hyp_61992.complex_analytic_eq_lem_676
  obtain ⟨a, ha⟩ := P.surjective (Pi.single k 1)
  refine ⟨(∑ i, (T.map a).1 i * A i j - a.1 j) / (2 * Real.pi * I), fun c d hd => ?_⟩
  have h1 := (HasDerivAt.fun_sum (u := Finset.univ) fun i _ =>
    (has_deriv_sum_eq_lem_10 hW d (T.map a) i).mul_const (A i j)).const_mul
      (κ * wittSubspaceDef_304 (wittSubspaceDef_82 (core_arithmetic_eq_lem_118 2 T.det_eq_lem_278) (T.map c)))
  have h2 := (has_deriv_sum_eq_lem_10 h_step_hyp_61992 c a j).unique (h1.congr_of_eventuallyEq (.of_forall fun t => by
    simp only [h.sum_eq_lem_260 h_step_hyp_61992 hW hA, hd, map_add, map_smul, ← T.sym_map c,
      core_arithmetic_eq_lem_16490, core_arithmetic_eq_lem_17964,
      ofReal_add, matrix_linear_eq_lem_13108, add_assoc, mul_assoc, ← Finset.mul_sum]
    ring))
  have h3 (i) : Summable fun l => (IsIdealCardAbsExistsPred d l ᵥ* A) k * (IsIdealCardAbsExistsPred d l i * term W d l) * A i j := by
    simp only [vecMul, dotProduct, Finset.sum_mul]
    exact summable_sum fun m _ =>
      (((norm_eq_lem_406 hW.2 d [m, i]).of_norm.mul_left (A m k)).mul_right
      (A i j)).congr fun l => by simp only [List.map, List.prod_cons, List.prod_nil]; ring
  have h4 : ∑' l, (IsIdealCardAbsExistsPred d l ᵥ* A) j * (IsIdealCardAbsExistsPred d l ᵥ* A) k * term W d l =
      ∑ i, (∑' l, (IsIdealCardAbsExistsPred d l ᵥ* A) k * (IsIdealCardAbsExistsPred d l i * term W d l)) * A i j := by
    simp only [← tsum_mul_right]
    rw [← Summable.tsum_finsetSum fun i _ => h3 i]
    refine tsum_congr fun l => ?_
    rw [vecMul, dotProduct, Finset.sum_mul, Finset.sum_mul]
    exact Finset.sum_congr rfl fun i _ => by ring
  have h5 : ∑' l, IsIdealCardAbsExistsPred c l j * IsIdealCardAbsExistsPred c l k * term Ω c l = ∑' l,
    IsIdealCardAbsExistsPred c l k * (IsIdealCardAbsExistsPred c l j * term Ω c l) :=
    tsum_congr fun l => by ring
  have core_arithmetic_eq_lem_23628 : ∑ i, (T.map a).1 i * (matrixDef_518 W d * A i j) = matrixDef_518 W d * ∑ i,
    (T.map a).1 i * A i j := by
    simp only [Finset.mul_sum, mul_left_comm]
  simp only [hA, ← hP, ha, dotProduct_mulVec, dotProduct_single_one, mul_assoc, tsum_mul_left,
    add_mul,
    Finset.sum_add_distrib, ← Finset.mul_sum, h.2.2 c, complex_analytic_prop_lem_48, ofReal_one, one_mul, ← hd,
      core_arithmetic_eq_lem_23628] at h2
  have h7 := two_pi_I_ne_zero
  rw [h4, h5, ← mul_right_inj' h7, ← mul_div_assoc, mul_left_comm, mul_add, mul_div_cancel₀ _ h7]
  linear_combination h2

end

variable {g : ℕ} {Ω W : Matrix (Fin g) (Fin g) ℂ} {T : CoreArithmeticNs194 (Fin g)} {κ : ℂ}

theorem CoreArithmeticNs194.MatrixLinearNs1850.matrix_det_eq_lem_260 (h : T.MatrixLinearNs1850 Ω W κ) (h_step_hyp_61992 : ComplexAnalyticNs12 Ω)
    (hW : ComplexAnalyticNs12 W) :
    ∃ B : Matrix (Option (matrixDef_580 g)) (Option (matrixDef_580 g)) ℂ,
      B.det ^ 4 = κ ^ (8 * (g + 1)) ∧ ∀ c,
      matrixMatrixDef_232 Ω c = (κ * wittSubspaceDef_304 (wittSubspaceDef_82 (core_arithmetic_eq_lem_118 2 T.det_eq_lem_278) (T.map c))) • matrixMatrixDef_232 W
        (T.map c + core_arithmetic_eq_lem_118 2 T.det_eq_lem_278) ᵥ* B := by
  obtain ⟨A, hA, hper⟩ := h.2.1
  obtain ⟨B, hB, hq⟩ := combinatorics_graph_prop_of_matrix_det_lem_4 A
  choose δ hδ using h.sum_exists_lem_174 h_step_hyp_61992 hW hper
  refine ⟨of fun q p => q.elim (p.elim 1 fun p => δ p.1.1 p.1.2) fun q => p.elim 0 (B q), ?_,
    fun c => funext fun p => ?_⟩
  · rw [pow_mul, ← hA, pow_right_comm, ← hB, ← det_reindex_self (Equiv.optionEquivSumPUnit.{0} _)]
    congr 1
    convert det_fromBlocks_zero₁₂ B (of fun (_ : PUnit.{1}) p => δ p.1.1 p.1.2) 1 using 2
    · ext (i | i) (j | j) <;> simp
    · simp
  cases p with
  | none =>
    simp [vecMul, dotProduct, Fintype.sum_option, core_arithmetic_eq_lem_7624 h_step_hyp_61992.1, core_arithmetic_eq_lem_7624 hW.1, h.2.2 c,
      complex_analytic_prop_lem_48, mul_assoc]
  | some p =>
    rw [sum_eq_lem_1056, Pi.smul_apply, vecMul, dotProduct, Fintype.sum_option, core_arithmetic_eq_lem_7624 hW.1]
    refine (hδ _ _ c _ rfl).trans (congrArg₂ (· * ·) rfl (congrArg₂ (· + ·) rfl ?_))
    simp only [sum_eq_lem_1056, hq, Option.elim, of_apply, ← tsum_mul_right, Finset.sum_mul]
    rw [← Summable.tsum_finsetSum fun q _ => ?_]
    · exact tsum_congr fun l => Finset.sum_congr rfl fun q _ => mul_right_comm _ _ _
    · simpa using (norm_eq_lem_406 hW.2 _ [q.1.1, q.1.2]).of_norm.mul_right (B q p)

end CoreArithmeticNs2522

end

section

open ExplicitBounds.TorusFourierNs22
namespace CoreArithmeticNs2522

open Matrix Complex Arithmetic2.AbelianHeights

variable {g M : ℕ} {Ω : Matrix (Fin g) (Fin g) ℂ}

theorem CoreArithmeticNs194.combinatorics_graph_eq_lem_5444 (T : CoreArithmeticNs194 (Fin g)) : ∃ γ : CombinatoricsGraphNs704 (Fin g),
    (∀ a, γ.map a = T.map a + core_arithmetic_eq_lem_118 2 T.det_eq_lem_278) ∧ ∀ a,
      γ.phase a = wittSubspaceDef_304 (wittSubspaceDef_82 (core_arithmetic_eq_lem_118 2 T.det_eq_lem_278) (T.map a)) := by
  have key : ∀ (n : ℕ) l, ∃ l', T.map (core_arithmetic_eq_lem_118 n l) = core_arithmetic_eq_lem_118 n l' := fun n l =>
    (T.prop_fld_302 l).imp fun l' e => by rw [core_arithmetic_eq_lem_118, core_arithmetic_eq_lem_118, map_smul, e]
  refine ⟨⟨T.map.toEquiv.trans (Equiv.addRight (core_arithmetic_eq_lem_118 2 T.det_eq_lem_278)),
    fun a => wittSubspaceDef_304 (wittSubspaceDef_82 (core_arithmetic_eq_lem_118 2 T.det_eq_lem_278) (T.map a)), fun n a a' => ?_, ⟨T.det_eq_lem_278, by
      simp⟩,
    fun a => norm_exists_lem_168 _, fun M l _ => ?_⟩, fun _ => rfl, fun _ => rfl⟩
  · simp only [CoreArithmeticNs22, Equiv.trans_apply, LinearEquiv.coe_toEquiv, Equiv.coe_addRight,
      add_sub_add_right_eq_sub, ← map_sub]
    refine ⟨fun ⟨l, e⟩ => (T.prop_fld_32 l).imp fun l' e' => ?_, fun ⟨l, e⟩ => e ▸ key n l⟩
    rw [← T.map.symm_apply_apply (a - a'), e, core_arithmetic_eq_lem_118, core_arithmetic_eq_lem_118, map_smul, e']
  · rcases eq_or_ne M 0 with rfl | hM
    · simp
    obtain ⟨l', e⟩ := key M l
    have M0 : (M : ℂ) ≠ 0 := Nat.cast_ne_zero.2 hM
    rw [e, core_arithmetic_eq_lem_118, core_arithmetic_eq_lem_118, core_arithmetic_eq_lem_12668, core_arithmetic_eq_lem_21946,
      core_arithmetic_eq_lem_18276, wittSubspaceDef_304, ← exp_nat_mul,
      ← exp_int_mul_two_pi_mul_I (T.det_eq_lem_278.1 ⬝ᵥ l'.2 - T.det_eq_lem_278.2 ⬝ᵥ l'.1)]
    generalize T.det_eq_lem_278.1 ⬝ᵥ l'.2 - T.det_eq_lem_278.2 ⬝ᵥ l'.1 = k
    congr 1
    push_cast
    field_simp
    ring

theorem matrix_linear_eq_lem_4100 {b b' : CoreArithmeticStruct10 (Fin g) M}
    (h : CoreArithmeticNs22 1 (matrixDef_680 b) (matrixDef_680 b')) : b = b' := by
  obtain ⟨l, hl⟩ := h
  have key (u v : Fin M) (k : ℤ) (e : (u : ℝ) / M - (v : ℝ) / M = k) : u = v := by
    have M0 : (M : ℝ) ≠ 0 := Nat.cast_ne_zero.2 u.pos.ne'
    rw [← sub_div, div_eq_iff M0] at e
    have e' : ((u : ℕ) : ℤ) - (v : ℕ) = k * M := by exact_mod_cast e
    have := Int.eq_zero_of_abs_lt_dvd (Dvd.intro_left k e'.symm) (abs_lt.2 (by omega))
    omega
  exact Prod.ext (funext fun i => key _ _ (l.1 i) (by
    simpa [matrixDef_680, core_arithmetic_eq_lem_118, wittSubspaceDef_170] using congrFun (congrArg Prod.fst hl) i))
    (funext fun i => key _ _ (l.2 i) (by
      simpa [matrixDef_680, core_arithmetic_eq_lem_118, wittSubspaceDef_170] using congrFun (congrArg Prod.snd hl) i))

theorem combinatorics_graph_eq_lem_5814 (hM : M ≠ 0) (b : CoreArithmeticStruct10 (Fin g) M) (l : (Fin g → ℤ) × (Fin g → ℤ)) :
    wittSubspaceDef_304 ((l.1 ⬝ᵥ l.2 : ℤ) + wittSubspaceDef_82 (matrixDef_680 b) (wittSubspaceDef_170 l)) ^ (2 * M) =
      1 := by
  have M0 : (M : ℂ) ≠ 0 := Nat.cast_ne_zero.2 hM
  rw [core_arithmetic_eq_lem_22874, core_arithmetic_eq_lem_12668,
    core_arithmetic_eq_lem_18276]
  generalize (coreArithmeticDef_2590 b).1 ⬝ᵥ l.2 - (coreArithmeticDef_2590 b).2 ⬝ᵥ l.1 = k
  generalize l.1 ⬝ᵥ l.2 = m
  rw [wittSubspaceDef_304, ← exp_nat_mul, ← exp_int_mul_two_pi_mul_I (M * m + k)]
  congr 1
  push_cast
  field_simp

theorem CoreArithmeticNs194.combinatorics_graph_prop_lem_666 (T : CoreArithmeticNs194 (Fin g)) (hM : M ≠ 0) (h₂ : Even M) :
    ∃ s : CoreArithmeticNs160 g M, ∀ Ω W κ, ComplexAnalyticNs12 Ω → ComplexAnalyticNs12 W → T.MatrixLinearNs1850 Ω W κ →
      s.CoreArithmeticNs3616 Ω W := by
  obtain ⟨γ, hγ, hφ⟩ := T.combinatorics_graph_eq_lem_5444
  have h₁ (b : CoreArithmeticStruct10 (Fin g) M) :
    ∃ (b' : CoreArithmeticStruct10 (Fin g) M) (l : _),
    γ.map (matrixDef_680 b) = matrixDef_680 b' + wittSubspaceDef_170 l := by
    obtain ⟨b', l, e⟩ :=
      (((γ.prop_fld_1958 M _ _).2 (matrix_linear_prop_lem_126 hM dvd_rfl b)).trans
      (γ.map_zero.core_arithmetic_prop_lem_3772 h₂ hM)).matrix_linear_prop_lem_128 hM
    exact ⟨b', l, by simpa [core_arithmetic_eq_lem_118, sub_eq_iff_eq_add'] using e⟩
  choose σ l hσ using h₁
  have h₃ (b) : CoreArithmeticNs22 1 (γ.map (matrixDef_680 b)) (matrixDef_680 (σ b)) :=
    ⟨l b, by simp [hσ, core_arithmetic_eq_lem_118]⟩
  have h₄ (b : CoreArithmeticStruct10 (Fin g) M) : coreArithmeticDef_2526 b ≠ 0 := matrix_linear_ne_zero_lem_250 _
  refine ⟨⟨σ, fun b => coreArithmeticDef_2526 b * γ.phase (matrixDef_680 b) * wittSubspaceDef_304
    (((l b).1 ⬝ᵥ (l b).2 : ℤ) + wittSubspaceDef_82 (matrixDef_680 (σ b)) (wittSubspaceDef_170 (l b))) /
    coreArithmeticDef_2526 (σ b), fun b => ?_, fun b => ?_, fun χ hχ q hq => ?_⟩, fun Ω W κ h_step_hyp_61992 hW h => ?_⟩
  · obtain ⟨b', e⟩ :=
      γ.matrix_linear_prop_lem_1948 hM h₂ (matrix_linear_prop_lem_126 hM dvd_rfl b)
    exact ⟨b', matrix_linear_eq_lem_4100 ((h₃ b').symm.trans e)⟩
  · have k (b : CoreArithmeticStruct10 (Fin g) M) : coreArithmeticDef_2526 b ^ (4 * M ^ 2) = 1 := by
      rw [show 4 * M ^ 2 = 2 * M ^ 2 * 2 by ring, pow_mul, abs_ne_zero_lem_282, one_pow]
    have k' : γ.phase (matrixDef_680 b) ^ (4 * M ^ 2) = 1 := by
      rw [show 4 * M ^ 2 = 4 * M * M by
        ring, pow_mul, core_arithmetic_eq_lem_22874, ← core_arithmetic_eq_lem_118, γ.combinatorics_graph_eq_lem_258 M _ h₂,
          one_pow]
    rw [div_pow, mul_pow, mul_pow, k, k, k', show 4 * M ^ 2 = 2 * M * (2 * M) by
      ring, pow_mul, combinatorics_graph_eq_lem_5814 hM]
    simp
  · obtain ⟨q, rfl⟩ := γ.map.surjective q
    obtain ⟨c, hc⟩ :=
      hχ q ((γ.prop_fld_1958 4 _ _).1 (hq.trans (γ.map_zero.core_arithmetic_prop_lem_3772 (by decide) four_ne_zero).symm))
    exact ⟨c, ((h₃ _).symm.polynomial_rings_eq_lem_88 two_ne_zero (one_dvd 2)).trans ((γ.prop_fld_1958 2 _ _).2 hc)⟩
  obtain ⟨B, hB, hj⟩ := h.matrix_det_eq_lem_260 h_step_hyp_61992 hW
  refine ⟨κ, h.1, funext fun b => ?_, funext fun f => ?_⟩
  · have := h₄ (σ b)
    rw [Pi.smul_apply, CoreArithmeticNs160.null, core_arithmetic_eq_lem_9660 h_step_hyp_61992.1,
      core_arithmetic_eq_lem_9660 hW.1,
      h.2.2, complex_analytic_prop_lem_48, ofReal_one, one_mul, ← hφ, ← hγ, hσ, ← core_arithmetic_eq_lem_7624 hW.1,
        core_arithmetic_eq_lem_5892, core_arithmetic_eq_lem_7624 hW.1,
      smul_eq_mul]
    field_simp
  · have e : (of fun i j => matrixMatrixDef_232 Ω (matrixDef_680 (f i)) j) = of (fun i j =>
      (κ * (γ.phase (matrixDef_680 (f i)) *
        wittSubspaceDef_304 (((l (f i)).1 ⬝ᵥ (l (f i)).2 : ℤ) + wittSubspaceDef_82 (matrixDef_680 (σ (f i)))
          (wittSubspaceDef_170 (l (f i)))))) *
          ((of fun i j => matrixMatrixDef_232 W (matrixDef_680 (σ (f i))) j) * B) i j) := by
      ext i j
      simp only [of_apply, hj, ← hφ, ← hγ, hσ, Pi.smul_apply, vecMul, dotProduct, mul_apply,
        core_arithmetic_eq_lem_5892,
        smul_eq_mul, mul_assoc, ← Finset.mul_sum]
    have k : ∏ i, coreArithmeticDef_2526 (σ (f i)) ≠ 0 := Finset.prod_ne_zero_iff.2 fun i _ => h₄ _
    rw [Pi.smul_apply, CoreArithmeticNs160.sum_eq_lem_32, prod_eq_lem_154 h_step_hyp_61992, prod_eq_lem_154 hW, detMatrixDef_2, e,
      det_mul_column,
      det_mul, detMatrixDef_2, smul_eq_mul]
    simp only [Finset.prod_mul_distrib, Finset.prod_div_distrib, Finset.prod_const,
      Finset.card_univ,
      Fintype.card_option, card_eq_lem_556, Function.comp_apply, abelianHeightsDef_282]
    rw [← mul_assoc (_ / _), div_mul_cancel₀ _ k, ← mul_assoc, ← mul_assoc, mul_pow _ B.det, hB]
    ring

theorem CoreArithmeticNs160.core_arithmetic_eq_lem_7642 :
    ∃ s : CoreArithmeticNs160 g M, s.CoreArithmeticNs44 ∧ ∀ Ω, s.null Ω = matrixDef_668 M Ω ∧
    s.sum_eq_lem_32 Ω = fun f => matrixDetMatrixDef_8 M Ω f ^ 4 := by
  let s : CoreArithmeticNs160 g M :=
    ⟨id, fun _ => 1, Function.surjective_id, fun _ => one_pow _, fun _ h => h⟩
  have h (Ω) : s.null Ω = matrixDef_668 M Ω ∧ s.sum_eq_lem_32 Ω = fun f => matrixDetMatrixDef_8 M Ω f ^ 4 :=
    ⟨funext fun b => one_mul _, funext fun f => by simp [CoreArithmeticNs160.sum_eq_lem_32, s]⟩
  have k (Ω) : s.CoreArithmeticNs3616 Ω Ω := ⟨1, one_ne_zero, by simp [h], by simp [h]⟩
  exact ⟨s, ⟨fun Ω h_step_hyp_61992 => ⟨Ω, h_step_hyp_61992, k Ω⟩, fun Ω h_step_hyp_61992 => ⟨Ω, h_step_hyp_61992, k Ω⟩⟩, h⟩

theorem CoreArithmeticNs160.core_arithmetic_prop_lem_3570 (r s : CoreArithmeticNs160 g M) :
    ∃ u : CoreArithmeticNs160 g M, ∀ Ω W Z, r.CoreArithmeticNs3616 Ω W → s.CoreArithmeticNs3616 W Z → u.CoreArithmeticNs3616 Ω Z := by
  refine ⟨⟨s.map ∘ r.map, fun b => r.phase b * s.phase (r.map b), s.surjective.comp r.surjective,
    fun b => by rw [mul_pow, r.combinatorics_graph_eq_lem_258, s.combinatorics_graph_eq_lem_258,
      one_mul], fun χ h => s.IsAbsExistsPred210 _ (r.IsAbsExistsPred210 χ h)⟩, ?_⟩
  rintro Ω W Z ⟨c, c0, h₁, h₂⟩ ⟨d, d0, k₁, k₂⟩
  refine ⟨c * d, mul_ne_zero c0 d0, funext fun b => ?_, funext fun f => ?_⟩
  · simp only [h₁, Pi.smul_apply, CoreArithmeticNs160.null, k₁, smul_eq_mul, Function.comp_apply]
    ring
  · have k := congrFun k₂ (r.map ∘ f)
    rw [congrFun h₂ f]
    simp only [Pi.smul_apply, CoreArithmeticNs160.sum_eq_lem_32, smul_eq_mul, Function.comp_apply, mul_pow,
      Finset.prod_mul_distrib,
      Function.comp_assoc] at k ⊢
    rw [k]
    ring

theorem CoreArithmeticNs24.matrix_exists_lem_276 {W : Matrix (Fin g) (Fin g) ℂ} (s : CoreArithmeticNs24 Ω W) :
    ∃ (T : CoreArithmeticNs194 (Fin g)) (f : Matrix (Fin g) (Fin g) ℂ → Matrix (Fin g) (Fin g) ℂ), f Ω = W ∧
      ∀ Z, ComplexAnalyticNs12 Z → ComplexAnalyticNs12 (f Z) ∧ (∃ Y, ComplexAnalyticNs12 Y ∧ f Y = Z) ∧ ∃ κ,
        T.MatrixLinearNs1850 Z (f Z) κ := by
  cases s with
  | translate S hS =>
    obtain ⟨T, hT⟩ := matrix_prop_lem_66 hS
    exact ⟨T, fun Z => Z + S.map (Int.cast : ℤ → ℂ), rfl, fun Z k =>
      ⟨matrix_det_eq_lem_116 k hS, matrix_eq_lem_2428 k hS, _, hT Z k⟩⟩
  | rotate U hU =>
    obtain ⟨T, hT⟩ := matrix_prop_of_det_lem_6 hU
    exact ⟨T, fun Z => (U.map (Int.cast : ℤ → ℂ))ᵀ * Z * U.map (Int.cast : ℤ → ℂ), rfl, fun Z k =>
      ⟨core_arithmetic_eq_of_matrix_det_lem_46 k hU, matrix_eq_of_det_lem_2 k hU, _, hT Z k⟩⟩
  | invert i =>
    exact ⟨_, matrixDetAbsDef i, rfl, fun Z k =>
      ⟨combinatorics_graph_prop_of_matrix_lem_26 k i, matrix_linear_exists_lem_1062 k i, _, core_arithmetic_prop_lem_1750 k i⟩⟩

theorem combinatorics_graph_prop_lem_666 (hM : M ≠ 0) (h₂ : Even M) (h : ComplexAnalyticNs12 Ω)
    {W : Matrix (Fin g) (Fin g) ℂ}
    (c : Relation.ReflTransGen CoreArithmeticNs24 Ω W) : ∃ s : CoreArithmeticNs160 g M, s.CoreArithmeticNs44 ∧ s.CoreArithmeticNs3616 Ω W := by
  induction c with
  | refl =>
    obtain ⟨s, hs, k⟩ := CoreArithmeticNs160.core_arithmetic_eq_lem_7642 (g := g) (M := M)
    exact ⟨s, hs, 1, one_ne_zero, by simp [k], by simp [k]⟩
  | tail c st ih =>
    obtain ⟨r, r₁, r₂⟩ := ih
    obtain ⟨T, f, rfl, hf⟩ := st.matrix_exists_lem_276
    obtain ⟨s, hs⟩ := T.combinatorics_graph_prop_lem_666 hM h₂
    have k (Z) (IsConvexMeasureExistsPred82 : ComplexAnalyticNs12 Z) : s.CoreArithmeticNs3616 Z (f Z) :=
      (hf Z IsConvexMeasureExistsPred82).2.2.elim fun κ => hs _ _ κ IsConvexMeasureExistsPred82 (hf Z IsConvexMeasureExistsPred82).1
    obtain ⟨u, hu⟩ := r.core_arithmetic_prop_lem_3570 s
    refine ⟨u, ⟨fun X hX => ?_, fun Z IsConvexMeasureExistsPred82 => ?_⟩, hu _ _ _ r₂ (k _ (abs_eq_lem_1432 c h))⟩
    · obtain ⟨Y, hY, e⟩ := r₁.1 X hX
      exact ⟨_, (hf Y hY).1, hu _ _ _ e (k Y hY)⟩
    · obtain ⟨Y, hY, rfl⟩ := (hf Z IsConvexMeasureExistsPred82).2.1
      obtain ⟨X, hX, e⟩ := r₁.2 Y hY
      exact ⟨X, hX, hu _ _ _ e (k Y hY)⟩

end CoreArithmeticNs2522

end
