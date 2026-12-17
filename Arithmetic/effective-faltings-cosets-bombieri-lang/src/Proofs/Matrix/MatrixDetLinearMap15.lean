import Proofs.Matrix.MatrixDetComplex59
import Proofs.Matrix.MatrixDetLinearMap14

namespace AuxNs4304

open aux_sym_5167.aux_sym_6953 Matrix

variable {g : ℕ}

noncomputable def matrixComplexDef_30 (Z : Matrix (Fin g) (Fin g) ℂ) (p : auxDef_8359 g) : ℂ :=
  Z p.1.1 p.1.2 / if p.1.1 = p.1.2 then 2 else 1

noncomputable def matrixComplexDef_78 (A : Matrix (Fin g) (Fin g) ℂ) :
    Matrix (auxDef_8359 g) (auxDef_8359 g) ℂ :=
  of fun q p => matrixComplexDef_30 (A * matrixComplexDef_129 p * Aᵀ) q

private theorem aux_lem_26244 (p : auxDef_8359 g) : (matrixComplexDef_129 p).IsSymm := by
  simp [matrixComplexDef_129, Matrix.IsSymm, add_comm]

private theorem aux_eq_lem_1369 (p q : auxDef_8359 g) :
    matrixComplexDef_30 (matrixComplexDef_129 p) q = if p = q then 1 else 0 := by
  obtain ⟨⟨i, j⟩, h : i ≤ j⟩ := p
  obtain ⟨⟨k, l⟩, h' : k ≤ l⟩ := q
  simp only [matrixComplexDef_30, matrixComplexDef_129, Matrix.add_apply, single_apply, Subtype.mk.injEq,
    Prod.mk.injEq]
  split_ifs <;> first | omega | norm_num

private theorem sum_eq_of_matrix_complex_lem_6 {Z : Matrix (Fin g) (Fin g) ℂ} (h : Z.IsSymm) :
    ∑ p, matrixComplexDef_30 Z p • matrixComplexDef_129 p = Z := by
  have key : ∀ q : auxDef_8359 g,
    (∑ p, matrixComplexDef_30 Z p • matrixComplexDef_129 p) q.1.1 q.1.2 = Z q.1.1 q.1.2 :=
    fun q => by
      have h0 : (if q.1.1 = q.1.2 then 2 else 1 : ℂ) ≠ 0 := by split_ifs <;> norm_num
      rw [← div_left_inj' h0, Matrix.sum_apply, Finset.sum_div]
      simp only [Matrix.smul_apply, smul_eq_mul, mul_div_assoc]
      change ∑ p, matrixComplexDef_30 Z p * matrixComplexDef_30 (matrixComplexDef_129 p) q = matrixComplexDef_30 Z
        q
      simp [aux_eq_lem_1369]
  ext i j
  rcases le_total i j with k | k
  · exact key ⟨(i, j), k⟩
  · rw [← h.apply i j, ← key ⟨(j, i), k⟩, Matrix.sum_apply, Matrix.sum_apply]
    exact Finset.sum_congr rfl fun p _ =>
      congrArg (matrixComplexDef_30 Z p * ·) ((aux_lem_26244 p).apply j i)

private theorem sum_eq_of_matrix_complex_lem_22 (A : Matrix (Fin g) (Fin g) ℂ) (p : auxDef_8359 g) :
    ∑ q, matrixComplexDef_78 A q p • matrixComplexDef_129 q = A * matrixComplexDef_129 p * Aᵀ :=
  sum_eq_of_matrix_complex_lem_6 (by simp [Matrix.IsSymm, (aux_lem_26244 p).eq, Matrix.mul_assoc])

private theorem eq_of_matrix_complex_lem_213 (A B : Matrix (Fin g) (Fin g) ℂ) :
    matrixComplexDef_78 (A * B) = matrixComplexDef_78 A * matrixComplexDef_78 B := by
  ext q p
  have : A * B * matrixComplexDef_129 p * (A * B)ᵀ = A * (B * matrixComplexDef_129 p * Bᵀ) * Aᵀ := by
    simp [Matrix.mul_assoc]
  rw [matrixComplexDef_78, of_apply, this, ← sum_eq_of_matrix_complex_lem_22, Matrix.mul_sum, Matrix.sum_mul,
    matrixComplexDef_30,
    Matrix.sum_apply, Finset.sum_div, mul_apply]
  refine Finset.sum_congr rfl fun r _ => ?_
  rw [Matrix.mul_smul, Matrix.smul_mul, Matrix.smul_apply, smul_eq_mul, mul_div_assoc, mul_comm]
  rfl

private theorem eq_of_complex_lem_1071 (d : Fin g → ℂ) :
    matrixComplexDef_78 (diagonal d) = diagonal fun p => d p.1.1 * d p.1.2 := by
  ext q p
  have : matrixComplexDef_78 (diagonal d) q p = d q.1.1 * d q.1.2 * matrixComplexDef_30
    (matrixComplexDef_129 p) q := by
    simp only [matrixComplexDef_78, of_apply, matrixComplexDef_30, diagonal_transpose, mul_diagonal,
      diagonal_mul]
    ring
  simp [this, aux_eq_lem_1369, diagonal_apply, eq_comm]

private theorem prod_eq_of_complex_lem_6 (d : Fin g → ℂ) :
    ∏ p : auxDef_8359 g, d p.1.1 * d p.1.2 = (∏ i, d i) ^ (g + 1) := by
  have h (f : Fin g × Fin g → ℂ) :
    ∏ p : auxDef_8359 g, f p.1 = ∏ i, ∏ j, if i ≤ j then f (i, j) else 1 := by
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

theorem det_eq_of_matrix_complex_lem_22 (A : Matrix (Fin g) (Fin g) ℂ) :
    (matrixComplexDef_78 A).det = A.det ^ (g + 1) := by
  have hd (d : Fin g → ℂ) : (matrixComplexDef_78 (diagonal d)).det = (diagonal d).det ^ (g + 1) := by
    rw [eq_of_complex_lem_1071, det_diagonal, det_diagonal, prod_eq_of_complex_lem_6]
  have hm (A B : Matrix (Fin g) (Fin g) ℂ) :
      (matrixComplexDef_78 (A * B)).det = (matrixComplexDef_78 A).det * (matrixComplexDef_78 B).det := by
    rw [eq_of_matrix_complex_lem_213, det_mul]
  refine diagonal_transvection_induction (fun A => (matrixComplexDef_78 A).det = A.det ^ (g + 1)) A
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
  have h₂ : (matrixComplexDef_78 (transvection i j c)).det ≠ 0 :=
    left_ne_zero_of_mul (h₁.symm.trans_ne (by simp))
  have h₃ : (matrixComplexDef_78 (diagonal (Function.update 1 i 2))).det ≠ 0 := by
    rw [hd, det_diagonal]
    exact pow_ne_zero _ (Finset.prod_ne_zero_iff.2 fun k _ => by
      rw [Function.update_apply]; split_ifs <;> simp)
  have h₄ := congrArg (fun A => (matrixComplexDef_78 A).det) e
  simp only [hm] at h₄
  rw [mul_comm, mul_left_inj' h₃, left_eq_mul₀ h₂] at h₄
  rw [TransvectionStruct.toMatrix_mk, h₄, det_transvection_of_ne _ _ h, one_pow]

theorem card_eq_lem_173 (g : ℕ) : Fintype.card (auxDef_8359 g) = g * (g + 1) / 2 := by
  have h := prod_eq_of_complex_lem_6 (g := g) fun _ => 2
  simp only [Finset.prod_const, Finset.card_univ, Fintype.card_fin, ← sq, ← pow_mul] at h
  have h' : 2 * Fintype.card (auxDef_8359 g) = g * (g + 1) :=
    Nat.pow_right_injective le_rfl (by exact_mod_cast h)
  omega

private theorem eq_of_complex_lem_122 (u : Fin g → ℂ) (p : auxDef_8359 g) :
    u ⬝ᵥ matrixComplexDef_129 p *ᵥ u = 2 * (u p.1.1 * u p.1.2) := by
  simp only [matrixComplexDef_129, add_mulVec, single_mulVec, dotProduct_add, one_mul]
  change u ⬝ᵥ Pi.single _ _ + u ⬝ᵥ Pi.single _ _ = _
  rw [dotProduct_single, dotProduct_single]
  ring

theorem matrix_det_eq_lem_72 (A : Matrix (Fin g) (Fin g) ℂ) :
    ∃ B : Matrix (auxDef_8359 g) (auxDef_8359 g) ℂ,
    B.det = A.det ^ (g + 1) ∧ ∀ (u : Fin g → ℂ) (p : auxDef_8359 g),
      (u ᵥ* A) p.1.1 * (u ᵥ* A) p.1.2 = ∑ q : auxDef_8359 g, u q.1.1 * u q.1.2 * B q p := by
  refine ⟨_, det_eq_of_matrix_complex_lem_22 A, fun u p => mul_left_cancel₀ two_ne_zero ?_⟩
  rw [← eq_of_complex_lem_122, ← dotProduct_mulVec, ← mulVec_transpose, mulVec_mulVec,
    mulVec_mulVec,
    ← sum_eq_of_matrix_complex_lem_22, sum_mulVec, dotProduct_sum, Finset.mul_sum]
  refine Finset.sum_congr rfl fun q _ => ?_
  rw [smul_mulVec, dotProduct_smul, eq_of_complex_lem_122, smul_eq_mul]
  ring

end AuxNs4304

section

open aux_sym_4781.AuxNs5210
namespace AuxNs4304

open Matrix Complex aux_sym_5167.aux_sym_6953

section
variable {ν : Type} [Fintype ν] [DecidableEq ν] {Ω W : Matrix ν ν ℂ} {T : AuxNs393 ν} {κ : ℂ}
    {A : Matrix ν ν ℂ}

omit [DecidableEq ν] in
theorem aux_lem_29864 (h : Ω.IsSymm) (c a : auxDef_5114 ν) (l : ν → ℤ) :
    complexExpDef_7 (auxDef_850 c a) * term Ω (a + c) l =
    complexExpDef_7 (complexDef_592 a.1 ⬝ᵥ matrixComplexDef_131 Ω a) *
      (complexExpDef_7 (2 * (aux_sym_4232 c l ⬝ᵥ matrixComplexDef_131 Ω a)) * term Ω c l) := by
  have e₁ : aux_sym_4232 (a + c) l = complexDef_592 a.1 + aux_sym_4232 c l :=
    funext fun i => by simp [aux_sym_4232, complexDef_592]; ring
  have e₂ : ∀ b : auxDef_5114 ν,
    (fun i => 2 * (l i : ℂ) + b.1 i) = 2 • aux_sym_4232 b l - complexDef_592 b.1 := fun b =>
    funext fun i => by simp [aux_sym_4232, complexDef_592]; ring
  rw [term, term, e₂, e₂, e₁]
  simp only [← eq_of_complex_lem_1045, auxDef_850, matrixComplexDef_131, ofReal_sub, ← complex_eq_lem_435,
    Prod.fst_add, Prod.snd_add, aux_eq_lem_15005, mulVec_add,
    add_dotProduct, dotProduct_add, two_smul, sub_dotProduct,
      eq_of_complex_lem_152 h (complexDef_592 a.1) (aux_sym_4232 c l),
    dotProduct_comm (complexDef_592 c.2)]
  congr 1
  ring

theorem complex_deriv_lem_65 (h : (Ω.map im).PosDef) (c : auxDef_5114 ν) (z : ν → ℂ) (j : ν) :
    HasDerivAt (fun s : ℂ => ∑' l,
      complexExpDef_7 (s * (2 * (aux_sym_4232 c l ⬝ᵥ z))) * (aux_sym_4232 c l j * term Ω c l))
      (Real.pi * I * ∑' l, 2 * (aux_sym_4232 c l ⬝ᵥ z) * (aux_sym_4232 c l j * term Ω c l)) 0 := by
  obtain ⟨ε, hε, K, hK⟩ := matrix_complex_le_lem_16 h c (Real.pi * (2 * ‖z‖) + 1)
  refine deriv_sum_of_complex_lem_5 one_pos ((exp_sum_lem_4.mul_left K).mul_left
    (Real.exp ((Real.pi * (2 * ‖z‖) + 1) * ∑ i, |c.1 i|))) fun l s hs => ?_
  refine le_trans ?_ (mul_le_mul_of_nonneg_left (hK Ω (fun _ _ => by
    simpa using hε.le) l) (Real.exp_pos _).le)
  have h1 (i) : ‖aux_sym_4232 c l i‖ ≤ |c.1 i| + |(l i : ℝ)| :=
    (norm_add_le _ _).trans (by simp [add_comm])
  have h2 : ‖aux_sym_4232 c l ⬝ᵥ z‖ ≤ ‖z‖ * ∑ i, (|c.1 i| + |(l i : ℝ)|) := by
    rw [Finset.mul_sum]
    refine (norm_sum_le _ _).trans (Finset.sum_le_sum fun i _ => ?_)
    rw [norm_mul, mul_comm]
    exact mul_le_mul (norm_le_pi_norm z i) (h1 i) (norm_nonneg _) (norm_nonneg _)
  have h3 := Finset.single_le_sum (f := fun i => |c.1 i| + |(l i : ℝ)|) (fun _ _ => by
    positivity) (Finset.mem_univ j)
  rw [norm_mul, norm_mul, ← mul_assoc (Real.exp _), ← Real.exp_add, norm_exp_eq_of_complex_lem_7, ← mul_add,
    ← Finset.sum_add_distrib,
    add_mul, one_mul, Real.exp_add, ← mul_assoc (Real.exp _), mul_assoc Real.pi, ← mul_neg]
  gcongr
  · refine (neg_le_abs _).trans ((abs_im_le_norm _).trans ?_)
    rw [norm_mul, norm_mul, mul_assoc, Complex.norm_two]
    exact (mul_le_of_le_one_left (by positivity) (mem_ball_zero_iff.1 hs).le).trans (by gcongr)
  · linarith [h1 j, Real.add_one_le_exp (∑ i, (|c.1 i| + |(l i : ℝ)|))]

theorem deriv_sum_lem (h : AuxNs628 Ω) (c a : auxDef_5114 ν) (j : ν) :
    HasDerivAt (fun t : ℝ => complexExpDef_7 (auxDef_850 c (t • a)) * matrixComplexOptionDef_12 Ω (t • a + c) (some j))
      (a.1 j * matrixComplexDef_110 Ω c + Real.pi * I * ∑' l,
        2 * (aux_sym_4232 c l ⬝ᵥ matrixComplexDef_131 Ω a) * (aux_sym_4232 c l j * term Ω c l)) 0 := by
  have h1 : HasDerivAt (fun s : ℂ => complexExpDef_7 (s * s * (complexDef_592 a.1 ⬝ᵥ matrixComplexDef_131 Ω a))) 0
    0 := by
    simpa [complexExpDef_7] using ((((hasDerivAt_id' (0 : ℂ)).mul (hasDerivAt_id' 0)).mul_const
      (complexDef_592 a.1 ⬝ᵥ matrixComplexDef_131 Ω a)).const_mul
      (Real.pi * I)).cexp
  have h2 := ((((hasDerivAt_id' (0 : ℝ)).mul_const (a.1 j)).ofReal_comp).mul
    (deriv_lem_2 h c a)).add
    (HasDerivAt.comp_ofReal (z := 0) (h1.mul (complex_deriv_lem_65 h.2 c (matrixComplexDef_131 Ω a) j)))
  convert h2 using 1
  · funext t
    have h3 := ((norm_of_option_lem_2 h.2 (t • a + c) (some j)).of_norm.hasSum.sub
      ((norm_of_option_lem_2 h.2 (t • a + c) none).of_norm.hasSum.mul_left
        ((t * a.1 j : ℝ) : ℂ))).mul_left
        (complexExpDef_7 (auxDef_850 c (t • a)))
    rw [← sum_eq_of_option_lem_3, ← sum_eq_of_option_lem_3, aux_eq_lem_12859 h.1] at h3
    rw [Pi.add_apply, Pi.mul_apply, Pi.mul_apply, aux_decl_655, ofReal_one, one_mul,
      mul_left_comm, ← sub_eq_iff_eq_add',
      ← mul_sub, ← h3.tsum_eq, ← tsum_mul_left]
    refine tsum_congr fun l => ?_
    have h4 := aux_lem_29864 h.1 c (t • a) l
    simp only [complex_eq_lem_556, Prod.smul_fst, complex_eq_lem_749, smul_dotProduct, dotProduct_smul,
      smul_eq_mul,
      mul_left_comm 2 (t : ℂ), ← mul_assoc (t : ℂ) t] at h4
    simp only [Option.elim, aux_sym_4232, Prod.fst_add, Prod.smul_fst, Pi.add_apply, Pi.smul_apply,
      smul_eq_mul, ofReal_add]
    linear_combination ((l j : ℂ) + c.1 j) * h4
  · simp [complexExpDef_7, aux_decl_655, auxDef_850]

theorem AuxNs393.AuxNs4634.sum_lem_22 (h : T.AuxNs4634 Ω W κ) (h_step_54887 : AuxNs628 Ω)
    (hW : AuxNs628 W)
    (hA : ∀ a, matrixComplexDef_131 W (T.map a) = A *ᵥ matrixComplexDef_131 Ω a) (c : auxDef_5114 ν) (j : ν) :
      matrixComplexOptionDef_12 Ω c (some j) =
      κ * complexExpDef_7 (auxDef_850 (aux_decl_185 2 T.aux_sym_8482) (T.map c)) * ∑ i,
        matrixComplexOptionDef_12 W (T.map c + aux_decl_185 2 T.aux_sym_8482) (some i) * A i j := by
  obtain ⟨P, hP⟩ := h_step_54887.complex_eq_lem_496
  obtain ⟨a, ha⟩ := P.surjective (Pi.single j 1)
  have h1 := deriv_lem_2 h_step_54887 c a
  simp only [h.aux_lem_13575 c, map_smul] at h1
  have h2 := h1.unique ((deriv_lem_2 hW (T.map c + aux_decl_185 2 T.aux_sym_8482)
    (T.map a)).const_mul _)
  rw [hA, ← hP, ha, dotProduct_single_one, mul_left_comm, mul_right_inj' two_pi_I_ne_zero] at h2
  simp [h2, dotProduct]

theorem AuxNs393.AuxNs4634.sum_eq_lem_465 (h : T.AuxNs4634 Ω W κ) (h_step_54887 : AuxNs628 Ω)
    (hW : AuxNs628 W)
    (hA : ∀ a, matrixComplexDef_131 W (T.map a) = A *ᵥ matrixComplexDef_131 Ω a) (j k : ν) :
      ∃ δ, ∀ c d, d = T.map c + aux_decl_185 2 T.aux_sym_8482 →
      ∑' l, aux_sym_4232 c l j * aux_sym_4232 c l k * term Ω c l = κ * complexExpDef_7
        (auxDef_850 (aux_decl_185 2 T.aux_sym_8482) (T.map c)) *
        (matrixComplexDef_110 W d * δ + ∑' l, (aux_sym_4232 d l ᵥ* A) j * (aux_sym_4232 d l ᵥ* A) k * term W d l) := by
  obtain ⟨P, hP⟩ := h_step_54887.complex_eq_lem_496
  obtain ⟨a, ha⟩ := P.surjective (Pi.single k 1)
  refine ⟨(∑ i, (T.map a).1 i * A i j - a.1 j) / (2 * Real.pi * I), fun c d hd => ?_⟩
  have h1 := (HasDerivAt.fun_sum (u := Finset.univ) fun i _ =>
    (deriv_sum_lem hW d (T.map a) i).mul_const (A i j)).const_mul
      (κ * complexExpDef_7 (auxDef_850 (aux_decl_185 2 T.aux_sym_8482) (T.map c)))
  have h2 := (deriv_sum_lem h_step_54887 c a j).unique (h1.congr_of_eventuallyEq (.of_forall fun t => by
    simp only [h.sum_lem_22 h_step_54887 hW hA, hd, map_add, map_smul, ← T.sym_map c,
      aux_eq_lem_10640, aux_eq_lem_11614,
      ofReal_add, eq_of_complex_lem_1045, add_assoc, mul_assoc, ← Finset.mul_sum]
    ring))
  have h3 (i) : Summable fun l => (aux_sym_4232 d l ᵥ* A) k * (aux_sym_4232 d l i * term W d l) * A i j := by
    simp only [vecMul, dotProduct, Finset.sum_mul]
    exact summable_sum fun m _ =>
      (((norm_prod_of_list_lem hW.2 d [m, i]).of_norm.mul_left (A m k)).mul_right
      (A i j)).congr fun l => by simp only [List.map, List.prod_cons, List.prod_nil]; ring
  have h4 : ∑' l, (aux_sym_4232 d l ᵥ* A) j * (aux_sym_4232 d l ᵥ* A) k * term W d l =
      ∑ i, (∑' l, (aux_sym_4232 d l ᵥ* A) k * (aux_sym_4232 d l i * term W d l)) * A i j := by
    simp only [← tsum_mul_right]
    rw [← Summable.tsum_finsetSum fun i _ => h3 i]
    refine tsum_congr fun l => ?_
    rw [vecMul, dotProduct, Finset.sum_mul, Finset.sum_mul]
    exact Finset.sum_congr rfl fun i _ => by ring
  have h5 : ∑' l, aux_sym_4232 c l j * aux_sym_4232 c l k * term Ω c l = ∑' l,
    aux_sym_4232 c l k * (aux_sym_4232 c l j * term Ω c l) :=
    tsum_congr fun l => by ring
  have aux_sym_10106 : ∑ i, (T.map a).1 i * (matrixComplexDef_110 W d * A i j) = matrixComplexDef_110 W d * ∑ i,
    (T.map a).1 i * A i j := by
    simp only [Finset.mul_sum, mul_left_comm]
  simp only [hA, ← hP, ha, dotProduct_mulVec, dotProduct_single_one, mul_assoc, tsum_mul_left,
    add_mul,
    Finset.sum_add_distrib, ← Finset.mul_sum, h.2.2 c, aux_decl_655, ofReal_one, one_mul, ← hd,
      aux_sym_10106] at h2
  have h7 := two_pi_I_ne_zero
  rw [h4, h5, ← mul_right_inj' h7, ← mul_div_assoc, mul_left_comm, mul_add, mul_div_cancel₀ _ h7]
  linear_combination h2

end

variable {g : ℕ} {Ω W : Matrix (Fin g) (Fin g) ℂ} {T : AuxNs393 (Fin g)} {κ : ℂ}

theorem AuxNs393.AuxNs4634.matrix_det_eq_lem_84 (h : T.AuxNs4634 Ω W κ) (h_step_54887 : AuxNs628 Ω)
    (hW : AuxNs628 W) :
    ∃ B : Matrix (Option (auxDef_8359 g)) (Option (auxDef_8359 g)) ℂ,
      B.det ^ 4 = κ ^ (8 * (g + 1)) ∧ ∀ c,
      matrixComplexOptionDef_13 Ω c = (κ * complexExpDef_7 (auxDef_850 (aux_decl_185 2 T.aux_sym_8482) (T.map c))) • matrixComplexOptionDef_13 W
        (T.map c + aux_decl_185 2 T.aux_sym_8482) ᵥ* B := by
  obtain ⟨A, hA, hper⟩ := h.2.1
  obtain ⟨B, hB, hq⟩ := matrix_det_eq_lem_72 A
  choose δ hδ using h.sum_eq_lem_465 h_step_54887 hW hper
  refine ⟨of fun q p => q.elim (p.elim 1 fun p => δ p.1.1 p.1.2) fun q => p.elim 0 (B q), ?_,
    fun c => funext fun p => ?_⟩
  · rw [pow_mul, ← hA, pow_right_comm, ← hB, ← det_reindex_self (Equiv.optionEquivSumPUnit.{0} _)]
    congr 1
    convert det_fromBlocks_zero₁₂ B (of fun (_ : PUnit.{1}) p => δ p.1.1 p.1.2) 1 using 2
    · ext (i | i) (j | j) <;> simp
    · simp
  cases p with
  | none =>
    simp [vecMul, dotProduct, Fintype.sum_option, aux_eq_lem_4925 h_step_54887.1, aux_eq_lem_4925 hW.1, h.2.2 c,
      aux_decl_655, mul_assoc]
  | some p =>
    rw [sum_of_option_lem_2, Pi.smul_apply, vecMul, dotProduct, Fintype.sum_option, aux_eq_lem_4925 hW.1]
    refine (hδ _ _ c _ rfl).trans (congrArg₂ (· * ·) rfl (congrArg₂ (· + ·) rfl ?_))
    simp only [sum_of_option_lem_2, hq, Option.elim, of_apply, ← tsum_mul_right, Finset.sum_mul]
    rw [← Summable.tsum_finsetSum fun q _ => ?_]
    · exact tsum_congr fun l => Finset.sum_congr rfl fun q _ => mul_right_comm _ _ _
    · simpa using (norm_prod_of_list_lem hW.2 _ [q.1.1, q.1.2]).of_norm.mul_right (B q p)

end AuxNs4304

end

section

open aux_sym_4781.AuxNs5210
namespace AuxNs4304

open Matrix Complex aux_sym_5167.aux_sym_6953

variable {g M : ℕ} {Ω : Matrix (Fin g) (Fin g) ℂ}

theorem AuxNs393.aux_eq_lem_14220 (T : AuxNs393 (Fin g)) : ∃ γ : AuxNs4456 (Fin g),
    (∀ a, γ.map a = T.map a + aux_decl_185 2 T.aux_sym_8482) ∧ ∀ a,
      γ.phase a = complexExpDef_7 (auxDef_850 (aux_decl_185 2 T.aux_sym_8482) (T.map a)) := by
  have key : ∀ (n : ℕ) l, ∃ l', T.map (aux_decl_185 n l) = aux_decl_185 n l' := fun n l =>
    (T.fld_401 l).imp fun l' e => by rw [aux_decl_185, aux_decl_185, map_smul, e]
  refine ⟨⟨T.map.toEquiv.trans (Equiv.addRight (aux_decl_185 2 T.aux_sym_8482)),
    fun a => complexExpDef_7 (auxDef_850 (aux_decl_185 2 T.aux_sym_8482) (T.map a)), fun n a a' => ?_, ⟨T.aux_sym_8482, by
      simp⟩,
    fun a => norm_eq_lem_106 _, fun M l _ => ?_⟩, fun _ => rfl, fun _ => rfl⟩
  · simp only [AuxNs56, Equiv.trans_apply, LinearEquiv.coe_toEquiv, Equiv.coe_addRight,
      add_sub_add_right_eq_sub, ← map_sub]
    refine ⟨fun ⟨l, e⟩ => (T.fld_43 l).imp fun l' e' => ?_, fun ⟨l, e⟩ => e ▸ key n l⟩
    rw [← T.map.symm_apply_apply (a - a'), e, aux_decl_185, aux_decl_185, map_smul, e']
  · rcases eq_or_ne M 0 with rfl | hM
    · simp
    obtain ⟨l', e⟩ := key M l
    have M0 : (M : ℂ) ≠ 0 := Nat.cast_ne_zero.2 hM
    rw [e, aux_decl_185, aux_decl_185, aux_eq_lem_8181, aux_eq_lem_14144,
      aux_eq_lem_11825, complexExpDef_7, ← exp_nat_mul,
      ← exp_int_mul_two_pi_mul_I (T.aux_sym_8482.1 ⬝ᵥ l'.2 - T.aux_sym_8482.2 ⬝ᵥ l'.1)]
    generalize T.aux_sym_8482.1 ⬝ᵥ l'.2 - T.aux_sym_8482.2 ⬝ᵥ l'.1 = k
    congr 1
    push_cast
    field_simp
    ring

theorem aux_eq_lem_4883 {b b' : auxDef_246 (Fin g) M}
    (h : AuxNs56 1 (auxDef_9866 b) (auxDef_9866 b')) : b = b' := by
  obtain ⟨l, hl⟩ := h
  have key (u v : Fin M) (k : ℤ) (e : (u : ℝ) / M - (v : ℝ) / M = k) : u = v := by
    have M0 : (M : ℝ) ≠ 0 := Nat.cast_ne_zero.2 u.pos.ne'
    rw [← sub_div, div_eq_iff M0] at e
    have e' : ((u : ℕ) : ℤ) - (v : ℕ) = k * M := by exact_mod_cast e
    have := Int.eq_zero_of_abs_lt_dvd (Dvd.intro_left k e'.symm) (abs_lt.2 (by omega))
    omega
  exact Prod.ext (funext fun i => key _ _ (l.1 i) (by
    simpa [auxDef_9866, aux_decl_185, aux_sym_1429] using congrFun (congrArg Prod.fst hl) i))
    (funext fun i => key _ _ (l.2 i) (by
      simpa [auxDef_9866, aux_decl_185, aux_sym_1429] using congrFun (congrArg Prod.snd hl) i))

theorem aux_lem_30497 (hM : M ≠ 0) (b : auxDef_246 (Fin g) M) (l : (Fin g → ℤ) × (Fin g → ℤ)) :
    complexExpDef_7 ((l.1 ⬝ᵥ l.2 : ℤ) + auxDef_850 (auxDef_9866 b) (aux_sym_1429 l)) ^ (2 * M) =
      1 := by
  have M0 : (M : ℂ) ≠ 0 := Nat.cast_ne_zero.2 hM
  rw [aux_eq_lem_14743, aux_eq_lem_8181,
    aux_eq_lem_11825]
  generalize (auxDef_12637 b).1 ⬝ᵥ l.2 - (auxDef_12637 b).2 ⬝ᵥ l.1 = k
  generalize l.1 ⬝ᵥ l.2 = m
  rw [complexExpDef_7, ← exp_nat_mul, ← exp_int_mul_two_pi_mul_I (M * m + k)]
  congr 1
  push_cast
  field_simp

theorem AuxNs393.aux_exists_lem_242 (T : AuxNs393 (Fin g)) (hM : M ≠ 0) (h₂ : Even M) :
    ∃ s : AuxNs312 g M, ∀ Ω W κ, AuxNs628 Ω → AuxNs628 W → T.AuxNs4634 Ω W κ →
      s.aux_sym_9908 Ω W := by
  obtain ⟨γ, hγ, hφ⟩ := T.aux_eq_lem_14220
  have h₁ (b : auxDef_246 (Fin g) M) :
    ∃ (b' : auxDef_246 (Fin g) M) (l : _),
    γ.map (auxDef_9866 b) = auxDef_9866 b' + aux_sym_1429 l := by
    obtain ⟨b', l, e⟩ :=
      (((γ.fld_2461 M _ _).2 (aux_lem_1633 hM dvd_rfl b)).trans
      (γ.map_zero.aux_lem_32055 h₂ hM)).aux_exists_lem_26 hM
    exact ⟨b', l, by simpa [aux_decl_185, sub_eq_iff_eq_add'] using e⟩
  choose σ l hσ using h₁
  have h₃ (b) : AuxNs56 1 (γ.map (auxDef_9866 b)) (auxDef_9866 (σ b)) :=
    ⟨l b, by simp [hσ, aux_decl_185]⟩
  have h₄ (b : auxDef_246 (Fin g) M) : complexDef_561 b ≠ 0 := ne_zero_of_complex_lem_14 _
  refine ⟨⟨σ, fun b => complexDef_561 b * γ.phase (auxDef_9866 b) * complexExpDef_7
    (((l b).1 ⬝ᵥ (l b).2 : ℤ) + auxDef_850 (auxDef_9866 (σ b)) (aux_sym_1429 (l b))) /
    complexDef_561 (σ b), fun b => ?_, fun b => ?_, fun χ hχ q hq => ?_⟩, fun Ω W κ h_step_54887 hW h => ?_⟩
  · obtain ⟨b', e⟩ :=
      γ.aux_exists_lem_447 hM h₂ (aux_lem_1633 hM dvd_rfl b)
    exact ⟨b', aux_eq_lem_4883 ((h₃ b').symm.trans e)⟩
  · have k (b : auxDef_246 (Fin g) M) : complexDef_561 b ^ (4 * M ^ 2) = 1 := by
      rw [show 4 * M ^ 2 = 2 * M ^ 2 * 2 by ring, pow_mul, aux_eq_lem_14490, one_pow]
    have k' : γ.phase (auxDef_9866 b) ^ (4 * M ^ 2) = 1 := by
      rw [show 4 * M ^ 2 = 4 * M * M by
        ring, pow_mul, aux_eq_lem_14743, ← aux_decl_185, γ.aux_sym_757 M _ h₂,
          one_pow]
    rw [div_pow, mul_pow, mul_pow, k, k, k', show 4 * M ^ 2 = 2 * M * (2 * M) by
      ring, pow_mul, aux_lem_30497 hM]
    simp
  · obtain ⟨q, rfl⟩ := γ.map.surjective q
    obtain ⟨c, hc⟩ :=
      hχ q ((γ.fld_2461 4 _ _).1 (hq.trans (γ.map_zero.aux_lem_32055 (by decide) four_ne_zero).symm))
    exact ⟨c, ((h₃ _).symm.aux_sym_339 two_ne_zero (one_dvd 2)).trans ((γ.fld_2461 2 _ _).2 hc)⟩
  obtain ⟨B, hB, hj⟩ := h.matrix_det_eq_lem_84 h_step_54887 hW
  refine ⟨κ, h.1, funext fun b => ?_, funext fun f => ?_⟩
  · have := h₄ (σ b)
    rw [Pi.smul_apply, AuxNs312.null, aux_eq_lem_6215 h_step_54887.1,
      aux_eq_lem_6215 hW.1,
      h.2.2, aux_decl_655, ofReal_one, one_mul, ← hφ, ← hγ, hσ, ← aux_eq_lem_4925 hW.1,
        eq_of_option_lem_20, aux_eq_lem_4925 hW.1,
      smul_eq_mul]
    field_simp
  · have e : (of fun i j => matrixComplexOptionDef_13 Ω (auxDef_9866 (f i)) j) = of (fun i j =>
      (κ * (γ.phase (auxDef_9866 (f i)) *
        complexExpDef_7 (((l (f i)).1 ⬝ᵥ (l (f i)).2 : ℤ) + auxDef_850 (auxDef_9866 (σ (f i)))
          (aux_sym_1429 (l (f i)))))) *
          ((of fun i j => matrixComplexOptionDef_13 W (auxDef_9866 (σ (f i))) j) * B) i j) := by
      ext i j
      simp only [of_apply, hj, ← hφ, ← hγ, hσ, Pi.smul_apply, vecMul, dotProduct, mul_apply,
        eq_of_option_lem_20,
        smul_eq_mul, mul_assoc, ← Finset.mul_sum]
    have k : ∏ i, complexDef_561 (σ (f i)) ≠ 0 := Finset.prod_ne_zero_iff.2 fun i _ => h₄ _
    rw [Pi.smul_apply, AuxNs312.aux_sym_198, aux_eq_lem_4962 h_step_54887, aux_eq_lem_4962 hW, matrixDetComplexDef_22, e,
      det_mul_column,
      det_mul, matrixDetComplexDef_22, smul_eq_mul]
    simp only [Finset.prod_mul_distrib, Finset.prod_div_distrib, Finset.prod_const,
      Finset.card_univ,
      Fintype.card_option, card_eq_lem_173, Function.comp_apply, auxDef_4242]
    rw [← mul_assoc (_ / _), div_mul_cancel₀ _ k, ← mul_assoc, ← mul_assoc, mul_pow _ B.det, hB]
    ring

theorem AuxNs312.aux_lem_9833 :
    ∃ s : AuxNs312 g M, s.AuxNs90 ∧ ∀ Ω, s.null Ω = matrixComplexDef_138 M Ω ∧
    s.aux_sym_198 Ω = fun f => auxDef_8630 M Ω f ^ 4 := by
  let s : AuxNs312 g M :=
    ⟨id, fun _ => 1, Function.surjective_id, fun _ => one_pow _, fun _ h => h⟩
  have h (Ω) : s.null Ω = matrixComplexDef_138 M Ω ∧ s.aux_sym_198 Ω = fun f => auxDef_8630 M Ω f ^ 4 :=
    ⟨funext fun b => one_mul _, funext fun f => by simp [AuxNs312.aux_sym_198, s]⟩
  have k (Ω) : s.aux_sym_9908 Ω Ω := ⟨1, one_ne_zero, by simp [h], by simp [h]⟩
  exact ⟨s, ⟨fun Ω h_step_54887 => ⟨Ω, h_step_54887, k Ω⟩, fun Ω h_step_54887 => ⟨Ω, h_step_54887, k Ω⟩⟩, h⟩

theorem AuxNs312.aux_exists_lem_533 (r s : AuxNs312 g M) :
    ∃ u : AuxNs312 g M, ∀ Ω W Z, r.aux_sym_9908 Ω W → s.aux_sym_9908 W Z → u.aux_sym_9908 Ω Z := by
  refine ⟨⟨s.map ∘ r.map, fun b => r.phase b * s.phase (r.map b), s.surjective.comp r.surjective,
    fun b => by rw [mul_pow, r.aux_sym_757, s.aux_sym_757,
      one_mul], fun χ h => s.aux_sym_6206 _ (r.aux_sym_6206 χ h)⟩, ?_⟩
  rintro Ω W Z ⟨c, c0, h₁, h₂⟩ ⟨d, d0, k₁, k₂⟩
  refine ⟨c * d, mul_ne_zero c0 d0, funext fun b => ?_, funext fun f => ?_⟩
  · simp only [h₁, Pi.smul_apply, AuxNs312.null, k₁, smul_eq_mul, Function.comp_apply]
    ring
  · have k := congrFun k₂ (r.map ∘ f)
    rw [congrFun h₂ f]
    simp only [Pi.smul_apply, AuxNs312.aux_sym_198, smul_eq_mul, Function.comp_apply, mul_pow,
      Finset.prod_mul_distrib,
      Function.comp_assoc] at k ⊢
    rw [k]
    ring

theorem AuxNs57.matrix_complex_eq_lem_49 {W : Matrix (Fin g) (Fin g) ℂ} (s : AuxNs57 Ω W) :
    ∃ (T : AuxNs393 (Fin g)) (f : Matrix (Fin g) (Fin g) ℂ → Matrix (Fin g) (Fin g) ℂ), f Ω = W ∧
      ∀ Z, AuxNs628 Z → AuxNs628 (f Z) ∧ (∃ Y, AuxNs628 Y ∧ f Y = Z) ∧ ∃ κ,
        T.AuxNs4634 Z (f Z) κ := by
  cases s with
  | translate S hS =>
    obtain ⟨T, hT⟩ := matrix_complex_exists_lem_6 hS
    exact ⟨T, fun Z => Z + S.map (Int.cast : ℤ → ℂ), rfl, fun Z k =>
      ⟨of_matrix_lem_150 k hS, matrix_complex_eq_lem_41 k hS, _, hT Z k⟩⟩
  | rotate U hU =>
    obtain ⟨T, hT⟩ := matrix_complex_exists_of_det_lem hU
    exact ⟨T, fun Z => (U.map (Int.cast : ℤ → ℂ))ᵀ * Z * U.map (Int.cast : ℤ → ℂ), rfl, fun Z k =>
      ⟨of_matrix_det_lem_65 k hU, matrix_complex_eq_of_det_lem k hU, _, hT Z k⟩⟩
  | invert i =>
    exact ⟨_, matrixComplexDef_99 i, rfl, fun Z k =>
      ⟨aux_lem_24135 k i, aux_eq_lem_11573 k i, _, complex_lem_171 k i⟩⟩

theorem aux_exists_lem_242 (hM : M ≠ 0) (h₂ : Even M) (h : AuxNs628 Ω)
    {W : Matrix (Fin g) (Fin g) ℂ}
    (c : Relation.ReflTransGen AuxNs57 Ω W) : ∃ s : AuxNs312 g M, s.AuxNs90 ∧ s.aux_sym_9908 Ω W := by
  induction c with
  | refl =>
    obtain ⟨s, hs, k⟩ := AuxNs312.aux_lem_9833 (g := g) (M := M)
    exact ⟨s, hs, 1, one_ne_zero, by simp [k], by simp [k]⟩
  | tail c st ih =>
    obtain ⟨r, r₁, r₂⟩ := ih
    obtain ⟨T, f, rfl, hf⟩ := st.matrix_complex_eq_lem_49
    obtain ⟨s, hs⟩ := T.aux_exists_lem_242 hM h₂
    have k (Z) (aux_sym_5944 : AuxNs628 Z) : s.aux_sym_9908 Z (f Z) :=
      (hf Z aux_sym_5944).2.2.elim fun κ => hs _ _ κ aux_sym_5944 (hf Z aux_sym_5944).1
    obtain ⟨u, hu⟩ := r.aux_exists_lem_533 s
    refine ⟨u, ⟨fun X hX => ?_, fun Z aux_sym_5944 => ?_⟩, hu _ _ _ r₂ (k _ (aux_lem_30932 c h))⟩
    · obtain ⟨Y, hY, e⟩ := r₁.1 X hX
      exact ⟨_, (hf Y hY).1, hu _ _ _ e (k Y hY)⟩
    · obtain ⟨Y, hY, rfl⟩ := (hf Z aux_sym_5944).2.1
      obtain ⟨X, hX, e⟩ := r₁.2 Y hY
      exact ⟨X, hX, hu _ _ _ e (k Y hY)⟩

end AuxNs4304

end
