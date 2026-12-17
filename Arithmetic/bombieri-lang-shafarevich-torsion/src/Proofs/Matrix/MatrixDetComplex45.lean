import Proofs.Matrix.MatrixComplexDeriv
import Proofs.Matrix.MatrixDetComplex27
import Proofs.Matrix.MatrixDetLinearMapEq15

namespace AuxNs4304

open AuxNs2092.K Matrix Complex aux_sym_5167.aux_sym_6953

section
variable {ν : Type} [Fintype ν] [DecidableEq ν] {Ω W : Matrix ν ν ℂ} {T : AuxNs393 ν} {κ : ℂ} {A : Matrix ν ν ℂ}

omit [DecidableEq ν] in
theorem aux_lem_29864 (h : Ω.IsSymm) (c a : V ν) (l : ν → ℤ) : ex (sym c a) * term Ω (a + c) l =
    ex (aux_sym_822 a.1 ⬝ᵥ aux_sym_5201 Ω a) * (ex (2 * (aux_sym_4232 c l ⬝ᵥ aux_sym_5201 Ω a)) * term Ω c l) := by
  have e₁ : aux_sym_4232 (a + c) l = aux_sym_822 a.1 + aux_sym_4232 c l := funext fun i => by simp [aux_sym_4232, aux_sym_822]; ring
  have e₂ : ∀ b : V ν, (fun i => 2 * (l i : ℂ) + b.1 i) = 2 • aux_sym_4232 b l - aux_sym_822 b.1 := fun b =>
    funext fun i => by simp [aux_sym_4232, aux_sym_822]; ring
  rw [term, term, e₂, e₂, e₁]
  simp only [← eq_of_complex_lem_376, sym, aux_sym_5201, ofReal_sub, ← complex_eq_lem_224, Prod.fst_add, Prod.snd_add, aux_eq_lem_8917, mulVec_add,
    add_dotProduct, dotProduct_add, two_smul, sub_dotProduct, eq_of_complex_lem_972 h (aux_sym_822 a.1) (aux_sym_4232 c l),
    dotProduct_comm (aux_sym_822 c.2)]
  congr 1
  ring

theorem complex_deriv_lem_65 (h : (Ω.map im).PosDef) (c : V ν) (z : ν → ℂ) (j : ν) :
    HasDerivAt (fun s : ℂ => ∑' l, ex (s * (2 * (aux_sym_4232 c l ⬝ᵥ z))) * (aux_sym_4232 c l j * term Ω c l))
      (Real.pi * I * ∑' l, 2 * (aux_sym_4232 c l ⬝ᵥ z) * (aux_sym_4232 c l j * term Ω c l)) 0 := by
  obtain ⟨ε, hε, K, hK⟩ := matrix_complex_le_lem_16 h c (Real.pi * (2 * ‖z‖) + 1)
  refine deriv_sum_of_complex_lem_2 one_pos ((exp_sum_lem_2.mul_left K).mul_left
    (Real.exp ((Real.pi * (2 * ‖z‖) + 1) * ∑ i, |c.1 i|))) fun l s hs => ?_
  refine le_trans ?_ (mul_le_mul_of_nonneg_left (hK Ω (fun _ _ => by simpa using hε.le) l) (Real.exp_pos _).le)
  have h1 (i) : ‖aux_sym_4232 c l i‖ ≤ |c.1 i| + |(l i : ℝ)| := (norm_add_le _ _).trans (by simp [add_comm])
  have h2 : ‖aux_sym_4232 c l ⬝ᵥ z‖ ≤ ‖z‖ * ∑ i, (|c.1 i| + |(l i : ℝ)|) := by
    rw [Finset.mul_sum]
    refine (norm_sum_le _ _).trans (Finset.sum_le_sum fun i _ => ?_)
    rw [norm_mul, mul_comm]
    exact mul_le_mul (norm_le_pi_norm z i) (h1 i) (norm_nonneg _) (norm_nonneg _)
  have h3 := Finset.single_le_sum (f := fun i => |c.1 i| + |(l i : ℝ)|) (fun _ _ => by positivity) (Finset.mem_univ j)
  rw [norm_mul, norm_mul, ← mul_assoc (Real.exp _), ← Real.exp_add, norm_exp_eq_of_complex_lem_12, ← mul_add, ← Finset.sum_add_distrib,
    add_mul, one_mul, Real.exp_add, ← mul_assoc (Real.exp _), mul_assoc Real.pi, ← mul_neg]
  gcongr
  · refine (neg_le_abs _).trans ((abs_im_le_norm _).trans ?_)
    rw [norm_mul, norm_mul, mul_assoc, Complex.norm_two]
    exact (mul_le_of_le_one_left (by positivity) (mem_ball_zero_iff.1 hs).le).trans (by gcongr)
  · linarith [h1 j, Real.add_one_le_exp (∑ i, (|c.1 i| + |(l i : ℝ)|))]

theorem deriv_sum_lem (h : aux_sym_4990 Ω) (c a : V ν) (j : ν) :
    HasDerivAt (fun t : ℝ => ex (sym c (t • a)) * aux_sym_3864 Ω (t • a + c) (some j))
      (a.1 j * aux_sym_4578 Ω c + Real.pi * I * ∑' l, 2 * (aux_sym_4232 c l ⬝ᵥ aux_sym_5201 Ω a) * (aux_sym_4232 c l j * term Ω c l)) 0 := by
  have h1 : HasDerivAt (fun s : ℂ => ex (s * s * (aux_sym_822 a.1 ⬝ᵥ aux_sym_5201 Ω a))) 0 0 := by
    simpa [ex] using ((((hasDerivAt_id' (0 : ℂ)).mul (hasDerivAt_id' 0)).mul_const (aux_sym_822 a.1 ⬝ᵥ aux_sym_5201 Ω a)).const_mul
      (Real.pi * I)).cexp
  have h2 := ((((hasDerivAt_id' (0 : ℝ)).mul_const (a.1 j)).ofReal_comp).mul (deriv_lem_40 h c a)).add
    (HasDerivAt.comp_ofReal (z := 0) (h1.mul (complex_deriv_lem_65 h.2 c (aux_sym_5201 Ω a) j)))
  convert h2 using 1
  · funext t
    have h3 := ((norm_of_option_lem h.2 (t • a + c) (some j)).of_norm.hasSum.sub
      ((norm_of_option_lem h.2 (t • a + c) none).of_norm.hasSum.mul_left ((t * a.1 j : ℝ) : ℂ))).mul_left
        (ex (sym c (t • a)))
    rw [← aux_sym_2515, ← aux_sym_2515, aux_eq_lem_12187 h.1] at h3
    rw [Pi.add_apply, Pi.mul_apply, Pi.mul_apply, aux_sym_79, ofReal_one, one_mul, mul_left_comm, ← sub_eq_iff_eq_add',
      ← mul_sub, ← h3.tsum_eq, ← tsum_mul_left]
    refine tsum_congr fun l => ?_
    have h4 := aux_lem_29864 h.1 c (t • a) l
    simp only [complex_eq_lem_304, Prod.smul_fst, complex_eq_lem_32, smul_dotProduct, dotProduct_smul, smul_eq_mul,
      mul_left_comm 2 (t : ℂ), ← mul_assoc (t : ℂ) t] at h4
    simp only [Option.elim, aux_sym_4232, Prod.fst_add, Prod.smul_fst, Pi.add_apply, Pi.smul_apply, smul_eq_mul, ofReal_add]
    linear_combination ((l j : ℂ) + c.1 j) * h4
  · simp [ex, aux_sym_79, sym]

theorem AuxNs393.AuxNs4634.sum_lem_163 (h : T.AuxNs4634 Ω W κ) (h_step_54887 : aux_sym_4990 Ω) (hW : aux_sym_4990 W)
    (hA : ∀ a, aux_sym_5201 W (T.map a) = A *ᵥ aux_sym_5201 Ω a) (c : V ν) (j : ν) : aux_sym_3864 Ω c (some j) =
      κ * ex (sym (aux_decl_185 2 T.aux_sym_8482) (T.map c)) * ∑ i, aux_sym_3864 W (T.map c + aux_decl_185 2 T.aux_sym_8482) (some i) * A i j := by
  obtain ⟨P, hP⟩ := h_step_54887.aux_lem_29120
  obtain ⟨a, ha⟩ := P.surjective (Pi.single j 1)
  have h1 := deriv_lem_40 h_step_54887 c a
  simp only [h.aux_lem_30529 c, map_smul] at h1
  have h2 := h1.unique ((deriv_lem_40 hW (T.map c + aux_decl_185 2 T.aux_sym_8482) (T.map a)).const_mul _)
  rw [hA, ← hP, ha, dotProduct_single_one, mul_left_comm, mul_right_inj' two_pi_I_ne_zero] at h2
  simp [h2, dotProduct]

theorem AuxNs393.AuxNs4634.sum_eq_lem_465 (h : T.AuxNs4634 Ω W κ) (h_step_54887 : aux_sym_4990 Ω) (hW : aux_sym_4990 W)
    (hA : ∀ a, aux_sym_5201 W (T.map a) = A *ᵥ aux_sym_5201 Ω a) (j k : ν) : ∃ δ, ∀ c d, d = T.map c + aux_decl_185 2 T.aux_sym_8482 →
      ∑' l, aux_sym_4232 c l j * aux_sym_4232 c l k * term Ω c l = κ * ex (sym (aux_decl_185 2 T.aux_sym_8482) (T.map c)) *
        (aux_sym_4578 W d * δ + ∑' l, (aux_sym_4232 d l ᵥ* A) j * (aux_sym_4232 d l ᵥ* A) k * term W d l) := by
  obtain ⟨P, hP⟩ := h_step_54887.aux_lem_29120
  obtain ⟨a, ha⟩ := P.surjective (Pi.single k 1)
  refine ⟨(∑ i, (T.map a).1 i * A i j - a.1 j) / (2 * Real.pi * I), fun c d hd => ?_⟩
  have h1 := (HasDerivAt.fun_sum (u := Finset.univ) fun i _ =>
    (deriv_sum_lem hW d (T.map a) i).mul_const (A i j)).const_mul (κ * ex (sym (aux_decl_185 2 T.aux_sym_8482) (T.map c)))
  have h2 := (deriv_sum_lem h_step_54887 c a j).unique (h1.congr_of_eventuallyEq (.of_forall fun t => by
    simp only [h.sum_lem_163 h_step_54887 hW hA, hd, map_add, map_smul, ← T.sym_map c, aux_sym_6445.aux_eq_lem_12285, aux_sym_6445.aux_eq_lem_11325,
      ofReal_add, aux_sym_6445.aux_lem_32162, add_assoc, mul_assoc, ← Finset.mul_sum]
    ring))
  have h3 (i) : Summable fun l => (aux_sym_4232 d l ᵥ* A) k * (aux_sym_4232 d l i * term W d l) * A i j := by
    simp only [vecMul, dotProduct, Finset.sum_mul]
    exact summable_sum fun m _ => (((norm_prod_of_list_lem hW.2 d [m, i]).of_norm.mul_left (A m k)).mul_right
      (A i j)).congr fun l => by simp only [List.map, List.prod_cons, List.prod_nil]; ring
  have h4 : ∑' l, (aux_sym_4232 d l ᵥ* A) j * (aux_sym_4232 d l ᵥ* A) k * term W d l =
      ∑ i, (∑' l, (aux_sym_4232 d l ᵥ* A) k * (aux_sym_4232 d l i * term W d l)) * A i j := by
    simp only [← tsum_mul_right]
    rw [← Summable.tsum_finsetSum fun i _ => h3 i]
    refine tsum_congr fun l => ?_
    rw [vecMul, dotProduct, Finset.sum_mul, Finset.sum_mul]
    exact Finset.sum_congr rfl fun i _ => by ring
  have h5 : ∑' l, aux_sym_4232 c l j * aux_sym_4232 c l k * term Ω c l = ∑' l, aux_sym_4232 c l k * (aux_sym_4232 c l j * term Ω c l) :=
    tsum_congr fun l => by ring
  have aux_sym_10106 : ∑ i, (T.map a).1 i * (aux_sym_4578 W d * A i j) = aux_sym_4578 W d * ∑ i, (T.map a).1 i * A i j := by
    simp only [Finset.mul_sum, mul_left_comm]
  simp only [hA, ← hP, ha, dotProduct_mulVec, dotProduct_single_one, mul_assoc, tsum_mul_left, add_mul,
    Finset.sum_add_distrib, ← Finset.mul_sum, h.2.2 c, aux_sym_79, ofReal_one, one_mul, ← hd, aux_sym_10106] at h2
  have h7 := two_pi_I_ne_zero
  rw [h4, h5, ← mul_right_inj' h7, ← mul_div_assoc, mul_left_comm, mul_add, mul_div_cancel₀ _ h7]
  linear_combination h2

end

variable {g : ℕ} {Ω W : Matrix (Fin g) (Fin g) ℂ} {T : AuxNs393 (Fin g)} {κ : ℂ}

theorem AuxNs393.AuxNs4634.matrix_det_eq_lem_84 (h : T.AuxNs4634 Ω W κ) (h_step_54887 : aux_sym_4990 Ω) (hW : aux_sym_4990 W) :
    ∃ B : Matrix (Option (auxDef_8359 g)) (Option (auxDef_8359 g)) ℂ, B.det ^ 4 = κ ^ (8 * (g + 1)) ∧ ∀ c,
      matrixComplexOptionDef_13 Ω c = (κ * ex (sym (aux_decl_185 2 T.aux_sym_8482) (T.map c))) • matrixComplexOptionDef_13 W (T.map c + aux_decl_185 2 T.aux_sym_8482) ᵥ* B := by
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
  | none => simp [vecMul, dotProduct, Fintype.sum_option, aux_eq_lem_4925 h_step_54887.1, aux_eq_lem_4925 hW.1, h.2.2 c, aux_sym_79, mul_assoc]
  | some p =>
    rw [sum_of_option_lem_2, Pi.smul_apply, vecMul, dotProduct, Fintype.sum_option, aux_eq_lem_4925 hW.1]
    refine (hδ _ _ c _ rfl).trans (congrArg₂ (· * ·) rfl (congrArg₂ (· + ·) rfl ?_))
    simp only [sum_of_option_lem_2, hq, Option.elim, of_apply, ← tsum_mul_right, Finset.sum_mul]
    rw [← Summable.tsum_finsetSum fun q _ => ?_]
    · exact tsum_congr fun l => Finset.sum_congr rfl fun q _ => mul_right_comm _ _ _
    · simpa using (norm_prod_of_list_lem hW.2 _ [q.1.1, q.1.2]).of_norm.mul_right (B q p)

end AuxNs4304
