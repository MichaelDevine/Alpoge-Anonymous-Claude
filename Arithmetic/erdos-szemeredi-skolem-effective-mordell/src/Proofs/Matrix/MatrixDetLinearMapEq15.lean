import Proofs.Matrix.MatrixDetLinearMapDefs
import Proofs.Matrix.MatrixComplexDeriv13
import Proofs.Matrix.MatrixSubmoduleLinearMapEq9

namespace AuxNs4304

open AuxNs2092.K Matrix Complex

variable {ν : Type} [Fintype ν] [DecidableEq ν] {Ω W : Matrix ν ν ℂ} {T : AuxNs393 ν} {κ : ℂ}

omit [DecidableEq ν] in
theorem norm_eq_lem_93 (t : ℝ) : ‖ex t‖ = 1 := by simp [norm_exp_eq_of_complex_lem_12]

theorem AuxNs393.AuxNs4634.aux_lem_30529 (h : T.AuxNs4634 Ω W κ) (c a : V ν) : aux_sym_79 1 c (aux_sym_4578 Ω) a =
    κ * ex (sym (aux_decl_185 2 T.aux_sym_8482) (T.map c)) * aux_sym_79 1 (T.map c + aux_decl_185 2 T.aux_sym_8482) (aux_sym_4578 W) (T.map a) := by
  rw [aux_sym_79, h.2.2, aux_sym_79, aux_sym_79, map_add, add_assoc, ← T.sym_map, aux_sym_6445.aux_eq_lem_12285, aux_sym_6445.aux_eq_lem_11325]
  simp only [ofReal_one, one_mul, ofReal_add, aux_sym_6445.aux_lem_32162]
  ring

theorem det_option_eq_of_matrix_lem_2 (A : Matrix ν ν ℂ) :
    (of fun j k : Option ν => j.elim (k.elim 1 fun _ => 0) fun j => k.elim 0 (A j)).det = A.det := by
  rw [← det_reindex_self (Equiv.optionEquivSumPUnit.{0} ν)]
  convert det_fromBlocks_zero₂₁ A (0 : Matrix ν PUnit.{1} ℂ) 1 using 2
  · ext (i | i) (j | j) <;> simp
  · simp

theorem AuxNs393.AuxNs4634.complex_lem_8 (h : T.AuxNs4634 Ω W κ) (h_step_54887 : aux_sym_4990 Ω) (hW : aux_sym_4990 W) :
    ∃ B : Matrix (Option ν) (Option ν) ℂ, B.det ^ 4 = κ ^ 8 ∧ ∀ c,
      aux_sym_3864 Ω c = (κ * ex (sym (aux_decl_185 2 T.aux_sym_8482) (T.map c))) • aux_sym_3864 W (T.map c + aux_decl_185 2 T.aux_sym_8482) ᵥ* B := by
  obtain ⟨A, hA, hper⟩ := h.2.1
  refine ⟨_, by rw [det_option_eq_of_matrix_lem_2 A, hA], fun c => funext fun j => ?_⟩
  cases j with
  | none =>
    have := h.aux_lem_30529 c 0
    simp only [aux_sym_79, map_zero, zero_add, sym, Prod.fst_zero, Prod.snd_zero, dotProduct_zero, sub_zero,
      ofReal_zero, mul_zero, aux_sym_6445.aux_eq_lem_5043, one_mul] at this
    simp [vecMul, dotProduct, Fintype.sum_option, aux_eq_lem_12187 h_step_54887.1, aux_eq_lem_12187 hW.1, this, sym]
  | some j =>
    obtain ⟨P, hP⟩ := h_step_54887.aux_lem_29120
    obtain ⟨a, ha⟩ := P.surjective (Pi.single j 1)
    have h1 := deriv_lem_40 h_step_54887 c a
    have h2 := (deriv_lem_40 hW (T.map c + aux_decl_185 2 T.aux_sym_8482) (T.map a)).const_mul
      (κ * ex (sym (aux_decl_185 2 T.aux_sym_8482) (T.map c)))
    simp only [h.aux_lem_30529 c, map_smul] at h1
    have h3 := h1.unique h2
    rw [hper, ← hP, ha, dotProduct_single_one, mul_left_comm, mul_right_inj' two_pi_I_ne_zero] at h3
    simp [h3, vecMul, dotProduct, Fintype.sum_option]

theorem AuxNs393.aux_lem_16621 (T : AuxNs393 ν) :
    ∃ γ : AuxNs4456 ν, ∀ Ω W κ, aux_sym_4990 Ω → aux_sym_4990 W → T.AuxNs4634 Ω W κ → γ.aux_sym_9908 Ω W := by
  have key : ∀ (n : ℕ) l, ∃ l', T.map (aux_decl_185 n l) = aux_decl_185 n l' := fun n l =>
    (T.fld_401 l).imp fun l' e => by rw [aux_decl_185, aux_decl_185, map_smul, e]
  refine ⟨⟨T.map.toEquiv.trans (Equiv.addRight (aux_decl_185 2 T.aux_sym_8482)),
    fun a => ex (sym (aux_decl_185 2 T.aux_sym_8482) (T.map a)), fun n a a' => ?_, ⟨T.aux_sym_8482, by simp⟩,
    fun a => norm_eq_lem_93 _, fun M l _ => ?_⟩, fun Ω W κ h_step_54887 hW h => ⟨κ, h.1, fun a => ?_, fun A => ?_⟩⟩
  · simp only [AuxNs56, Equiv.trans_apply, LinearEquiv.coe_toEquiv, Equiv.coe_addRight,
      add_sub_add_right_eq_sub, ← map_sub]
    refine ⟨fun ⟨l, e⟩ => (T.fld_43 l).imp fun l' e' => ?_, fun ⟨l, e⟩ => e ▸ key n l⟩
    rw [← T.map.symm_apply_apply (a - a'), e, aux_decl_185, aux_decl_185, map_smul, e']
  · rcases eq_or_ne M 0 with rfl | hM
    · simp
    obtain ⟨l', e⟩ := key M l
    have M0 : (M : ℂ) ≠ 0 := Nat.cast_ne_zero.2 hM
    rw [e, aux_decl_185, aux_decl_185, aux_sym_6445.aux_eq_lem_6377, aux_sym_6445.aux_eq_lem_9227, aux_sym_6445.aux_eq_lem_5543, ex, ← exp_nat_mul,
      ← exp_int_mul_two_pi_mul_I (T.aux_sym_8482.1 ⬝ᵥ l'.2 - T.aux_sym_8482.2 ⬝ᵥ l'.1)]
    generalize T.aux_sym_8482.1 ⬝ᵥ l'.2 - T.aux_sym_8482.2 ⬝ᵥ l'.1 = k
    congr 1
    push_cast
    field_simp
    ring
  · simp [h.2.2 a, aux_sym_79, mul_assoc]
  · obtain ⟨B, hB, hj⟩ := h.complex_lem_8 h_step_54887 hW
    have e : (of fun i j => aux_sym_3864 Ω (A i) j) = of (fun i j => (κ * ex (sym (aux_decl_185 2 T.aux_sym_8482) (T.map (A i)))) *
        ((of fun i j => aux_sym_3864 W (T.map (A i) + aux_decl_185 2 T.aux_sym_8482) j) * B) i j) := by
      ext i j
      rw [of_apply, hj]
      rfl
    rw [aux_decl_280, e, det_mul_column, det_mul, Finset.prod_mul_distrib, Finset.prod_const, Finset.card_univ,
      Fintype.card_option, mul_pow, mul_pow _ B.det, hB, aux_decl_280]
    simp only [Equiv.trans_apply, LinearEquiv.coe_toEquiv, Equiv.coe_addRight]
    ring

theorem AuxNs393.AuxNs4634.aux_lem_26260 (h : T.AuxNs4634 Ω W κ) (c : V ν) : ∃ a, ‖aux_sym_4578 Ω a‖ = ‖κ‖ * ‖aux_sym_4578 W c‖ := by
  refine ⟨T.map.symm (c - aux_decl_185 2 T.aux_sym_8482), ?_⟩
  rw [h.2.2, aux_sym_79, T.map.apply_symm_apply, sub_add_cancel, norm_mul, norm_mul, ofReal_one, one_mul,
    norm_eq_lem_93, one_mul]

end AuxNs4304
