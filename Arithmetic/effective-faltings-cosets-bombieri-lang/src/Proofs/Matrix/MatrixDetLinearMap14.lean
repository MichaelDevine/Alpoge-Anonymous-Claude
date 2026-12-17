import Proofs.Matrix.MatrixLinearMapComplexNeZero2
import Proofs.Matrix.MatrixDetComplexEq36

section

open aux_sym_4781.AuxNs5210
namespace AuxNs4304

open Matrix Complex

variable {ν : Type} [Fintype ν] [DecidableEq ν] {Ω W : Matrix ν ν ℂ} {T : AuxNs393 ν} {κ : ℂ}

theorem AuxNs393.AuxNs4634.aux_lem_13575 (h : T.AuxNs4634 Ω W κ) (c a : auxDef_5114 ν) :
    aux_decl_655 1 c (matrixComplexDef_110 Ω) a =
    κ * complexExpDef_7 (auxDef_850 (aux_decl_185 2 T.aux_sym_8482) (T.map c)) * aux_decl_655 1
      (T.map c + aux_decl_185 2 T.aux_sym_8482) (matrixComplexDef_110 W) (T.map a) := by
  rw [aux_decl_655, h.2.2, aux_decl_655, aux_decl_655, map_add, add_assoc, ← T.sym_map,
    aux_eq_lem_10640, aux_eq_lem_11614]
  simp only [ofReal_one, one_mul, ofReal_add, eq_of_complex_lem_1045]
  ring

theorem det_option_eq_of_matrix_lem_2 (A : Matrix ν ν ℂ) :
    (of fun j k : Option ν => j.elim (k.elim 1 fun _ => 0) fun j =>
      k.elim 0 (A j)).det = A.det := by
  rw [← det_reindex_self (Equiv.optionEquivSumPUnit.{0} ν)]
  convert det_fromBlocks_zero₂₁ A (0 : Matrix ν PUnit.{1} ℂ) 1 using 2
  · ext (i | i) (j | j) <;> simp
  · simp

theorem AuxNs393.AuxNs4634.matrix_det_eq_lem_40 (h : T.AuxNs4634 Ω W κ) (h_step_54887 : AuxNs628 Ω)
    (hW : AuxNs628 W) :
    ∃ B : Matrix (Option ν) (Option ν) ℂ, B.det ^ 4 = κ ^ 8 ∧ ∀ c,
      matrixComplexOptionDef_12 Ω c = (κ * complexExpDef_7 (auxDef_850 (aux_decl_185 2 T.aux_sym_8482) (T.map c))) • matrixComplexOptionDef_12 W
        (T.map c + aux_decl_185 2 T.aux_sym_8482) ᵥ* B := by
  obtain ⟨A, hA, hper⟩ := h.2.1
  refine ⟨_, by rw [det_option_eq_of_matrix_lem_2 A, hA], fun c => funext fun j => ?_⟩
  cases j with
  | none =>
    have := h.aux_lem_13575 c 0
    simp only [aux_decl_655, map_zero, zero_add, auxDef_850, Prod.fst_zero, Prod.snd_zero,
      dotProduct_zero, sub_zero,
      ofReal_zero, mul_zero, aux_eq_lem_15405, one_mul] at this
    simp [vecMul, dotProduct, Fintype.sum_option, aux_eq_lem_12859 h_step_54887.1, aux_eq_lem_12859 hW.1, this,
      auxDef_850]
  | some j =>
    obtain ⟨P, hP⟩ := h_step_54887.complex_eq_lem_496
    obtain ⟨a, ha⟩ := P.surjective (Pi.single j 1)
    have h1 := deriv_lem_2 h_step_54887 c a
    have h2 := (deriv_lem_2 hW (T.map c + aux_decl_185 2 T.aux_sym_8482) (T.map a)).const_mul
      (κ * complexExpDef_7 (auxDef_850 (aux_decl_185 2 T.aux_sym_8482) (T.map c)))
    simp only [h.aux_lem_13575 c, map_smul] at h1
    have h3 := h1.unique h2
    rw [hper, ← hP, ha, dotProduct_single_one, mul_left_comm, mul_right_inj' two_pi_I_ne_zero] at h3
    simp [h3, vecMul, dotProduct, Fintype.sum_option]

theorem AuxNs393.aux_lem_16621 (T : AuxNs393 ν) :
    ∃ γ : AuxNs4456 ν, ∀ Ω W κ, AuxNs628 Ω → AuxNs628 W → T.AuxNs4634 Ω W κ →
      γ.aux_sym_9908 Ω W := by
  have key : ∀ (n : ℕ) l, ∃ l', T.map (aux_decl_185 n l) = aux_decl_185 n l' := fun n l =>
    (T.fld_401 l).imp fun l' e => by rw [aux_decl_185, aux_decl_185, map_smul, e]
  refine ⟨⟨T.map.toEquiv.trans (Equiv.addRight (aux_decl_185 2 T.aux_sym_8482)),
    fun a => complexExpDef_7 (auxDef_850 (aux_decl_185 2 T.aux_sym_8482) (T.map a)), fun n a a' => ?_, ⟨T.aux_sym_8482, by
      simp⟩,
    fun a => norm_eq_lem_106 _, fun M l _ => ?_⟩, fun Ω W κ h_step_54887 hW h => ⟨κ, h.1, fun a => ?_,
      fun A => ?_⟩⟩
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
  · simp [h.2.2 a, aux_decl_655, mul_assoc]
  · obtain ⟨B, hB, hj⟩ := h.matrix_det_eq_lem_40 h_step_54887 hW
    have e : (of fun i j => matrixComplexOptionDef_12 Ω (A i) j) = of (fun i j =>
      (κ * complexExpDef_7 (auxDef_850 (aux_decl_185 2 T.aux_sym_8482) (T.map (A i)))) *
        ((of fun i j => matrixComplexOptionDef_12 W (T.map (A i) + aux_decl_185 2 T.aux_sym_8482) j) * B) i j) := by
      ext i j
      rw [of_apply, hj]
      rfl
    rw [aux_decl_280, e, det_mul_column, det_mul, Finset.prod_mul_distrib, Finset.prod_const,
      Finset.card_univ,
      Fintype.card_option, mul_pow, mul_pow _ B.det, hB, aux_decl_280]
    simp only [Equiv.trans_apply, LinearEquiv.coe_toEquiv, Equiv.coe_addRight]
    ring

theorem AuxNs393.AuxNs4634.aux_lem_26260 (h : T.AuxNs4634 Ω W κ) (c : auxDef_5114 ν) :
    ∃ a, ‖matrixComplexDef_110 Ω a‖ = ‖κ‖ * ‖matrixComplexDef_110 W c‖ := by
  refine ⟨T.map.symm (c - aux_decl_185 2 T.aux_sym_8482), ?_⟩
  rw [h.2.2, aux_decl_655, T.map.apply_symm_apply, sub_add_cancel, norm_mul, norm_mul, ofReal_one,
    one_mul,
    norm_eq_lem_106, one_mul]

end AuxNs4304

end

section

open aux_sym_4781.AuxNs5210
namespace AuxNs4304

open Matrix Complex

variable {ν : Type} [Fintype ν] [DecidableEq ν] {Ω W : Matrix ν ν ℂ}

theorem AuxNs57.aux_sym_5808 (s : AuxNs57 Ω W) (h : AuxNs628 Ω) : AuxNs628 W := by
  cases s with
  | translate S hS => exact of_matrix_lem_150 h hS
  | rotate U hU => exact of_matrix_det_lem_65 h hU
  | invert i => exact aux_lem_24135 h i

theorem norm_eq_of_matrix_lem (h : AuxNs628 Ω) (S : Matrix ν ν ℤ) (hS : S.IsSymm)
    (c : auxDef_5114 ν) :
    ∃ a, ‖matrixComplexDef_110 (Ω + S.map (↑)) c‖ = ‖matrixComplexDef_110 Ω a‖ := by
  obtain ⟨T, hT⟩ := matrix_complex_exists_lem_6 hS
  obtain ⟨a, ha⟩ := (hT Ω h).aux_lem_26260 c
  exact ⟨a, by simp [ha]⟩

theorem norm_eq_of_matrix_det_lem_2 (h : AuxNs628 Ω) (U : Matrix ν ν ℤ) (hU : IsUnit U.det)
    (c : auxDef_5114 ν) :
    ∃ a, ‖matrixComplexDef_110 ((U.map (↑))ᵀ * Ω * U.map (↑)) c‖ = ‖matrixComplexDef_110 Ω a‖ := by
  obtain ⟨T, hT⟩ := matrix_complex_exists_of_det_lem hU
  obtain ⟨a, ha⟩ := (hT Ω h).aux_lem_26260 c
  exact ⟨a, by simp [ha]⟩

theorem norm_eq_lem_16 (h : AuxNs628 Ω) (i : ν) (c : auxDef_5114 ν) :
    ∃ a, ‖matrixComplexDef_110 (matrixComplexDef_99 i Ω) c‖ ^ 2 = ‖Ω i i‖ * ‖matrixComplexDef_110 Ω a‖ ^ 2 := by
  obtain ⟨a, ha⟩ := (complex_lem_171 h i).aux_lem_26260 c
  have h0 : Ω i i ≠ 0 := fun e => by simpa [e] using aux_lt_lem_291 h i
  have h1 : ‖(-I * Ω i i) ^ (1 / 2 : ℂ)‖ ^ 2 = ‖Ω i i‖ := by
    rw [← norm_pow, one_div, cpow_ofNat_inv_pow]
    simp
  refine ⟨a, ?_⟩
  rw [ha, mul_pow, norm_div, div_pow, h1, norm_one, one_pow, ← mul_assoc,
    mul_one_div_cancel (norm_ne_zero_iff.2 h0),
    one_mul]

end AuxNs4304

end

section

open aux_sym_4781.AuxNs5210
namespace AuxNs4304

open Matrix Complex

variable {ν : Type} [Fintype ν] [DecidableEq ν] {Ω W : Matrix ν ν ℂ}

theorem exists_of_matrix_complex_lem_15 (T : AuxNs393 ν) {f : Matrix ν ν ℂ → Matrix ν ν ℂ} (h₁ : ∀ Z,
    AuxNs628 Z → AuxNs628 (f Z))
    (h₂ : ∀ Z, AuxNs628 Z → ∃ Y, AuxNs628 Y ∧ f Y = Z) (h₃ : ∀ Z, AuxNs628 Z →
      ∃ κ, T.AuxNs4634 Z (f Z) κ) (h : AuxNs628 Ω) :
    ∃ γ : AuxNs4456 ν, γ.AuxNs90 ∧ γ.aux_sym_9908 Ω (f Ω) := by
  obtain ⟨γ, hγ⟩ := T.aux_lem_16621
  have k : ∀ Z, AuxNs628 Z → γ.aux_sym_9908 Z (f Z) :=
    fun Z aux_sym_5944 => (h₃ Z aux_sym_5944).elim fun κ => hγ _ _ κ aux_sym_5944 (h₁ Z aux_sym_5944)
  refine ⟨γ, ⟨fun Z aux_sym_5944 => ⟨_, h₁ Z aux_sym_5944, k Z aux_sym_5944⟩, fun Z aux_sym_5944 => ?_⟩, k Ω h⟩
  obtain ⟨Y, hY, rfl⟩ := h₂ Z aux_sym_5944
  exact ⟨Y, hY, k Y hY⟩

theorem AuxNs57.aux_lem_16621 (s : AuxNs57 Ω W) (h : AuxNs628 Ω) :
    ∃ γ : AuxNs4456 ν, γ.AuxNs90 ∧ γ.aux_sym_9908 Ω W := by
  cases s with
  | translate S hS =>
    obtain ⟨T, hT⟩ := matrix_complex_exists_lem_6 hS
    have := exists_of_matrix_complex_lem_15 T (f := fun Z => Z + S.map (Int.cast : ℤ → ℂ)) (fun _ k =>
      of_matrix_lem_150 k hS)
      (fun _ k => matrix_complex_eq_lem_41 k hS) (fun Z k => ⟨_, hT Z k⟩) h
    exact this
  | rotate U hU =>
    obtain ⟨T, hT⟩ := matrix_complex_exists_of_det_lem hU
    have := exists_of_matrix_complex_lem_15 T (f := fun Z =>
      (U.map (Int.cast : ℤ → ℂ))ᵀ * Z * U.map (Int.cast : ℤ → ℂ))
      (fun _ k => of_matrix_det_lem_65 k hU) (fun _ k => matrix_complex_eq_of_det_lem k hU) (fun Z k => ⟨_, hT Z k⟩) h
    exact this
  | invert i =>
    exact exists_of_matrix_complex_lem_15 _ (fun _ k => aux_lem_24135 k i)
      (fun _ k => aux_eq_lem_11573 k i) (fun Z k => ⟨_, complex_lem_171 k i⟩) h

theorem aux_lem_30932 (c : Relation.ReflTransGen AuxNs57 Ω W) (h : AuxNs628 Ω) :
    AuxNs628 W := by
  induction c with
  | refl => exact h
  | tail _ s ih => exact s.aux_sym_5808 ih

theorem aux_lem_17252 : matrixComplexDef_11 := by
  intro g Ω W h c
  induction c with
  | refl =>
    obtain ⟨γ, hγ⟩ := AuxNs4456.aux_lem_9833 (ν := Fin g)
    exact ⟨γ, ⟨fun Z k => ⟨Z, k, hγ Z⟩, fun Z k => ⟨Z, k, hγ Z⟩⟩, hγ Ω⟩
  | tail c s ih =>
    obtain ⟨γ, γ₁, γ₂⟩ := ih
    obtain ⟨δ, δ₁, δ₂⟩ := s.aux_lem_16621 (aux_lem_30932 c h)
    obtain ⟨ε, hε⟩ := γ.aux_exists_lem_533 δ
    refine ⟨ε, ⟨fun X hX => ?_, fun Z aux_sym_5944 => ?_⟩, hε _ _ _ γ₂ δ₂⟩
    · obtain ⟨Y, hY, k⟩ := γ₁.1 X hX
      obtain ⟨Z, aux_sym_5944, k'⟩ := δ₁.1 Y hY
      exact ⟨Z, aux_sym_5944, hε _ _ _ k k'⟩
    · obtain ⟨Y, hY, k'⟩ := δ₁.2 Z aux_sym_5944
      obtain ⟨X, hX, k⟩ := γ₁.2 Y hY
      exact ⟨X, hX, hε _ _ _ k k'⟩

theorem aux_lem_27458 : matrixComplexDef_175 := fun _ _ h a =>
  ⟨aux_eq_lem_12859 h.1 a, fun m j => by rw [eq_of_option_lem_77, add_comm]⟩

theorem aux_lem_12432 : matrixComplexDef_169 := by
  intro g Ω h q
  obtain ⟨b, hb⟩ :=
    Function.ne_iff.1 (h.aux_ne_zero_lem_59 (m := 2) even_two two_ne_zero ((2 : ℝ)⁻¹ • q))
  refine ⟨q + auxDef_9866 b, ⟨(fun i => (b.1 i : ℕ), fun i => (b.2 i : ℕ)), ?_⟩, fun e =>
    hb ?_⟩
  · ext i <;> simp [auxDef_9866, aux_decl_185, aux_sym_1429, div_eq_inv_mul]
  · simp [auxDef_6720, aux_decl_655, smul_smul, e]

end AuxNs4304

end
