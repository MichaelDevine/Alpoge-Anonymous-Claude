module
public import Proofs.MvPolynomial.MvpolyMatrixSubmodule14

@[expose] public section

noncomputable section

namespace aux_sym_5167.aux_sym_6953

open MvPolynomial

variable {g M : ℕ}

private def subringComplexDef_8 (ι : Type*) (K : Subfield ℂ) : Subring (MvPolynomial ι ℂ) where
  carrier := {R | ∀ m, R.coeff m ∈ K}
  mul_mem' {a b} ha hb m := by
    classical
    rw [coeff_mul]
    exact K.sum_mem fun p _ => K.mul_mem (ha _) (hb _)
  one_mem' m := by
    classical
    rw [coeff_one]
    split_ifs
    · exact K.one_mem
    · exact K.zero_mem
  add_mem' {a b} ha hb m := by
    simpa using K.add_mem (ha m) (hb m)
  zero_mem' m := by
    simp
  neg_mem' {a} ha m := by
    rw [coeff_neg]
    exact K.neg_mem (ha m)

private lemma coeff_iff_of_complex_lem {ι : Type*} {K : Subfield ℂ} {R : MvPolynomial ι ℂ} :
    R ∈ subringComplexDef_8 ι K ↔ ∀ m, R.coeff m ∈ K :=
  Iff.rfl

private lemma mvpoly_complex_mem_of_subfield_lem_2 {ι : Type*} {K : Subfield ℂ} {a : ℂ} (ha : a ∈ K) :
    (C a : MvPolynomial ι ℂ) ∈ subringComplexDef_8 ι K := by
  classical
  intro m
  rw [coeff_C]
  split_ifs
  · exact ha
  · exact K.zero_mem

private lemma mvpoly_complex_mem_of_subfield_lem {ι : Type*} {K : Subfield ℂ} (i : ι) :
    (X i : MvPolynomial ι ℂ) ∈ subringComplexDef_8 ι K := by
  classical
  intro m
  rw [coeff_X]
  split_ifs
  · exact K.one_mem
  · exact K.zero_mem

private lemma aeval_mem_of_mvpoly_subfield_lem {ι : Type*} {K : Subfield ℂ}
    {s : ι → MvPolynomial ι ℂ} (hs : ∀ i, s i ∈ subringComplexDef_8 ι K) {R : MvPolynomial ι ℂ}
    (hR : ∀ m, R.coeff m ∈ K) : aeval s R ∈ subringComplexDef_8 ι K :=
  eval₂_mem (fun m _ => mvpoly_complex_mem_of_subfield_lem_2 (hR m)) hs

private def mvpolyComplexDef_26 (σ : aux_sym_10374 g M ≃ aux_sym_10374 g M)
    (ε : aux_sym_10374 g M → ℂ) :
    aux_sym_10374 g M ⊕ aux_sym_10374 g M →
      MvPolynomial (aux_sym_10374 g M ⊕ aux_sym_10374 g M) ℂ :=
  Sum.elim (fun c => C (ε (σ.symm c))⁻¹ * X (Sum.inl (σ.symm c)))
    (fun c => C (ε (σ.symm c))⁻¹ * X (Sum.inr (σ.symm c)))

private lemma aeval_eq_of_mvpoly_complex_lem_10 (σ : aux_sym_10374 g M ≃ aux_sym_10374 g M)
    (ε : aux_sym_10374 g M → ℂ) (hε : ∀ c, ε c ≠ 0)
    (R : MvPolynomial (aux_sym_10374 g M ⊕ aux_sym_10374 g M) ℂ) :
    mvpolyAlgHomComplexDef_3 σ ε (aeval (mvpolyComplexDef_26 σ ε) R) = R := by
  have h : (mvpolyAlgHomComplexDef_3 σ ε).comp (aeval (mvpolyComplexDef_26 σ ε)) = AlgHom.id ℂ _ := by
    rw [comp_aeval]
    ext i : 1
    rcases i with c | c <;>
    · simp only [mvpolyComplexDef_26, mvpolyAlgHomComplexDef_3, Sum.elim_inl, Sum.elim_inr, map_mul,
        algHom_C, aeval_X, Equiv.apply_symm_apply, AlgHom.coe_id, id_eq, aeval_X]
      rw [← mul_assoc, algebraMap_eq, ← map_mul, inv_mul_cancel₀ (hε _), map_one, one_mul]
  exact AlgHom.congr_fun h R

private lemma aux_ne_zero_lem_256 (k : ℕ) (c : aux_sym_10374 g M) : complexExpSumDef_5 M k c ≠ 0 :=
  Complex.exp_ne_zero _

private lemma aeval_eval_eq_of_mvpoly_lem_76 (φ : ℂ ≃+* ℂ) (σ : aux_sym_10374 g M ≃ aux_sym_10374 g M)
    (ε : aux_sym_10374 g M → ℂ) (τ : Matrix (Fin g) (Fin g) ℂ) (z : Fin g → ℂ)
    (R : MvPolynomial (aux_sym_10374 g M ⊕ aux_sym_10374 g M) ℂ) :
    eval (φ ∘ Sum.elim (matrixComplexDef_138 M τ) (fun c => aux_sym_3667 M τ z c))
      (aeval (mvpolyComplexDef_26 σ ε) R) = eval (matrixRingHomComplexDef φ σ ε τ z) R := by
  have h : (aeval (φ ∘ Sum.elim (matrixComplexDef_138 M τ) (fun c => aux_sym_3667 M τ z c))).comp
      (aeval (mvpolyComplexDef_26 σ ε)) = aeval (matrixRingHomComplexDef φ σ ε τ z) := by
    rw [comp_aeval]
    congr 1
    funext i
    rcases i with c | c <;>
    · simp only [mvpolyComplexDef_26, matrixRingHomComplexDef, Sum.elim_inl, Sum.elim_inr, map_mul,
        aeval_C, aeval_X, Function.comp_apply]
      rw [div_eq_mul_inv, mul_comm]
      rfl
  exact AlgHom.congr_fun h R

private lemma eval_eq_zero_of_mvpoly_matrix_lem_3 (hF : ringHomComplexDef_72) (hM : 0 < M)
    (hT : mvpolyRingHomCoprimeDef g M hM) (φ : ℂ ≃+* ℂ) (k : ℕ) (hk : Nat.Coprime k M)
    (hφ : φ (complexExpDef_8 M 1) = complexExpDef_8 M k)
    (σ : aux_sym_10374 g M ≃ aux_sym_10374 g M) (hσ : ∀ c, σ c = auxDef_13416 hM k c)
    (τ : Matrix (Fin g) (Fin g) ℂ) (hτ : AuxNs1421 τ) (z : Fin g → ℂ)
    (Q : MvPolynomial (aux_sym_10374 g M ⊕ aux_sym_10374 g M) ℂ)
    (hQ : Q ∈ mvpolyIdealComplexDef_17 g M) (h_step_21179 : ∀ m, Q.coeff m ∈ subfieldComplexDef M) :
    eval (matrixRingHomComplexDef φ σ (complexExpSumDef_5 M k) τ z) Q = 0 := by
  set ε := complexExpSumDef_5 M k with hε
  set K := subfieldComplexDef M
  set U := aeval (mvpolyComplexDef_26 σ ε) Q with hU
  set Q' := U.map (φ.symm : ℂ →+* ℂ) with hQ'
  have aux_sym_8526 : (φ : ℂ →+* ℂ).comp (φ.symm : ℂ →+* ℂ) = RingHom.id ℂ := by
    ext x
    simp
  have hs : ∀ i, mvpolyComplexDef_26 σ ε i ∈ subringComplexDef_8 _ K := by
    intro i
    rcases i with c | c <;>
    · refine Subring.mul_mem _ (mvpoly_complex_mem_of_subfield_lem_2 ?_) (mvpoly_complex_mem_of_subfield_lem _)
      exact K.inv_mem ((hF g M hM).2 k _)
  have hUK : U ∈ subringComplexDef_8 _ K := aeval_mem_of_mvpoly_subfield_lem hs h_step_21179
  have h_step_17021 : ∀ m, Q'.coeff m ∈ K := by
    intro m
    rw [hQ', coeff_map]
    exact (hF g M hM).1 _ _ (hUK m)
  have h_step_14939 : mvpolyAlgHomComplexDef_3 σ ε (Q'.map (φ : ℂ →+* ℂ)) = Q := by
    rw [hQ', map_map, aux_sym_8526, map_id]
    exact aeval_eq_of_mvpoly_complex_lem_10 σ ε (aux_ne_zero_lem_256 k) Q
  have h_step_36875 : Q' ∈ mvpolyIdealComplexDef_17 g M := by
    rw [hT φ k hk hφ σ hσ Q' h_step_17021, h_step_14939]
    exact hQ
  have aux_sym_6589 : Sum.elim (matrixComplexDef_138 M τ) (fun c => aux_sym_3667 M τ z c) ∈ matrixComplexDef_86 g M :=
    ⟨τ, hτ, z, 1, 1, by simp only [one_smul]; rfl⟩
  have h0 : eval (Sum.elim (matrixComplexDef_138 M τ) (fun c => aux_sym_3667 M τ z c)) Q' = 0 :=
    (mem_vanishingIdeal_iff.1 h_step_36875) _ aux_sym_6589
  have h1 : φ (eval (Sum.elim (matrixComplexDef_138 M τ) (fun c => aux_sym_3667 M τ z c)) Q') =
      eval (matrixRingHomComplexDef φ σ ε τ z) Q := by
    rw [hQ', eval_map, ← RingEquiv.coe_toRingHom, eval₂_comp_left, aux_sym_8526,
      ← aeval_eval_eq_of_mvpoly_lem_76 φ σ ε τ z Q]
    rfl
  rw [← h1, h0, map_zero]

theorem aux_lem_15627 : auxDef_13873 := by
  intro hF g M hM hD hT φ k hk hφ σ hσ τ hτ z P hP
  have h_step_26873 := hD hM P hP
  have hle : Submodule.span ℂ {Q : MvPolynomial (aux_sym_10374 g M ⊕ aux_sym_10374 g M) ℂ |
      Q ∈ mvpolyIdealComplexDef_17 g M ∧ ∀ m, Q.coeff m ∈ subfieldComplexDef M} ≤
      LinearMap.ker (aeval (matrixRingHomComplexDef φ σ (complexExpSumDef_5 M k) τ z)).toLinearMap := by
    rw [Submodule.span_le]
    rintro Q ⟨hQ, h_step_21179⟩
    exact eval_eq_zero_of_mvpoly_matrix_lem_3 hF hM hT φ k hk hφ σ hσ τ hτ z Q hQ h_step_21179
  exact hle h_step_26873

end aux_sym_5167.aux_sym_6953
