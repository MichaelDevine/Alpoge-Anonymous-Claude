module
public import Proofs.MatrixLinear.AbelianHeightsMvpolyPoly190

@[expose] public section

noncomputable section

namespace Arithmetic2.AbelianHeights

open MvPolynomial

variable {g M : ℕ}

private def mvpolyPolyDef_872 (ι : Type*) (K : Subfield ℂ) : Subring (MvPolynomial ι ℂ) where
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

private lemma coeff_iff_of_mvpoly_poly_lem_20 {ι : Type*} {K : Subfield ℂ} {R : MvPolynomial ι ℂ} :
    R ∈ mvpolyPolyDef_872 ι K ↔ ∀ m, R.coeff m ∈ K :=
  Iff.rfl

private lemma mvpoly_poly_mem_lem_146 {ι : Type*} {K : Subfield ℂ} {a : ℂ} (ha : a ∈ K) :
    (C a : MvPolynomial ι ℂ) ∈ mvpolyPolyDef_872 ι K := by
  classical
  intro m
  rw [coeff_C]
  split_ifs
  · exact ha
  · exact K.zero_mem

private lemma mvpoly_poly_mem_lem_34 {ι : Type*} {K : Subfield ℂ} (i : ι) :
    (X i : MvPolynomial ι ℂ) ∈ mvpolyPolyDef_872 ι K := by
  classical
  intro m
  rw [coeff_X]
  split_ifs
  · exact K.one_mem
  · exact K.zero_mem

private lemma matrix_linear_mem_of_mvpoly_poly_lem_224 {ι : Type*} {K : Subfield ℂ}
    {s : ι → MvPolynomial ι ℂ} (hs : ∀ i, s i ∈ mvpolyPolyDef_872 ι K) {R : MvPolynomial ι ℂ}
    (hR : ∀ m, R.coeff m ∈ K) : aeval s R ∈ mvpolyPolyDef_872 ι K :=
  eval₂_mem (fun m _ => mvpoly_poly_mem_lem_146 (hR m)) hs

private def mvpolyPolyDef_1380 (σ : CoreArithmeticNs3768 g M ≃ CoreArithmeticNs3768 g M)
    (ε : CoreArithmeticNs3768 g M → ℂ) :
    CoreArithmeticNs3768 g M ⊕ CoreArithmeticNs3768 g M →
      MvPolynomial (CoreArithmeticNs3768 g M ⊕ CoreArithmeticNs3768 g M) ℂ :=
  Sum.elim (fun c => C (ε (σ.symm c))⁻¹ * X (Sum.inl (σ.symm c)))
    (fun c => C (ε (σ.symm c))⁻¹ * X (Sum.inr (σ.symm c)))

private lemma matrix_linear_eq_of_mvpoly_poly_lem_318 (σ : CoreArithmeticNs3768 g M ≃ CoreArithmeticNs3768 g M)
    (ε : CoreArithmeticNs3768 g M → ℂ) (hε : ∀ c, ε c ≠ 0)
    (R : MvPolynomial (CoreArithmeticNs3768 g M ⊕ CoreArithmeticNs3768 g M) ℂ) :
    mvpolyPolyDef_406 σ ε (aeval (mvpolyPolyDef_1380 σ ε) R) = R := by
  have h : (mvpolyPolyDef_406 σ ε).comp (aeval (mvpolyPolyDef_1380 σ ε)) = AlgHom.id ℂ _ := by
    rw [comp_aeval]
    ext i : 1
    rcases i with c | c <;>
    · simp only [mvpolyPolyDef_1380, mvpolyPolyDef_406, Sum.elim_inl, Sum.elim_inr, map_mul,
        algHom_C, aeval_X, Equiv.apply_symm_apply, AlgHom.coe_id, id_eq, aeval_X]
      rw [← mul_assoc, algebraMap_eq, ← map_mul, inv_mul_cancel₀ (hε _), map_one, one_mul]
  exact AlgHom.congr_fun h R

private lemma polynomial_rings_ne_zero_lem_116 (k : ℕ) (c : CoreArithmeticNs3768 g M) : IsSumLtPred22 M k c ≠ 0 :=
  Complex.exp_ne_zero _

private lemma matrix_linear_eq_of_mvpoly_poly_lem_602 (φ : ℂ ≃+* ℂ) (σ : CoreArithmeticNs3768 g M ≃ CoreArithmeticNs3768 g M)
    (ε : CoreArithmeticNs3768 g M → ℂ) (τ : Matrix (Fin g) (Fin g) ℂ) (z : Fin g → ℂ)
    (R : MvPolynomial (CoreArithmeticNs3768 g M ⊕ CoreArithmeticNs3768 g M) ℂ) :
    eval (φ ∘ Sum.elim (matrixDef_668 M τ) (fun c => matrixDef_362 M τ z c))
      (aeval (mvpolyPolyDef_1380 σ ε) R) = eval (matrixDef_54 φ σ ε τ z) R := by
  have h : (aeval (φ ∘ Sum.elim (matrixDef_668 M τ) (fun c => matrixDef_362 M τ z c))).comp
      (aeval (mvpolyPolyDef_1380 σ ε)) = aeval (matrixDef_54 φ σ ε τ z) := by
    rw [comp_aeval]
    congr 1
    funext i
    rcases i with c | c <;>
    · simp only [mvpolyPolyDef_1380, matrixDef_54, Sum.elim_inl, Sum.elim_inr, map_mul,
        aeval_C, aeval_X, Function.comp_apply]
      rw [div_eq_mul_inv, mul_comm]
      rfl
  exact AlgHom.congr_fun h R

private lemma matrix_linear_eq_zero_of_mvpoly_poly_lem_36 (hF : IsMatrixLinearLtPred74) (hM : 0 < M)
    (hT : IsMvpolyPolyCoprimeIffPred g M hM) (φ : ℂ ≃+* ℂ) (k : ℕ) (hk : Nat.Coprime k M)
    (hφ : φ (IsPolynomialRingsLtPred52 M 1) = IsPolynomialRingsLtPred52 M k)
    (σ : CoreArithmeticNs3768 g M ≃ CoreArithmeticNs3768 g M) (hσ : ∀ c, σ c = polynomialRingsDef_1190 hM k c)
    (τ : Matrix (Fin g) (Fin g) ℂ) (hτ : Siegel τ) (z : Fin g → ℂ)
    (Q : MvPolynomial (CoreArithmeticNs3768 g M ⊕ CoreArithmeticNs3768 g M) ℂ)
    (hQ : Q ∈ mvpolyPolyIdealDef_52 g M) (h_ne_zero_hyp_738 : ∀ m, Q.coeff m ∈ mvpolyPolyDef_190 M) :
    eval (matrixDef_54 φ σ (IsSumLtPred22 M k) τ z) Q = 0 := by
  set ε := IsSumLtPred22 M k with hε
  set K := mvpolyPolyDef_190 M
  set U := aeval (mvpolyPolyDef_1380 σ ε) Q with hU
  set Q' := U.map (φ.symm : ℂ →+* ℂ) with hQ'
  have coreArithmeticDef_2274 : (φ : ℂ →+* ℂ).comp (φ.symm : ℂ →+* ℂ) = RingHom.id ℂ := by
    ext x
    simp
  have hs : ∀ i, mvpolyPolyDef_1380 σ ε i ∈ mvpolyPolyDef_872 _ K := by
    intro i
    rcases i with c | c <;>
    · refine Subring.mul_mem _ (mvpoly_poly_mem_lem_146 ?_) (mvpoly_poly_mem_lem_34 _)
      exact K.inv_mem ((hF g M hM).2 k _)
  have hUK : U ∈ mvpolyPolyDef_872 _ K := matrix_linear_mem_of_mvpoly_poly_lem_224 hs h_ne_zero_hyp_738
  have h_coeff_mem_hyp_4 : ∀ m, Q'.coeff m ∈ K := by
    intro m
    rw [hQ', coeff_map]
    exact (hF g M hM).1 _ _ (hUK m)
  have h_step_hyp_16948 : mvpolyPolyDef_406 σ ε (Q'.map (φ : ℂ →+* ℂ)) = Q := by
    rw [hQ', map_map, coreArithmeticDef_2274, map_id]
    exact matrix_linear_eq_of_mvpoly_poly_lem_318 σ ε (polynomial_rings_ne_zero_lem_116 k) Q
  have h_mem_hyp_2846 : Q' ∈ mvpolyPolyIdealDef_52 g M := by
    rw [hT φ k hk hφ σ hσ Q' h_coeff_mem_hyp_4, h_step_hyp_16948]
    exact hQ
  have core_arithmetic_eq_lem_15176 : Sum.elim (matrixDef_668 M τ) (fun c => matrixDef_362 M τ z c) ∈ IsMvpolyPolyIdealExistsPred84 g M :=
    ⟨τ, hτ, z, 1, 1, by simp only [one_smul]; rfl⟩
  have h0 : eval (Sum.elim (matrixDef_668 M τ) (fun c => matrixDef_362 M τ z c)) Q' = 0 :=
    (mem_vanishingIdeal_iff.1 h_mem_hyp_2846) _ core_arithmetic_eq_lem_15176
  have h1 : φ (eval (Sum.elim (matrixDef_668 M τ) (fun c => matrixDef_362 M τ z c)) Q') =
      eval (matrixDef_54 φ σ ε τ z) Q := by
    rw [hQ', eval_map, ← RingEquiv.coe_toRingHom, eval₂_comp_left, coreArithmeticDef_2274,
      ← matrix_linear_eq_of_mvpoly_poly_lem_602 φ σ ε τ z Q]
    rfl
  rw [← h1, h0, map_zero]

theorem matrix_linear_eq_lem_6644 : IsMatrixLinearLtPred72 := by
  intro hF g M hM hD hT φ k hk hφ σ hσ τ hτ z P hP
  have h_mem_hyp_2074 := hD hM P hP
  have hle : Submodule.span ℂ {Q : MvPolynomial (CoreArithmeticNs3768 g M ⊕ CoreArithmeticNs3768 g M) ℂ |
      Q ∈ mvpolyPolyIdealDef_52 g M ∧ ∀ m, Q.coeff m ∈ mvpolyPolyDef_190 M} ≤
      LinearMap.ker (aeval (matrixDef_54 φ σ (IsSumLtPred22 M k) τ z)).toLinearMap := by
    rw [Submodule.span_le]
    rintro Q ⟨hQ, h_ne_zero_hyp_738⟩
    exact matrix_linear_eq_zero_of_mvpoly_poly_lem_36 hF hM hT φ k hk hφ σ hσ τ hτ z Q hQ h_ne_zero_hyp_738
  exact hle h_mem_hyp_2074

end Arithmetic2.AbelianHeights
