module
public import Proofs.ArtinGalois.ArtinGaloisNs3096PrimePrime

@[expose] public section

noncomputable section
namespace Arithmetic2.V.ArtinGaloisNs3096
open MvPolynomial

theorem deriv_sum_eq_of_mvpoly_poly_lem_16 {K : Type} [Field K] [CharZero K] {E : IntermediateField ℚ K} {τ : Type} [Fintype τ]
    (D : Derivation ℚ K K) (hD : ∀ y ∈ E, D y = 0) (x : τ → K) (P : MvPolynomial τ E) :
    D (aeval x P) = ∑ j, aeval x (pderiv j P) * D (x j) := by
  induction P using MvPolynomial.induction_on with
  | C a => simp [hD _ a.2]
  | add p q hp hq => simp [hp, hq, add_mul, Finset.sum_add_distrib]
  | mul_X p i hp =>
    have aux : ∑ j, D (x j) * aeval x (pderiv j (X i : MvPolynomial τ E)) = D (x i) := by
      classical
      rw [Finset.sum_eq_single i]
      · simp [pderiv_X]
      · intro j _ hj
        simp [pderiv_X, Pi.single_apply, Ne.symm hj]
      · simp
    have e : ∀ j, D (x j) * ((aeval x) p * (aeval x) ((pderiv j) (X i)) + x i * (aeval x) ((pderiv j) p)) =
        aeval x p * (D (x j) * aeval x (pderiv j (X i : MvPolynomial τ E))) + x i * (D (x j) * aeval x (pderiv j p)) := fun j => by
      ring
    simp [Derivation.leibniz, hp, pderiv_X, Pi.single_apply, add_mul, Finset.sum_add_distrib, Finset.mul_sum,
      mul_comm, mul_left_comm, mul_assoc]
    simp only [e, Finset.sum_add_distrib, ← Finset.mul_sum, aux]
    ring

private theorem matrix_linear_ne_zero_lem_130 {K : Type} [Field K] [CharZero K] {s : ℕ} (D : Fin s → Derivation ℚ K K)
    {u : Fin s → K} (hu : abelianHeightsDef_608 D u ≠ 0) (i : Fin s) : u i ≠ 0 := by
  intro h0
  apply hu
  exact Matrix.det_eq_zero_of_column_eq_zero i fun a => by simp [h0]

theorem artin_galois_eq_zero_of_sum_lem_36 {K : Type} [Field K] [CharZero K] {s : ℕ} (D : Fin s → Derivation ℚ K K)
    (η η' : Fin s → K) (i₀ : Fin s) (hη : abelianHeightsDef_608 D η ≠ 0) (val_fld_128 : abelianHeightsDef_608 D η' ≠ 0) (heq : ∀ i ≠ i₀, η' i = η i)
    (g : Option (Fin s) → K) (hg : ∀ a, ∑ j, g j * D a ((fun o : Option (Fin s) => o.elim (η' i₀) η) j) = 0) :
    abelianHeightsDef_608 D η' * η' i₀ * g none = -(abelianHeightsDef_608 D η * η i₀ * g (some i₀)) ∧ (g none = 0 → ∀ j, g j = 0) := by
  have h_lt_hyp_1032 := matrix_linear_ne_zero_lem_130 D hη
  have h_lt_hyp_1718 := matrix_linear_ne_zero_lem_130 D val_fld_128 i₀
  set N : Matrix (Fin s) (Fin s) K := Matrix.of fun a i => D a (η i) / η i with hN
  set v : Fin s → K := fun a => D a (η' i₀) / η' i₀ with core_arithmetic_eq_lem_15176
  set h : Fin s → K := fun i => g (some i) * η i with hh
  have hmul : N.mulVec h = (-(g none * η' i₀)) • v := by
    funext a
    have := hg a
    rw [Fintype.sum_option] at this
    simp only [Option.elim] at this
    simp only [Matrix.mulVec, dotProduct, hN, hh, core_arithmetic_eq_lem_15176, Matrix.of_apply, Pi.smul_apply, smul_eq_mul]
    have e1 : ∀ i, D a (η i) / η i * (g (some i) * η i) = g (some i) * D a (η i) := fun i => by
      field_simp [h_lt_hyp_1032 i]
    have e2 : g none * D a (η' i₀) = g none * η' i₀ * (D a (η' i₀) / η' i₀) := by
      field_simp [h_lt_hyp_1718]
    simp only [e1]
    linear_combination this - e2
  have hcol : (Matrix.of fun a i => D a (η' i) / η' i) = N.updateCol i₀ v := by
    ext a i
    by_cases hi : i = i₀
    · subst hi; simp [hN, core_arithmetic_eq_lem_15176]
    · simp [hN, Matrix.updateCol_apply, hi, heq i hi]
  have h_det_hyp_40 : N.det = abelianHeightsDef_608 D η := rfl
  have hdet' : (N.updateCol i₀ v).det = abelianHeightsDef_608 D η' := by rw [← hcol]; rfl
  have h_step_hyp_41694 : (N.updateCol i₀ (N.mulVec h)).det = N.det * h i₀ := by
    rw [← Matrix.cramer_apply, Matrix.cramer_eq_adjugate_mulVec, Matrix.mulVec_mulVec, Matrix.adjugate_mul]
    simp [Matrix.smul_mulVec]
  rw [hmul, Matrix.det_updateCol_smul, hdet', h_det_hyp_40] at h_step_hyp_41694
  have hhi : h i₀ = g (some i₀) * η i₀ := rfl
  rw [hhi] at h_step_hyp_41694
  refine ⟨by linear_combination -h_step_hyp_41694, fun h0 j => ?_⟩
  have hz : N.mulVec h = 0 := by rw [hmul, h0]; simp
  have hz' := Matrix.eq_zero_of_mulVec_eq_zero (by rw [h_det_hyp_40]; exact hη) hz
  cases j with
  | none => exact h0
  | some i =>
    have := congrFun hz' i
    simp only [hh, Pi.zero_apply] at this
    exact (mul_eq_zero.mp this).resolve_right (h_lt_hyp_1032 i)

theorem artin_galois_eq_lem_3778 : IsArtinGaloisEqPred1466 := by
  intro hsep hint X γ c hκ η η' i₀ hη val_fld_128 heq
  have h_lin_indep_not_hyp : ¬ AlgebraicIndependent X.κ (fun o : Option (Fin X.s) => o.elim (η' i₀) η) := by
    intro hind
    have h1 := hind.lift_cardinalMk_le_trdeg
    have h2 := X.basis.lift_cardinalMk_eq_trdeg
    simp only [Cardinal.lift_id, Cardinal.mk_fintype, Fintype.card_option, Fintype.card_fin] at h1 h2
    rw [← h2] at h1
    norm_cast at h1
    omega
  rw [hκ] at h_lin_indep_not_hyp
  obtain ⟨P, hP0, j, hj⟩ := hsep _ X.K (Option (Fin X.s)) _ h_lin_indep_not_hyp
  obtain ⟨q, P', hq, hP'⟩ := hint X.K γ (Option (Fin X.s)) c P
  have hD : ∀ a, ∀ y ∈ IntermediateField.adjoin ℚ (Set.range c), X.D a y = 0 := fun a y hy =>
    X.vertical a y (hκ ▸ hy)
  have chain : ∀ a, ∑ j, aeval (fun o : Option (Fin X.s) => o.elim (η' i₀) η) (pderiv j P) *
      X.D a ((fun o : Option (Fin X.s) => o.elim (η' i₀) η) j) = 0 := fun a => by
    rw [← deriv_sum_eq_of_mvpoly_poly_lem_16 (X.D a) (hD a), hP0, map_zero]
  obtain ⟨coreArithmeticDef_2274, witt_subspace_eq_zero_lem_174⟩ := artin_galois_eq_zero_of_sum_lem_36 X.D η η' i₀ hη val_fld_128 heq _ chain
  have hx := hP' (fun o : Option (Fin X.s) => o.elim (η' i₀) η)
  have hnone : aeval (fun o : Option (Fin X.s) => o.elim (η' i₀) η) (pderiv none P) ≠ 0 :=
    fun h0 => hj (witt_subspace_eq_zero_lem_174 h0 j)
  have hsome : aeval (fun o : Option (Fin X.s) => o.elim (η' i₀) η) (pderiv (some i₀) P) ≠ 0 := by
    intro h0
    rw [h0, mul_zero, neg_zero] at coreArithmeticDef_2274
    exact hnone ((mul_eq_zero.mp coreArithmeticDef_2274).resolve_left
      (mul_ne_zero val_fld_128 (matrix_linear_ne_zero_lem_130 X.D val_fld_128 i₀)))
  refine ⟨P', ?_, ?_, ?_, ?_⟩
  · rw [hx.1, hP0, mul_zero]
  · rw [hx.2]; exact mul_ne_zero hq hnone
  · rw [hx.2]; exact mul_ne_zero hq hsome
  · rw [hx.2, hx.2]; linear_combination q * coreArithmeticDef_2274

end Arithmetic2.V.ArtinGaloisNs3096
