import Proofs.PolynomialRings.PolynomialRingsNs754PolyNeZero

noncomputable section

namespace Arithmetic2.SearchHeights.PolynomialRingsNs754

open MvPolynomial V.SchemeSetting V.EffectiveForm Module AbcStatement

variable {c : ArtinGaloisNs2698} {N : ℕ} {T : List ℕ} {η : ℕ → ℂ} (core_arithmetic_eq_lem_15176 : c.CoreArithmeticModelNs N T η) (hT : ∀ i ∈ T, i < N)
  (δ : Basis (Fin T.length) (polynomialRingsDef_528 c N T η) (Derivation ℚ (polynomialRingsDef_528 c N T η) (polynomialRingsDef_528 c N T η)))
  (hδ : ∀ l a, δ l (schemesCurvesDef_850 core_arithmetic_eq_lem_15176 hT a) = if l = a then 1 else 0)

include core_arithmetic_eq_lem_15176 hT in
theorem core_arithmetic_exists_lem_418 (hg : ArtinGaloisNs1996 T η) (l : Fin T.length) :
    ∃ j : Fin ((mvpoly_poly_eq_lem_28 core_arithmetic_eq_lem_15176 δ).M + 1), mvpolyPolySuppDef_10 c N T η j = schemesCurvesDef_850 core_arithmetic_eq_lem_15176 hT l := by
  have coeff_ne_zero_of_val_lem : schemesCurvesDef_850 core_arithmetic_eq_lem_15176 hT l ≠ 0 := (polynomial_rings_eq_lem_734 core_arithmetic_eq_lem_15176 hT hg).ne_zero l
  rcases core_arithmetic_eq_lem_15176.2.2.2.2.1 (T.get l) (hT _ (List.get_mem _ _)) with h | ⟨j, hj, h⟩
  · exact absurd (Subtype.ext h) coeff_ne_zero_of_val_lem
  · refine ⟨⟨j, ?_⟩, Subtype.ext h.symm⟩
    show j < c.2.1.length - 1 + 1
    have := polynomial_rings_lt_lem_228 core_arithmetic_eq_lem_15176
    omega

variable (T' : Fin T.length → Fin ((mvpoly_poly_eq_lem_28 core_arithmetic_eq_lem_15176 δ).M + 1)) (hT' : ∀ l, mvpolyPolySuppDef_10 c N T η (T' l) = schemesCurvesDef_850 core_arithmetic_eq_lem_15176 hT l)

include hδ hT' in
theorem abelian_heights_eq_lem_1862 : (mvpoly_poly_eq_lem_28 core_arithmetic_eq_lem_15176 δ).matrixDetDef_90 ((mvpoly_poly_eq_lem_28 core_arithmetic_eq_lem_15176 δ).x ∘ T') = ∏ l, (schemesCurvesDef_850 core_arithmetic_eq_lem_15176 hT l)⁻¹ := by
  rw [Pair.matrixDetDef_90, ← Matrix.det_diagonal]
  congr 1
  ext a l
  simp only [Function.comp_apply, hT', Matrix.of_apply, Matrix.diagonal_apply]
  rw [hδ]
  by_cases h : a = l
  · subst h
    simp
  · simp [h, Ne.symm h]

include hT' in
theorem prod_prop_lem_24 (hC : MvpolyPolyStruct146) (hB : CombinatoricsGraphNs518) (hg : ArtinGaloisNs1996 T η) (A B : SearchProcedure) (m : ℕ) {g : ℕ}
    (hA : size A + T.length * m ≤ g) (hBs : size B ≤ g) :
    QuotOfSize g (mvpoly_poly_eq_lem_28 core_arithmetic_eq_lem_15176 δ).x (A.val (mvpolyPolySuppDef_10 c N T η) / B.val (mvpolyPolySuppDef_10 c N T η) / (∏ l, (schemesCurvesDef_850 core_arithmetic_eq_lem_15176 hT l)⁻¹) ^ m) := by
  let vA : ℕ → MvPolynomial (Fin ((mvpoly_poly_eq_lem_28 core_arithmetic_eq_lem_15176 δ).M + 1)) ℤ := fun j =>
    if h : j < (mvpoly_poly_eq_lem_28 core_arithmetic_eq_lem_15176 δ).M + 1 then X ⟨j, h⟩ else 0
  have h_det_lt_hyp_2 : ∀ p : SearchProcedure, aeval (mvpoly_poly_eq_lem_28 core_arithmetic_eq_lem_15176 δ).x (p.val vA) = p.val (mvpolyPolySuppDef_10 c N T η) := by
    intro p
    rw [← AlgHom.coe_toRingHom, artin_galois_eq_lem_8756]
    congr 1
    funext j
    by_cases h : j < (mvpoly_poly_eq_lem_28 core_arithmetic_eq_lem_15176 δ).M + 1
    · simp only [Function.comp_apply, vA, h, ↓reduceDIte, AlgHom.coe_toRingHom, aeval_X]
    · simp only [Function.comp_apply, vA, h, ↓reduceDIte, map_zero]
      have h2 : ¬ j < c.2.1.length - 1 + 1 := h
      have := polynomial_rings_lt_lem_228 core_arithmetic_eq_lem_15176
      exact (polynomial_rings_eq_zero_lem_284 c N T η (by omega)).symm
  have h_step_hyp_61566 : ∀ k, vA k = 0 ∨ ∃ t, vA k = X t := fun k => by
    by_cases h : k < (mvpoly_poly_eq_lem_28 core_arithmetic_eq_lem_15176 δ).M + 1
    · exact Or.inr ⟨⟨k, h⟩, by simp only [vA, h, ↓reduceDIte]⟩
    · exact Or.inl (by simp only [vA, h, ↓reduceDIte])
  have coeff_ne_zero_of_val_lem : ∀ l, schemesCurvesDef_850 core_arithmetic_eq_lem_15176 hT l ≠ 0 := (polynomial_rings_eq_lem_734 core_arithmetic_eq_lem_15176 hT hg).ne_zero
  by_cases hB0 : B.val (mvpolyPolySuppDef_10 c N T η) = 0
  · refine ⟨0, 1, (hB _ (Fin 1) g g 0 0).2.1, mvpoly_poly_eq_lem_34 hB g, by simp, ?_⟩
    simp [hB0]
  · refine ⟨A.val vA * ∏ l, X (T' l) ^ m, B.val vA, ?_, witt_subspace_prop_of_mvpoly_poly_lem_190 hB hBs (hC.bounded B vA h_step_hyp_61566), ?_, ?_⟩
    · have h3 := polynomial_rings_prop_of_mvpoly_poly_lem_300 hB (hC.bounded A vA h_step_hyp_61566) (mvpoly_poly_mem_of_sum_lem hB Finset.univ T' m)
      rw [Finset.card_univ, Fintype.card_fin] at h3
      exact witt_subspace_prop_of_mvpoly_poly_lem_190 hB hA h3
    · rwa [h_det_lt_hyp_2]
    · rw [map_mul, h_det_lt_hyp_2, h_det_lt_hyp_2, map_prod]
      simp only [map_pow, aeval_X, hT']
      rw [Finset.prod_inv_distrib, inv_pow, div_inv_eq_mul, Finset.prod_pow]
      field_simp

include hδ hT' in
theorem matrix_linear_prop_lem_162 (hC : MvpolyPolyStruct146) (hB : CombinatoricsGraphNs518) (hg : ArtinGaloisNs1996 T η) {g : ℕ} (i : ℕ)
    (hA : size (c.2.2.2.2.1.getD i ([], [])).1 + T.length * c.2.2.2.1 ≤ g)
    (hBs : size (c.2.2.2.2.1.getD i ([], [])).2 ≤ g) :
    QuotOfSize g (mvpoly_poly_eq_lem_28 core_arithmetic_eq_lem_15176 δ).x (polynomialRingsDef_1020 c N T η i / (mvpoly_poly_eq_lem_28 core_arithmetic_eq_lem_15176 δ).matrixDetDef_90 ((mvpoly_poly_eq_lem_28 core_arithmetic_eq_lem_15176 δ).x ∘ T') ^ c.2.2.2.1) := by
  rw [abelian_heights_eq_lem_1862 core_arithmetic_eq_lem_15176 hT δ hδ T' hT']
  exact prod_prop_lem_24 core_arithmetic_eq_lem_15176 hT δ T' hT' hC hB hg _ _ _ hA hBs

include hT' in
theorem matrix_linear_prop_lem_2586 (hL : IsMvpolyPolyDerivIffPred) (hC : MvpolyPolyStruct146) (hB : CombinatoricsGraphNs518) {g : ℕ} (b : Fin ((mvpoly_poly_eq_lem_28 core_arithmetic_eq_lem_15176 δ).M + 1))
    (hQ : size (c.2.2.1.getD b []) ≤ g) : AlgOfSize g ((mvpoly_poly_eq_lem_28 core_arithmetic_eq_lem_15176 δ).x ∘ T') ((mvpoly_poly_eq_lem_28 core_arithmetic_eq_lem_15176 δ).x b) := by
  have hb : (b : ℕ) < c.2.1.length := by
    have h2 : (b : ℕ) < c.2.1.length - 1 + 1 := b.2
    have := polynomial_rings_lt_lem_228 core_arithmetic_eq_lem_15176
    omega
  obtain ⟨-, hs0, hs1⟩ := core_arithmetic_eq_lem_15176.2.2.2.1 b hb
  let h_step_hyp_5248 : ℕ → MvPolynomial (Option (Fin T.length)) ℤ :=
    computable_eq_lem_6 (X none) fun k => if h : k < T.length then X (some ⟨k, h⟩) else 0
  have h_step_hyp_46874 : ∀ k, h_step_hyp_5248 k = 0 ∨ ∃ t, h_step_hyp_5248 k = X t := by
    intro k
    cases k with
    | zero => exact Or.inr ⟨none, rfl⟩
    | succ k =>
      by_cases h : k < T.length
      · exact Or.inr ⟨some ⟨k, h⟩, by simp [h_step_hyp_5248, h]⟩
      · exact Or.inl (by simp [h_step_hyp_5248, h])
  let ψ : MvPolynomial (Option (Fin T.length)) ℤ →+* polynomialRingsDef_528 c N T η :=
    ((aeval fun o : Option (Fin T.length) => o.elim ((mvpoly_poly_eq_lem_28 core_arithmetic_eq_lem_15176 δ).x b) ((mvpoly_poly_eq_lem_28 core_arithmetic_eq_lem_15176 δ).x ∘ T') :
      MvPolynomial (Option (Fin T.length)) ℤ →ₐ[ℤ] polynomialRingsDef_528 c N T η) : _ →+* _)
  have matrix_linear_eq_of_mvpoly_poly_lem_12 : ψ ∘ h_step_hyp_5248 = computable_eq_lem_6 (mvpolyPolySuppDef_10 c N T η b) (core_arithmetic_eq_lem_25240 core_arithmetic_eq_lem_15176 hT) := by
    funext k
    cases k with
    | zero => simp [ψ, h_step_hyp_5248]
    | succ k =>
      by_cases h : k < T.length
      · simp [ψ, h_step_hyp_5248, h, core_arithmetic_eq_lem_25240, hT']
      · simp [ψ, h_step_hyp_5248, h, core_arithmetic_eq_lem_25240]
  let φ : MvPolynomial (Option (Fin T.length)) ℤ →+* Polynomial (polynomialRingsDef_528 c N T η) :=
    ((aeval fun o : Option (Fin T.length) => o.elim Polynomial.X fun l => Polynomial.C (schemesCurvesDef_850 core_arithmetic_eq_lem_15176 hT l) :
      MvPolynomial (Option (Fin T.length)) ℤ →ₐ[ℤ] Polynomial (polynomialRingsDef_528 c N T η)) : _ →+* _)
  have hφ : φ ∘ h_step_hyp_5248 = computable_eq_lem_6 Polynomial.X fun k => Polynomial.C (core_arithmetic_eq_lem_25240 core_arithmetic_eq_lem_15176 hT k) := by
    funext k
    cases k with
    | zero => simp [φ, h_step_hyp_5248]
    | succ k =>
      by_cases h : k < T.length
      · simp [φ, h_step_hyp_5248, h, core_arithmetic_eq_lem_25240]
      · simp [φ, h_step_hyp_5248, h, core_arithmetic_eq_lem_25240]
  refine ⟨(c.2.2.1.getD b []).val h_step_hyp_5248, fun h0 => poly_ne_zero_lem_28 hL (c.2.2.1.getD b []) (mvpolyPolySuppDef_10 c N T η b) (core_arithmetic_eq_lem_25240 core_arithmetic_eq_lem_15176 hT) ?_ ?_,
    witt_subspace_prop_of_mvpoly_poly_lem_190 hB hQ (hC.bounded _ h_step_hyp_5248 h_step_hyp_46874), ?_⟩
  · intro e
    apply hs1
    rw [← polynomial_rings_eq_lem_4550, ← polynomial_rings_eq_lem_6384 core_arithmetic_eq_lem_15176 hT, e, map_zero]
  · have h3 := artin_galois_eq_lem_8756 φ h_step_hyp_5248 (c.2.2.1.getD b [])
    rw [h0, map_zero, hφ] at h3
    exact h3.symm
  · have h3 := artin_galois_eq_lem_8756 ψ h_step_hyp_5248 (c.2.2.1.getD b [])
    rw [matrix_linear_eq_of_mvpoly_poly_lem_12] at h3
    exact h3.trans (inj_eq_lem_342 c N T η ((polynomial_rings_eq_lem_6384 core_arithmetic_eq_lem_15176 hT _ _).trans (hs0.trans (map_zero _).symm)))

end Arithmetic2.SearchHeights.PolynomialRingsNs754

