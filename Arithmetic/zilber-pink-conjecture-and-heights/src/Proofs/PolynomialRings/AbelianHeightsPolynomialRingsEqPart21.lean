module
public import Proofs.MatrixLinear.AbelianHeightsMvpolyPoly190

@[expose] public section

noncomputable section

namespace Arithmetic2.AbelianHeights

open MvPolynomial

variable {g M : ℕ}

private lemma polynomial_rings_eq_of_matrix_lem_106 (φ : ℂ ≃+* ℂ) (σ : CoreArithmeticNs3768 g M ≃ CoreArithmeticNs3768 g M)
    (ε : CoreArithmeticNs3768 g M → ℂ) (τ : Matrix (Fin g) (Fin g) ℂ) (z : Fin g → ℂ)
    (c : CoreArithmeticNs3768 g M) :
    matrixDef_54 φ σ ε τ z (Sum.inl (σ c)) = φ (matrixDef_668 M τ c) / ε c := by
  simp [matrixDef_54]

private lemma polynomial_rings_eq_of_matrix_lem_18 (φ : ℂ ≃+* ℂ) (σ : CoreArithmeticNs3768 g M ≃ CoreArithmeticNs3768 g M)
    (ε : CoreArithmeticNs3768 g M → ℂ) (τ : Matrix (Fin g) (Fin g) ℂ) (z : Fin g → ℂ)
    (c : CoreArithmeticNs3768 g M) :
    matrixDef_54 φ σ ε τ z (Sum.inr (σ c)) = φ (matrixDef_362 M τ z c) / ε c := by
  simp [matrixDef_54]

private lemma polynomial_rings_exists_lem_122 {T : Finset (CoreArithmeticNs3768 g M)}
    (hT : IsMvpolyPolyAbsLtPred M T) : ∃ c, c ∈ T := by
  obtain ⟨c, hc, -⟩ := hT.2.surjOn
    (show ((fun _ => 0, fun _ => 0) : (Fin g → ℕ) × (Fin g → ℕ)) ∈
      {e : (Fin g → ℕ) × (Fin g → ℕ) | ∀ j, e.1 j < 2 ∧ e.2 j < 2} from
      fun _ => ⟨by norm_num, by norm_num⟩)
  exact ⟨c, hc⟩

private lemma polynomial_rings_ne_zero_of_matrix_lem {τ : Matrix (Fin g) (Fin g) ℂ}
    {T : Finset (CoreArithmeticNs3768 g M)} (h : eval (matrixDef_484 M τ) (mvpolyPolyProdDef_52 T) ≠ 0)
    {c : CoreArithmeticNs3768 g M} (hc : c ∈ T) : matrixDef_668 M τ c ≠ 0 := by
  simp only [mvpolyPolyProdDef_52, map_prod, eval_X, matrixDef_484] at h
  exact Finset.prod_ne_zero_iff.mp h c hc

private lemma polynomial_rings_ne_zero_lem_116 (mvpoly_poly_supp_mem_lem_114 : IsNormLtPred2) (hM : 0 < M) (k : ℕ)
    (c : CoreArithmeticNs3768 g M) : IsSumLtPred22 M k c ≠ 0 := fun h => by
  have := (mvpoly_poly_supp_mem_lem_114 g M hM k).1 c
  rw [h, norm_zero] at this
  exact zero_ne_one this

private lemma polynomial_rings_prop_lem_1438 (hχ : IsMatrixExistsPred114)
    (hT : IsCoprimeLtPred2) (core_arithmetic_eq_lem_15176 : IsMatrixNeZeroPred6) (mvpoly_poly_supp_mem_lem_114 : IsNormLtPred2) {M₁ : ℕ}
    (hB : ∀ M : ℕ, 0 < M → M₁ ∣ M → ∀ x ∈ zeroLocus ℂ (mvpolyPolyIdealDef_52 g M),
      (∃ T : Finset (CoreArithmeticNs3768 g M), IsMvpolyPolyAbsLtPred M T ∧
        eval (fun c => x (Sum.inl c)) (mvpolyPolyProdDef_52 T) ≠ 0) →
      (∃ c : CoreArithmeticNs3768 g M, x (Sum.inr c) ≠ 0) → x ∈ IsMvpolyPolyIdealExistsPred84 g M)
    (hM : 0 < M) (h4 : 4 ∣ M) (h1 : M₁ ∣ M) (witt_subspace_eq_zero_lem_174 : IsMatrixCoprimeEqZeroPred g M hM)
    (φ : ℂ ≃+* ℂ) (k : ℕ) (hk : Nat.Coprime k M)
    (hφ : φ (IsPolynomialRingsLtPred52 M 1) = IsPolynomialRingsLtPred52 M k)
    (σ : CoreArithmeticNs3768 g M ≃ CoreArithmeticNs3768 g M) (hσ : ∀ c, σ c = polynomialRingsDef_1190 hM k c)
    (τ : Matrix (Fin g) (Fin g) ℂ) (hτ : Siegel τ) (z : Fin g → ℂ) :
    matrixDef_54 φ σ (IsSumLtPred22 M k) τ z ∈ IsMvpolyPolyIdealExistsPred84 g M := by
  obtain ⟨T₀, hT₀, coeff_ne_zero_of_val_lem⟩ := hχ g M hM h4 τ hτ
  refine hB M hM h1 _ (fun P hP => witt_subspace_eq_zero_lem_174 φ k hk hφ σ hσ τ hτ z P hP)
    ⟨T₀.map σ.toEmbedding, hT g M hM k h4 hk σ hσ T₀ hT₀, ?_⟩ ?_
  · simp only [mvpolyPolyProdDef_52, map_prod, eval_X, Finset.prod_map, Equiv.coe_toEmbedding,
      polynomial_rings_eq_of_matrix_lem_106]
    exact Finset.prod_ne_zero_iff.mpr fun c hc =>
      div_ne_zero ((map_ne_zero φ).mpr (polynomial_rings_ne_zero_of_matrix_lem coeff_ne_zero_of_val_lem hc))
        (polynomial_rings_ne_zero_lem_116 mvpoly_poly_supp_mem_lem_114 hM k c)
  · have h2 : 2 ≤ M := Nat.le_of_dvd hM (dvd_trans (by norm_num) h4)
    obtain ⟨c, hc⟩ := Function.ne_iff.mp (core_arithmetic_eq_lem_15176 g M τ z h2 hτ)
    refine ⟨σ c, ?_⟩
    rw [polynomial_rings_eq_of_matrix_lem_18]
    exact div_ne_zero ((map_ne_zero φ).mpr hc) (polynomial_rings_ne_zero_lem_116 mvpoly_poly_supp_mem_lem_114 hM k c)

theorem polynomial_rings_eq_lem_1154 : IsMatrixLinearExistsPred310 := by
  intro hB hχ hT core_arithmetic_eq_lem_15176 h_step_hyp_50286 mvpoly_poly_supp_mem_lem_114 g
  obtain ⟨M₁, hM₁, hB⟩ := hB g
  obtain ⟨M₂, hM₂, h_step_hyp_50286⟩ := h_step_hyp_50286 g
  refine ⟨Nat.lcm 4 (Nat.lcm M₁ M₂), Nat.lcm_pos (by norm_num) (Nat.lcm_pos hM₁ hM₂), ?_⟩
  intro M hM log_height_le_lem_26 witt_subspace_eq_zero_lem_174 φ k hk hφ σ hσ τ hτ
  have h4 : 4 ∣ M := dvd_trans (Nat.dvd_lcm_left _ _) log_height_le_lem_26
  have h1 : M₁ ∣ M := dvd_trans (dvd_trans (Nat.dvd_lcm_left _ _) (Nat.dvd_lcm_right _ _)) log_height_le_lem_26
  have h2 : M₂ ∣ M := dvd_trans (dvd_trans (Nat.dvd_lcm_right _ _) (Nat.dvd_lcm_right _ _)) log_height_le_lem_26
  have hmem := polynomial_rings_prop_lem_1438 hχ hT core_arithmetic_eq_lem_15176 mvpoly_poly_supp_mem_lem_114 hB hM h4 h1 witt_subspace_eq_zero_lem_174 φ k hk hφ σ hσ
    τ hτ
  simp only [IsMvpolyPolyIdealExistsPred84, Set.mem_ofPred_eq] at hmem
  choose h_matrix_hyp_52 h_le_hyp_7494 schemesCurvesDef_654 sf norm_le_lem_972 hxf using hmem
  have hε : ∀ c : CoreArithmeticNs3768 g M, IsSumLtPred22 M k c ≠ 0 := polynomial_rings_ne_zero_lem_116 mvpoly_poly_supp_mem_lem_114 hM k
  have hinl : ∀ z c, sf z * matrixDef_668 M (h_matrix_hyp_52 z) (σ c) =
      φ (matrixDef_668 M τ c) / IsSumLtPred22 M k c := by
    intro z c
    have := congrFun (hxf z) (Sum.inl (σ c))
    simp only [polynomial_rings_eq_of_matrix_lem_106, Sum.elim_inl, Pi.smul_apply, smul_eq_mul,
      matrixDef_484] at this
    exact this.symm
  have hinr : ∀ z c, norm_le_lem_972 z * matrixDef_362 M (h_matrix_hyp_52 z) (schemesCurvesDef_654 z) (σ c) =
      φ (matrixDef_362 M τ z c) / IsSumLtPred22 M k c := by
    intro z c
    have := congrFun (hxf z) (Sum.inr (σ c))
    simp only [polynomial_rings_eq_of_matrix_lem_18, Sum.elim_inr, Pi.smul_apply, smul_eq_mul] at this
    exact this.symm
  obtain ⟨T₀, hT₀, coeff_ne_zero_of_val_lem⟩ := hχ g M hM h4 τ hτ
  obtain ⟨c₀, hc₀⟩ := polynomial_rings_exists_lem_122 hT₀
  have hs : ∀ z, sf z ≠ 0 := fun z h => by
    have := hinl z c₀
    rw [h, zero_mul] at this
    exact div_ne_zero ((map_ne_zero φ).mpr (polynomial_rings_ne_zero_of_matrix_lem coeff_ne_zero_of_val_lem hc₀))
      (hε c₀) this.symm
  refine ⟨h_matrix_hyp_52 0, (sf 0)⁻¹, h_le_hyp_7494 0, funext fun c => ?_, fun z => ?_⟩
  · have h0 := hinl 0 c
    rw [eq_div_iff (hε c)] at h0
    simp only [Pi.smul_apply, Function.comp_apply, smul_eq_mul]
    rw [← h0]
    field_simp [hs 0]
  · have h_step_hyp_34084 : IsMatrixMatrixExistsPred16 M (h_matrix_hyp_52 z) (h_matrix_hyp_52 0) := by
      refine ⟨sf z / sf 0, div_ne_zero (hs z) (hs 0), funext fun c => ?_⟩
      have h0 := hinl 0 (σ.symm c)
      have hz := hinl z (σ.symm c)
      rw [Equiv.apply_symm_apply] at h0 hz
      rw [← hz] at h0
      simp only [Pi.smul_apply, smul_eq_mul]
      rw [div_mul_eq_mul_div, eq_div_iff (hs 0)]
      linear_combination h0
    obtain ⟨z', κ, hκ, h_step_hyp_2004⟩ :=
      h_step_hyp_50286 M hM h2 (h_matrix_hyp_52 z) (h_matrix_hyp_52 0) (h_le_hyp_7494 z) (h_le_hyp_7494 0) h_step_hyp_34084 (schemesCurvesDef_654 z)
    refine ⟨norm_le_lem_972 z / κ, z', funext fun c => ?_⟩
    have hp := congrFun h_step_hyp_2004 (σ c)
    simp only [matrixMatrixDef_128, Pi.smul_apply, smul_eq_mul] at hp
    have hr := hinr z c
    rw [eq_div_iff (hε c)] at hr
    simp only [Pi.smul_apply, smul_eq_mul]
    rw [hp, ← hr]
    field_simp

end Arithmetic2.AbelianHeights
