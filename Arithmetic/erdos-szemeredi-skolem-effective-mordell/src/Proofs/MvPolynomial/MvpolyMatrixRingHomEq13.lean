module
public import Proofs.MvPolynomial.MvpolyMatrixSubmodule14

@[expose] public section

noncomputable section

namespace aux_sym_5167.aux_sym_6953

open MvPolynomial

variable {g M : ℕ}

private lemma eq_of_matrix_ring_hom_lem_27 (φ : ℂ ≃+* ℂ) (σ : aux_sym_10374 g M ≃ aux_sym_10374 g M)
    (ε : aux_sym_10374 g M → ℂ) (τ : Matrix (Fin g) (Fin g) ℂ) (z : Fin g → ℂ)
    (c : aux_sym_10374 g M) :
    matrixRingHomComplexDef φ σ ε τ z (Sum.inl (σ c)) = φ (matrixComplexDef_138 M τ c) / ε c := by
  simp [matrixRingHomComplexDef]

private lemma eq_of_matrix_ring_hom_lem_6 (φ : ℂ ≃+* ℂ) (σ : aux_sym_10374 g M ≃ aux_sym_10374 g M)
    (ε : aux_sym_10374 g M → ℂ) (τ : Matrix (Fin g) (Fin g) ℂ) (z : Fin g → ℂ)
    (c : aux_sym_10374 g M) :
    matrixRingHomComplexDef φ σ ε τ z (Sum.inr (σ c)) = φ (aux_sym_3667 M τ z c) / ε c := by
  simp [matrixRingHomComplexDef]

private lemma mem_of_finset_lem_20 {T : Finset (aux_sym_10374 g M)}
    (hT : finsetDef_323 M T) : ∃ c, c ∈ T := by
  obtain ⟨c, hc, -⟩ := hT.2.surjOn
    (show ((fun _ => 0, fun _ => 0) : (Fin g → ℕ) × (Fin g → ℕ)) ∈
      {e : (Fin g → ℕ) × (Fin g → ℕ) | ∀ j, e.1 j < 2 ∧ e.2 j < 2} from
      fun _ => ⟨by norm_num, by norm_num⟩)
  exact ⟨c, hc⟩

private lemma ne_zero_of_matrix_complex_lem_3 {τ : Matrix (Fin g) (Fin g) ℂ}
    {T : Finset (aux_sym_10374 g M)} (h : eval (aux_sym_5297 M τ) (mvpolyComplexFinsetDef_19 T) ≠ 0)
    {c : aux_sym_10374 g M} (hc : c ∈ T) : matrixComplexDef_138 M τ c ≠ 0 := by
  simp only [mvpolyComplexFinsetDef_19, map_prod, eval_X, aux_sym_5297] at h
  exact Finset.prod_ne_zero_iff.mp h c hc

private lemma aux_ne_zero_lem_256 (aux_sym_9897 : normDef_21) (hM : 0 < M) (k : ℕ)
    (c : aux_sym_10374 g M) : complexExpSumDef_5 M k c ≠ 0 := fun h => by
  have := (aux_sym_9897 g M hM k).1 c
  rw [h, norm_zero] at this
  exact zero_ne_one this

private lemma mem_of_matrix_ring_hom_lem (hχ : matrixComplexFinsetDef)
    (hT : coprimeFinsetDef) (aux_sym_6589 : auxDef_5155) (aux_sym_9897 : normDef_21) {M₁ : ℕ}
    (hB : ∀ M : ℕ, 0 < M → M₁ ∣ M → ∀ x ∈ zeroLocus ℂ (mvpolyIdealComplexDef_17 g M),
      (∃ T : Finset (aux_sym_10374 g M), finsetDef_323 M T ∧
        eval (fun c => x (Sum.inl c)) (mvpolyComplexFinsetDef_19 T) ≠ 0) →
      (∃ c : aux_sym_10374 g M, x (Sum.inr c) ≠ 0) → x ∈ matrixComplexDef_86 g M)
    (hM : 0 < M) (h4 : 4 ∣ M) (h1 : M₁ ∣ M) (aux_sym_6647 : matrixRingHomCoprimeDef_3 g M hM)
    (φ : ℂ ≃+* ℂ) (k : ℕ) (hk : Nat.Coprime k M)
    (hφ : φ (complexExpDef_8 M 1) = complexExpDef_8 M k)
    (σ : aux_sym_10374 g M ≃ aux_sym_10374 g M) (hσ : ∀ c, σ c = auxDef_13416 hM k c)
    (τ : Matrix (Fin g) (Fin g) ℂ) (hτ : AuxNs1421 τ) (z : Fin g → ℂ) :
    matrixRingHomComplexDef φ σ (complexExpSumDef_5 M k) τ z ∈ matrixComplexDef_86 g M := by
  obtain ⟨T₀, hT₀, aux_sym_8036⟩ := hχ g M hM h4 τ hτ
  refine hB M hM h1 _ (fun P hP => aux_sym_6647 φ k hk hφ σ hσ τ hτ z P hP)
    ⟨T₀.map σ.toEmbedding, hT g M hM k h4 hk σ hσ T₀ hT₀, ?_⟩ ?_
  · simp only [mvpolyComplexFinsetDef_19, map_prod, eval_X, Finset.prod_map, Equiv.coe_toEmbedding,
      eq_of_matrix_ring_hom_lem_27]
    exact Finset.prod_ne_zero_iff.mpr fun c hc =>
      div_ne_zero ((map_ne_zero φ).mpr (ne_zero_of_matrix_complex_lem_3 aux_sym_8036 hc))
        (aux_ne_zero_lem_256 aux_sym_9897 hM k c)
  · have h2 : 2 ≤ M := Nat.le_of_dvd hM (dvd_trans (by norm_num) h4)
    obtain ⟨c, hc⟩ := Function.ne_iff.mp (aux_sym_6589 g M τ z h2 hτ)
    refine ⟨σ c, ?_⟩
    rw [eq_of_matrix_ring_hom_lem_6]
    exact div_ne_zero ((map_ne_zero φ).mpr hc) (aux_ne_zero_lem_256 aux_sym_9897 hM k c)

theorem aux_lem_5566 : auxDef_7404 := by
  intro hB hχ hT aux_sym_6589 h_step_44515 aux_sym_9897 g
  obtain ⟨M₁, hM₁, hB⟩ := hB g
  obtain ⟨M₂, hM₂, h_step_44515⟩ := h_step_44515 g
  refine ⟨Nat.lcm 4 (Nat.lcm M₁ M₂), Nat.lcm_pos (by norm_num) (Nat.lcm_pos hM₁ hM₂), ?_⟩
  intro M hM aux_sym_2075 aux_sym_6647 φ k hk hφ σ hσ τ hτ
  have h4 : 4 ∣ M := dvd_trans (Nat.dvd_lcm_left _ _) aux_sym_2075
  have h1 : M₁ ∣ M := dvd_trans (dvd_trans (Nat.dvd_lcm_left _ _) (Nat.dvd_lcm_right _ _)) aux_sym_2075
  have h2 : M₂ ∣ M := dvd_trans (dvd_trans (Nat.dvd_lcm_right _ _) (Nat.dvd_lcm_right _ _)) aux_sym_2075
  have hmem := mem_of_matrix_ring_hom_lem hχ hT aux_sym_6589 aux_sym_9897 hB hM h4 h1 aux_sym_6647 φ k hk hφ σ hσ
    τ hτ
  simp only [matrixComplexDef_86, Set.mem_ofPred_eq] at hmem
  choose h_step_35649 h_step_26793 aux_sym_8275 sf aux_sym_8801 hxf using hmem
  have hε : ∀ c : aux_sym_10374 g M, complexExpSumDef_5 M k c ≠ 0 := aux_ne_zero_lem_256 aux_sym_9897 hM k
  have hinl : ∀ z c, sf z * matrixComplexDef_138 M (h_step_35649 z) (σ c) =
      φ (matrixComplexDef_138 M τ c) / complexExpSumDef_5 M k c := by
    intro z c
    have := congrFun (hxf z) (Sum.inl (σ c))
    simp only [eq_of_matrix_ring_hom_lem_27, Sum.elim_inl, Pi.smul_apply, smul_eq_mul,
      aux_sym_5297] at this
    exact this.symm
  have hinr : ∀ z c, aux_sym_8801 z * aux_sym_3667 M (h_step_35649 z) (aux_sym_8275 z) (σ c) =
      φ (aux_sym_3667 M τ z c) / complexExpSumDef_5 M k c := by
    intro z c
    have := congrFun (hxf z) (Sum.inr (σ c))
    simp only [eq_of_matrix_ring_hom_lem_6, Sum.elim_inr, Pi.smul_apply, smul_eq_mul] at this
    exact this.symm
  obtain ⟨T₀, hT₀, aux_sym_8036⟩ := hχ g M hM h4 τ hτ
  obtain ⟨c₀, hc₀⟩ := mem_of_finset_lem_20 hT₀
  have hs : ∀ z, sf z ≠ 0 := fun z h => by
    have := hinl z c₀
    rw [h, zero_mul] at this
    exact div_ne_zero ((map_ne_zero φ).mpr (ne_zero_of_matrix_complex_lem_3 aux_sym_8036 hc₀))
      (hε c₀) this.symm
  refine ⟨h_step_35649 0, (sf 0)⁻¹, h_step_26793 0, funext fun c => ?_, fun z => ?_⟩
  · have h0 := hinl 0 c
    rw [eq_div_iff (hε c)] at h0
    simp only [Pi.smul_apply, Function.comp_apply, smul_eq_mul]
    rw [← h0]
    field_simp [hs 0]
  · have h_step_30039 : matrixComplexDef_166 M (h_step_35649 z) (h_step_35649 0) := by
      refine ⟨sf z / sf 0, div_ne_zero (hs z) (hs 0), funext fun c => ?_⟩
      have h0 := hinl 0 (σ.symm c)
      have hz := hinl z (σ.symm c)
      rw [Equiv.apply_symm_apply] at h0 hz
      rw [← hz] at h0
      simp only [Pi.smul_apply, smul_eq_mul]
      rw [div_mul_eq_mul_div, eq_div_iff (hs 0)]
      linear_combination h0
    obtain ⟨z', κ, hκ, h_step_1732⟩ :=
      h_step_44515 M hM h2 (h_step_35649 z) (h_step_35649 0) (h_step_26793 z) (h_step_26793 0) h_step_30039 (aux_sym_8275 z)
    refine ⟨aux_sym_8801 z / κ, z', funext fun c => ?_⟩
    have hp := congrFun h_step_1732 (σ c)
    simp only [matrixComplexDef_77, Pi.smul_apply, smul_eq_mul] at hp
    have hr := hinr z c
    rw [eq_div_iff (hε c)] at hr
    simp only [Pi.smul_apply, smul_eq_mul]
    rw [hp, ← hr]
    field_simp

end aux_sym_5167.aux_sym_6953
