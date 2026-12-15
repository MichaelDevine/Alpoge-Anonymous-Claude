module
public import Proofs.MatrixLinear.CorollariesMatrixLinearIffPart2
public import Proofs.AbelianHeights.CorollariesNonsingularComplexAnalyticEq
public import Proofs.AbelianHeights.CorollariesAbelianHeightsEqPart34

@[expose] public section

namespace Corollaries

private theorem abelian_heights_eq_lem_1420 (hF : IsAbelianHeightsExistsPred152) (τ : ℂ →+* ℂ)
    {W : WeierstrassCurve ℂ} {L L₁ : PeriodPair} (hL : IsAbelianHeightsEqPred336 W L)
    (hL₁ : IsAbelianHeightsEqPred336 (W.map τ) L₁) {t u : ℂ} (ht : t ∉ L.lattice) (hu : u ∉ L₁.lattice)
    (h : matrixMatrixDef_236 (W.map τ) L₁ u = schemesCurvesDef_512 τ (matrixMatrixDef_236 W L t)) :
    L₁.weierstrassP u = τ (L.weierstrassP t) := by
  obtain ⟨h₁, e₁⟩ := abelian_heights_eq_lem_882 hF hL ht
  obtain ⟨h₂, e₂⟩ := abelian_heights_eq_lem_882 hF hL₁ hu
  rw [e₁, e₂] at h
  simp only [schemesCurvesDef_512] at h
  injection h with hx
  simp only [abelianHeightsDef_220, map_sub, map_div₀, WeierstrassCurve.map_b₂, map_ofNat] at hx
  linear_combination hx

theorem abelian_heights_eq_lem_2564 (hF : IsAbelianHeightsExistsPred152) (τ : ℂ →+* ℂ)
    {W : WeierstrassCurve ℂ} {L L₁ L' : PeriodPair} {s : Finset ℂ} (hL : IsAbelianHeightsEqPred336 W L)
    (hL₁ : IsAbelianHeightsEqPred336 (W.map τ) L₁) (hs : IsAbelianHeightsExistsPred136 L L' s) :
    ∃ (L'' : PeriodPair) (s'' : Finset ℂ), IsAbelianHeightsExistsPred136 L₁ L'' s'' ∧
      ∃ e : s ≃ s'', ∀ t : s, L₁.weierstrassP (e t) = τ (L.weierstrassP t) ∧
        matrixMatrixDef_236 (W.map τ) L₁ (e t) = schemesCurvesDef_512 τ (matrixMatrixDef_236 W L t) := by
  obtain ⟨h_mem_hyp_3192, h_mem_hyp_3808, h_inj_hyp_90, h_step_hyp_9094⟩ := hs
  obtain ⟨n, hn, h_step_hyp_16⟩ := matrix_linear_lt_lem_300 h_mem_hyp_3192
  let P := abelianHeightsDef_606 hF hL
  let P₁ := abelianHeightsDef_606 hF hL₁
  let Φ : W.toAffine.Point →+ (W.map τ).toAffine.Point := abelianHeightsDef_570 τ
  have hP0 : ∀ z, P z = 0 ↔ z ∈ L.lattice := abelian_heights_iff_lem_158 hF hL
  have h_ne_zero_hyp_1794 : ∀ z, P₁ z = 0 ↔ z ∈ L₁.lattice := abelian_heights_iff_lem_158 hF hL₁
  have hΦ : Function.Injective Φ := inj_abs_eq_lem_24 τ
  let M : AddSubgroup ℂ := ((L'.lattice.toAddSubgroup.map P).map Φ).comap P₁
  have h_iff_hyp_92 : ∀ z, z ∈ M ↔ ∃ y ∈ L'.lattice, Φ (P y) = P₁ z := by
    intro z
    simp only [M, AddSubgroup.mem_comap, AddSubgroup.mem_map, Submodule.mem_toAddSubgroup]
    constructor
    · rintro ⟨_, ⟨y, hy, rfl⟩, h⟩
      exact ⟨y, hy, h⟩
    · rintro ⟨y, hy, h⟩
      exact ⟨_, ⟨y, hy, rfl⟩, h⟩
  have h_eq_hyp_9294 : ∀ x ∈ L₁.lattice, x ∈ M := fun x hx =>
    (h_iff_hyp_92 x).2 ⟨0, zero_mem _, by rw [map_zero, map_zero, (h_ne_zero_hyp_1794 x).2 hx]⟩
  have hM : ∀ x ∈ M, (n : ℂ) * x ∈ L₁.lattice := by
    intro x hx
    obtain ⟨y, hy, h⟩ := (h_iff_hyp_92 x).1 hx
    rw [← h_ne_zero_hyp_1794, ← nsmul_eq_mul, map_nsmul, ← h, ← map_nsmul, ← map_nsmul, nsmul_eq_mul,
      (hP0 _).2 (h_step_hyp_16 y hy), map_zero]
  obtain ⟨L'', h_step_hyp_24320⟩ := matrix_linear_iff_lem_814 L₁ M hn h_eq_hyp_9294 hM
  choose e he using fun t : ℂ =>
    surj_prop_lem_78 hF hL₁ (schemesCurvesDef_512 τ (matrixMatrixDef_236 W L t))
  have matrix_linear_eq_zero_lem_1192 : ∀ t, P₁ (e t) = Φ (P t) := he
  have h_eq_hyp_322 : ∀ t t', P₁ (e t) = P₁ (e t') → t - t' ∈ L.lattice := by
    intro t t' h
    rw [matrix_linear_eq_zero_lem_1192, matrix_linear_eq_zero_lem_1192] at h
    rw [← hP0, map_sub, hΦ h, sub_self]
  have hnot : ∀ t ∈ s, e t ∉ L₁.lattice := by
    intro t ht h
    apply (h_mem_hyp_3808 t ht).2
    rw [← hP0]
    apply hΦ
    rw [map_zero, ← matrix_linear_eq_zero_lem_1192, (h_ne_zero_hyp_1794 _).2 h]
  have h_inj_hyp_146 : ∀ t ∈ s, ∀ t' ∈ s, e t = e t' → t = t' := fun t ht t' ht' h =>
    h_inj_hyp_90 t ht t' ht' (h_eq_hyp_322 t t' (by rw [h]))
  refine ⟨L'', s.image e, ⟨?_, ?_, ?_, ?_⟩, ?_⟩
  · exact fun x hx => (h_step_hyp_24320 x).2 (h_eq_hyp_9294 x hx)
  · simp only [Finset.mem_image]
    rintro _ ⟨t, ht, rfl⟩
    exact ⟨(h_step_hyp_24320 _).2 ((h_iff_hyp_92 _).2 ⟨t, (h_mem_hyp_3808 t ht).1, (matrix_linear_eq_zero_lem_1192 t).symm⟩), hnot t ht⟩
  · simp only [Finset.mem_image]
    rintro _ ⟨t, ht, rfl⟩ _ ⟨t', ht', rfl⟩ h
    rw [h_inj_hyp_90 t ht t' ht' (h_eq_hyp_322 t t' ?_)]
    rw [← sub_eq_zero, ← map_sub, (h_ne_zero_hyp_1794 _).2 h]
  · intro z hz
    obtain ⟨y, hy, h⟩ := (h_iff_hyp_92 z).1 ((h_step_hyp_24320 z).1 hz)
    rcases h_step_hyp_9094 y hy with hyL | ⟨t, ht, polynomial_rings_le_lem_1006⟩
    · left
      rw [← h_ne_zero_hyp_1794, ← h, (hP0 y).2 hyL, map_zero]
    · right
      refine ⟨e t, Finset.mem_image_of_mem e ht, ?_⟩
      rw [← h_ne_zero_hyp_1794, map_sub, ← h, matrix_linear_eq_zero_lem_1192, ← map_sub, ← map_sub, (hP0 _).2 polynomial_rings_le_lem_1006, map_zero]
  · refine ⟨Equiv.ofBijective (fun t : s => ⟨e t, Finset.mem_image_of_mem e t.2⟩) ⟨?_, ?_⟩, ?_⟩
    · rintro ⟨t, ht⟩ ⟨t', ht'⟩ h
      exact Subtype.ext (h_inj_hyp_146 t ht t' ht' (congrArg Subtype.val h))
    · rintro ⟨_, h⟩
      obtain ⟨t, ht, rfl⟩ := Finset.mem_image.1 h
      exact ⟨⟨t, ht⟩, rfl⟩
    · rintro ⟨t, ht⟩
      exact ⟨abelian_heights_eq_lem_1420 hF τ hL hL₁ (h_mem_hyp_3808 t ht).2 (hnot t ht) (he t),
        he t⟩

end Corollaries
