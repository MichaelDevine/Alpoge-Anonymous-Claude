module
public import Proofs.Matrix.MatrixFinrankSubmoduleIff2
public import Proofs.Weierstrass.WeierstrassComplex
public import Proofs.Weierstrass.WeierstrassRingHomEq

@[expose] public section

namespace AuxNs3019

private theorem weierstrass_eq_of_ring_hom_complex_lem (hF : weierstrassComplexDef_18) (τ : ℂ →+* ℂ)
    {W : WeierstrassCurve ℂ} {L L₁ : PeriodPair} (hL : weierstrassComplexDef_10 W L)
    (hL₁ : weierstrassComplexDef_10 (W.map τ) L₁) {t u : ℂ} (ht : t ∉ L.lattice) (hu : u ∉ L₁.lattice)
    (h : aux_sym_8733 (W.map τ) L₁ u = auxDef_7842 τ (aux_sym_8733 W L t)) :
    L₁.weierstrassP u = τ (L.weierstrassP t) := by
  obtain ⟨h₁, e₁⟩ := eq_of_complex_lem_283 hF hL ht
  obtain ⟨h₂, e₂⟩ := eq_of_complex_lem_283 hF hL₁ hu
  rw [e₁, e₂] at h
  simp only [auxDef_7842] at h
  injection h with hx
  simp only [aux_sym_2585, map_sub, map_div₀, WeierstrassCurve.map_b₂, map_ofNat] at hx
  linear_combination hx

theorem weierstrass_complex_eq_of_ring_hom_lem (hF : weierstrassComplexDef_18) (τ : ℂ →+* ℂ)
    {W : WeierstrassCurve ℂ} {L L₁ L' : PeriodPair} {s : Finset ℂ} (hL : weierstrassComplexDef_10 W L)
    (hL₁ : weierstrassComplexDef_10 (W.map τ) L₁) (hs : complexFinsetDef_9 L L' s) :
    ∃ (L'' : PeriodPair) (s'' : Finset ℂ), complexFinsetDef_9 L₁ L'' s'' ∧
      ∃ e : s ≃ s'', ∀ t : s, L₁.weierstrassP (e t) = τ (L.weierstrassP t) ∧
        aux_sym_8733 (W.map τ) L₁ (e t) = auxDef_7842 τ (aux_sym_8733 W L t) := by
  obtain ⟨h_step_41376, h_step_48857, h_step_14876, h_step_7998⟩ := hs
  obtain ⟨n, hn, h_step_15⟩ := complex_lt_lem_19 h_step_41376
  let P := complexDef_458 hF hL
  let P₁ := complexDef_458 hF hL₁
  let Φ : W.toAffine.Point →+ (W.map τ).toAffine.Point := auxDef_9259 τ
  have hP0 : ∀ z, P z = 0 ↔ z ∈ L.lattice := iff_of_complex_lem_109 hF hL
  have h_step_48178 : ∀ z, P₁ z = 0 ↔ z ∈ L₁.lattice := iff_of_complex_lem_109 hF hL₁
  have hΦ : Function.Injective Φ := aux_injective_lem_267 τ
  let M : AddSubgroup ℂ := ((L'.lattice.toAddSubgroup.map P).map Φ).comap P₁
  have h_step_45821 : ∀ z, z ∈ M ↔ ∃ y ∈ L'.lattice, Φ (P y) = P₁ z := by
    intro z
    simp only [M, AddSubgroup.mem_comap, AddSubgroup.mem_map, Submodule.mem_toAddSubgroup]
    constructor
    · rintro ⟨_, ⟨y, hy, rfl⟩, h⟩
      exact ⟨y, hy, h⟩
    · rintro ⟨y, hy, h⟩
      exact ⟨_, ⟨y, hy, rfl⟩, h⟩
  have h_step_53199 : ∀ x ∈ L₁.lattice, x ∈ M := fun x hx =>
    (h_step_45821 x).2 ⟨0, zero_mem _, by rw [map_zero, map_zero, (h_step_48178 x).2 hx]⟩
  have hM : ∀ x ∈ M, (n : ℂ) * x ∈ L₁.lattice := by
    intro x hx
    obtain ⟨y, hy, h⟩ := (h_step_45821 x).1 hx
    rw [← h_step_48178, ← nsmul_eq_mul, map_nsmul, ← h, ← map_nsmul, ← map_nsmul, nsmul_eq_mul,
      (hP0 _).2 (h_step_15 y hy), map_zero]
  obtain ⟨L'', h_step_21556⟩ := iff_of_complex_lem_74 L₁ M hn h_step_53199 hM
  choose e he using fun t : ℂ =>
    aux_surjective_lem_66 hF hL₁ (auxDef_7842 τ (aux_sym_8733 W L t))
  have aux_sym_7719 : ∀ t, P₁ (e t) = Φ (P t) := he
  have h_step_2030 : ∀ t t', P₁ (e t) = P₁ (e t') → t - t' ∈ L.lattice := by
    intro t t' h
    rw [aux_sym_7719, aux_sym_7719] at h
    rw [← hP0, map_sub, hΦ h, sub_self]
  have hnot : ∀ t ∈ s, e t ∉ L₁.lattice := by
    intro t ht h
    apply (h_step_48857 t ht).2
    rw [← hP0]
    apply hΦ
    rw [map_zero, ← aux_sym_7719, (h_step_48178 _).2 h]
  have h_step_24987 : ∀ t ∈ s, ∀ t' ∈ s, e t = e t' → t = t' := fun t ht t' ht' h =>
    h_step_14876 t ht t' ht' (h_step_2030 t t' (by rw [h]))
  refine ⟨L'', s.image e, ⟨?_, ?_, ?_, ?_⟩, ?_⟩
  · exact fun x hx => (h_step_21556 x).2 (h_step_53199 x hx)
  · simp only [Finset.mem_image]
    rintro _ ⟨t, ht, rfl⟩
    exact ⟨(h_step_21556 _).2 ((h_step_45821 _).2 ⟨t, (h_step_48857 t ht).1, (aux_sym_7719 t).symm⟩), hnot t ht⟩
  · simp only [Finset.mem_image]
    rintro _ ⟨t, ht, rfl⟩ _ ⟨t', ht', rfl⟩ h
    rw [h_step_14876 t ht t' ht' (h_step_2030 t t' ?_)]
    rw [← sub_eq_zero, ← map_sub, (h_step_48178 _).2 h]
  · intro z hz
    obtain ⟨y, hy, h⟩ := (h_step_45821 z).1 ((h_step_21556 z).1 hz)
    rcases h_step_7998 y hy with hyL | ⟨t, ht, aux_sym_5826⟩
    · left
      rw [← h_step_48178, ← h, (hP0 y).2 hyL, map_zero]
    · right
      refine ⟨e t, Finset.mem_image_of_mem e ht, ?_⟩
      rw [← h_step_48178, map_sub, ← h, aux_sym_7719, ← map_sub, ← map_sub, (hP0 _).2 aux_sym_5826, map_zero]
  · refine ⟨Equiv.ofBijective (fun t : s => ⟨e t, Finset.mem_image_of_mem e t.2⟩) ⟨?_, ?_⟩, ?_⟩
    · rintro ⟨t, ht⟩ ⟨t', ht'⟩ h
      exact Subtype.ext (h_step_24987 t ht t' ht' (congrArg Subtype.val h))
    · rintro ⟨_, h⟩
      obtain ⟨t, ht, rfl⟩ := Finset.mem_image.1 h
      exact ⟨⟨t, ht⟩, rfl⟩
    · rintro ⟨t, ht⟩
      exact ⟨weierstrass_eq_of_ring_hom_complex_lem hF τ hL hL₁ (h_step_48857 t ht).2 (hnot t ht) (he t),
        he t⟩

end AuxNs3019
