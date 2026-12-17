module
public import Proofs.Weierstrass.WeierstrassSubmoduleRingHomEq
public import Proofs.Weierstrass.WeierstrassComplexFinset2
public import Proofs.Weierstrass.WeierstrassLinIndepComplex
public import Proofs.Weierstrass.WeierstrassLinearMapComplexEq2
public import Proofs.Complex.ComplexFinset
public import Proofs.Weierstrass.WeierstrassRingHom
public import Proofs.Weierstrass.WeierstrassComplexNhdsNe

@[expose] public section

namespace AuxNs3019.AuxNs273

open WeierstrassCurve WeierstrassCurve.Affine

private lemma aux_eq_lem_11127 {P Q : PeriodPair} (h : P.lattice = Q.lattice) (n : ℕ) :
    P.G n = Q.G n := by
  rw [PeriodPair.G, PeriodPair.G, ← (LinearEquiv.ofEq _ _ h).toEquiv.tsum_eq]
  rfl

private lemma eq_of_weierstrass_ring_hom_lem_20 {τ : ℂ →+* ℂ} {W : WeierstrassCurve ℂ} {L M : PeriodPair}
    (hL : weierstrassComplexDef_10 W L) (hM : weierstrassComplexDef_10 (W.map τ) M) :
    M.g₂ = τ L.g₂ ∧ M.g₃ = τ L.g₃ := by
  rw [hM.1, hM.2, hL.1, hL.2, WeierstrassCurve.map_c₄, WeierstrassCurve.map_c₆, map_div₀, map_div₀,
    map_ofNat, map_ofNat]
  exact ⟨rfl, rfl⟩

private lemma eq_of_weierstrass_ring_hom_lem_27 (τ : ℂ →+* ℂ) {L L' M M' : PeriodPair}
    {s s'' : Finset ℂ} (hs : complexFinsetDef_9 L L' s) (hs'' : complexFinsetDef_9 M M' s'') (e : s ≃ s'')
    (he : ∀ t : s, M.weierstrassP (e t) = τ (L.weierstrassP t)) (h₂ : M.g₂ = τ L.g₂)
    (h₃ : M.g₃ = τ L.g₃) : M'.g₂ = τ L'.g₂ ∧ M'.g₃ = τ L'.g₃ := by
  constructor
  · rw [weierstrass_sum_eq_lem hs'', weierstrass_sum_eq_lem hs, ← Finset.sum_coe_sort s'',
      ← e.sum_comp, ← Finset.sum_coe_sort s, map_add, map_sum]
    simp only [he, h₂, map_sub, map_mul, map_pow, map_ofNat]
  · rw [weierstrass_sum_eq_lem_2 hs'', weierstrass_sum_eq_lem_2 hs, ← Finset.sum_coe_sort s'',
      ← e.sum_comp, ← Finset.sum_coe_sort s, map_add, map_sum]
    simp only [he, h₂, h₃, map_sub, map_mul, map_pow, map_ofNat]

private lemma weierstrass_ring_hom_iff_lem (hF : weierstrassComplexDef_18) (τ : ℂ ≃+* ℂ)
    {W₁ W₂ : WeierstrassCurve ℂ} {L₁ L₂ M₁ M₂ L' : PeriodPair} (hL₁ : weierstrassComplexDef_10 W₁ L₁)
    (hL₂ : weierstrassComplexDef_10 W₂ L₂) (hM₁ : weierstrassComplexDef_10 (W₁.map (τ : ℂ →+* ℂ)) M₁)
    (hM₂ : weierstrassComplexDef_10 (W₂.map (τ : ℂ →+* ℂ)) M₂) {β : ℂ} (hβ : β ≠ 0)
    (hL' : ∀ z, z ∈ L'.lattice ↔ β * z ∈ L₂.lattice) {s : Finset ℂ} (hs : complexFinsetDef_9 L₁ L' s) :
    ∃ (L'' : PeriodPair) (s'' : Finset ℂ), (∀ z, z ∈ L''.lattice ↔ τ β * z ∈ M₂.lattice) ∧
      complexFinsetDef_9 M₁ L'' s'' ∧ ∃ e : s ≃ s'', ∀ t : s,
        M₁.weierstrassP (e t) = τ (L₁.weierstrassP t) ∧
          aux_sym_8733 (W₁.map (τ : ℂ →+* ℂ)) M₁ (e t) =
            auxDef_7842 (τ : ℂ →+* ℂ) (aux_sym_8733 W₁ L₁ t) := by
  obtain ⟨L'', s'', hs'', e, he⟩ := weierstrass_complex_eq_of_ring_hom_lem hF (τ : ℂ →+* ℂ) hL₁ hM₁ hs
  obtain ⟨hg₂, hg₃⟩ := eq_of_weierstrass_ring_hom_lem_20 hL₁ hM₁
  obtain ⟨hm₂, h_step_49666⟩ := eq_of_weierstrass_ring_hom_lem_20 hL₂ hM₂
  obtain ⟨h₂, h₃⟩ := eq_of_weierstrass_ring_hom_lem_27 (τ : ℂ →+* ℂ) hs hs'' e (fun t ↦ (he t).1) hg₂ hg₃
  obtain ⟨L₀, h_step_39855, h_step_29682, h_step_53298, -⟩ := weierstrass_iff_of_complex_lem_2 L₂ hβ
  have h_step_6662 : L'.lattice = L₀.lattice := by
    ext z
    rw [hL', h_step_39855]
  have h_step_34208 : τ β ≠ 0 := (map_ne_zero τ).mpr hβ
  obtain ⟨L₃, h_step_4187, h_step_20188, h_step_21290, -⟩ := weierstrass_iff_of_complex_lem_2 M₂ h_step_34208
  have h_step_52487 : L''.lattice = L₃.lattice := by
    have h_step_51300 : L'.g₂ = L₀.g₂ := by rw [PeriodPair.g₂, PeriodPair.g₂, aux_eq_lem_11127 h_step_6662]
    have h_step_44208 : L'.g₃ = L₀.g₃ := by rw [PeriodPair.g₃, PeriodPair.g₃, aux_eq_lem_11127 h_step_6662]
    refine aux_eq_lem_399 ?_ ?_
    · rw [h₂, h_step_51300, h_step_29682, h_step_20188, hm₂, map_mul, map_pow]
      rfl
    · rw [h₃, h_step_44208, h_step_53298, h_step_21290, h_step_49666, map_mul, map_pow]
      rfl
  exact ⟨L'', s'', fun z ↦ by rw [h_step_52487, h_step_4187], hs'', e, he⟩

private lemma weierstrass_iff_of_ring_hom_complex_lem (τ : ℂ →+* ℂ) (W : WeierstrassCurve ℂ) (L M : PeriodPair)
    (u v : ℂ) :
    aux_sym_2585 (W.map τ) M u = τ (aux_sym_2585 W L v) ∧ weierstrassComplexDef_13 (W.map τ) M u = τ (weierstrassComplexDef_13 W L v) ↔
      M.weierstrassP u = τ (L.weierstrassP v) ∧
        M.derivWeierstrassP u = τ (L.derivWeierstrassP v) := by
  simp only [weierstrassComplexDef_13, aux_sym_2585, map_sub, map_div₀, map_mul, map_ofNat, WeierstrassCurve.map_b₂,
    WeierstrassCurve.map_a₁, WeierstrassCurve.map_a₃]
  constructor
  · rintro ⟨hx, hy⟩
    have hP : M.weierstrassP u = τ (L.weierstrassP v) := by linear_combination hx
    exact ⟨hP, by linear_combination 2 * hy + τ W.a₁ * hP⟩
  · rintro ⟨hP, hD⟩
    rw [hP, hD]
    exact ⟨rfl, rfl⟩

private lemma aux_sym_9602 (hF : weierstrassComplexDef_18) (τ : ℂ →+* ℂ)
    {W : WeierstrassCurve ℂ} {L M : PeriodPair} (hL : weierstrassComplexDef_10 W L)
    (hM : weierstrassComplexDef_10 (W.map τ) M) {u v : ℂ} (aux_sym_6589 : v ∉ L.lattice)
    (h : aux_sym_8733 (W.map τ) M u = auxDef_7842 τ (aux_sym_8733 W L v)) :
    u ∉ M.lattice ∧ M.weierstrassP u = τ (L.weierstrassP v) ∧
      M.derivWeierstrassP u = τ (L.derivWeierstrassP v) := by
  obtain ⟨h₁, e₁⟩ := eq_of_complex_lem_283 hF hL aux_sym_6589
  rw [e₁] at h
  simp only [auxDef_7842] at h
  have hu : u ∉ M.lattice := fun hu ↦ by
    rw [(iff_of_complex_lem_109 hF hM u).2 hu] at h
    exact Point.some_ne_zero _ h.symm
  obtain ⟨h₂, e₂⟩ := eq_of_complex_lem_283 hF hM hu
  rw [e₂, Point.some.injEq] at h
  exact ⟨hu, (weierstrass_iff_of_ring_hom_complex_lem τ W L M u v).1 h⟩

private lemma eq_of_weierstrass_ring_hom_lem_3 (hF : weierstrassComplexDef_18) (τ : ℂ →+* ℂ)
    {W : WeierstrassCurve ℂ} {L M : PeriodPair} (hL : weierstrassComplexDef_10 W L)
    (hM : weierstrassComplexDef_10 (W.map τ) M) {u v : ℂ} (hu : u ∉ M.lattice) (aux_sym_6589 : v ∉ L.lattice)
    (hP : M.weierstrassP u = τ (L.weierstrassP v))
    (hD : M.derivWeierstrassP u = τ (L.derivWeierstrassP v)) :
    aux_sym_8733 (W.map τ) M u = auxDef_7842 τ (aux_sym_8733 W L v) := by
  obtain ⟨h₁, e₁⟩ := eq_of_complex_lem_283 hF hL aux_sym_6589
  obtain ⟨h₂, e₂⟩ := eq_of_complex_lem_283 hF hM hu
  rw [e₁, e₂]
  simp only [auxDef_7842, Point.some.injEq]
  exact (weierstrass_iff_of_ring_hom_complex_lem τ W L M u v).2 ⟨hP, hD⟩

theorem ring_hom_complex_eq_of_weierstrass_lem_5 (hF : weierstrassComplexDef_18) (τ : ℂ ≃+* ℂ)
    {W₁ W₂ W₁' W₂' : WeierstrassCurve ℂ} (h₁ : W₁.map (τ : ℂ →+* ℂ) = W₁')
    (h₂ : W₂.map (τ : ℂ →+* ℂ) = W₂') {L₁ L₂ M₁ M₂ : PeriodPair} (hL₁ : weierstrassComplexDef_10 W₁ L₁)
    (hL₂ : weierstrassComplexDef_10 W₂ L₂) (hM₁ : weierstrassComplexDef_10 W₁' M₁) (hM₂ : weierstrassComplexDef_10 W₂' M₂)
    {β : ℂ} (h_step_45916 : β ≠ 0) (hβ : ∀ ω ∈ L₁.lattice, β * ω ∈ L₂.lattice) :
    (∀ ω ∈ M₁.lattice, τ β * ω ∈ M₂.lattice) ∧
      ∀ (Ψ : W₁.toAffine.Point →+ W₂.toAffine.Point) (h_step_17131 : W₁'.toAffine.Point →+ W₂'.toAffine.Point),
        (∀ z, Ψ (aux_sym_8733 W₁ L₁ z) = aux_sym_8733 W₂ L₂ (β * z)) →
        (∀ z, h_step_17131 (aux_sym_8733 W₁' M₁ z) = aux_sym_8733 W₂' M₂ (τ β * z)) →
        ∀ P, auxDef_8265 (τ : ℂ →+* ℂ) h₂ (Ψ P) = h_step_17131 (auxDef_8265 (τ : ℂ →+* ℂ) h₁ P) := by
  subst h₁ h₂
  obtain ⟨L', hL', -⟩ := weierstrass_iff_of_complex_lem_2 L₂ h_step_45916
  obtain ⟨s, hs⟩ := complex_finset_exists_lem (L := L₁) (L' := L') fun ω hω ↦ (hL' ω).mpr (hβ ω hω)
  obtain ⟨L'', s'', h_step_21556, hs'', e, he⟩ :=
    weierstrass_ring_hom_iff_lem hF τ hL₁ hL₂ hM₁ hM₂ h_step_45916 hL' hs
  refine ⟨fun ω hω ↦ (h_step_21556 ω).mp (hs''.1 hω), fun Ψ h_step_17131 hΨ h_step_44832 P ↦ ?_⟩
  change auxDef_7842 (τ : ℂ →+* ℂ) (Ψ P) = h_step_17131 (auxDef_7842 (τ : ℂ →+* ℂ) P)
  have h_step_34208 : τ β ≠ 0 := (map_ne_zero τ).2 h_step_45916
  have h0 : ∀ {W : WeierstrassCurve ℂ} {L : PeriodPair}, weierstrassComplexDef_10 W L →
      ∀ w ∈ L.lattice, aux_sym_8733 W L w = 0 := fun hL w hw ↦
    (iff_of_complex_lem_109 hF hL w).2 hw
  have hsub : ∀ {W : WeierstrassCurve ℂ} {L : PeriodPair}, weierstrassComplexDef_10 W L → ∀ z w,
      aux_sym_8733 W L (z - w) = aux_sym_8733 W L z - aux_sym_8733 W L w := fun hL z w ↦
    map_sub (complexDef_458 hF hL) z w
  have h_step_7638 : ∀ {W : WeierstrassCurve ℂ},
      auxDef_7842 (τ : ℂ →+* ℂ) (0 : W.toAffine.Point) = 0 := fun {_} ↦ rfl
  have aux_sym_5060 : ∀ P Q : W₁.toAffine.Point, auxDef_7842 (τ : ℂ →+* ℂ) (P - Q) =
      auxDef_7842 (τ : ℂ →+* ℂ) P - auxDef_7842 (τ : ℂ →+* ℂ) Q :=
    map_sub (auxDef_9259 (τ : ℂ →+* ℂ))
  have hinj := aux_injective_lem_267 (τ : ℂ →+* ℂ) (W := W₁)
  obtain ⟨z, rfl⟩ := aux_surjective_lem_66 hF hL₁ P
  obtain ⟨z', h_step_32892⟩ := aux_surjective_lem_66 hF hM₁
    (auxDef_7842 (τ : ℂ →+* ℂ) (aux_sym_8733 W₁ L₁ z))
  rw [← h_step_32892, hΨ, h_step_44832]
  have h_step_6494 : ∀ t : s, aux_sym_8733 (W₁.map (τ : ℂ →+* ℂ)) M₁ (z' - e t) =
      auxDef_7842 (τ : ℂ →+* ℂ) (aux_sym_8733 W₁ L₁ (z - t)) := fun t ↦ by
    rw [hsub hM₁, hsub hL₁, aux_sym_5060, h_step_32892, (he t).2]
  have aux_sym_5181 : z ∈ L'.lattice ↔ z' ∈ L''.lattice := by
    constructor
    · intro hz
      rcases hs.2.2.2 z hz with aux_sym_10234 | ⟨t, ht, hzt⟩
      · have h1 : aux_sym_8733 (W₁.map (τ : ℂ →+* ℂ)) M₁ z' = 0 := by
          rw [h_step_32892, h0 hL₁ z aux_sym_10234, h_step_7638]
        exact hs''.1 ((iff_of_complex_lem_109 hF hM₁ z').1 h1)
      · have h1 : aux_sym_8733 (W₁.map (τ : ℂ →+* ℂ)) M₁ (z' - e ⟨t, ht⟩) = 0 := by
          rw [h_step_6494, h0 hL₁ _ hzt, h_step_7638]
        have h2 := hs''.1 ((iff_of_complex_lem_109 hF hM₁ _).1 h1)
        simpa using add_mem h2 (hs''.2.1 _ (e ⟨t, ht⟩).2).1
    · intro hz
      rcases hs''.2.2.2 z' hz with aux_sym_10234 | ⟨t'', ht'', hzt⟩
      · have h1 : aux_sym_8733 W₁ L₁ z = 0 := hinj (by rw [← h_step_32892, h0 hM₁ _ aux_sym_10234, h_step_7638])
        exact hs.1 ((iff_of_complex_lem_109 hF hL₁ z).1 h1)
      · obtain ⟨t, ht⟩ : ∃ t : s, e t = ⟨t'', ht''⟩ := e.surjective _
        have h1 : aux_sym_8733 W₁ L₁ (z - t) = 0 := by
          apply hinj
          rw [← h_step_6494, ht, h_step_7638]
          exact h0 hM₁ _ hzt
        have h2 := hs.1 ((iff_of_complex_lem_109 hF hL₁ _).1 h1)
        simpa using add_mem h2 (hs.2.1 _ t.2).1
  by_cases hz : z ∈ L'.lattice
  · rw [h0 hL₂ _ ((hL' z).1 hz), h0 hM₂ _ ((h_step_21556 z').1 (aux_sym_5181.1 hz)), h_step_7638]
  have aux_sym_10234 : z ∉ L₁.lattice := fun h ↦ hz (hs.1 h)
  have hzt : ∀ t : s, z - t ∉ L₁.lattice := fun t h ↦
    hz (by simpa using add_mem (hs.1 h) (hs.2.1 _ t.2).1)
  obtain ⟨-, hP0, hD0⟩ := aux_sym_9602 hF _ hL₁ hM₁ aux_sym_10234 h_step_32892
  have h_step_26073 : ∀ t : s, M₁.weierstrassP (z' - e t) = τ (L₁.weierstrassP (z - t)) := fun t ↦
    (aux_sym_9602 hF _ hL₁ hM₁ (hzt t) (h_step_6494 t)).2.1
  have h_step_21322 : ∀ t : s, M₁.derivWeierstrassP (z' - e t) = τ (L₁.derivWeierstrassP (z - t)) :=
    fun t ↦ (aux_sym_9602 hF _ hL₁ hM₁ (hzt t) (h_step_6494 t)).2.2
  have hPe : ∀ t : s, M₁.weierstrassP (e t) = τ (L₁.weierstrassP t) := fun t ↦ (he t).1
  obtain ⟨A₁, A₂⟩ := weierstrass_sum_eq_of_complex_lem h_step_45916 hL' hs z
  obtain ⟨B₁, B₂⟩ := weierstrass_sum_eq_of_complex_lem h_step_34208 h_step_21556 hs'' z'
  refine (eq_of_weierstrass_ring_hom_lem_3 hF _ hL₂ hM₂ (fun h ↦ aux_sym_5181.not.mp hz
    ((h_step_21556 z').2 h)) (fun h ↦ hz ((hL' z).2 h)) ?_ ?_).symm
  · rw [B₁, A₁, ← Finset.sum_coe_sort s'', ← e.sum_comp, ← Finset.sum_coe_sort s]
    simp only [RingHom.coe_coe, map_mul, map_pow, map_inv₀, map_add, map_sum, map_sub, hP0, h_step_26073,
      hPe]
  · rw [B₂, A₂, ← Finset.sum_coe_sort s'', ← e.sum_comp, ← Finset.sum_coe_sort s]
    simp only [RingHom.coe_coe, map_mul, map_pow, map_inv₀, map_add, map_sum, hD0, h_step_21322]

end AuxNs3019.AuxNs273
