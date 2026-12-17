module
public import Proofs.Weierstrass.WeierstrassSubmoduleRingHomEq
public import Proofs.Weierstrass.WeierstrassComplexFinset2
public import Proofs.Weierstrass.WeierstrassLinIndepComplex
public import Proofs.Weierstrass.WeierstrassRingHom
public import Proofs.Weierstrass.WeierstrassComplexNhdsNe

@[expose] public section

namespace AuxNs3019

open WeierstrassCurve WeierstrassCurve.Affine

variable {W₁ W₂ : WeierstrassCurve ℂ} (τ : ℂ ≃+* ℂ) {L₁ L₂ : PeriodPair}

private lemma aux_eq_lem_8052 {P Q : PeriodPair} (h : P.lattice = Q.lattice) (n : ℕ) :
    P.G n = Q.G n := by
  rw [PeriodPair.G, PeriodPair.G, ← (LinearEquiv.ofEq _ _ h).toEquiv.tsum_eq]
  rfl

private lemma aux_eq_lem_10677 {P Q : PeriodPair} (h : P.lattice = Q.lattice) :
    P.g₂ = Q.g₂ := by
  rw [PeriodPair.g₂, PeriodPair.g₂, aux_eq_lem_8052 h]

private lemma aux_eq_lem_12408 {P Q : PeriodPair} (h : P.lattice = Q.lattice) :
    P.g₃ = Q.g₃ := by
  rw [PeriodPair.g₃, PeriodPair.g₃, aux_eq_lem_8052 h]

private lemma eq_of_weierstrass_ring_hom_lem_18 {f : ℂ →+* ℂ} {W : WeierstrassCurve ℂ} {L : PeriodPair}
    (hL : weierstrassComplexDef_10 W L) (hf : W.map f = W) : f L.g₂ = L.g₂ := by
  have h := congrArg WeierstrassCurve.c₄ hf
  rw [WeierstrassCurve.map_c₄] at h
  rw [hL.1, map_div₀, h, map_ofNat]

private lemma eq_of_weierstrass_ring_hom_lem {f : ℂ →+* ℂ} {W : WeierstrassCurve ℂ} {L : PeriodPair}
    (hL : weierstrassComplexDef_10 W L) (hf : W.map f = W) : f L.g₃ = L.g₃ := by
  have h := congrArg WeierstrassCurve.c₆ hf
  rw [WeierstrassCurve.map_c₆] at h
  rw [hL.2, map_div₀, h, map_ofNat]

private lemma eq_of_weierstrass_ring_hom_lem_6 {f : ℂ →+* ℂ} {L L' L'' : PeriodPair} {s s'' : Finset ℂ}
    (hs : complexFinsetDef_9 L L' s) (hs'' : complexFinsetDef_9 L L'' s'') (e : s ≃ s'')
    (he : ∀ t : s, L.weierstrassP (e t) = f (L.weierstrassP t)) (hg₂ : f L.g₂ = L.g₂) :
    L''.g₂ = f L'.g₂ := by
  rw [weierstrass_sum_eq_lem hs'', weierstrass_sum_eq_lem hs, map_add, map_sum, hg₂,
    ← Finset.sum_coe_sort s'', ← Finset.sum_coe_sort s, ← e.sum_comp]
  congr 1
  refine Finset.sum_congr rfl fun t _ ↦ ?_
  rw [he t, map_sub, map_mul, map_mul, map_pow, map_ofNat, map_ofNat, hg₂]

private lemma eq_of_weierstrass_ring_hom_lem_22 {f : ℂ →+* ℂ} {L L' L'' : PeriodPair} {s s'' : Finset ℂ}
    (hs : complexFinsetDef_9 L L' s) (hs'' : complexFinsetDef_9 L L'' s'') (e : s ≃ s'')
    (he : ∀ t : s, L.weierstrassP (e t) = f (L.weierstrassP t)) (hg₂ : f L.g₂ = L.g₂)
    (hg₃ : f L.g₃ = L.g₃) : L''.g₃ = f L'.g₃ := by
  rw [weierstrass_sum_eq_lem_2 hs'', weierstrass_sum_eq_lem_2 hs, map_add, map_sum, hg₃,
    ← Finset.sum_coe_sort s'', ← Finset.sum_coe_sort s, ← e.sum_comp]
  congr 1
  refine Finset.sum_congr rfl fun t _ ↦ ?_
  simp only [he t, map_sub, map_mul, map_pow, map_ofNat, hg₂, hg₃]

private lemma eq_of_weierstrass_ring_hom_lem_15 {f : ℂ →+* ℂ} {W W' : WeierstrassCurve ℂ}
    (h : W.map f = W') {L L₁ : PeriodPair} {t u : ℂ}
    (hu : aux_sym_8733 (W.map f) L₁ u = auxDef_7842 f (aux_sym_8733 W L t)) :
    aux_sym_8733 W' L₁ u = auxDef_8265 f h (aux_sym_8733 W L t) := by
  subst h
  exact hu

theorem ring_hom_complex_iff_lem_4 (hF : weierstrassComplexDef_18) (hτ₁ : W₁.map (τ : ℂ →+* ℂ) = W₁)
    (hτ₂ : W₂.map (τ : ℂ →+* ℂ) = W₂) (hL₁ : weierstrassComplexDef_10 W₁ L₁)
    (hL₂ : weierstrassComplexDef_10 W₂ L₂) {L' : PeriodPair} {β : ℂ} (hβ : β ≠ 0)
    (hL' : ∀ z, z ∈ L'.lattice ↔ β * z ∈ L₂.lattice) {s : Finset ℂ} (hs : complexFinsetDef_9 L₁ L' s) :
    ∃ (L'' : PeriodPair) (s'' : Finset ℂ), (∀ z, z ∈ L''.lattice ↔ τ β * z ∈ L₂.lattice) ∧
      complexFinsetDef_9 L₁ L'' s'' ∧ ∃ e : s ≃ s'', ∀ t : s,
        aux_sym_8733 W₁ L₁ (e t) = auxDef_8265 (τ : ℂ →+* ℂ) hτ₁ (aux_sym_8733 W₁ L₁ t) := by
  have h_step_46473 : weierstrassComplexDef_10 (W₁.map (τ : ℂ →+* ℂ)) L₁ := by rw [hτ₁]; exact hL₁
  obtain ⟨L'', s'', hs'', e, he⟩ := weierstrass_complex_eq_of_ring_hom_lem hF (τ : ℂ →+* ℂ) hL₁ h_step_46473 hs
  have hg₂ := eq_of_weierstrass_ring_hom_lem_18 hL₁ hτ₁
  have hg₃ := eq_of_weierstrass_ring_hom_lem hL₁ hτ₁
  have h₂ := eq_of_weierstrass_ring_hom_lem_6 hs hs'' e (fun t ↦ (he t).1) hg₂
  have h₃ := eq_of_weierstrass_ring_hom_lem_22 hs hs'' e (fun t ↦ (he t).1) hg₂ hg₃
  obtain ⟨L₀, h_step_39855, h_step_29682, h_step_53298, -⟩ := weierstrass_iff_of_complex_lem_2 L₂ hβ
  have h_step_6662 : L'.lattice = L₀.lattice := by
    ext z
    rw [hL', h_step_39855]
  have h_step_34208 : τ β ≠ 0 := (map_ne_zero τ).mpr hβ
  obtain ⟨L₃, h_step_4187, h_step_20188, h_step_21290, -⟩ := weierstrass_iff_of_complex_lem_2 L₂ h_step_34208
  have h_step_52487 : L''.lattice = L₃.lattice := by
    refine aux_eq_lem_399 ?_ ?_
    · rw [h₂, aux_eq_lem_10677 h_step_6662, h_step_29682, map_mul, map_pow,
        eq_of_weierstrass_ring_hom_lem_18 hL₂ hτ₂, h_step_20188]
      rfl
    · rw [h₃, aux_eq_lem_12408 h_step_6662, h_step_53298, map_mul, map_pow,
        eq_of_weierstrass_ring_hom_lem hL₂ hτ₂, h_step_21290]
      rfl
  refine ⟨L'', s'', fun z ↦ by rw [h_step_52487, h_step_4187], hs'', e, fun t ↦ ?_⟩
  exact eq_of_weierstrass_ring_hom_lem_15 hτ₁ (he t).2

theorem mem_of_ring_hom_complex_lem_27 (hF : weierstrassComplexDef_18) (hτ₁ : W₁.map (τ : ℂ →+* ℂ) = W₁)
    (hτ₂ : W₂.map (τ : ℂ →+* ℂ) = W₂) (hL₁ : weierstrassComplexDef_10 W₁ L₁)
    (hL₂ : weierstrassComplexDef_10 W₂ L₂) {β : ℂ} (hβ : ∀ ω ∈ L₁.lattice, β * ω ∈ L₂.lattice) :
    ∀ ω ∈ L₁.lattice, τ β * ω ∈ L₂.lattice := by
  rcases eq_or_ne β 0 with rfl | h_step_45916
  · intro ω _
    rw [map_zero, zero_mul]
    exact zero_mem _
  obtain ⟨L', hL', -⟩ := weierstrass_iff_of_complex_lem_2 L₂ h_step_45916
  obtain ⟨s, hs⟩ := complex_finset_exists_lem (L := L₁) (L' := L') fun ω hω ↦ (hL' ω).mpr (hβ ω hω)
  obtain ⟨L'', s'', h_step_21556, hs'', -⟩ := ring_hom_complex_iff_lem_4 τ hF hτ₁ hτ₂ hL₁ hL₂ h_step_45916 hL' hs
  exact fun ω hω ↦ (h_step_21556 ω).mp (hs''.1 hω)

end AuxNs3019
