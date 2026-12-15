module
public import Proofs.AbelianHeights.CorollariesAbelianHeightsEqPart13
public import Proofs.AbelianHeights.CorollariesAbelianHeights64
public import Proofs.AbelianHeights.CorollariesAbelianHeights346
public import Proofs.AbelianHeights.CorollariesAbelianHeightsExistsPart3
public import Proofs.AbelianHeights.CorollariesAbelianHeightsNe

@[expose] public section

namespace Corollaries

open WeierstrassCurve WeierstrassCurve.Affine

variable {W₁ W₂ : WeierstrassCurve ℂ} (τ : ℂ ≃+* ℂ) {L₁ L₂ : PeriodPair}

private lemma abelian_heights_eq_lem_1596 {P Q : PeriodPair} (h : P.lattice = Q.lattice) (n : ℕ) :
    P.G n = Q.G n := by
  rw [PeriodPair.G, PeriodPair.G, ← (LinearEquiv.ofEq _ _ h).toEquiv.tsum_eq]
  rfl

private lemma abelian_heights_eq_lem_2076 {P Q : PeriodPair} (h : P.lattice = Q.lattice) :
    P.g₂ = Q.g₂ := by
  rw [PeriodPair.g₂, PeriodPair.g₂, abelian_heights_eq_lem_1596 h]

private lemma abelian_heights_eq_lem_2410 {P Q : PeriodPair} (h : P.lattice = Q.lattice) :
    P.g₃ = Q.g₃ := by
  rw [PeriodPair.g₃, PeriodPair.g₃, abelian_heights_eq_lem_1596 h]

private lemma abelian_heights_eq_lem_1992 {f : ℂ →+* ℂ} {W : WeierstrassCurve ℂ} {L : PeriodPair}
    (hL : IsAbelianHeightsEqPred336 W L) (hf : W.map f = W) : f L.g₂ = L.g₂ := by
  have h := congrArg WeierstrassCurve.c₄ hf
  rw [WeierstrassCurve.map_c₄] at h
  rw [hL.1, map_div₀, h, map_ofNat]

private lemma abelian_heights_eq_lem_66 {f : ℂ →+* ℂ} {W : WeierstrassCurve ℂ} {L : PeriodPair}
    (hL : IsAbelianHeightsEqPred336 W L) (hf : W.map f = W) : f L.g₃ = L.g₃ := by
  have h := congrArg WeierstrassCurve.c₆ hf
  rw [WeierstrassCurve.map_c₆] at h
  rw [hL.2, map_div₀, h, map_ofNat]

private lemma abelian_heights_eq_lem_394 {f : ℂ →+* ℂ} {L L' L'' : PeriodPair} {s s'' : Finset ℂ}
    (hs : IsAbelianHeightsExistsPred136 L L' s) (hs'' : IsAbelianHeightsExistsPred136 L L'' s'') (e : s ≃ s'')
    (he : ∀ t : s, L.weierstrassP (e t) = f (L.weierstrassP t)) (hg₂ : f L.g₂ = L.g₂) :
    L''.g₂ = f L'.g₂ := by
  rw [sum_mem_lem_284 hs'', sum_mem_lem_284 hs, map_add, map_sum, hg₂,
    ← Finset.sum_coe_sort s'', ← Finset.sum_coe_sort s, ← e.sum_comp]
  congr 1
  refine Finset.sum_congr rfl fun t _ ↦ ?_
  rw [he t, map_sub, map_mul, map_mul, map_pow, map_ofNat, map_ofNat, hg₂]

private lemma abelian_heights_eq_lem_2892 {f : ℂ →+* ℂ} {L L' L'' : PeriodPair} {s s'' : Finset ℂ}
    (hs : IsAbelianHeightsExistsPred136 L L' s) (hs'' : IsAbelianHeightsExistsPred136 L L'' s'') (e : s ≃ s'')
    (he : ∀ t : s, L.weierstrassP (e t) = f (L.weierstrassP t)) (hg₂ : f L.g₂ = L.g₂)
    (hg₃ : f L.g₃ = L.g₃) : L''.g₃ = f L'.g₃ := by
  rw [sum_mem_lem_354 hs'', sum_mem_lem_354 hs, map_add, map_sum, hg₃,
    ← Finset.sum_coe_sort s'', ← Finset.sum_coe_sort s, ← e.sum_comp]
  congr 1
  refine Finset.sum_congr rfl fun t _ ↦ ?_
  simp only [he t, map_sub, map_mul, map_pow, map_ofNat, hg₂, hg₃]

private lemma abelian_heights_eq_lem_1658 {f : ℂ →+* ℂ} {W W' : WeierstrassCurve ℂ}
    (h : W.map f = W') {L L₁ : PeriodPair} {t u : ℂ}
    (hu : matrixMatrixDef_236 (W.map f) L₁ u = schemesCurvesDef_512 f (matrixMatrixDef_236 W L t)) :
    matrixMatrixDef_236 W' L₁ u = IsAbelianHeightsExistsPred162 f h (matrixMatrixDef_236 W L t) := by
  subst h
  exact hu

theorem abelian_heights_eq_lem_1214 (hF : IsAbelianHeightsExistsPred152) (hτ₁ : W₁.map (τ : ℂ →+* ℂ) = W₁)
    (hτ₂ : W₂.map (τ : ℂ →+* ℂ) = W₂) (hL₁ : IsAbelianHeightsEqPred336 W₁ L₁)
    (hL₂ : IsAbelianHeightsEqPred336 W₂ L₂) {L' : PeriodPair} {β : ℂ} (hβ : β ≠ 0)
    (hL' : ∀ z, z ∈ L'.lattice ↔ β * z ∈ L₂.lattice) {s : Finset ℂ} (hs : IsAbelianHeightsExistsPred136 L₁ L' s) :
    ∃ (L'' : PeriodPair) (s'' : Finset ℂ), (∀ z, z ∈ L''.lattice ↔ τ β * z ∈ L₂.lattice) ∧
      IsAbelianHeightsExistsPred136 L₁ L'' s'' ∧ ∃ e : s ≃ s'', ∀ t : s,
        matrixMatrixDef_236 W₁ L₁ (e t) = IsAbelianHeightsExistsPred162 (τ : ℂ →+* ℂ) hτ₁ (matrixMatrixDef_236 W₁ L₁ t) := by
  have h_step_hyp_52496 : IsAbelianHeightsEqPred336 (W₁.map (τ : ℂ →+* ℂ)) L₁ := by rw [hτ₁]; exact hL₁
  obtain ⟨L'', s'', hs'', e, he⟩ := abelian_heights_eq_lem_2564 hF (τ : ℂ →+* ℂ) hL₁ h_step_hyp_52496 hs
  have hg₂ := abelian_heights_eq_lem_1992 hL₁ hτ₁
  have hg₃ := abelian_heights_eq_lem_66 hL₁ hτ₁
  have h₂ := abelian_heights_eq_lem_394 hs hs'' e (fun t ↦ (he t).1) hg₂
  have h₃ := abelian_heights_eq_lem_2892 hs hs'' e (fun t ↦ (he t).1) hg₂ hg₃
  obtain ⟨L₀, h_lt_hyp_1648, h_step_hyp_33702, h_step_hyp_60216, -⟩ := deriv_iff_lem_18 L₂ hβ
  have h_step_hyp_7594 : L'.lattice = L₀.lattice := by
    ext z
    rw [hL', h_lt_hyp_1648]
  have h_step_hyp_38728 : τ β ≠ 0 := (map_ne_zero τ).mpr hβ
  obtain ⟨L₃, h_step_hyp_4766, h_le_hyp_5618, h_step_hyp_24026, -⟩ := deriv_iff_lem_18 L₂ h_step_hyp_38728
  have h_step_hyp_59322 : L''.lattice = L₃.lattice := by
    refine abelian_heights_eq_lem_48 ?_ ?_
    · rw [h₂, abelian_heights_eq_lem_2076 h_step_hyp_7594, h_step_hyp_33702, map_mul, map_pow,
        abelian_heights_eq_lem_1992 hL₂ hτ₂, h_le_hyp_5618]
      rfl
    · rw [h₃, abelian_heights_eq_lem_2410 h_step_hyp_7594, h_step_hyp_60216, map_mul, map_pow,
        abelian_heights_eq_lem_66 hL₂ hτ₂, h_step_hyp_24026]
      rfl
  refine ⟨L'', s'', fun z ↦ by rw [h_step_hyp_59322, h_step_hyp_4766], hs'', e, fun t ↦ ?_⟩
  exact abelian_heights_eq_lem_1658 hτ₁ (he t).2

theorem abelian_heights_mem_lem_140 (hF : IsAbelianHeightsExistsPred152) (hτ₁ : W₁.map (τ : ℂ →+* ℂ) = W₁)
    (hτ₂ : W₂.map (τ : ℂ →+* ℂ) = W₂) (hL₁ : IsAbelianHeightsEqPred336 W₁ L₁)
    (hL₂ : IsAbelianHeightsEqPred336 W₂ L₂) {β : ℂ} (hβ : ∀ ω ∈ L₁.lattice, β * ω ∈ L₂.lattice) :
    ∀ ω ∈ L₁.lattice, τ β * ω ∈ L₂.lattice := by
  rcases eq_or_ne β 0 with rfl | h_ne_zero_hyp_1696
  · intro ω _
    rw [map_zero, zero_mul]
    exact zero_mem _
  obtain ⟨L', hL', -⟩ := deriv_iff_lem_18 L₂ h_ne_zero_hyp_1696
  obtain ⟨s, hs⟩ := core_arithmetic_prop_lem_1794 (L := L₁) (L' := L') fun ω hω ↦ (hL' ω).mpr (hβ ω hω)
  obtain ⟨L'', s'', h_step_hyp_24320, hs'', -⟩ := abelian_heights_eq_lem_1214 τ hF hτ₁ hτ₂ hL₁ hL₂ h_ne_zero_hyp_1696 hL' hs
  exact fun ω hω ↦ (h_step_hyp_24320 ω).mp (hs''.1 hω)

end Corollaries
