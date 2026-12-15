module
public import Proofs.ArtinGalois.PolynomialRingsNs518FinrankCardStruct8

@[expose] public section

noncomputable section

namespace Arithmetic2.PolynomialRingsNs518

open Module

namespace ArtinGaloisNs1438

theorem artin_galois_eq_lem_1782 {F : Type} [Field F] [NumberField F] {T : Finset F}
    (hT : IntermediateField.adjoin ℚ (T : Set F) = ⊤) {σ τ : F →ₐ[ℚ] ℂ}
    (h : ∀ t ∈ T, σ t = τ t) : σ = τ := by
  exact AlgHom.ext_of_adjoin_eq_top (IntermediateField.adjoin_eq_top_iff.mp hT) fun t ht => h t ht

end ArtinGaloisNs1438

open ArtinGaloisNs1438 in
theorem artin_galois_eq_lem_8412 : ArtinGaloisNs1438 := by
  intro h_eq_hyp_3728 h_eq_hyp_8170 F _ _ T hT
  classical
  set d := finrank ℚ F
  set n := T.card
  let e : T ≃ Fin n := T.equivFin
  let v : (F →ₐ[ℚ] ℂ) × (F →ₐ[ℚ] ℂ) → Fin n → ℂ := fun p i => p.1 (e.symm i) - p.2 (e.symm i)
  let L : Finset (Fin n → ℂ) := (Finset.univ.filter fun p : (F →ₐ[ℚ] ℂ) × (F →ₐ[ℚ] ℂ) => p.1 ≠ p.2).image v
  have hL : ∀ l ∈ L, l ≠ 0 := by
    intro l hl h_ne_zero_hyp_608
    obtain ⟨⟨σ, τ⟩, hp, rfl⟩ := Finset.mem_image.mp hl
    refine (Finset.mem_filter.mp hp).2 (artin_galois_eq_lem_1782 hT fun t ht => ?_)
    have := congrFun h_ne_zero_hyp_608 (e ⟨t, ht⟩)
    simpa [v, sub_eq_zero] using this
  have hcard : L.card ≤ d ^ 2 := by
    calc L.card ≤ (Finset.univ.filter fun p : (F →ₐ[ℚ] ℂ) × (F →ₐ[ℚ] ℂ) => p.1 ≠ p.2).card :=
          Finset.card_image_le
      _ ≤ Fintype.card ((F →ₐ[ℚ] ℂ) × (F →ₐ[ℚ] ℂ)) := Finset.card_le_univ _
      _ = d ^ 2 := by rw [Fintype.card_prod, AlgHom.card, sq]
  obtain ⟨c, hc, prop_fld_2202⟩ := h_eq_hyp_3728 ℂ n (d ^ 2) L hL hcard
  let c' : F → ℕ := fun x => if h : x ∈ T then c (e ⟨x, h⟩) else 0
  refine ⟨c', fun t => ?_, h_eq_hyp_8170 F _ fun σ τ hστ => ?_⟩
  · by_cases h : t ∈ T
    · simp only [c', h, ↓reduceDIte]; exact hc _
    · simp [c', h]
  · by_contra coeff_ne_zero_of_val_lem
    apply prop_fld_2202 (v (σ, τ)) (Finset.mem_image_of_mem v (Finset.mem_filter.mpr ⟨Finset.mem_univ _, coeff_ne_zero_of_val_lem⟩))
    have hsum : ∀ g : F → ℂ, ∑ t ∈ T, g t = ∑ i : Fin n, g (e.symm i) := by
      intro g
      rw [← Finset.sum_coe_sort T g]
      exact (Equiv.sum_comp e.symm (fun t : T => g t)).symm
    have hc' : ∀ i : Fin n, c' (e.symm i) = c i := by
      intro i
      simp [c', e]
    have key : σ (∑ t ∈ T, (c' t : F) * t) - τ (∑ t ∈ T, (c' t : F) * t) =
        ∑ i : Fin n, (c i : ℂ) * v (σ, τ) i := by
      simp only [map_sum, map_mul, map_natCast, ← Finset.sum_sub_distrib, ← mul_sub]
      rw [hsum]
      refine Finset.sum_congr rfl fun i _ => ?_
      rw [hc']
    rw [← key, hστ, sub_self]

end Arithmetic2.PolynomialRingsNs518
