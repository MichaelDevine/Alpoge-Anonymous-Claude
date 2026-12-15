module
public import Proofs.AbelianHeights.CorollariesAbelianHeightsEqPart7

@[expose] public section

noncomputable section

namespace Corollaries

open NumberField IsDedekindDomain Real Module Polynomial AbcStatement

private lemma deriv_eq_of_separable_lem {P Q : ℂ[X]} (hQ : Q.Separable)
    (hP : derivative P ≠ 0) {z : ℂ} (hz : (Q.comp P).IsRoot z) :
    (derivative P).rootMultiplicity z = (Q.comp P).rootMultiplicity z - 1 := by
  set α := P.eval z
  have hα : Q.IsRoot α := by simpa [IsRoot, eval_comp, α] using hz
  set g₁ := Q /ₘ (X - C α)
  have h_step_hyp_19758 : (X - C α) * g₁ = Q := mul_divByMonic_eq_iff_isRoot.mpr hα
  have hg₁ : g₁.eval α ≠ 0 := by
    intro h
    obtain ⟨q, hq⟩ := dvd_iff_isRoot.mpr h
    have hsq : (X - C α) * (X - C α) ∣ Q := ⟨q, by rw [← h_step_hyp_19758, hq]; ring⟩
    exact not_isUnit_X_sub_C α (hQ.squarefree _ hsq)
  have hPα : derivative (P - C α) = derivative P := by simp
  have h_ne_zero_hyp_1244 : P - C α ≠ 0 := fun h ↦ hP (by rw [← hPα, h, derivative_zero])
  have h_not_hyp_62 : ¬ (g₁.comp P).IsRoot z := by simpa [IsRoot, eval_comp] using hg₁
  have h_ne_zero_hyp_482 : g₁.comp P ≠ 0 := fun h ↦ h_not_hyp_62 (by rw [h]; simp [IsRoot])
  have hF : Q.comp P = (P - C α) * g₁.comp P := by
    rw [← h_step_hyp_19758, mul_comp, sub_comp, X_comp, C_comp]
  have witt_subspace_prop_of_mvpoly_poly_lem_138 : (P - C α).IsRoot z := by simp [IsRoot, α]
  rw [← hPα, derivative_rootMultiplicity_of_root witt_subspace_prop_of_mvpoly_poly_lem_138, hF,
    rootMultiplicity_mul (mul_ne_zero h_ne_zero_hyp_1244 h_ne_zero_hyp_482), rootMultiplicity_eq_zero h_not_hyp_62, add_zero]

theorem linear_recurrence_eq_lem_236 : IsDerivSeparableNatDegExistsPred2 := by
  intro p g hp hg polynomialRingsDef_1086
  set φ := algebraMap ℚ ℂ
  have hp' : derivative p ≠ 0 := by
    intro h
    have := congrArg natDegree (eq_C_of_derivative_eq_zero h)
    rw [natDegree_C] at this
    omega
  have hF0 : g.comp p ≠ 0 := by
    rw [Ne, comp_eq_zero_iff, not_or, not_and]
    refine ⟨hg.ne_zero, fun _ h ↦ ?_⟩
    have := congrArg natDegree h
    rw [natDegree_C] at this
    omega
  set P := p.map φ
  set Q := g.map φ
  have h_step_hyp_16332 : (g.comp p).map φ = Q.comp P := Polynomial.map_comp _ _ _
  have h_step_hyp_16166 : (derivative p).map φ = derivative P := (derivative_map _ _).symm
  have h_step_hyp_22486 : ∀ z, (derivative P).IsRoot z → (Q.comp P).IsRoot z := by
    intro z hz
    have := polynomialRingsDef_1086 z (by rwa [aeval_def, eval₂_eq_eval_map, h_step_hyp_16166])
    simpa [IsRoot, eval_comp, P, Q, φ, eval_map_algebraMap] using this
  have hP' : derivative P ≠ 0 := by rw [← h_step_hyp_16166]; exact Polynomial.map_ne_zero hp'
  have hQ : Q.Separable := hg.map
  have h_ne_zero_hyp_744 : Q.comp P ≠ 0 := by rw [← h_step_hyp_16332]; exact Polynomial.map_ne_zero hF0
  have key := fun z hz ↦ deriv_eq_of_separable_lem hQ hP' (z := z) hz
  have hdvd : derivative P ∣ Q.comp P := by
    classical
    rw [IsAlgClosed.dvd_iff_roots_le_roots hP' h_ne_zero_hyp_744, Multiset.le_iff_count]
    intro z
    simp only [count_roots]
    by_cases hz : (derivative P).IsRoot z
    · rw [key z (h_step_hyp_22486 z hz)]
      omega
    · rw [rootMultiplicity_eq_zero hz]
      omega
  obtain ⟨G, hG⟩ := (map_dvd_map' φ (x := derivative p) (y := g.comp p)).mp
    (by rw [h_step_hyp_16166, h_step_hyp_16332]; exact hdvd)
  have hFG : Q.comp P = derivative P * G.map φ := by rw [← h_step_hyp_16332, hG, Polynomial.map_mul, h_step_hyp_16166]
  have h_ne_zero_hyp_1506 : G.map φ ≠ 0 := fun h ↦ h_ne_zero_hyp_744 (by rw [hFG, h, mul_zero])
  have h_step_hyp_6248 : ∀ z, (G.map φ).rootMultiplicity z = if (Q.comp P).IsRoot z then 1 else 0 := by
    intro z
    have hm := rootMultiplicity_mul (x := z) (hFG ▸ h_ne_zero_hyp_744)
    rw [← hFG] at hm
    split_ifs with hz
    · have h1 := key z hz
      have h2 : 0 < (Q.comp P).rootMultiplicity z := (rootMultiplicity_pos h_ne_zero_hyp_744).2 hz
      omega
    · rw [rootMultiplicity_eq_zero hz] at hm
      omega
  refine ⟨G, hG, ?_, (g.comp p).natDegree, ?_⟩
  · classical
    rw [← separable_map φ, ← nodup_roots_iff_of_splits h_ne_zero_hyp_1506 (IsAlgClosed.splits _),
      Multiset.nodup_iff_count_le_one]
    intro z
    rw [count_roots, h_step_hyp_6248]
    split_ifs <;> omega
  · classical
    rw [← map_dvd_map' φ, Polynomial.map_pow, h_step_hyp_16332,
      IsAlgClosed.dvd_iff_roots_le_roots h_ne_zero_hyp_744 (pow_ne_zero _ h_ne_zero_hyp_1506), Multiset.le_iff_count]
    intro z
    rw [roots_pow, Multiset.count_nsmul, count_roots (G.map φ), h_step_hyp_6248]
    split_ifs with hz
    · calc _ ≤ Multiset.card (Q.comp P).roots := Multiset.count_le_card _ _
        _ ≤ (Q.comp P).natDegree := card_roots' _
        _ = _ := by rw [← h_step_hyp_16332, natDegree_map, mul_one]
    · rw [count_roots, rootMultiplicity_eq_zero hz]
      simp

end Corollaries
