module
public import Proofs.MvPolynomial.MvpolyExpLog

@[expose] public section

noncomputable section
namespace aux_sym_5167.V.AuxNs1303.AuxNs47
open MvPolynomial aux_sym_5167.V.aux_sym_7037
open Fintype (card)

private theorem of_mvpoly_lem_375 {ι κ : Type} (e : ι ≃ κ) {k Q : ℕ} {J : ℝ} {H : MvPolynomial ι ℤ}
    (h : aux_sym_5167.AuxNs296 k Q J H) : aux_sym_5167.AuxNs296 k Q J (rename e H) := by
  refine ⟨(totalDegree_rename_le _ _).trans h.1, fun d => ?_⟩
  have hd : d = Finsupp.mapDomain e (Finsupp.mapDomain e.symm d) := by
    rw [← Finsupp.mapDomain_comp, e.self_comp_symm, Finsupp.mapDomain_id]
  rw [hd, coeff_rename_mapDomain _ e.injective]
  exact h.2 _

theorem aux_lem_324 : aux_sym_214 := by
  classical
  intro h_step_3579 h_step_33213 h_step_11673 𝒢 a X L A J τ _ ω hcard hA h_step_47722
  obtain ⟨hsa, h_step_4123, hL, hX, m, hm, hrel⟩ := h_step_47722
  obtain ⟨U, X', L', m', h_step_46668, h_step_41376, h_step_6676, ⟨ρ, hρ, het⟩, hm', h_step_31574⟩ :=
    h_step_11673 𝒢.s τ a X L A m J (𝒢.z.val ∘ 𝒢.T) ω hcard hA h_step_4123 hL hX hm hrel
  have hX' : 2 ≤ X' := hX.trans h_step_46668
  have h_step_7409 : card (Fin 𝒢.s) + card τ ≤ 2 ^ a := by
    rw [Fintype.card_fin]; exact hcard.trans (Nat.lt_two_pow_self).le
  obtain ⟨𝒢', ε, c, e, hc, he, hT, -⟩ :=
    h_step_33213 ℚ ℚ 𝒢 a X' L' (Fin 𝒢.s) τ 𝒢.T U ρ ω hsa (h_step_4123.trans h_step_41376) hX' h_step_7409
      (fun k => ((h_step_3579 ℚ 𝒢 a X' L').2.1 hX').2 k) hρ het
  have hs' : 𝒢'.s ≤ 𝒢.s + card τ := by
    have h := Fintype.card_congr e
    simp only [Fintype.card_sum, Fintype.card_fin, Fintype.card_coe] at h
    rw [← h]
    exact Nat.add_le_add_left (Finset.card_le_univ U) _
  have aux_sym_1515 : 𝒢'.z.val ∘ 𝒢'.T = Sum.elim (𝒢.z.val ∘ 𝒢.T) (ω ∘ Subtype.val) ∘ e.symm := by
    funext k
    obtain ⟨j, rfl⟩ := e.surjective k
    simp only [Function.comp_apply, Equiv.symm_apply_apply]
    rcases j with i | u
    · rw [he, ε.coord, (ε.val _ (𝒢.mem i)).2]
      rfl
    · rw [hT]
      exact (hc u).2
  refine ⟨𝒢', ε, c, X', L' + aux_sym_4185 a 1, h_step_46668, h_step_41376.trans (Nat.le_add_right _ _), h_step_6676, hs',
    fun i => (hc i), fun k hk => ?_, ?_⟩
  · obtain ⟨j, rfl⟩ := e.surjective k
    rcases j with i | u
    · exact absurd ⟨i, (he i).symm⟩ hk
    · exact ⟨u, (hT u).symm⟩
  · refine ⟨hs'.trans hcard, (h_step_4123.trans h_step_41376).trans (Nat.le_add_right _ _), by omega, hX', m', hm',
      fun H hH h_step_26619 => ?_⟩
    rw [aux_sym_1515, ← aeval_rename]
    exact h_step_31574 _ ((rename_injective _ e.symm.injective).ne_iff.2 (by simpa using hH)) (of_mvpoly_lem_375 e.symm h_step_26619)

end aux_sym_5167.V.AuxNs1303.AuxNs47
