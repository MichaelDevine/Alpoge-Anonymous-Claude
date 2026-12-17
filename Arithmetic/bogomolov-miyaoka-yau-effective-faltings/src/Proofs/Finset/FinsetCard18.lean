module
public import Proofs.NumberField.NumberFieldDerivationMvpoly14

@[expose] public section

noncomputable section
namespace aux_sym_5167.V.AuxNs1934.AuxNs228

open Finset

private def aux_sym_7676 {F Ξ : Type} [Field F] (w : AbsoluteValue F ℝ) {t : ℕ} (x : Ξ → F)
    (τ : Fin t → Ξ) : ℕ := by
  classical
  exact (univ.filter fun a => w (x (τ a)) = 1).card

private theorem aux_eq_lem_10585 {F Ξ : Type} [Field F] (w : AbsoluteValue F ℝ) {t : ℕ}
    (x : Ξ → F) (τ : Fin t → Ξ) (a : Fin t) (f : Ξ) (h1 : w (x f) = 1)
    (h2 : w (x (τ a)) ≠ 1) : aux_sym_7676 w x (Function.update τ a f) = aux_sym_7676 w x τ + 1 := by
  classical
  have h_step_10179 : (univ.filter fun b => w (x (Function.update τ a f b)) = 1) =
      insert a (univ.filter fun b => w (x (τ b)) = 1) := by
    ext b
    by_cases hb : b = a
    · subst hb; simp [h1]
    · simp [hb]
  unfold aux_sym_7676
  convert (congrArg Finset.card h_step_10179).trans
    (Finset.card_insert_of_notMem (by simp [h2])) using 2

theorem aux_lem_14552 : auxDef_9248 := by
  intro F Ξ _ _ w t x j hj
  classical
  obtain ⟨σ, hσ⟩ : ∃ σ, j σ ≠ 0 := Function.ne_iff.1 hj
  obtain ⟨μ, -, hμ⟩ := exists_max_image univ (fun τ => w (j τ)) ⟨σ, mem_univ _⟩
  obtain ⟨τ, h_step_24743, hτ⟩ := exists_max_image (univ.filter fun τ => w (j τ) = w (j μ))
    (aux_sym_7676 w x) ⟨μ, by simp⟩
  have h_step_22197 : w (j τ) = w (j μ) := (mem_filter.1 h_step_24743).2
  refine ⟨τ, ?_, fun a f => ⟨?_, fun h1 h2 => ?_⟩⟩
  · intro h0
    have hle := hμ σ (mem_univ _)
    rw [← h_step_22197, h0, map_zero] at hle
    exact absurd hle (not_le.2 (w.pos hσ))
  · rw [h_step_22197]
    exact hμ _ (mem_univ _)
  · by_contra hlt
    replace hlt := not_lt.1 hlt
    have heq : w (j (Function.update τ a f)) = w (j μ) :=
      le_antisymm (hμ _ (mem_univ _)) (h_step_22197 ▸ hlt)
    have hc := hτ (Function.update τ a f) (mem_filter.2 ⟨mem_univ _, heq⟩)
    rw [aux_eq_lem_10585 w x τ a f h1 h2] at hc
    omega

end aux_sym_5167.V.AuxNs1934.AuxNs228
