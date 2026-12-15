module
public import Proofs.PolynomialRings.HeightTransferNcardAbsStruct10

@[expose] public section

noncomputable section
namespace Arithmetic2.V.MatrixLinearNs768.HeightTransfer

open Finset

private def combinatoricsGraphDef_488 {F Ξ : Type} [Field F] (w : AbsoluteValue F ℝ) {t : ℕ} (x : Ξ → F)
    (τ : Fin t → Ξ) : ℕ := by
  classical
  exact (univ.filter fun a => w (x (τ a)) = 1).card

private theorem combinatorics_graph_eq_lem_3970 {F Ξ : Type} [Field F] (w : AbsoluteValue F ℝ) {t : ℕ}
    (x : Ξ → F) (τ : Fin t → Ξ) (a : Fin t) (f : Ξ) (h1 : w (x f) = 1)
    (h2 : w (x (τ a)) ≠ 1) : combinatoricsGraphDef_488 w x (Function.update τ a f) = combinatoricsGraphDef_488 w x τ + 1 := by
  classical
  have h_closed_hyp_32 : (univ.filter fun b => w (x (Function.update τ a f b)) = 1) =
      insert a (univ.filter fun b => w (x (τ b)) = 1) := by
    ext b
    by_cases hb : b = a
    · subst hb; simp [h1]
    · simp [hb]
  unfold combinatoricsGraphDef_488
  convert (congrArg Finset.card h_closed_hyp_32).trans
    (Finset.card_insert_of_notMem (by simp [h2])) using 2

theorem combinatorics_graph_exists_lem_196 : PolynomialRingsStruct296 := by
  intro F Ξ _ _ w t x j hj
  classical
  obtain ⟨σ, hσ⟩ : ∃ σ, j σ ≠ 0 := Function.ne_iff.1 hj
  obtain ⟨μ, -, hμ⟩ := exists_max_image univ (fun τ => w (j τ)) ⟨σ, mem_univ _⟩
  obtain ⟨τ, h_mem_hyp_1942, hτ⟩ := exists_max_image (univ.filter fun τ => w (j τ) = w (j μ))
    (combinatoricsGraphDef_488 w x) ⟨μ, by simp⟩
  have h_step_hyp_25076 : w (j τ) = w (j μ) := (mem_filter.1 h_mem_hyp_1942).2
  refine ⟨τ, ?_, fun a f => ⟨?_, fun h1 h2 => ?_⟩⟩
  · intro h0
    have hle := hμ σ (mem_univ _)
    rw [← h_step_hyp_25076, h0, map_zero] at hle
    exact absurd hle (not_le.2 (w.pos hσ))
  · rw [h_step_hyp_25076]
    exact hμ _ (mem_univ _)
  · by_contra hlt
    replace hlt := not_lt.1 hlt
    have heq : w (j (Function.update τ a f)) = w (j μ) :=
      le_antisymm (hμ _ (mem_univ _)) (h_step_hyp_25076 ▸ hlt)
    have hc := hτ (Function.update τ a f) (mem_filter.2 ⟨mem_univ _, heq⟩)
    rw [combinatorics_graph_eq_lem_3970 w x τ a f h1 h2] at hc
    omega

end Arithmetic2.V.MatrixLinearNs768.HeightTransfer
