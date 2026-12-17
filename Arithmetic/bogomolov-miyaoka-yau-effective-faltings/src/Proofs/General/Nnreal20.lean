import Proofs.Valuation.ValuationMatrixDet5

noncomputable section

namespace aux_sym_5167.AuxNs6225.Loc

open Module AuxNs6291 Val
open scoped NNReal Classical

theorem aux_lem_4411 : auxDef_1471 := by
  intro T hb h1 h2 h3 h4 L Ω F _ _ _ _ _ _ t₀ hB X b hg A hA hf η hη
  obtain ⟨S, M, E, μ, hM, hE, hμ⟩ := h1 L Ω F t₀ hB X b hg (η / 3) (by positivity)
  obtain ⟨S', M', P, p1, p2, aux_sym_838⟩ := h4 L Ω F t₀ hB hg X b S M hM E μ hE A hA hf
  have μ1 : ∀ n : ℕ, b.1 (μ ^ n) ≤ 1 := fun n => by
    rw [map_pow]
    exact pow_le_one' hE.small.2.le n
  refine ⟨S', M', P, μ ^ 3, p1, pow_ne_zero _ hE.small.1, μ1 3, ?_, p2, fun φ hφ g hg' => ?_⟩
  · rw [map_pow, aux_lem_27474]
    push_cast
    linarith
  obtain ⟨f, f1, f2, aux_sym_2616⟩ := h3 L Ω F t₀ hB hg X b S M hM hE.aux_sym_1380 E hE.aux_sym_8482 A hA (μ • φ)
    ((hb L Ω F t₀ hB X b S M hM.pre 2).2.2.1 (aux_sym_9718 hE.small.2.le (aux_mem_lem_519 ((iff_of_finset_lem_3 ..).mp hφ).1)))
    (aux_sym_838 φ hφ) g hg'
  convert aux_sym_10549 (aux_subset_lem_163 (fun _ h => aux_mem_lem_519 (Set.mem_union_left (aux_decl_144 A (aux_decl_65 X b.1 30)) h))
    (h2 L Ω F t₀ hB hg X b S M hM E μ hE f f1 f2))
    (aux_sym_9718 (μ1 2) (aux_subset_lem_163 (fun _ h => aux_mem_lem_519 (Set.mem_union_right _ h)) aux_sym_2616)) using 1
  simp only [Algebra.smul_def, map_pow]
  ring

end aux_sym_5167.AuxNs6225.Loc
