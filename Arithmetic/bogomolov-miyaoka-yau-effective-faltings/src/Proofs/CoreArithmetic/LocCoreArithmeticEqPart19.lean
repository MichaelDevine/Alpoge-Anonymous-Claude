import Proofs.MatrixLinear.LocMatrixDetInj

noncomputable section

namespace Arithmetic2.Parshin.Loc

open Module CoreArithmeticNs3662 Val
open scoped NNReal Classical

theorem core_arithmetic_eq_lem_3386 : IsMatrixLinearEqPred180 := by
  intro T hb h1 h2 h3 h4 L Ω F _ _ _ _ _ _ t₀ hB X b hg A hA hf η hη
  obtain ⟨S, M, E, μ, hM, hE, hμ⟩ := h1 L Ω F t₀ hB X b hg (η / 3) (by positivity)
  obtain ⟨S', M', P, p1, p2, core_arithmetic_ne_zero_lem_70⟩ := h4 L Ω F t₀ hB hg X b S M hM E μ hE A hA hf
  have μ1 : ∀ n : ℕ, b.1 (μ ^ n) ≤ 1 := fun n => by
    rw [map_pow]
    exact pow_le_one' hE.small.2.le n
  refine ⟨S', M', P, μ ^ 3, p1, pow_ne_zero _ hE.small.1, μ1 3, ?_, p2, fun φ hφ g hg' => ?_⟩
  · rw [map_pow, card_eq_lem_550]
    push_cast
    linarith
  obtain ⟨f, f1, f2, linear_recurrence_eq_lem_228⟩ := h3 L Ω F t₀ hB hg X b S M hM hE.val_fld_652 E hE.det_eq_lem_278 A hA (μ • φ)
    ((hb L Ω F t₀ hB X b S M hM.pre 2).2.2.1 (convex_measure_eq_of_zmod_lem_578 hE.small.2.le (submodule_mem_lem_82 ((matrix_linear_iff_lem_74 ..).mp hφ).1)))
    (core_arithmetic_ne_zero_lem_70 φ hφ) g hg'
  convert combinatorics_graph_eq_lem_6112 (matrix_linear_subset_lem_68 (fun _ h => submodule_mem_lem_82 (Set.mem_union_left (prods_2 A (core_arithmetic_mem_lem_4 X b.1 30)) h))
    (h2 L Ω F t₀ hB hg X b S M hM E μ hE f f1 f2))
    (convex_measure_eq_of_zmod_lem_578 (μ1 2) (matrix_linear_subset_lem_68 (fun _ h => submodule_mem_lem_82 (Set.mem_union_right _ h)) linear_recurrence_eq_lem_228)) using 1
  simp only [Algebra.smul_def, map_pow]
  ring

end Arithmetic2.Parshin.Loc
