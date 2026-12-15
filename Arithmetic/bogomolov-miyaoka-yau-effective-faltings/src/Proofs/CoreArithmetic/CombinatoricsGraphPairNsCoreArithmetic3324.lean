import Proofs.CoreArithmetic.CombinatoricsGraphPairNsCurves

namespace Arithmetic2.MilnorWood.CoreArithmeticNs2162.CombinatoricsGraphPairNs
open _root_.Arithmetic2.MilnorWood.Order CoreArithmeticNs52 LinearRecurrenceNs140 Filter Topology
open CoreArithmeticNs2042 (CoreArithmeticStruct280)

variable {k d n : ℕ}

private lemma core_arithmetic_prop_lem_3324 (hG : CoreArithmeticStruct280) {V : Type} [DecidableEq V] [Fintype V]
    {j : Fin (d + 2) ↪o Fin (d + n + 2)} {ε : Fin (d + 2) → Sym2 V} {ε' : Fin (d + n + 2) → Sym2 V}
    (hε : SchemesCurvesNs66 j ε ε') (h : IsCoreArithmeticExistsPred258 ε') : IsCoreArithmeticExistsPred258 ε := by
  obtain ⟨π, σ, -, -, polynomial_rings_eq_lem_148, core_arithmetic_eq_lem_15176⟩ := hG.erase d (d + n) V j ε ε' hε
  intro v w
  obtain ⟨m, hm⟩ := h v w
  refine ⟨m, ?_⟩
  have hu : π (coreArithmeticDef_36 .univ) = coreArithmeticDef_36 .univ := by
    rw [polynomial_rings_eq_lem_148]
    congr 1
    ext i
    simp
  rw [← hm, ← ((core_arithmetic_eq_lem_15176 v).1 (coreArithmeticDef_36 .univ ^ m)).1, map_pow, hu]

theorem core_arithmetic_eq_lem_19136 : IsCoreArithmeticEqPred406 := by
  intro hC hG hE hN k d n Q u L a β v hu h_eq_hyp_4572 hcusp
  obtain ⟨O, hO, hOu⟩ := hN k d n Q (u 0) L a β h_eq_hyp_4572
  have matrix_linear_eq_of_mvpoly_poly_lem_12 : ∀ᶠ s in 𝓝 (0 : ℂ), u s ∈ O := hu.eventually hO
  by_cases hpc : Plane.IsLinearRecurrenceEqPred132 (fun s => (u s).1)
  ·
    have hi : ∃ i, (u 0).1.IsWittSubspaceNeZeroPred14 ((u 0).2 i).1 := by
      by_contra coeff_ne_zero_of_val_lem
      push Not at coeff_ne_zero_of_val_lem
      exact hcusp ⟨hpc, coeff_ne_zero_of_val_lem⟩
    obtain ⟨i, hi⟩ := hi
    filter_upwards [matrix_linear_eq_of_mvpoly_poly_lem_12] with s hs w col hw hcol
    by_contra hoff
    push Not at hoff
    have h_supp_mem_hyp_54 := hG.val_fld_4520 d (d + n) (Fin k) (Q.j w) (Q.ε w.polynomial_rings_mem_of_has_deriv_deriv_lem) (Q.ε' w) (Q.extend w) col v
      (core_arithmetic_prop_lem_3324 hG (Q.extend w) ((hE k d n Q).2 w).1) (((hE k d n Q).2 w).2.1 v).1 hcol.1
      (fun l t => hoff l t)
    have hm : Q.m w i ∉ Set.range (Q.j w) := (Q.cover w (Q.m w i)).2 ⟨i, rfl⟩
    obtain ⟨x, hx⟩ := h_supp_mem_hyp_54.2 (Q.m w i) hm
    obtain ⟨-, hβ, hnorm⟩ := (hOu w (hw ▸ hs)).2 col hcol
    exact hx ((hnorm _ (hcol.2 _).1).1 (hβ i ▸ hi) x)
  ·
    have h_step_hyp_52800 := hC.val_fld_2102 k d Q.toArtinGaloisNs206 (fun s => (u s).1) L a β v
      (continuous_fst.continuousAt.comp hu) h_eq_hyp_4572.1 hpc
    filter_upwards [matrix_linear_eq_of_mvpoly_poly_lem_12, h_step_hyp_52800] with s hs h_step_hyp_36784 w col hw hcol
    by_contra hoff
    push Not at hoff
    have h_supp_mem_hyp_54 := hG.val_fld_4520 d (d + n) (Fin k) (Q.j w) (Q.ε w.polynomial_rings_mem_of_has_deriv_deriv_lem) (Q.ε' w) (Q.extend w) col v
      (core_arithmetic_prop_lem_3324 hG (Q.extend w) ((hE k d n Q).2 w).1) (((hE k d n Q).2 w).2.1 v).1 hcol.1
      (fun l t => hoff l t)
    obtain ⟨l, t, hlt⟩ := h_step_hyp_36784 w.polynomial_rings_mem_of_has_deriv_deriv_lem (col ∘ Q.j w) (by rw [← hw]; rfl) ((hOu w (hw ▸ hs)).2 col hcol).1
    exact h_supp_mem_hyp_54.1 l t hlt

end Arithmetic2.MilnorWood.CoreArithmeticNs2162.CombinatoricsGraphPairNs
