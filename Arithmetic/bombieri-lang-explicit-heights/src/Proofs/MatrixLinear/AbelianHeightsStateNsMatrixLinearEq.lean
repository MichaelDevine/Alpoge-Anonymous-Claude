import Proofs.WittSubspace.AbelianHeightsStateNsLogHeightSubmodule
import Proofs.MatrixLinear.PolynomialRingsNs106Value

noncomputable section
namespace Arithmetic2.AbelianHeightsStateNs
open WittSubspaceNs424 AbcStatement NumberField Height MvPolynomial Module V V.PolynomialRingsNs106 V.PolynomialRingsNs106.Frames2

theorem matrix_linear_eq_lem_9432 : IsWittSubspaceEqPred598 := by
  intro 𝒟 err h_step_hyp_47076 S lead M ε hε
  classical
  obtain ⟨G₀, hG₀⟩ := h_step_hyp_47076 M.P
    {k : S.Frame // (∀ i, combinatorics_graph_eq_of_finrank_lem M k i ≠ 0) ∧ M.P.matrixDetDef_90 (combinatorics_graph_eq_of_finrank_lem M k) ≠ 0} (fun k => combinatorics_graph_eq_of_finrank_lem M k.1)
    (fun k => k.2.1) (fun k => k.2.2) ε hε
  refine ⟨G₀ ∪ Finset.univ.image (fun l => (M.X l)⁻¹) ∪
    Finset.univ.image (fun p : Fin M.P.n × (S.σ ⊕ S.ν) => M.P.deriv_sum_eq_of_coeff_lem p.1 (M.X p.2)) ∪
    Finset.univ.image (fun p : S.Frame × Fin M.P.n => (combinatorics_graph_eq_of_finrank_lem M p.1 p.2)⁻¹), fun d hd => ?_⟩
  obtain ⟨C, hC⟩ := hG₀ d hd
  refine ⟨C, ?_⟩
  intro F _ _ h_eq_hyp_4166 x v z hx _ hG hq hX a b ha hb
  have h_step_hyp_14060 : ∀ l, HasValue z (M.X l) (x l) := hX
  have hinv : ∀ l, (M.X l)⁻¹ ∈ z.A := fun l => hG _ (Finset.mem_union_left _ (Finset.mem_union_left _
    (Finset.mem_union_right _ (Finset.mem_image_of_mem _ (Finset.mem_univ l)))))
  have h_step_hyp_44744 : ∀ j l, M.P.deriv_sum_eq_of_coeff_lem j (M.X l) ∈ z.A := fun j l => hG _ (Finset.mem_union_left _
    (Finset.mem_union_right _ (Finset.mem_image_of_mem
      (fun p : Fin M.P.n × (S.σ ⊕ S.ν) => M.P.deriv_sum_eq_of_coeff_lem p.1 (M.X p.2)) (Finset.mem_univ (j, l)))))
  have hUinv : ∀ k i, (combinatorics_graph_eq_of_finrank_lem M k i)⁻¹ ∈ z.A := fun k i => hG _ (Finset.mem_union_right _
    (Finset.mem_image_of_mem (fun p : S.Frame × Fin M.P.n => (combinatorics_graph_eq_of_finrank_lem M p.1 p.2)⁻¹) (Finset.mem_univ (k, i))))
  have diff_deriv_eq_lem_12 : ∀ j l, HasValue z (M.P.deriv_sum_eq_of_coeff_lem j (M.X l)) (v (M.free j).1 l) := by
    intro j
    have hw : (fun l => z.φ ⟨_, h_step_hyp_44744 j l⟩) = v (M.free j).1 := by
      refine matrix_linear_eq_of_deriv_sum_lem S hx _ _ (fun t => ?_) (fun i => ?_)
      · have e := M.dual j t
        by_cases h : (M.free j).1 = t
        · rw [if_pos h] at e
          have e' : (⟨_, h_step_hyp_44744 j (.inl t)⟩ : z.A) = 1 := Subtype.ext e
          simp only [e', map_one, if_pos h]
        · rw [if_neg h] at e
          have e' : (⟨_, h_step_hyp_44744 j (.inl t)⟩ : z.A) = 0 := Subtype.ext e
          simp only [e', map_zero, if_neg h]
      · have core_arithmetic_eq_lem_15176 := HasValue.core_arithmetic_prop_lem_8 Finset.univ fun l =>
          (HasValue.aeval h_step_hyp_14060 (pderiv l (S.ρ i))).mul (HasValue.matrix_linear_prop_lem_36 (z := z) ⟨_, h_step_hyp_44744 j l⟩)
        rw [← deriv_eq_of_mvpoly_poly_lem_214, M.zero i, map_zero] at core_arithmetic_eq_lem_15176
        rw [← core_arithmetic_eq_lem_15176.polynomial_rings_eq_zero_lem_8]
        exact Finset.sum_congr rfl fun l _ => mul_comm _ _
    exact fun l => ⟨h_step_hyp_44744 j l, congrFun hw l⟩
  have hU : ∀ k i, HasValue z (combinatorics_graph_eq_of_finrank_lem M k i) (S.wittSubspaceDef_840 lead x k (M.free i)) := by
    intro k i
    simp only [combinatorics_graph_eq_of_finrank_lem, System.wittSubspaceDef_840, div_eq_mul_inv]
    exact ((h_step_hyp_14060 _).mul ((h_step_hyp_14060 _).core_arithmetic_eq_lem_90 (hinv _))).add (HasValue.natCast _)
  have matrix_eq_zero_lem_168 : ∀ k, HasValue z (M.P.matrixDetDef_90 (combinatorics_graph_eq_of_finrank_lem M k)) (S.wittSubspaceDef_178 lead x v k) := by
    intro k
    have h := HasValue.det (z := z) (M := Matrix.of fun i j => M.P.deriv_sum_eq_of_coeff_lem j (combinatorics_graph_eq_of_finrank_lem M k i) / combinatorics_graph_eq_of_finrank_lem M k i)
      fun i j => matrix_linear_prop_lem_566 (M.P.deriv_sum_eq_of_coeff_lem j) (k.2.2 (M.free i) : ℕ) (h_step_hyp_14060 _) (h_step_hyp_14060 _) (hinv _) (diff_deriv_eq_lem_12 j _)
        (diff_deriv_eq_lem_12 j _) (hUinv k i)
    refine h.matrix_linear_eq_zero_lem_4 ?_
    rw [System.wittSubspaceDef_178, ← Matrix.det_submatrix_equiv_self M.free, ← Matrix.det_transpose]
    rfl
  have h_step_hyp_54034 : ∀ k, (S.wittSubspaceDef_178 lead x v k ≠ 0 ∧ ∀ t, S.wittSubspaceDef_840 lead x k t ≠ 0) →
      (∀ i, combinatorics_graph_eq_of_finrank_lem M k i ≠ 0) ∧ M.P.matrixDetDef_90 (combinatorics_graph_eq_of_finrank_lem M k) ≠ 0 := by
    rintro k ⟨hj, hu⟩
    refine ⟨fun i h0 => hu (M.free i) ?_, fun h0 => hj ?_⟩
    · have h := hU k i
      rw [h0] at h
      exact h.polynomial_rings_eq_zero_lem_8
    · have h := matrix_eq_zero_lem_168 k
      rw [h0] at h
      exact h.polynomial_rings_eq_zero_lem_8
  have key := hC F h_eq_hyp_4166 z (fun g hg => hG g (Finset.mem_union_left _ (Finset.mem_union_left _
    (Finset.mem_union_left _ hg)))) hq (fun w => ⟨a w, h_step_hyp_54034 _ (ha w)⟩) (fun w => ⟨b w, h_step_hyp_54034 _ (hb w)⟩)
  refine le_trans (le_of_eq ?_) key
  unfold infPlaceFinPlaceDef_4
  refine congrArg₂ HAdd.hAdd ?_ ?_
  · exact Finset.sum_congr rfl fun w _ => by dsimp only; rw [(matrix_eq_zero_lem_168 (a w)).matrix_linear_eq_lem_226]
  · refine finsum_congr fun w => ?_
    dsimp only
    have hiff : (∃ t, w (S.wittSubspaceDef_840 lead x (b w) t) ≠ 1) ↔ ∃ i, w (z.val (combinatorics_graph_eq_of_finrank_lem M (b w) i)) ≠ 1 := by
      have core_arithmetic_eq_lem_15176 : ∀ i, z.val (combinatorics_graph_eq_of_finrank_lem M (b w) i) = S.wittSubspaceDef_840 lead x (b w) (M.free i) := fun i => (hU (b w) i).matrix_linear_eq_lem_226
      simp only [core_arithmetic_eq_lem_15176]
      exact ⟨fun ⟨t, h⟩ => ⟨M.free.symm t, by simpa using h⟩, fun ⟨i, h⟩ => ⟨_, h⟩⟩
    rw [(matrix_eq_zero_lem_168 (b w)).matrix_linear_eq_lem_226]
    by_cases h : ∃ t, w (S.wittSubspaceDef_840 lead x (b w) t) ≠ 1
    · rw [if_pos h, if_pos (hiff.1 h)]
    · rw [if_neg h, if_neg (mt hiff.2 h)]

end Arithmetic2.AbelianHeightsStateNs
