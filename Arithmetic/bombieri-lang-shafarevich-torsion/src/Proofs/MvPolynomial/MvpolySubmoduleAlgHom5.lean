module
public import Proofs.MvPolynomial.MvpolySubmoduleSubalgebra

@[expose] public section

noncomputable section
namespace aux_sym_5167.AuxNs2876
open MvPolynomial aux_sym_5167.V.aux_sym_7037 aux_sym_5167.AuxNs2876.Order

theorem aux_sym_2995 : auxDef_1650 := by
  intro hTR G G' hL hS hK E g z D O hz hD hD0 hO hint
  classical
  have hG : aux_sym_8606 G := hL.1
  have h_step_32240 := hS.1.1
  have hR := hS.1.2.1
  have hg : 0 < g := by
    rcases Nat.eq_zero_or_pos g with rfl | h
    · obtain ⟨a, -, h1⟩ := (sum_iff_of_submodule_lem hO).mp O.one_mem
      simp at h1
    · exact h
  have h_step_18726 := hz.2.2 ⟨0, hg⟩
  have h_step_55440 : ∀ i, aux_sym_9536 (G g) E.y (E.y i) := (h_step_32240 E g _ _ h_step_18726 h_step_18726).2.2.2.2.1
  have hle : ∀ i k, i ≤ k → G^[i] g ≤ G^[k] g := fun i k hik => hG.aux_sym_3857 hik le_rfl
  obtain ⟨j, hjs, aux_sym_5952⟩ := submodule_aeval_iff_of_mvpoly_lem E hTR hG hS hK hz hD hD0 hO hint
  have aux_sym_6653 : aeval E.y D ≠ 0 := by
    intro h
    apply hD0
    have h' : aeval E.y (map (algebraMap ℤ ℚ) D) = 0 := by
      rw [aeval_map_algebraMap (R := ℤ) (A := ℚ)]; exact h
    have h0 := (algebraicIndependent_iff.mp E.indep) _ h'
    exact map_injective _ (algebraMap ℤ ℚ).injective_int (by rw [h0, map_zero])
  have h_step_52063 : aeval E.y D ∈ O := by simpa using hint 1 (one_mem _) isIntegral_one
  have hds : aux_sym_9536 (G^[13] g) E.y (aeval E.y D) :=
    aux_sym_10705 (aeval_of_mvpoly_lem_77 hR E h_step_55440 (aux_sym_6714 hD (hle 0 1 (by norm_num)))) (hle 2 13 (by norm_num))
  obtain ⟨w, hws, h_step_50776⟩ := submodule_eq_of_subring_card_lem E hG hS hK (s := G^[13] g) hO aux_sym_6653
    (J := {x | x ∈ O ∧ ∃ n : ℕ, ∃ y ∈ O, x ^ n = aeval E.y D * y}) aux_sym_5952 ⟨h_step_52063, 1, 1, O.one_mem, by simp⟩
    (fun x hx => hx.1) (hg.trans_le (hle 0 13 (by norm_num))) (hz.1.trans (hle 0 13 (by norm_num)))
    (hle 0 13 (by norm_num)) (hle 9 13 (by norm_num))
    (fun k => aux_sym_10705 (hz.2.2 k) (hle 0 13 (by norm_num))) hjs hds
  have hn : G (G^[3] (G^[13] g)) ≤ G' g := hL.le (i := 17) (le_of_eq rfl) (by norm_num)
  have h0 : aux_sym_9536 (G' g) E.y (0 : E.K) := by
    have h := (h_step_32240 E g _ _ h_step_18726 h_step_18726).2.2.2.2.2 0 (by simp)
    simpa using aux_sym_10705 h (hL.le (i := 1) le_rfl (by norm_num))
  refine ⟨fun r => if h : (r : ℕ) < G (G^[3] (G^[13] g)) then w ⟨r, h⟩ else 0, ⟨?_, by simp, ?_⟩, ?_⟩
  · exact hz.1.trans (hL.le (i := 0) le_rfl (by norm_num))
  · intro r
    dsimp only
    split_ifs with h
    · exact aux_sym_10705 (hws _) (hL.le (i := 23) (le_of_eq rfl) (by norm_num))
    · exact h0
  · rw [← h_step_50776]
    congr 1
    apply le_antisymm
    · rw [Submodule.span_le]
      rintro _ ⟨r, rfl⟩
      dsimp only
      split_ifs with h
      · exact Submodule.subset_span ⟨_, rfl⟩
      · exact zero_mem _
    · rw [Submodule.span_le]
      rintro _ ⟨r, rfl⟩
      refine Submodule.subset_span ⟨⟨r, r.2.trans_le hn⟩, ?_⟩
      dsimp only
      split_ifs with h
      · rfl
      · exact absurd r.2 h

end aux_sym_5167.AuxNs2876
