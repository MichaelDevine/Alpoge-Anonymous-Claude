module
public import Proofs.MatrixLinear.OrderMatrixLinear590

@[expose] public section

noncomputable section
namespace Arithmetic2.ArtinGaloisNs1256
open MvPolynomial Arithmetic2.V.EffectiveForm Arithmetic2.ArtinGaloisNs1256.Order

theorem matrix_linear_eq_lem_3614 : IsMatrixLinearEqPred196 := by
  intro hTR G G' hL hS hK E g z D O hz hD hD0 hO hint
  classical
  have hG : CoreArithmeticNs3170 G := hL.1
  have h_mem_hyp_2498 := hS.1.1
  have hR := hS.1.2.1
  have hg : 0 < g := by
    rcases Nat.eq_zero_or_pos g with rfl | h
    · obtain ⟨a, -, h1⟩ := (sum_mem_of_submodule_lem_12 hO).mp O.one_mem
      simp at h1
    · exact h
  have h_step_hyp_21172 := hz.2.2 ⟨0, hg⟩
  have h_mem_hyp_4320 : ∀ i, AlgOfSize (G g) E.y (E.y i) := (h_mem_hyp_2498 E g _ _ h_step_hyp_21172 h_step_hyp_21172).2.2.2.2.1
  have hle : ∀ i k, i ≤ k → G^[i] g ≤ G^[k] g := fun i k hik => hG.core_arithmetic_le_lem_2330 hik le_rfl
  obtain ⟨j, hjs, matrix_eq_zero_lem_168⟩ := artin_galois_iff_of_mvpoly_poly_lem_42 E hTR hG hS hK hz hD hD0 hO hint
  have core_arithmetic_exists_lem_828 : aeval E.y D ≠ 0 := by
    intro h
    apply hD0
    have h' : aeval E.y (map (algebraMap ℤ ℚ) D) = 0 := by
      rw [aeval_map_algebraMap (R := ℤ) (A := ℚ)]; exact h
    have h0 := (algebraicIndependent_iff.mp E.indep) _ h'
    exact map_injective _ (algebraMap ℤ ℚ).injective_int (by rw [h0, map_zero])
  have h_step_hyp_58820 : aeval E.y D ∈ O := by simpa using hint 1 (one_mem _) isIntegral_one
  have hds : AlgOfSize (G^[13] g) E.y (aeval E.y D) :=
    artin_galois_prop_lem_3028 (artin_galois_prop_of_mvpoly_poly_lem_342 hR E h_mem_hyp_4320 (witt_subspace_prop_of_mvpoly_poly_lem_190 hD (hle 0 1 (by norm_num)))) (hle 2 13 (by norm_num))
  obtain ⟨w, hws, h_eq_hyp_8874⟩ := matrix_linear_prop_of_submodule_card_lem_2 E hG hS hK (s := G^[13] g) hO core_arithmetic_exists_lem_828
    (J := {x | x ∈ O ∧ ∃ n : ℕ, ∃ y ∈ O, x ^ n = aeval E.y D * y}) matrix_eq_zero_lem_168 ⟨h_step_hyp_58820, 1, 1, O.one_mem, by simp⟩
    (fun x hx => hx.1) (hg.trans_le (hle 0 13 (by norm_num))) (hz.1.trans (hle 0 13 (by norm_num)))
    (hle 0 13 (by norm_num)) (hle 9 13 (by norm_num))
    (fun k => artin_galois_prop_lem_3028 (hz.2.2 k) (hle 0 13 (by norm_num))) hjs hds
  have hn : G (G^[3] (G^[13] g)) ≤ G' g := hL.le (i := 17) (le_of_eq rfl) (by norm_num)
  have h0 : AlgOfSize (G' g) E.y (0 : E.K) := by
    have h := (h_mem_hyp_2498 E g _ _ h_step_hyp_21172 h_step_hyp_21172).2.2.2.2.2 0 (by simp)
    simpa using artin_galois_prop_lem_3028 h (hL.le (i := 1) le_rfl (by norm_num))
  refine ⟨fun r => if h : (r : ℕ) < G (G^[3] (G^[13] g)) then w ⟨r, h⟩ else 0, ⟨?_, by simp, ?_⟩, ?_⟩
  · exact hz.1.trans (hL.le (i := 0) le_rfl (by norm_num))
  · intro r
    dsimp only
    split_ifs with h
    · exact artin_galois_prop_lem_3028 (hws _) (hL.le (i := 23) (le_of_eq rfl) (by norm_num))
    · exact h0
  · rw [← h_eq_hyp_8874]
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

end Arithmetic2.ArtinGaloisNs1256
