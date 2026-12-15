module
public import Proofs.CoreArithmetic.MatrixLinearNs8CoreArithmeticStruct524

@[expose] public section

namespace Arithmetic2.AbelianHeights.MatrixLinearNs8

universe u

variable {ι B κ : Type*} [Fintype ι] [LinearOrder ι] [CommRing B]

private lemma combinatorics_graph_eq_zero_lem_16 (vertex : (ι → ℤ) → ι) :
    matrixLinearDef_1210 vertex (0 : Finset ι → κ → matrixLinearDef_856 ι B) = 0 := by
  funext K l
  ext a
  simp [matrixLinearDef_1210]

private lemma combinatorics_graph_exists_of_card_supp_lem {n : ℕ} {μ : κ → ℤ}
    {c : Finset ι → κ → matrixLinearDef_856 ι B} (hc : CoreArithmeticNs2174 n c) (hμ : CoreArithmeticNs2596 μ c)
    (htop : n = Fintype.card ι → ∀ l, -(Fintype.card ι : ℤ) < μ l) (J : Finset ι) (l : κ)
    (a : ι → ℤ) (ha : a ∈ (c J l).coeff.support) : ∃ i, 0 ≤ a i := by
  by_cases matrix_eq_zero_lem_168 : ∃ i, i ∉ J
  · obtain ⟨i, hi⟩ := matrix_eq_zero_lem_168
    exact ⟨i, hc.convex_measure_prop_lem_1182 J l a ha i hi⟩
  push Not at matrix_eq_zero_lem_168
  have coeff_ne_zero_of_val_lem : c J ≠ 0 := fun h => by simp [h] at ha
  have hn : n = Fintype.card ι := by
    rw [← hc.card_eq J coeff_ne_zero_of_val_lem, Finset.eq_univ_iff_forall.2 matrix_eq_zero_lem_168, Finset.card_univ]
  by_contra hneg
  push Not at hneg
  have hle : ∑ i, a i ≤ ∑ _i : ι, (-1 : ℤ) :=
    Finset.sum_le_sum fun i _ => by linarith [hneg i]
  have := htop hn l
  simp only [Finset.sum_const, Finset.card_univ, nsmul_eq_mul, mul_neg, mul_one] at hle
  linarith [hμ J l a ha]

theorem combinatorics_graph_eq_lem_4532 : IsCoreArithmeticEqPred2694.{u} := by
  intro hcone hcc ι B κ _ _ _ _ n μ c hc hμ hδ htop
  obtain ⟨hb, h_mem_hyp_1844⟩ := hcc ι B κ (Classical.arbitrary ι) n μ c hc hμ
    (combinatorics_graph_exists_of_card_supp_lem hc hμ htop)
  refine ⟨_, hb, h_mem_hyp_1844, ?_⟩
  have h := hcone ι B κ (IsMatrixLinearExistsPred502 (Classical.arbitrary ι)) c
  rwa [hδ, combinatorics_graph_eq_zero_lem_16, add_zero] at h

end Arithmetic2.AbelianHeights.MatrixLinearNs8
