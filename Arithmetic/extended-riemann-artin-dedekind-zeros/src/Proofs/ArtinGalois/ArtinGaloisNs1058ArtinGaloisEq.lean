module

public import Proofs.ArtinGalois.MatrixLinearNs2048ArtinGaloisLe
public import Proofs.ArtinGalois.ArtinGaloisNs2234MatrixDetEq

@[expose] public section

noncomputable section
open MeasureTheory Polynomial
open scoped BigOperators NumberField NNReal ENNReal

namespace ArtinDedekindLSeries.ArtinGaloisNs38.MatrixLinearNs2048.ArtinGaloisNs1058

open PlacedTensorLiouville AnalyticZeroFree AnalyticZeroFree.Field CoreArithmeticNs3666 ArtinDedekindLSeries.ArtinGaloisNs38.MatrixLinearNs2048
variable {L : Type} [Field L] [NumberField L] [IsGalois ℚ L] (h : ConvexMeasureReductionNs L)

theorem artin_galois_eq_zero_lem_250 {k : ℕ} (E : h.ArtinGaloisNs1830 k) (h₀ : E.MatrixLinearNs2764 (0, 1)) : matrixDef_2 h E (fun _ => (0 : h.W.M.F)) 1 = 0 := by
  classical
  have hV : primeDef_2 h (fun _ => (0 : h.W.M.F)) 1 =
      ConvexMeasureNs2026.sum_eq_of_has_deriv_lem fun p : Fin k × Fin (2 * 1) => if (p.2 : ℕ) = 0 then ⊥ else ⊤ := by
    unfold primeDef_2
    congr 1
    funext p
    rw [FilteredRingGrading.convex_measure_ne_zero_lem_168]
    have := p.2.isLt
    rcases Nat.lt_or_ge (p.2 : ℕ) 1 with h1 | h1
    · have h2 : (p.2 : ℕ) = 0 := by omega
      rw [if_pos h2, if_neg]
      rw [h2]; norm_num
    · have h2 : (p.2 : ℕ) = 1 := by omega
      rw [if_neg (show ¬ ((p.2 : ℕ) = 0) by omega), if_pos]
      rw [h2]; norm_num
  have hG : polynomialRingsDef_682 h E (fun _ => (0 : h.W.M.F)) 1 =
      ConvexMeasureNs2026.sum_eq_of_has_deriv_lem fun m : Fin (artin_galois_le_lem_2990 k 1) => if (m : ℕ) < k then ⊤ else ⊥ := by
    apply CoreArithmeticNs170.Sub.ext
    intro x
    rw [polynomialRingsDef_682, artinGaloisDef_1432, CoreArithmeticNs170.Sub.matrix_linear_iff_of_matrix_lem, CoreArithmeticNs170.Sub.matrix_linear_iff_of_matrix_lem, core_arithmetic_eq_lem_6568, hV, ConvexMeasureNs2026.matrix_linear_iff_lem_502, ConvexMeasureNs2026.matrix_linear_iff_lem_502]
    constructor
    · intro hx m
      split_ifs with hm
      · exact CoreArithmeticNs170.Sub.submodule_iff_lem_4 _
      · rw [CoreArithmeticNs170.Sub.submodule_iff_lem_2]
        funext u
        refine ArtinGaloisNs2234.artin_galois_eq_zero_of_sum_lem_8 E h₀ x (fun v => ?_) m (not_lt.1 hm)
        have h0 := hx (v, ⟨0, by omega⟩)
        rw [if_pos rfl, CoreArithmeticNs170.Sub.submodule_iff_lem_2] at h0
        have h_deriv_hyp_28 := congrFun h0 ()
        rw [matrix_sum_iff_lem_12, Pi.zero_apply] at h_deriv_hyp_28
        refine Eq.trans (Finset.sum_congr rfl fun m' _ => ?_) h_deriv_hyp_28
        split_ifs with h1
        · rw [ArtinGaloisNs2234.artin_galois_prop_lem_124 E v _ rfl m' h1]
        · rw [ArtinGaloisNs2234.artin_galois_prop_lem_614 E v _ rfl m' (not_lt.1 h1)]
    · intro hx p
      obtain ⟨v, i⟩ := p
      split_ifs with hp
      · rw [CoreArithmeticNs170.Sub.submodule_iff_lem_2]
        funext u
        rw [matrix_sum_iff_lem_12]
        refine Finset.sum_eq_zero fun m' _ => ?_
        by_cases h1 : (m' : ℕ) < k
        · rw [ArtinGaloisNs2234.artin_galois_prop_lem_124 E v i hp m' h1, _root_.zero_smul]
        · have hm' := hx m'
          rw [if_neg h1, CoreArithmeticNs170.Sub.submodule_iff_lem_2] at hm'
          rw [congrFun hm' (), Pi.zero_apply, _root_.smul_zero]
      · exact CoreArithmeticNs170.Sub.submodule_iff_lem_4 _
  have h_prod_eq_hyp_8 : h.W.ConvexMeasureNs104 (⊤ : h.W.M.Sub Unit) := CoreArithmeticNs170.ConvexMeasureNs104.gen h.W.convex_measure_mem_lem_316
  have h_step_hyp_44912 : h.W.ConvexMeasureNs104 (⊥ : h.W.M.Sub Unit) := CoreArithmeticNs170.ConvexMeasureNs104.bot Unit
  unfold matrixDef_2
  rw [hG, hV, h.sum_eq_lem_1308 _ (fun m => by split_ifs; exacts [h_prod_eq_hyp_8, h_step_hyp_44912]),
    h.sum_eq_lem_1308 _ (fun p => by split_ifs; exacts [h_step_hyp_44912, h_prod_eq_hyp_8])]
  simp only [apply_ite h.sumDef_304, h.artin_galois_eq_zero_lem_414, h.sum_eq_zero_lem_260, ite_self, Finset.sum_const_zero, sub_zero]

end ArtinDedekindLSeries.ArtinGaloisNs38.MatrixLinearNs2048.ArtinGaloisNs1058
