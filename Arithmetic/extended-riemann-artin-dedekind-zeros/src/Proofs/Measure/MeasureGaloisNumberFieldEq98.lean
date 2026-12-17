module
public import Proofs.Measure.MeasureGaloisNumberField141
public import Proofs.Measure.MeasureIntegralGalois9

@[expose] public section

noncomputable section
open MeasureTheory Polynomial
open scoped BigOperators NumberField NNReal ENNReal

namespace aux_sym_10207.AuxNs214.aux_sym_7961

open aux_sym_4249 aux_sym_9833 aux_sym_9833.Field aux_sym_10020
variable {L : Type} [Field L] [NumberField L] [IsGalois ℚ L] (h : AuxStruct6 L)

theorem sum_eq_lem_628 {k : ℕ} (z : Fin k → h.W.M.F) (hz : ∀ v, h.AuxNs1526 (z v)) (R : ℕ) (hR : ∀ v, aux_sym_10033.AuxNs2652 (z v) R) :
    h.auxDef_6549 (aux_decl_228 h z R) = -∑ v, h.aux_decl_136 (z v) := by
  have hw : ∀ p : Fin k × Fin (2 * R), h.W.AuxNs457 ((z p.1).step ((R : ℝ) - ((p.2 : ℕ) : ℝ))) :=
    fun p => (hz p.1).2 _
  rw [aux_decl_228, h.toExt.sum_eq_lem_453 _ hw, Fintype.sum_prod_type, ← Finset.sum_neg_distrib]
  refine Finset.sum_congr rfl fun v _ => ?_
  rw [AuxNs4158.finset_sum_eq_lem_76 (hz v) (hR v), neg_neg]
  rw [Fin.sum_univ_eq_sum_range (fun i => h.auxDef_6549 ((z v).step ((R : ℝ) - (i : ℝ)))) (2 * R)]
  symm
  refine Finset.sum_nbij' (fun j : ℤ => ((R : ℤ) - j).toNat) (fun i : ℕ => (R : ℤ) - i) ?_ ?_ ?_ ?_ ?_
  · intro j hj
    simp only [Finset.mem_Ioc] at hj
    simp only [Finset.mem_range]
    omega
  · intro i hi
    simp only [Finset.mem_range] at hi
    simp only [Finset.mem_Ioc]
    omega
  · intro j hj
    simp only [Finset.mem_Ioc] at hj
    omega
  · intro i hi
    simp only [Finset.mem_range] at hi
    omega
  · intro j hj
    simp only [Finset.mem_Ioc] at hj
    have e : ((((R : ℤ) - j).toNat : ℕ) : ℝ) = (R : ℝ) - (j : ℝ) := by
      rw [show ((((R : ℤ) - j).toNat : ℕ) : ℝ) = ((((R : ℤ) - j).toNat : ℤ) : ℝ) by norm_cast,
        Int.toNat_of_nonneg (by omega)]
      push_cast
      ring
    simp only [e, sub_sub_cancel]

end aux_sym_10207.AuxNs214.aux_sym_7961
