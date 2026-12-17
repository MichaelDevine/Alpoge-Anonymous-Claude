module
public import Proofs.Measure.MeasureIntegrableGalois3
public import Proofs.Galois.GaloisNumberFieldMatrix42
public import Proofs.Measure.MeasureIntegrableIntegralLe81
public import Proofs.Measure.MeasureIntegrableIntegralLe35
public import Proofs.Measure.MeasureIntegralFilter9

namespace aux_sym_4249.aux_sym_6157
end aux_sym_4249.aux_sym_6157
open aux_sym_4249.aux_sym_6157

@[expose] public section

noncomputable section
open scoped BigOperators NumberField
namespace aux_sym_9833.Field
open aux_sym_4249
namespace IntegralGaloisNs3
variable {L : Type} [Field L] [NumberField L] [IsGalois ℚ L] (h : AuxStruct6 L)

theorem finset_sum_mem_lem_56 {k : ℕ} (E : h.AuxNs4061 k) {Q : ℕ} (hQ : 1 ≤ Q)
    (hg : ∀ v, E.aux_sym_9587 v = !![1, ((v : ℕ) : 𝓞 L); 0, 1]) :
    h.aux_decl_136 (E.aux_sym_347 ((Q : L), 1)) =
      ∑ j ∈ Finset.range (2 * E.aux_sym_5734), -h.auxDef_6549 ((E.aux_sym_347 ((Q : L), 1)).step ((E.aux_sym_5734 : ℝ) - j)) := by
  have hoff := MeasureIntegrableNs47.aux_lem_30265 h E hg hQ
  have hI : aux_sym_10033.AuxNs2652 (E.aux_sym_347 ((Q : L), 1)) E.aux_sym_5734 := by
    rw [← E.toAuxStruct29.aux_eq_lem_13012 hoff]
    exact E.toAuxStruct29.aux_lem_3719 hoff.1
  show -∫ a, h.auxDef_6549 ((E.aux_sym_347 ((Q : L), 1)).step a) = _
  rw [hI.integral_lem_8 (fun S => h.auxDef_6549 S) h.aux_eq_zero_lem_1971 h.aux_eq_zero_lem_958, Finset.sum_neg_distrib, neg_inj]
  refine Finset.sum_bij' (fun i _ => ((E.aux_sym_5734 : ℤ) - i).toNat) (fun j _ => (E.aux_sym_5734 : ℤ) - j) ?_ ?_ ?_ ?_ ?_
  · intro i hi
    simp only [Finset.mem_Ioc] at hi
    simp only [Finset.mem_range]
    omega
  · intro j hj
    simp only [Finset.mem_range] at hj
    simp only [Finset.mem_Ioc]
    omega
  · intro i hi
    simp only [Finset.mem_Ioc] at hi
    omega
  · intro j _
    omega
  · intro i hi
    simp only [Finset.mem_Ioc] at hi
    have hz : ((((E.aux_sym_5734 : ℤ) - i).toNat : ℤ) : ℝ) = (((E.aux_sym_5734 : ℤ) - i : ℤ) : ℝ) := by
      rw [Int.toNat_of_nonneg (by omega)]
    have h2 : (E.aux_sym_5734 : ℝ) - (((E.aux_sym_5734 : ℤ) - i).toNat : ℝ) = (i : ℝ) := by
      push_cast at hz
      linarith
    rw [h2]

end IntegralGaloisNs3
end aux_sym_9833.Field
