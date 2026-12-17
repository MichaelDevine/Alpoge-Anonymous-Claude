module

public import Proofs.Measure.MeasureGaloisNumberFieldEq115
import Proofs.Measure.MeasurableMeasureIntegral104
import Proofs.Measure.MeasureZmodPrime123
import Proofs.Measure.MeasureFinsetCard2
import Proofs.Measure.MeasureZmodPrimeNonempty5
import Proofs.Measure.MeasureSubgroupTendstoDefs2
import Proofs.Measure.MeasureFilterContinuousEq3

@[expose] public section

noncomputable section
open MeasureTheory
open scoped BigOperators NumberField NNReal
namespace aux_sym_10207.AuxNs205.AuxNs6105.AuxNs3251.MeasureGaloisNs139
open aux_sym_4249 aux_sym_4249.aux_sym_1256 aux_sym_10020 aux_sym_9833 aux_sym_9833.Field

variable {L : Type} [Field L] [NumberField L] [IsGalois ℚ L]

theorem finset_le_of_alg_hom_zmod_lem (w : aux_sym_9833.Field.AuxNs305.AuxNs1686 L) (P : Nat.Primes) {ν ν' : Type} [Fintype ν] [Fintype ν']
    {n n' : ℕ} {A : ν × (L ≃ₐ[ℚ] L) → ℕ → ℝ → ℝ≥0} {A' : ν' × (L ≃ₐ[ℚ] L) → ℕ → ℝ → ℝ≥0}
    (hA : ∀ i, AuxNs5949 n (A i)) (hA' : ∀ i, AuxNs5949 n' (A' i))
    {E : ν × (L ≃ₐ[ℚ] L) → aux_sym_1797 → ZMod ((P : ℕ) ^ n)} {E' : ν' × (L ≃ₐ[ℚ] L) → aux_sym_1797 → ZMod ((P : ℕ) ^ n')}
    {V : ν → aux_sym_1797 → 𝓞 L} {V' : ν' → aux_sym_1797 → 𝓞 L} {ε ε' : ℝ} (hE : w.algHomZmodDef_5 P n ε E V) (h_step_42058 : w.algHomZmodDef_5 P n' ε' E' V') :
    0 ≤ aux_sym_6129 (aux_sym_4518 Finset.univ fun i => w.aux_sym_345.aux_decl_194 P n (A i) (E i))
      (aux_sym_4518 Finset.univ fun i => w.aux_sym_345.aux_decl_194 P n' (A' i) (E' i)) := by
  classical
  have h_step_4308 : AuxNs2909 fun o i => E i o := hE.1
  have h_step_44856 : AuxNs2909 fun o i => E' i o := h_step_42058.1
  have h_step_53596 : ∀ i, AuxNs2909 (E i) := (aux_sym_4249.aux_sym_1256.aux_iff_lem_1763.mp h_step_4308).1
  have h_step_29075 : ∀ j, AuxNs2909 (E' j) := (aux_sym_4249.aux_sym_1256.aux_iff_lem_1763.mp h_step_44856).1
  have single : ∀ i j, 0 ≤ aux_sym_6129 (w.aux_sym_345.aux_decl_194 P n (A i) (E i)) (w.aux_sym_345.aux_decl_194 P n' (A' j) (E' j)) := by
    intro i j
    simp only [aux_sym_9833.AuxNs1686.aux_decl_194]
    split_ifs with h
    · rw [((w.aux_sym_345.core P).aux_eq_lem_14581 _ _).1]
      exact aux_sym_9833.Cone.aux_lem_3482 _ (hA i) (h_step_53596 i)
        ((aux_sym_9833.Cone.AuxNs933.of_zmod_nnreal_lem_85 _ (hA' j) (h_step_29075 j)).aux_lem_32935 (h_step_29075 j).1)
    · simp
  set u := fun i => w.aux_sym_345.aux_decl_194 P n (A i) (E i)
  set v := fun j => w.aux_sym_345.aux_decl_194 P n' (A' j) (E' j)
  calc (0 : ℝ) ≤ ∑ i, ∑ j, aux_sym_6129 (u i) (v j) :=
        Finset.sum_nonneg fun i _ => Finset.sum_nonneg fun j _ => single i j
    _ ≤ ∑ i, aux_sym_6129 (u i) (aux_sym_4518 Finset.univ v) := Finset.sum_le_sum fun i _ => sum_lem_175 _ _ _
    _ = ∑ i, aux_sym_6129 (aux_sym_4518 Finset.univ v) (u i) := Finset.sum_congr rfl fun i _ => aux_sym_876 _ _
    _ ≤ aux_sym_6129 (aux_sym_4518 Finset.univ v) (aux_sym_4518 Finset.univ u) := sum_lem_175 _ _ _
    _ = aux_sym_6129 (aux_sym_4518 Finset.univ u) (aux_sym_4518 Finset.univ v) := aux_sym_876 _ _

end aux_sym_10207.AuxNs205.AuxNs6105.AuxNs3251.MeasureGaloisNs139
