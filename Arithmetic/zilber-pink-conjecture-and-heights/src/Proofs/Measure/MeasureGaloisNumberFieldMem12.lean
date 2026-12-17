module
public import Proofs.Measure.MeasureGaloisNumberFieldDefs12
public import Proofs.Measure.MeasureGaloisNumberFieldEqZero64
public import Proofs.Measure.MeasurableMeasurePrime11

namespace aux_sym_4249.aux_sym_6157
end aux_sym_4249.aux_sym_6157
open aux_sym_4249.aux_sym_6157

@[expose] public section

noncomputable section
open MeasureTheory
open scoped NNReal BigOperators NumberField
namespace aux_sym_9833.Field.AuxNs305.AuxNs6649
open aux_sym_4249 aux_sym_4249.aux_sym_1256 aux_sym_10020 aux_sym_9833.Field aux_sym_9833.Field.AuxNs305

variable {L : Type} [Field L] [NumberField L] [IsGalois ℚ L] (w : AuxNs1686 L)

open Classical in
theorem finset_mem_of_alg_hom_zmod_lem {ν : Type} [Fintype ν] [DecidableEq ν] (P : Nat.Primes) (n : ℕ)
    (a : ν × (L ≃ₐ[ℚ] L) → ℕ → ℝ → ℝ≥0) (ha : ∀ i, AuxNs5949 n (a i))
    (E : ν × (L ≃ₐ[ℚ] L) → aux_sym_1797 → ZMod ((P : ℕ) ^ n)) (hE : AuxNs2909 fun o i => E i o)
    (aux_sym_4525 : Finset (ν × (L ≃ₐ[ℚ] L))) (ha0 : ∀ i ∉ aux_sym_4525, a i = 0) :
    (aux_sym_4518 Finset.univ fun γ => aux_sym_4518 Finset.univ fun τ' =>
        if (γ, τ') ∈ aux_sym_4525 then w.aux_sym_345.aux_decl_194 P n (a (γ, τ')) (E (γ, τ')) else 0) =
      aux_sym_4518 Finset.univ fun i => w.aux_sym_345.aux_decl_194 P n (a i) (E i) := by
  by_cases h7 : 7 ≤ (P : ℕ)
  · have h_step_23314 := aux_sym_9833.aux_lem_23252 hE
    obtain ⟨K, hK, hmem, -⟩ := aux_mem_lem_1470 (aux_sym_9833.aux_lem_722 hE)
      (x := fun i => zmodPrimeNnrealDef_6 (w.aux_sym_345.sys P h7) n (a i) (E i))
      fun i => ⟨(aux_sym_9833.Cone.aux_sym_460 (w.aux_sym_345.sys P h7) (ha i)).aux_sym_3123 _ (h_step_23314 i),
        (aux_sym_9833.Cone.aux_sym_460 (w.aux_sym_345.sys P h7) (ha i)).eqv.aux_sym_35 (h_step_23314 i)⟩
    have h_step_20648 : (w.aux_sym_345.core P).aux_decl_62 0 = 0 := by
      have h := aux_sym_9833.Core.eq_of_finset_lem_235 (w.aux_sym_345.core P) (∅ : Finset Unit) (fun _ => 0)
      simpa [aux_sym_4518] using h
    have hif : ∀ i, (if i ∈ aux_sym_4525 then w.aux_sym_345.aux_decl_194 P n (a i) (E i) else 0) =
        (w.aux_sym_345.core P).aux_decl_62 (zmodPrimeNnrealDef_6 (w.aux_sym_345.sys P h7) n (a i) (E i)) := by
      intro i
      simp only [aux_sym_9833.AuxNs1686.aux_decl_194, dif_pos h7]
      split_ifs with hi
      · rfl
      · rw [ha0 i hi, aux_sym_9833.Cone.aux_eq_zero_lem_1251 (w.aux_sym_345.sys P h7) (h_step_23314 i), h_step_20648]
    have aux_sym_7472 : (fun γ => aux_sym_4518 Finset.univ fun τ' =>
        if (γ, τ') ∈ aux_sym_4525 then w.aux_sym_345.aux_decl_194 P n (a (γ, τ')) (E (γ, τ')) else 0) =
        fun γ => (w.aux_sym_345.core P).aux_decl_62 (aux_sym_4518 Finset.univ fun τ' => zmodPrimeNnrealDef_6 (w.aux_sym_345.sys P h7) n (a (γ, τ')) (E (γ, τ'))) := by
      funext γ
      rw [aux_sym_9833.Core.eq_of_finset_lem_235 (w.aux_sym_345.core P)]
      exact aux_eq_lem_11186 fun τ' _ => hif (γ, τ')
    rw [aux_sym_7472, ← aux_sym_9833.Core.eq_of_finset_lem_235 (w.aux_sym_345.core P)]
    have hr : (fun i => w.aux_sym_345.aux_decl_194 P n (a i) (E i)) =
        fun i => (w.aux_sym_345.core P).aux_decl_62 (zmodPrimeNnrealDef_6 (w.aux_sym_345.sys P h7) n (a i) (E i)) := by
      funext i
      simp only [aux_sym_9833.AuxNs1686.aux_decl_194, dif_pos h7]
    rw [hr, ← aux_sym_9833.Core.eq_of_finset_lem_235 (w.aux_sym_345.core P)]
    congr 1
    rw [← aux_sym_9833.Cone.AuxNs2022.eq_of_finset_lem_400 hK Finset.univ Finset.univ (fun q => hmem q),
      Finset.univ_product_univ]
  · have hz : ∀ i, w.aux_sym_345.aux_decl_194 P n (a i) (E i) = 0 := fun i => by
      simp only [aux_sym_9833.AuxNs1686.aux_decl_194, dif_neg h7]
    simp only [hz, ite_self, aux_sym_9833.eq_zero_of_finset_lem_21]

end aux_sym_9833.Field.AuxNs305.AuxNs6649
