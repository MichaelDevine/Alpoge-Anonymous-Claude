import Proofs.ArtinGalois.EffectiveFormTensorLiouville22
import Proofs.ArtinGalois.Data2TensorLiouvilleEq

noncomputable section

namespace Arithmetic2.EffectiveForm

open Module CoreArithmeticNs3662 IntermediateField DynamicalSetting Parshin Parshin.Data2 Parshin.CoreArithmeticNs48
open scoped Classical

theorem artin_galois_eq_lem_10144 : IsArtinGaloisEqPred106 := by
  intro o normSumDef_16 k K _ _ _ _ X s b hb L
  have pd := normSumDef_16.mvpolyPolyDef_1002 k K
  have cl := o.matrix_linear_eq_lem_7804.polynomial_rings_mem_of_has_deriv_deriv_lem
  have fin := tensor_liouville_eq_lem_676 cl o.val.coreArithmeticDef_992 hb L
  have h (c : k) := pd.zeros _ (sub_ne_zero.mpr (artin_galois_ne_lem_38 X c))
  have le (c : k) : (h c).1.toFinset.card ≤ deg_ne_lem X := by
    rw [← Set.ncard_eq_toFinset_card _ (h c).1]
    refine (h c).2.1.trans ?_
    rw [sub_eq_add_neg, ← map_neg]
    exact (pd.add _ _).trans (by rw [pd.const, (pd.rank _ (artin_galois_ne_lem_38 X)).1]; rfl)
  refine ⟨fin.toFinset.card, ?_, fun i => fin.toFinset.equivFin.symm i, ?_⟩
  · refine le_trans (Finset.card_le_card (t := Finset.univ.biUnion fun t : Fin s × Fin s × Fin (L + 1) =>
      (h (b t.1 + (t.2.2 : ℕ) * (b t.2.1 - b t.1))).1.toFinset) fun y hy => ?_) ?_
    · obtain ⟨h1, -, i, j, l, hl, h2⟩ := fin.mem_toFinset.mp hy
      exact Finset.mem_biUnion.mpr ⟨(i, j, ⟨l, by omega⟩), Finset.mem_univ _,
        (Set.Finite.mem_toFinset _).mpr (h2 ▸ cl.val_fld_4816 k K y _ h1)⟩
    · exact (Finset.card_biUnion_le_card_mul _ _ _ fun t _ => le _).trans (by simp [mul_assoc])
  · ext y
    exact ⟨fun ⟨i, e⟩ => e ▸ fin.mem_toFinset.mp (fin.toFinset.equivFin.symm i).2,
      fun hy => ⟨fin.toFinset.equivFin ⟨y, fin.mem_toFinset.mpr hy⟩, by simp⟩⟩

end Arithmetic2.EffectiveForm
