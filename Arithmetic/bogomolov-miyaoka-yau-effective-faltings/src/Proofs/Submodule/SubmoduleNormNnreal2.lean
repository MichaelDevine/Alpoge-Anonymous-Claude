import Proofs.Submodule.SubmoduleAlgHomEventuallyDefs
import Proofs.Valuation.ValuationAlgHomSubmonoidNeZero
import Proofs.Submodule.SubmoduleLocalRingAlgHomEqZero2

namespace aux_sym_5167.AuxNs6291.aux_sym_141

open Module
open scoped NNReal Classical

theorem aux_lem_4427 : auxDef_11395 := by
  intro G hG L Ω F _ _ _ _ _ _ t hB X b S M hM s W hs hW
  have hV := hM.toAuxStruct159
  have one : ∀ i, s i ≠ 0 → AuxNs420 b.1 (fun q => M.v i (q * s i)) W := fun i hi => by
    obtain ⟨g, grp, -⟩ := (hG L Ω F t hB X b).2 S _ hV i
    obtain ⟨r, e, he, on⟩ := (G.aux_sym_3533 L Ω F t hB b _ _ g).2.2.1 W hW
    obtain ⟨c, hc0, hc⟩ := hV.aux_lem_4866 grp hi
    refine ⟨r, fun l => c • e l, ?_, fun a => ?_⟩
    · rw [← he, ← Set.smul_set_range, Submodule.span_smul_eq_of_isUnit _ c hc0.isUnit]
    · simp only [smul_comm _ c, ← Finset.smul_sum]
      rw [smul_mul_assoc, ← mul_smul_comm, map_mul, hc, mul_one, on]
  have many : ∀ T : Finset S.ι, T.Nonempty → (∀ i ∈ T, s i ≠ 0) →
      AuxNs420 b.1 (fun q => T.sup fun i => M.v i (q * s i)) W := by
    intro T hT
    induction hT using Finset.Nonempty.cons_induction with
    | singleton i => simpa using one i
    | cons i T hi _ ih =>
      intro h
      simp only [Finset.sup_cons]
      exact (G.fld_761.norm Ω F F b.1).inter _ _ W (one i (h i (by simp))) (ih fun j hj => h j (by simp [hj]))
  obtain ⟨i, hi⟩ := Function.ne_iff.1 hs
  refine (many (Finset.univ.filter fun i => s i ≠ 0) ⟨i, by simpa using hi⟩ (by simp)).congr fun q _ =>
    le_antisymm (Finset.sup_mono (Finset.filter_subset _ _)) (Finset.sup_le fun j _ => ?_)
  by_cases h : s j = 0
  · simp [h]
  · exact Finset.le_sup (f := fun i => M.v i (q * s i)) (by simpa using h)

end aux_sym_5167.AuxNs6291.aux_sym_141
