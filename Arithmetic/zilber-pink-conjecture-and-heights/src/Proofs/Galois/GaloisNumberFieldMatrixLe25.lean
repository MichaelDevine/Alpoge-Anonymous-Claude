module
public import Proofs.Integration.IntegralGaloisNumberField4
public import Proofs.Galois.GaloisNumberFieldMatrix46

namespace aux_sym_4249.aux_sym_6157
end aux_sym_4249.aux_sym_6157
open aux_sym_4249.aux_sym_6157

@[expose] public section

noncomputable section
open scoped NNReal NumberField
namespace aux_sym_9833.Field.AuxNs305.AuxNs615
open aux_sym_4249 aux_sym_4249.aux_sym_1256 aux_sym_10020 aux_sym_10033 aux_sym_9833.Field aux_sym_9833.Field.AuxNs305

variable {L : Type} [Field L] [NumberField L] [IsGalois ℚ L]

namespace GaloisNumberFieldNs28

theorem aux_le_lem_4090 (c : ℤ) (i l : Fin 2) :
    ∃ x : ℤ, auxDef_653 ((c : ℤ) : 𝓞 L) i l = (x : 𝓞 L) ∧ x.natAbs ≤ c.natAbs + 1 := by
  fin_cases i <;> fin_cases l
  · exact ⟨1, by simp [auxDef_653], by omega⟩
  · exact ⟨-c, by simp [auxDef_653], by simp⟩
  · exact ⟨0, by simp [auxDef_653], by omega⟩
  · exact ⟨1, by simp [auxDef_653], by omega⟩

theorem number_field_eq_lem_3 (x : ℤ) : NumberField.house (((x : 𝓞 L) : L)) = ((x.natAbs : ℕ) : ℝ) := by
  rw [Nat.cast_natAbs, ← NumberField.house_intCast (K := L) x]
  congr 1

def matrixFinsetSumDef_3 (w : AuxNs1686 L) {k : ℕ} (cN : Fin k → ℤ) (D : aux_sym_10033.AuxStruct29 w.W.M k)
    (hg : ∀ v, D.g v = toF (auxDef_653 ((cN v : ℤ) : 𝓞 L))) (hfin : ∀ v, w.AuxNs1526 (D.z v)) (hk : 1 ≤ k) :
    w.AuxNs4061 k where
  toAuxStruct29 := D
  aux_sym_9587 v := auxDef_653 ((cN v : ℤ) : 𝓞 L)
  cast := hg
  one v := by simp [auxDef_653, Matrix.det_fin_two]
  fin := hfin
  H := ∑ v, ((cN v).natAbs + 1)
  one_le := le_trans (by omega) (Finset.single_le_sum (f := fun v => (cN v).natAbs + 1)
    (fun _ _ => Nat.zero_le _) (Finset.mem_univ (⟨0, by omega⟩ : Fin k)))
  bound v i l := by
    obtain ⟨x, hx, hxc⟩ := aux_le_lem_4090 (L := L) (cN v) i l
    rw [hx, number_field_eq_lem_3]
    have h1 : x.natAbs ≤ ∑ v, ((cN v).natAbs + 1) := hxc.trans
      (Finset.single_le_sum (f := fun v => (cN v).natAbs + 1) (fun _ _ => Nat.zero_le _) (Finset.mem_univ v))
    exact_mod_cast h1

end GaloisNumberFieldNs28

end aux_sym_9833.Field.AuxNs305.AuxNs615
