import Proofs.NumberField.NumberFieldDerivationMvpoly22

noncomputable section
namespace aux_sym_5167.V.AuxNs1303.AuxNs3210.AuxNs1435

namespace AuxNs5600

theorem aux_eq_lem_9463 {K F : Type} [Field K] [Field F] (z : aux_sym_5167.V.AuxStruct13 K F) (p : Prop) [Decidable p] :
    z.val (if p then (1 : K) else 0) = if p then 1 else 0 := by
  split_ifs
  · simp only [aux_sym_5167.V.AuxStruct13.val, z.A.one_mem, ↓reduceDIte]
    exact z.φ.map_one
  · simp only [aux_sym_5167.V.AuxStruct13.val, z.A.zero_mem, ↓reduceDIte]
    exact z.φ.map_zero

end AuxNs5600

theorem aux_lem_31354 : AuxNs5600 := by
  intro F _ 𝒢 κ γ e y he hy
  classical
  rw [linearIndependent_iff']
  intro s g hg i hi
  obtain ⟨l, hl⟩ := hy i
  have h := congrFun hg l
  simp only [Finset.sum_apply, Pi.smul_apply, smul_eq_mul, Pi.zero_apply, Matrix.row, Germ.aux_sym_6674,
    Matrix.of_apply, Function.comp_apply, hl, 𝒢.dual, he.eq_iff, AuxNs5600.aux_eq_lem_9463] at h
  simpa [he.eq_iff, hi] using h

end aux_sym_5167.V.AuxNs1303.AuxNs3210.AuxNs1435
