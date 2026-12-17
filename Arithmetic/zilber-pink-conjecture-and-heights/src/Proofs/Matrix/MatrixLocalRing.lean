import Proofs.PowerSeries.PowerSeriesLaurentMatrix2
import Proofs.Polynomial.PolyMatrixDet61
import Proofs.Matrix.MatrixLinearMapLocalRing

set_option autoImplicit false
noncomputable section
namespace aux_sym_6671.aux_sym_4504.aux_sym_3159
open Matrix

theorem aux_sym_6857 : localRingSubringDef := fun _ _ _ σ => by
  obtain ⟨c, c0, c1⟩ := σ.aux_sym_9587
  refine ⟨c, c0, fun Λ A _ _ ok g a h => ?_⟩
  obtain ⟨γ, δ⟩ := c1 c le_rfl _ ok.unit'
  refine γ.lift δ (IsLocalRing.residue A) IsLocalRing.residue_surjective a.1.2 (mul_nonsing_inv _ (aux_sym_6424.det_lem_27 a))
    (fun i j b => by_contra fun z => b (a.2 i j z)) (fun i j b => by_contra fun z => b ((aux_sym_6424.aux_lem_28887 a).2 i j z)) ?_
  have : (IsLocalRing.residue A).mapMatrix (g - 1) = 0 := Matrix.ext fun i j => (IsLocalRing.residue_eq_zero_iff _).2 (h i j)
  rw [map_sub, map_one, sub_eq_zero] at this
  rw [this]
  exact one_mem _

end aux_sym_6671.aux_sym_4504.aux_sym_3159
