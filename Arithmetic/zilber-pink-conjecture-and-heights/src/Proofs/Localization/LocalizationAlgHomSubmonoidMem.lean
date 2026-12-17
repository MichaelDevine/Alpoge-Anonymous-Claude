module

public import Proofs.Submodule.SubmoduleIdealLocalRing

@[expose] public section

namespace aux_sym_5167.aux_sym_6953.AuxNs109

private lemma aux_mem_lem_1666 {A : Type} [CommRing A] {x : A}
    (hx : IsSMulRegular A x) : x ∈ nonZeroDivisors A :=
  mem_nonZeroDivisors_iff_right.mpr fun y hy ↦
    hx.right_eq_zero_of_smul (by rw [smul_eq_mul, mul_comm, hy])

theorem aux_lem_15086 : localizationAlgHomDef_5 := by
  intro A _ a b ha hb hdvd z ⟨u, m, hu⟩ ⟨v, n, aux_sym_6589⟩
  have hinj : Function.Injective (algebraMap A (Localization.Away (a * b))) :=
    IsLocalization.injective _
      (Submonoid.powers_le.mpr (aux_mem_lem_1666 (ha.mul hb)))
  obtain ⟨t, rfl, -⟩ := hdvd m n u v <| hinj <| by
    rw [map_mul, map_mul, ← hu, ← aux_sym_6589]
    ring
  have hunit : IsUnit (algebraMap A (Localization.Away (a * b)) (a ^ m)) :=
    map_pow (algebraMap A (Localization.Away (a * b))) a m ▸
      (IsLocalization.Away.isUnit_of_dvd (a * b) (dvd_mul_right a b)).pow m
  refine ⟨t, hunit.mul_left_inj.mp ?_⟩
  rw [hu, map_mul]
  exact mul_comm _ _

end aux_sym_5167.aux_sym_6953.AuxNs109
