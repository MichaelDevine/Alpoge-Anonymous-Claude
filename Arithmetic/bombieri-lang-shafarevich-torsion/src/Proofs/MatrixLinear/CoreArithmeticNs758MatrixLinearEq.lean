module
public import Proofs.MatrixLinear.CoreArithmeticNs758MatrixLinearStruct308

public section

namespace Arithmetic2.AbelianHeights.CoreArithmeticNs758

theorem matrix_linear_eq_lem_7840 : IsMatrixLinearEqPred388 := by
  intro hloc R K _ _ _ g F i
  have := (hloc R K F.injective (F.den i) (F.den_ne_zero i)).1
  have htop : (1 : matrixLinearDef_4 K (F.den i)) ∈
      Ideal.map (algebraMap R (matrixLinearDef_4 K (F.den i))) (Ideal.span (Set.range F.minor)) := by
    have h_step_hyp_22058 : algebraMap R (matrixLinearDef_4 K (F.den i)) ∘ F.minor = (F.prop_fld_930 i).minor :=
      funext fun E ↦ (F.prop_fld_1278 i E).symm
    rw [Ideal.map_span, ← Set.range_comp, h_step_hyp_22058, (F.prop_fld_930 i).ideal_eq_fld]
    exact Submodule.mem_top
  obtain ⟨⟨⟨a, ha⟩, ⟨_, m, rfl⟩⟩, hm⟩ :=
    (IsLocalization.mem_map_algebraMap_iff (Submonoid.powers (F.den i)) _).mp htop
  rw [one_mul] at hm
  obtain ⟨⟨_, n, rfl⟩, hn⟩ := IsLocalization.exists_of_eq (M := Submonoid.powers (F.den i)) hm
  refine ⟨n + m, ?_⟩
  rw [pow_add, hn]
  exact Ideal.mul_mem_left _ _ ha

end Arithmetic2.AbelianHeights.CoreArithmeticNs758
