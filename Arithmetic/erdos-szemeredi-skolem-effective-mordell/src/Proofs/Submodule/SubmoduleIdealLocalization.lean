module
public import Proofs.MvPolynomial.MvpolyLinIndepIdeal2

public section

namespace aux_sym_5167.aux_sym_6953.AuxNs1443

theorem aux_lem_18457 : auxDef_3225 := by
  intro hloc R K _ _ _ g F i
  have := (hloc R K F.injective (F.den i) (F.den_ne_zero i)).1
  have htop : (1 : aux_decl_45 K (F.den i)) ∈
      Ideal.map (algebraMap R (aux_decl_45 K (F.den i))) (Ideal.span (Set.range F.minor)) := by
    have h_step_19501 : algebraMap R (aux_decl_45 K (F.den i)) ∘ F.minor = (F.fld_1200 i).minor :=
      funext fun E ↦ (F.aux_sym_6143 i E).symm
    rw [Ideal.map_span, ← Set.range_comp, h_step_19501, (F.fld_1200 i).aux_sym_2128]
    exact Submodule.mem_top
  obtain ⟨⟨⟨a, ha⟩, ⟨_, m, rfl⟩⟩, hm⟩ :=
    (IsLocalization.mem_map_algebraMap_iff (Submonoid.powers (F.den i)) _).mp htop
  rw [one_mul] at hm
  obtain ⟨⟨_, n, rfl⟩, hn⟩ := IsLocalization.exists_of_eq (M := Submonoid.powers (F.den i)) hm
  refine ⟨n + m, ?_⟩
  rw [pow_add, hn]
  exact Ideal.mul_mem_left _ _ ha

end aux_sym_5167.aux_sym_6953.AuxNs1443
