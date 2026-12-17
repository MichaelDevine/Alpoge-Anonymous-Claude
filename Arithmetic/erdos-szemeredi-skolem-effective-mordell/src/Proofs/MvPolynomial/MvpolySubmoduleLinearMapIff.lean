module
public import Proofs.MvPolynomial.MvpolyLinIndepIdeal2

@[expose] public section

noncomputable section

namespace aux_sym_5167.aux_sym_6953.AuxNs1443

open MvPolynomial aux_sym_5167.AuxNs256 TensorProduct AuxNs60

variable {R K : Type} [CommRing R] [Field K] [Algebra R K] {g : ℕ} {F : AuxNs4083 R K g}
  {B T : Type} [CommRing B] [Algebra R B] [Algebra B K] [CommRing T] [Algebra B T]
  {π : AuxNs4935 F B} {𝒟 : auxDef_12311 F B T}

private theorem linear_map_iff_lem_15 (hT : auxDef_7052 F B T) (h_step_24746 : π.AuxNs1447 𝒟) {m : ℕ}
    (hm : F.order ≤ m) (z : T ⊗[B] aux_sym_2624 B F.coord) :
    z ∈ 𝒟.aux_decl_58 m ↔ z ∈ LinearMap.range (auxDef_11666 F B T m) := by
  obtain ⟨-, -, -, h_step_206, h_step_52772, -⟩ := h_step_24746
  change (∀ c, 𝒟.pole c ^ m * z ∈ 𝒟.aux_sym_7565 c) ↔ _
  simp only [h_step_206, h_step_52772]
  exact (hT.2.2.2.2 m hm).2 z

private def linearMapDef_19 (hT : auxDef_7052 F B T) (h_step_24746 : π.AuxNs1447 𝒟) {m : ℕ}
    (hm : F.order ≤ m) : T ⊗[B] aux_sym_2433 B F.coord m ≃ₗ[T] 𝒟.aux_decl_58 m :=
  (LinearEquiv.ofInjective _ (hT.2.2.2.2 m hm).1).trans
    (LinearEquiv.ofEq _ _ (SetLike.ext fun z => (linear_map_iff_lem_15 hT h_step_24746 hm z).symm))

private theorem prod_mem_lem_16 (hT : auxDef_7052 F B T) (h_step_24746 : π.AuxNs1447 𝒟)
    (β : Fin F.order → F.fld_219) :
    ∏ i, (auxDef_3034 F B T (β i) : T ⊗[B] aux_sym_2624 B F.coord) ∈ 𝒟.aux_decl_58 F.order := by
  refine (linear_map_iff_lem_15 hT h_step_24746 le_rfl _).2
    ⟨1 ⊗ₜ ⟨aux_sym_4545 F.coord β, aux_sym_4486 _ _ _⟩, ?_⟩
  rw [LinearMap.baseChange_tmul]
  simp only [auxDef_3034, auxDef_4159, Units.coe_map, ← map_prod]
  congr 1
  ext
  simp [linearMapDef_50, aux_sym_4545, auxDef_6989, Finset.prod_div_distrib]

variable (π 𝒟) in
private def submoduleLinearMapAlgHomDef (E : Fin g → F.fld_1262) (j : Fin g) :
    𝒟.aux_sym_4531 →ₗ[T] 𝒟.aux_decl_58 (F.order + 2) :=
  LinearMap.codRestrict _ ((↑(π.fld_1266.map (algebraMap B T)).unit⁻¹ : T) •
    ∑ i, algebraMap B T (π.aux_decl_4 E j i) • (LinearMap.proj i ∘ₗ 𝒟.aux_sym_4531.subtype)) fun ω => by
    simp only [LinearMap.smul_apply, LinearMap.sum_apply, LinearMap.comp_apply,
      LinearMap.proj_apply, Submodule.subtype_apply]
    exact Submodule.smul_mem _ _ (Submodule.sum_mem _ fun i _ =>
      Submodule.smul_mem _ _ (ω.2 i (Set.mem_univ i)))

theorem aux_lem_24889 : auxDef_7090 := by
  intro R K _ _ _ g F B T _ _ _ _ _ π 𝒟 hT h_step_24746
  let e := linearMapDef_19 hT h_step_24746 (Nat.le_add_right F.order 2)
  refine ⟨⟨fun β => ⟨_, prod_mem_lem_16 hT h_step_24746 β⟩, fun q =>
    linearMapDef_110 B T (π.form q.2.2) ∘ₗ e.symm.toLinearMap ∘ₗ submoduleLinearMapAlgHomDef π 𝒟 q.1 q.2.1⟩,
    fun β => rfl, fun E j l ω t ht => ?_⟩
  change linearMapDef_110 B T (π.form l) (e.symm (submoduleLinearMapAlgHomDef π 𝒟 E j ω)) = _
  congr 1
  rw [LinearEquiv.symm_apply_eq]
  ext
  change _ = auxDef_11666 F B T _ t
  simp only [submoduleLinearMapAlgHomDef, LinearMap.codRestrict_apply, LinearMap.smul_apply,
    LinearMap.sum_apply, LinearMap.comp_apply, LinearMap.proj_apply, Submodule.subtype_apply]
  rw [← ht, smul_smul, IsUnit.val_inv_mul, one_smul]

end aux_sym_5167.aux_sym_6953.AuxNs1443
