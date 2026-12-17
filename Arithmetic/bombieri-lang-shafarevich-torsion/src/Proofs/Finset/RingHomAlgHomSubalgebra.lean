module

public import Proofs.MvPolynomial.MvpolyLinIndepIdeal2

@[expose] public section

noncomputable section

namespace aux_sym_5167.aux_sym_6953.AuxNs1443

open aux_sym_5167.AuxNs256 TensorProduct AuxNs60

variable {R K : Type} [CommRing R] [Field K] [Algebra R K] {g : ℕ} {F : AuxNs4083 R K g}
  {B T : Type} [CommRing B] [Algebra B K] [CommRing T] [Algebra B T]

private theorem prod_lem_45 (β : Fin F.order → F.fld_219) :
    ∏ i, (auxDef_3034 F B T (β i) : T ⊗[B] aux_sym_2624 B F.coord) =
      (1 : T) ⊗ₜ[B] linearMapDef_50 B F.coord F.origin F.order
        ⟨aux_sym_4545 F.coord β, aux_sym_4486 _ _ _⟩ := by
  have h : linearMapDef_50 B F.coord F.origin F.order
      ⟨aux_sym_4545 F.coord β, aux_sym_4486 _ _ _⟩ =
        ∏ i, (auxDef_6989 B F.aux_sym_9665 F.origin (β i) : aux_sym_2624 B F.coord) := by
    apply Subtype.ext
    simp [linearMapDef_50, auxDef_6989, aux_sym_4545, Finset.prod_div_distrib]
  rw [h, ← Algebra.TensorProduct.includeRight_apply, map_prod]
  rfl

theorem aux_lem_5209 : auxDef_9251 := by
  intro aux_sym_4336 h_step_16316 R K _ _ _ g F B T _ _ _ _ _ π 𝒟 μ h_step_52168 h_step_33362 h_step_838 A _ x h_step_21078
  refine ⟨?_, ?_⟩
  · obtain ⟨e, he⟩ := π.exists_point A (x.comp (algebraMap B T))
    obtain ⟨e', aux_sym_7719⟩ :=
      h_step_16316 B K F.fld_219 T A F.coord F.aux_sym_9665 F.origin x e h_step_52168.2.1 he
    have h_step_206 : 𝒟.aux_sym_7565 𝒟.origin = subalgebraDef_21 T (auxDef_3034 F B T) F.origin := by
      rw [h_step_33362.2.2.2.1, h_step_33362.2.2.2.2.2.1]
    refine ⟨e'.comp (Subalgebra.equivOfEq _ _ h_step_206 : _ →+* _), fun w => ?_⟩
    simpa using aux_sym_7719 w
  · obtain ⟨β, hβ⟩ := π.independent A (x.comp (algebraMap B T)) h_step_21078
    refine ⟨β, ?_⟩
    convert hβ using 1
    funext b ⟨E, j, l⟩
    exact congrArg x (aux_sym_4336 R K g F B T π 𝒟 μ h_step_33362 h_step_838 _ _
      ((h_step_838.1 (β b)).trans (prod_lem_45 (β b))) E j l)

end aux_sym_5167.aux_sym_6953.AuxNs1443
