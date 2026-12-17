import Proofs.Scheme.SchemeIntermediateFieldNumberFieldBijective
import Proofs.Scheme.SchemeIntermediateFieldNumberFieldEq2

noncomputable section
namespace aux_sym_5167.AuxNs6225.aux_sym_956
open CategoryTheory AlgebraicGeometry Module NumberField KaehlerDifferential AuxNs2369 TopologicalSpace
open scoped TensorProduct

open AuxNs2544 in
theorem aux_lem_22620 : auxDef_6703 := by
  intro aux_sym_6199 hI hP hC hS hL hF E _ _ C 𝒳 f i m hM hm
  have hf : auxDef_3164 E C.field := (aux_sym_6199.aux_sym_4681 E C).1
  obtain ⟨t, ht, -⟩ := hf.1
  obtain ⟨d, h1, hD, hreg, -⟩ := Scheme.AuxNs2892 aux_sym_6199.toAuxStruct70 E C t ht
  obtain ⟨hA, hH⟩ := hF E C 𝒳 f i m hM hm d t ht h1 hD
  obtain ⟨M, h_step_7713, hfg, h_step_26873⟩ := hL E C.field hf d t m ht h1 hD hm hA
  let L := LinearMap.toSpanSingleton C.field _ (aux_decl_196 E m (D E C.field t))
  have hL : ∀ φ, L φ = φ • aux_decl_196 E m (D E C.field t) := fun _ => rfl
  have hb := aux_lem_472 aux_sym_6199 ht m
  have h_step_10179 : (auxDef_6 C f i m : Set _) = L '' M := by
    ext ω
    obtain ⟨φ, rfl⟩ := hb.2 ω
    rw [h_step_7713]
    exact (hH φ).trans (Function.Injective.mem_set_image (f := L) hb.1).symm
  refine ⟨fun U δ hU aux_sym_8036 => ?_, aux_iff_lem_47 hP hM h1 hD m, fun ω => ⟨fun hω y => ?_, fun H => ?_⟩, ?_, ?_⟩
  · obtain ⟨y, hy⟩ := (Opens.ne_bot_iff_nonempty U).mp aux_sym_8036
    have h := aux_sym_7162 hI hM hy
    obtain ⟨_, e, hg, -, hr, -⟩ := hI E (𝓞 E) C 𝒳 f i hM
    have g : genericPoint 𝒳 ∈ U := hg ▸ h
    obtain ⟨B, θ, -, -, hθ⟩ := aux_sym_7565 hP hM h1 hD h hU
    exact ⟨h, fun a b hab => germ_injective_of_isIntegral 𝒳 _ g (e.injective (by rw [hr U g h, hr U g h, hab])),
      _, (hθ _).mpr rfl, fun ϑ => (hθ ϑ).mp⟩
  · obtain ⟨U, h, ϑ, hy, hU⟩ := aux_lem_41 hI hP hM h1 hD y
    obtain ⟨a, ha⟩ := (aux_iff_lem_47 hP hM h1 hD m ω).mp hω U h ϑ hU
    exact ⟨U, h, ϑ, a, hy, hU, ha⟩
  · obtain ⟨φ, rfl⟩ := hb.2 ω
    exact (hH φ).mpr (aux_lem_9221 aux_sym_6199 hP hC hS hM ht h1 hD hm φ H)
  · have : auxDef_6 C f i m = M.map (L.restrictScalars (𝓞 E)) := SetLike.coe_injective h_step_10179
    rw [Module.Finite.iff_fg, this]
    exact hfg.map _
  · have h2 : Submodule.span E (auxDef_6 C f i m : Set _) =
        (Submodule.span E (M : Set C.field)).map (L.restrictScalars E) := by
      rw [h_step_10179, Submodule.map_span]
      rfl
    rw [h2]
    ext ω
    obtain ⟨φ, rfl⟩ := hb.2 ω
    refine Iff.trans ?_ ((hreg m φ).trans (h_step_26873 φ)).symm
    exact Function.Injective.mem_set_image (f := L) hb.1

end aux_sym_5167.AuxNs6225.aux_sym_956
