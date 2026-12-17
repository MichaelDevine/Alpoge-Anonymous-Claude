import Proofs.Scheme.SchemeSheafNumberFieldIff
noncomputable section
namespace aux_sym_5167.AuxNs6225.aux_sym_956.AuxNs3286
open CategoryTheory AlgebraicGeometry

theorem of_scheme_lem_424 {X Y : Scheme.{0}} (f : X ⟶ Y) [Smooth f] (x : X) :
    (f.stalkMap x).hom.FormallySmooth := by
  obtain ⟨V, hV, hxV, -⟩ := exists_isAffineOpen_mem_and_subset (x := f x) (U := ⊤) trivial
  have hxf : x ∈ f ⁻¹ᵁ V := hxV
  obtain ⟨W, hW, hxW, h_step_12609⟩ := exists_isAffineOpen_mem_and_subset hxf
  have hWV : W ≤ f ⁻¹ᵁ V := h_step_12609
  let h_step_36816 : W := ⟨x, hxW⟩
  let h_step_31243 : V := ⟨f x, hxV⟩
  let R := Γ(Y, V)
  let B := Γ(X, W)
  let S := X.presheaf.stalk (h_step_36816 : X)
  let aux_sym_8586 := Y.presheaf.stalk (h_step_31243 : Y)
  letI : Algebra R B := (f.appLE V W hWV).hom.toAlgebra
  letI : Algebra B S := (X.presheaf.germ W x hxW).hom.toAlgebra
  letI : Algebra R aux_sym_8586 := (Y.presheaf.germ V (f x) hxV).hom.toAlgebra
  have : IsLocalization.AtPrime S (hW.primeIdealOf h_step_36816).asIdeal := hW.isLocalization_stalk h_step_36816
  have : IsLocalization.AtPrime aux_sym_8586 (hV.primeIdealOf h_step_31243).asIdeal := hV.isLocalization_stalk h_step_31243
  letI : Algebra aux_sym_8586 S := (f.stalkMap x).hom.toAlgebra
  letI : Algebra R S := ((algebraMap B S).comp (algebraMap R B)).toAlgebra
  have : IsScalarTower R B S := IsScalarTower.of_algebraMap_eq (fun _ => rfl)
  have : IsScalarTower R aux_sym_8586 S := IsScalarTower.of_algebraMap_eq (fun r => by
    change (X.presheaf.germ W x hxW).hom ((f.appLE V W hWV).hom r) =
      (f.stalkMap x).hom ((Y.presheaf.germ V (f x) hxV).hom r)
    rw [Scheme.Hom.germ_stalkMap_apply, Scheme.Hom.appLE, CommRingCat.hom_comp, RingHom.comp_apply,
      TopCat.Presheaf.germ_res_apply])
  have : Algebra.FormallySmooth R B := (Smooth.smooth_appLE f hV hW hWV).formallySmooth
  have : Algebra.FormallySmooth B S := Algebra.FormallySmooth.of_isLocalization (hW.primeIdealOf h_step_36816).asIdeal.primeCompl
  have : Algebra.FormallySmooth R S := Algebra.FormallySmooth.comp R B S
  exact Algebra.FormallySmooth.localization_base (hV.primeIdealOf h_step_31243).asIdeal.primeCompl

end aux_sym_5167.AuxNs6225.aux_sym_956.AuxNs3286
