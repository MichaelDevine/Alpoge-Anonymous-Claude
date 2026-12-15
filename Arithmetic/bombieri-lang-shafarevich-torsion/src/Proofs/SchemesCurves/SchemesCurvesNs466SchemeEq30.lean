module
public import Proofs.SchemesCurves.SchemesCurvesNs466SchemesCurvesStruct186

@[expose] public section

noncomputable section
namespace Arithmetic2.AbelianHeights.Neron.SchemesCurvesNs466
open CategoryTheory AlgebraicGeometry

private lemma scheme_eq_lem_30 {X : Scheme} (x : X) (V : X.Opens) (hx : x ∈ V) (e)
    (t : Γ(X, V)) :
    (Scheme.ΓSpecIso (X.presheaf.stalk x)).hom ((X.fromSpecStalk x).appLE V ⊤ e t) =
      X.presheaf.germ V x hx t := by
  have H : (X.fromSpecStalk x).appLE V ⊤ e ≫ (Scheme.ΓSpecIso _).hom = X.presheaf.germ V x hx := by
    rw [Scheme.Hom.appLE, Scheme.fromSpecStalk_app hx, Category.assoc, Category.assoc, Category.assoc,
      ← Functor.map_comp_assoc,
      show (homOfLE le_top).op ≫ (homOfLE e).op = 𝟙 (Opposite.op (⊤ : (Spec (X.presheaf.stalk x)).Opens)) from rfl]
    simp
  exact congr($H t)

private lemma scheme_eq_lem_156 {X : Scheme} {A B : Type} [CommRing A] [CommRing B] (ι : A →+* B)
    (h : Spec (.of A) ⟶ X) (U : X.Opens) (e e') (t : Γ(X, U)) :
    (Scheme.ΓSpecIso (.of B)).hom ((Spec.map (CommRingCat.ofHom ι) ≫ h).appLE U ⊤ e t) =
      ι ((Scheme.ΓSpecIso (.of A)).hom (h.appLE U ⊤ e' t)) := by
  rw [← Scheme.Hom.appLE_comp_appLE (Spec.map (CommRingCat.ofHom ι)) h U ⊤ ⊤ e' le_rfl]
  have := Scheme.ΓSpecIso_naturality (CommRingCat.ofHom ι)
  exact congr($this (h.appLE U ⊤ e' t))

public theorem schemes_curves_le_lem_464 : SchemesCurvesStruct186 := by
  intro L R _ _ _ A 𝒩 O _ _ ι h hh
  refine ⟨h (IsLocalRing.closedPoint O), ?_⟩
  rintro _ ⟨U, h_mem_hyp_1992, coeff_ne_zero_of_val_lem, s, rfl⟩
  have hU : ⊤ ≤ h ⁻¹ᵁ U := (IsLocalRing.closed_point_mem_iff.mp h_mem_hyp_1992).ge
  refine ⟨(Scheme.ΓSpecIso (.of O)).hom (h.appLE U ⊤ hU s), ?_⟩
  have key : ∀ (f : Spec (.of A.SchemesCurvesStruct8) ⟶ 𝒩.left) (e : ⊤ ≤ f ⁻¹ᵁ U),
      f = A.toOver.left.fromSpecStalk (genericPoint _) ≫ 𝒩.generic →
      (Scheme.ΓSpecIso (.of A.SchemesCurvesStruct8)).hom (f.appLE U ⊤ e s) =
        A.toOver.left.germToFunctionField (𝒩.generic ⁻¹ᵁ U) (𝒩.generic.app U s) := by
    rintro f e rfl
    rw [Scheme.Hom.comp_appLE, CommRingCat.comp_apply]
    exact scheme_eq_lem_30 _ _ _ _ _
  rw [← scheme_eq_lem_156 ι h U (fun _ _ => hU trivial) hU s]
  exact key _ _ hh

end Arithmetic2.AbelianHeights.Neron.SchemesCurvesNs466
