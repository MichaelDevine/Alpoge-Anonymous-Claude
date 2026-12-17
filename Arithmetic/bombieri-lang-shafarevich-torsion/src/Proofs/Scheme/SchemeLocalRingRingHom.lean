module
public import Proofs.Scheme.SchemeNumberFieldLocalRing

@[expose] public section

noncomputable section
namespace aux_sym_5167.aux_sym_6953.AuxNs4886.AuxNs3246
open CategoryTheory AlgebraicGeometry

private lemma scheme_lem_9 {X : Scheme} (x : X) (V : X.Opens) (hx : x ∈ V) (e)
    (t : Γ(X, V)) :
    (Scheme.ΓSpecIso (X.presheaf.stalk x)).hom ((X.fromSpecStalk x).appLE V ⊤ e t) =
      X.presheaf.germ V x hx t := by
  have H : (X.fromSpecStalk x).appLE V ⊤ e ≫ (Scheme.ΓSpecIso _).hom = X.presheaf.germ V x hx := by
    rw [Scheme.Hom.appLE, Scheme.fromSpecStalk_app hx, Category.assoc, Category.assoc, Category.assoc,
      ← Functor.map_comp_assoc,
      show (homOfLE le_top).op ≫ (homOfLE e).op = 𝟙 (Opposite.op (⊤ : (Spec (X.presheaf.stalk x)).Opens)) from rfl]
    simp
  exact congr($H t)

private lemma scheme_of_ring_hom_lem {X : Scheme} {A B : Type} [CommRing A] [CommRing B] (ι : A →+* B)
    (h : Spec (.of A) ⟶ X) (U : X.Opens) (e e') (t : Γ(X, U)) :
    (Scheme.ΓSpecIso (.of B)).hom ((Spec.map (CommRingCat.ofHom ι) ≫ h).appLE U ⊤ e t) =
      ι ((Scheme.ΓSpecIso (.of A)).hom (h.appLE U ⊤ e' t)) := by
  rw [← Scheme.Hom.appLE_comp_appLE (Spec.map (CommRingCat.ofHom ι)) h U ⊤ ⊤ e' le_rfl]
  have := Scheme.ΓSpecIso_naturality (CommRingCat.ofHom ι)
  exact congr($this (h.appLE U ⊤ e' t))

public theorem aux_lem_32797 : schemeLocalRingRingHomDef := by
  intro L R _ _ _ A 𝒩 O _ _ ι h hh
  refine ⟨h (IsLocalRing.closedPoint O), ?_⟩
  rintro _ ⟨U, h_step_25586, aux_sym_8036, s, rfl⟩
  have hU : ⊤ ≤ h ⁻¹ᵁ U := (IsLocalRing.closed_point_mem_iff.mp h_step_25586).ge
  refine ⟨(Scheme.ΓSpecIso (.of O)).hom (h.appLE U ⊤ hU s), ?_⟩
  have key : ∀ (f : Spec (.of A.auxDef_212) ⟶ 𝒩.left) (e : ⊤ ≤ f ⁻¹ᵁ U),
      f = A.toOver.left.fromSpecStalk (genericPoint _) ≫ 𝒩.aux_sym_7162 →
      (Scheme.ΓSpecIso (.of A.auxDef_212)).hom (f.appLE U ⊤ e s) =
        A.toOver.left.germToFunctionField (𝒩.aux_sym_7162 ⁻¹ᵁ U) (𝒩.aux_sym_7162.app U s) := by
    rintro f e rfl
    rw [Scheme.Hom.comp_appLE, CommRingCat.comp_apply]
    exact scheme_lem_9 _ _ _ _ _
  rw [← scheme_of_ring_hom_lem ι h U (fun _ _ => hU trivial) hU s]
  exact key _ _ hh

end aux_sym_5167.aux_sym_6953.AuxNs4886.AuxNs3246
