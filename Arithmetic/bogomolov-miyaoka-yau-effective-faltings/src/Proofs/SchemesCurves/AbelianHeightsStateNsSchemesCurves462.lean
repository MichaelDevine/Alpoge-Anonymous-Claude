import Proofs.CoreArithmetic.AbelianHeightsStateNsCoreArithmeticStruct36

noncomputable section

namespace Arithmetic2.SmoothCurve.AbelianHeightsStateNs



section
open CategoryTheory AlgebraicGeometry

variable {T : Scheme.{0}} {L : Type} [Field L]

lemma schemes_curves_prop_lem_462 {L' : Type} [Field L'] (σ : L →+* L') :
    IsLocalHom (CommRingCat.ofHom σ).hom :=
  ⟨fun a ha => by
    by_contra h0
    have : a = 0 := by simpa using h0
    simp [this] at ha⟩

lemma scheme_iff_lem_18 (t : Spec (.of L) ⟶ T) {V : T.Opens} (h : sum_eq_lem_44 t ∈ V)
    (g : Γ(T, V)) (z : L) :
    IsSchemeExistsPred16 t g z ↔ Scheme.stalkClosedPointTo t (T.presheaf.germ V _ h g) = z :=
  ⟨fun ⟨_, e⟩ => e, fun e => ⟨h, e⟩⟩

lemma scheme_eq_lem_52 (t : Spec (.of L) ⟶ T) {V : T.Opens} (h : sum_eq_lem_44 t ∈ V)
    (g : Γ(T, V)) :
    Scheme.stalkClosedPointTo t (T.presheaf.germ V _ h g) =
      (Scheme.ΓSpecIso (.of L)).hom
        (t.appLE V ⊤ (Scheme.preimage_eq_top_of_closedPoint_mem t h).ge g) := by
  rw [← CommRingCat.comp_apply, Scheme.germ_stalkClosedPointTo]
  simp only [Scheme.Hom.appLE, Iso.trans_hom, Functor.mapIso_hom, Iso.op_hom, eqToIso.hom,
    CommRingCat.comp_apply]
  rfl

lemma scheme_eq_lem_150 (t : Spec (.of L) ⟶ T) {V : T.Opens} (hV : IsAffineOpen V)
    (h : sum_eq_lem_44 t ∈ V) :
    t = Spec.map (T.presheaf.germ V _ h ≫ Scheme.stalkClosedPointTo t) ≫ hV.fromSpec := by
  conv_lhs => rw [← Scheme.Spec_stalkClosedPointTo_fromSpecStalk t]
  rw [← hV.fromSpecStalk_eq_fromSpecStalk h, IsAffineOpen.fromSpecStalk, Spec.map_comp,
    Category.assoc]

lemma scheme_eq_lem_184 (t : Spec (.of L) ⟶ T) {V : T.Opens} (h : sum_eq_lem_44 t ∈ V)
    (φ : Γ(T, V) →+* L) (H : ∀ g, IsSchemeExistsPred16 t g (φ g)) :
    T.presheaf.germ V _ h ≫ Scheme.stalkClosedPointTo t = CommRingCat.ofHom φ := by
  ext g
  exact (scheme_iff_lem_18 t h g _).1 (H g)

end

theorem scheme_eq_lem_286 : MatrixLinearNs168 := by
  open CategoryTheory AlgebraicGeometry in
  intro _ T V L _
  refine ⟨fun t => ⟨fun h => ?_, fun L' _ σ g z hz => ?_, fun T' π V' hle g z h => ?_⟩,
    fun hV φ => ?_⟩
  · refine ⟨(T.presheaf.germ V _ h ≫ Scheme.stalkClosedPointTo t).hom, fun g => ⟨fun z => ?_, ?_⟩⟩
    · rw [scheme_iff_lem_18 t h]
      rfl
    · rw [Scheme.mem_basicOpen T g (sum_eq_lem_44 t) h, ← isUnit_map_iff (Scheme.stalkClosedPointTo t).hom,
        isUnit_iff_ne_zero]
      rfl
  · obtain ⟨h, rfl⟩ := hz
    have hp : sum_eq_lem_44 (spec σ ≫ t) = sum_eq_lem_44 t := by
      have := schemes_curves_prop_lem_462 σ
      show t ((Spec.map (CommRingCat.ofHom σ)) (IsLocalRing.closedPoint L')) = _
      rw [Spec_closedPoint]
    have h' : sum_eq_lem_44 (spec σ ≫ t) ∈ V := hp ▸ h
    have e1 := (Scheme.preimage_eq_top_of_closedPoint_mem t h).ge
    have key := Scheme.Hom.appLE_comp_appLE (spec σ) t V ⊤ ⊤ e1 (by simp)
    have nat := Scheme.ΓSpecIso_naturality (CommRingCat.ofHom σ)
    refine ⟨h', ?_⟩
    rw [scheme_eq_lem_52, scheme_eq_lem_52 t h, ← key]
    have top : (spec σ).appLE ⊤ ⊤ (by simp) = (spec σ).appTop := by
      rw [Scheme.Hom.appTop, ← Scheme.Hom.appLE_eq_app]
      rfl
    rw [top, CommRingCat.comp_apply, ← CommRingCat.comp_apply (Scheme.Hom.appTop _), nat,
      CommRingCat.comp_apply]
    rfl
  · have h' : sum_eq_lem_44 (t ≫ π) ∈ V' := show π (sum_eq_lem_44 t) ∈ V' from hle h
    have e1 := (Scheme.preimage_eq_top_of_closedPoint_mem t h).ge
    have key := Scheme.Hom.appLE_comp_appLE t π V' V ⊤ hle e1
    rw [scheme_iff_lem_18 t h, scheme_iff_lem_18 _ h', scheme_eq_lem_52,
      scheme_eq_lem_52, ← key, CommRingCat.comp_apply]
  · let t0 : Spec (.of L) ⟶ T := Spec.map (CommRingCat.ofHom φ) ≫ hV.fromSpec
    have h0 : sum_eq_lem_44 t0 ∈ V := by
      have : sum_eq_lem_44 t0 ∈ Set.range hV.fromSpec := ⟨_, rfl⟩
      rwa [hV.range_fromSpec] at this
    have hψ : T.presheaf.germ V _ h0 ≫ Scheme.stalkClosedPointTo t0 = CommRingCat.ofHom φ := by
      have e : Spec.map (CommRingCat.ofHom φ) ≫ hV.fromSpec =
          Spec.map (T.presheaf.germ V _ h0 ≫ Scheme.stalkClosedPointTo t0) ≫ hV.fromSpec :=
        scheme_eq_lem_150 t0 hV h0
      exact (Spec.map_inj.1 ((cancel_mono _).1 e)).symm
    refine ⟨t0, fun g => ⟨h0, ?_⟩, fun t ht => ?_⟩
    · rw [← CommRingCat.comp_apply, hψ]
      rfl
    · have h := (ht 0).1
      rw [scheme_eq_lem_150 t hV h, scheme_eq_lem_184 t h φ ht]

end Arithmetic2.SmoothCurve.AbelianHeightsStateNs
