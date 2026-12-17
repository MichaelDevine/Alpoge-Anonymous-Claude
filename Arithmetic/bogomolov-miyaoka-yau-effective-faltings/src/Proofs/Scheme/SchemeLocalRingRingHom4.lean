import Proofs.General.AuxDefs37

noncomputable section

namespace aux_sym_5167.AuxNs2369.AuxNs409



section
open CategoryTheory AlgebraicGeometry

variable {T : Scheme.{0}} {L : Type} [Field L]

lemma of_ring_hom_lem_69 {L' : Type} [Field L'] (σ : L →+* L') :
    IsLocalHom (CommRingCat.ofHom σ).hom :=
  ⟨fun a ha => by
    by_contra h0
    have : a = 0 := by simpa using h0
    simp [this] at ha⟩

lemma scheme_iff_lem_2 (t : Spec (.of L) ⟶ T) {V : T.Opens} (h : aux_sym_234 t ∈ V)
    (g : Γ(T, V)) (z : L) :
    schemeDef_249 t g z ↔ Scheme.stalkClosedPointTo t (T.presheaf.germ V _ h g) = z :=
  ⟨fun ⟨_, e⟩ => e, fun e => ⟨h, e⟩⟩

lemma scheme_lem_23 (t : Spec (.of L) ⟶ T) {V : T.Opens} (h : aux_sym_234 t ∈ V)
    (g : Γ(T, V)) :
    Scheme.stalkClosedPointTo t (T.presheaf.germ V _ h g) =
      (Scheme.ΓSpecIso (.of L)).hom
        (t.appLE V ⊤ (Scheme.preimage_eq_top_of_closedPoint_mem t h).ge g) := by
  rw [← CommRingCat.comp_apply, Scheme.germ_stalkClosedPointTo]
  simp only [Scheme.Hom.appLE, Iso.trans_hom, Functor.mapIso_hom, Iso.op_hom, eqToIso.hom,
    CommRingCat.comp_apply]
  rfl

lemma scheme_eq_lem_35 (t : Spec (.of L) ⟶ T) {V : T.Opens} (hV : IsAffineOpen V)
    (h : aux_sym_234 t ∈ V) :
    t = Spec.map (T.presheaf.germ V _ h ≫ Scheme.stalkClosedPointTo t) ≫ hV.fromSpec := by
  conv_lhs => rw [← Scheme.Spec_stalkClosedPointTo_fromSpecStalk t]
  rw [← hV.fromSpecStalk_eq_fromSpecStalk h, IsAffineOpen.fromSpecStalk, Spec.map_comp,
    Category.assoc]

lemma scheme_eq_of_ring_hom_lem_7 (t : Spec (.of L) ⟶ T) {V : T.Opens} (h : aux_sym_234 t ∈ V)
    (φ : Γ(T, V) →+* L) (H : ∀ g, schemeDef_249 t g (φ g)) :
    T.presheaf.germ V _ h ≫ Scheme.stalkClosedPointTo t = CommRingCat.ofHom φ := by
  ext g
  exact (scheme_iff_lem_2 t h g _).1 (H g)

end

theorem aux_lem_26589 : AuxNs544 := by
  open CategoryTheory AlgebraicGeometry in
  intro _ T V L _
  refine ⟨fun t => ⟨fun h => ?_, fun L' _ σ g z hz => ?_, fun T' π V' hle g z h => ?_⟩,
    fun hV φ => ?_⟩
  · refine ⟨(T.presheaf.germ V _ h ≫ Scheme.stalkClosedPointTo t).hom, fun g => ⟨fun z => ?_, ?_⟩⟩
    · rw [scheme_iff_lem_2 t h]
      rfl
    · rw [Scheme.mem_basicOpen T g (aux_sym_234 t) h, ← isUnit_map_iff (Scheme.stalkClosedPointTo t).hom,
        isUnit_iff_ne_zero]
      rfl
  · obtain ⟨h, rfl⟩ := hz
    have hp : aux_sym_234 (spec σ ≫ t) = aux_sym_234 t := by
      have := of_ring_hom_lem_69 σ
      show t ((Spec.map (CommRingCat.ofHom σ)) (IsLocalRing.closedPoint L')) = _
      rw [Spec_closedPoint]
    have h' : aux_sym_234 (spec σ ≫ t) ∈ V := hp ▸ h
    have e1 := (Scheme.preimage_eq_top_of_closedPoint_mem t h).ge
    have key := Scheme.Hom.appLE_comp_appLE (spec σ) t V ⊤ ⊤ e1 (by simp)
    have nat := Scheme.ΓSpecIso_naturality (CommRingCat.ofHom σ)
    refine ⟨h', ?_⟩
    rw [scheme_lem_23, scheme_lem_23 t h, ← key]
    have top : (spec σ).appLE ⊤ ⊤ (by simp) = (spec σ).appTop := by
      rw [Scheme.Hom.appTop, ← Scheme.Hom.appLE_eq_app]
      rfl
    rw [top, CommRingCat.comp_apply, ← CommRingCat.comp_apply (Scheme.Hom.appTop _), nat,
      CommRingCat.comp_apply]
    rfl
  · have h' : aux_sym_234 (t ≫ π) ∈ V' := show π (aux_sym_234 t) ∈ V' from hle h
    have e1 := (Scheme.preimage_eq_top_of_closedPoint_mem t h).ge
    have key := Scheme.Hom.appLE_comp_appLE t π V' V ⊤ hle e1
    rw [scheme_iff_lem_2 t h, scheme_iff_lem_2 _ h', scheme_lem_23,
      scheme_lem_23, ← key, CommRingCat.comp_apply]
  · let t0 : Spec (.of L) ⟶ T := Spec.map (CommRingCat.ofHom φ) ≫ hV.fromSpec
    have h0 : aux_sym_234 t0 ∈ V := by
      have : aux_sym_234 t0 ∈ Set.range hV.fromSpec := ⟨_, rfl⟩
      rwa [hV.range_fromSpec] at this
    have hψ : T.presheaf.germ V _ h0 ≫ Scheme.stalkClosedPointTo t0 = CommRingCat.ofHom φ := by
      have e : Spec.map (CommRingCat.ofHom φ) ≫ hV.fromSpec =
          Spec.map (T.presheaf.germ V _ h0 ≫ Scheme.stalkClosedPointTo t0) ≫ hV.fromSpec :=
        scheme_eq_lem_35 t0 hV h0
      exact (Spec.map_inj.1 ((cancel_mono _).1 e)).symm
    refine ⟨t0, fun g => ⟨h0, ?_⟩, fun t ht => ?_⟩
    · rw [← CommRingCat.comp_apply, hψ]
      rfl
    · have h := (ht 0).1
      rw [scheme_eq_lem_35 t hV h, scheme_eq_of_ring_hom_lem_7 t h φ ht]

end aux_sym_5167.AuxNs2369.AuxNs409
