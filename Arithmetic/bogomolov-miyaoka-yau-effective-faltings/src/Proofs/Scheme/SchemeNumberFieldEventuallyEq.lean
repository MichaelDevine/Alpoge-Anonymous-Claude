import Proofs.General.AuxDefs36

namespace aux_sym_5167.AuxNs2369.aux_sym_126
open CategoryTheory AlgebraicGeometry Module NumberField Height Filter AuxNs409 AuxStruct314

namespace AuxNs124
variable {X : Scheme.{0}} [IsIntegral X] {L : Type} [Field L] {p : Spec (.of L) ⟶ X} {f : X.functionField} {a b : L}

theorem aux_eq_lem_5790 (hV : AuxNs1781) (h : algHomDef_4 p f a) (h' : algHomDef_4 p f b) : a = b := by
  obtain ⟨ψ, hψ, -⟩ := (hV X L p).1
  obtain ⟨_, rfl⟩ := (hψ f a).1 h
  obtain ⟨_, rfl⟩ := (hψ f b).1 h'
  rfl

theorem aux_sym_6685 (hV : AuxNs1781) (h : algHomDef_4 p f a) : a ≠ 0 ↔ AuxNs5534 (aux_sym_234 p) f := by
  obtain ⟨ψ, hψ, h2⟩ := (hV X L p).1
  obtain ⟨_, rfl⟩ := (hψ f a).1 h
  exact h2 _

theorem aux_exists_lem_69 (h : f ∈ aux_sym_5398 (aux_sym_234 p)) : ∃ a, algHomDef_4 p f a :=
  let ⟨u, hu⟩ := h
  ⟨_, u, hu, rfl⟩

end AuxNs124
open AuxNs124

theorem aux_lem_5936 : auxDef_5141 := by
  intro hK Φ 𝒰 E _ K _ e p he
  have : IsLocallyNoetherian Φ.X := LocallyOfFiniteType.isLocallyNoetherian (Φ.π ≫ Φ.b)
  have : CompactSpace Φ.X := QuasiCompact.compactSpace_of_compactSpace (Φ.π ≫ Φ.b)
  have : IsNoetherian Φ.X := {}
  have hV := hK.fld_782
  obtain ⟨q, h1, h2⟩ := hK.fld_193 Φ.X 𝒰 E K e p he
  have heq : ∀ w w', e w = e w' ↔ ∀ᶠ k in 𝒰, w k = w' k := fun w w' => by
    rw [← sub_eq_zero, ← map_sub, he.2]
    simp only [Pi.sub_apply, sub_eq_zero]
  have h3 : ∀ U : Φ.X.Opens, (∀ᶠ k in 𝒰, aux_sym_234 (p k) ∈ U) → aux_sym_234 q ∈ U := fun U hU => by
    obtain ⟨V, hA, hq, -⟩ := TopologicalSpace.Opens.isBasis_iff_nbhd.mp Φ.X.isBasis_affineOpens
      (show aux_sym_234 q ∈ (⊤ : Φ.X.Opens) from trivial)
    have hg : genericPoint Φ.X ∈ V := ((genericPoint_spec Φ.X).mem_open_set_iff V.isOpen).2 ⟨_, trivial, hq⟩
    obtain ⟨s, hs, hf, hc⟩ := (TopologicalSpace.NoetherianSpace.isCompact
      ((U : Set Φ.X) ∩ V)).elim_finite_subcover_image
      (b := {g : Γ(Φ.X, V) | Φ.X.basicOpen g ≤ U}) (fun g _ => (Φ.X.basicOpen g).isOpen) fun x hx => by
        obtain ⟨g, hg, hx'⟩ := IsAffineOpen.exists_basicOpen_le hA ⟨x, hx.1⟩ hx.2
        exact Set.mem_biUnion hg hx'
    obtain ⟨g, hgs, aux_sym_398⟩ := (Ultrafilter.finite_biUnion_mem_iff (f := 𝒰)
      (s := fun g => {k | aux_sym_234 (p k) ∈ Φ.X.basicOpen g}) hf).1 ((hU.and (h1 V hq)).mono fun k hk =>
        let ⟨g, g1, g2⟩ := Set.mem_iUnion₂.1 (hc hk)
        Set.mem_iUnion₂.2 ⟨g, g1, g2⟩)
    have hu := (hK.fld_1671 Φ.X).2.2 V hg g
    obtain ⟨z, hz⟩ := aux_exists_lem_69 (hu _ hq).1
    obtain ⟨w, rfl, hw⟩ := h2 _ z hz
    refine hs hgs ((hu _ hq).2.1 ((aux_sym_6685 hV hz).1 fun h0 => ?_))
    obtain ⟨k, hk⟩ := ((hw.and ((he.2 w).1 h0)).and aux_sym_398).exists
    exact (aux_sym_6685 hV hk.1.1).2 ((hu _ (Φ.X.basicOpen_le g hk.2)).2.2 hk.2) hk.1.2
  refine ⟨q, fun U => ⟨h1 U, h3 U⟩, fun f w => ⟨fun h => ?_, fun h => ?_⟩⟩
  · obtain ⟨w', e1, e2⟩ := h2 f _ h
    exact (e2.and ((heq _ _).1 e1)).mono fun k hk => hk.2 ▸ hk.1
  · obtain ⟨z, hz⟩ := aux_exists_lem_69 (h3 ⟨_, ((hK.fld_1671 Φ.X).1 f).1⟩ (h.mono fun k ⟨a, ha, _⟩ => ⟨a, ha⟩))
    obtain ⟨w', rfl, e2⟩ := h2 f z hz
    rwa [(heq w w').2 ((h.and e2).mono fun k hk => aux_eq_lem_5790 hV hk.1 hk.2)]

end aux_sym_5167.AuxNs2369.aux_sym_126
