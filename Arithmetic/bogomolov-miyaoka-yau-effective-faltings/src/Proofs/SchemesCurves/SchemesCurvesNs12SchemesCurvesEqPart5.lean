import Proofs.CoreArithmetic.SchemesCurvesNs12CoreArithmeticStruct526

namespace Arithmetic2.SmoothCurve.SchemesCurvesNs12
open CategoryTheory AlgebraicGeometry Module NumberField Height Filter AbelianHeightsStateNs SchemesCurvesNs914

namespace PolynomialRingsNs34
variable {X : Scheme.{0}} [IsIntegral X] {L : Type} [Field L] {p : Spec (.of L) ⟶ X} {f : X.functionField} {a b : L}

theorem schemes_curves_eq_of_scheme_lem_404 (hV : SchemesCurvesNs258) (h : Value2 p f a) (h' : Value2 p f b) : a = b := by
  obtain ⟨ψ, hψ, -⟩ := (hV X L p).1
  obtain ⟨_, rfl⟩ := (hψ f a).1 h
  obtain ⟨_, rfl⟩ := (hψ f b).1 h'
  rfl

theorem schemes_curves_iff_lem_148 (hV : SchemesCurvesNs258) (h : Value2 p f a) : a ≠ 0 ↔ IsUnitAt (sum_eq_lem_44 p) f := by
  obtain ⟨ψ, hψ, h2⟩ := (hV X L p).1
  obtain ⟨_, rfl⟩ := (hψ f a).1 h
  exact h2 _

theorem schemes_curves_exists_lem_34 (h : f ∈ localRing (sum_eq_lem_44 p)) : ∃ a, Value2 p f a :=
  let ⟨u, hu⟩ := h
  ⟨_, u, hu, rfl⟩

end PolynomialRingsNs34
open PolynomialRingsNs34

theorem schemes_curves_eq_lem_696 : IsCoreArithmeticEqPred1082 := by
  intro hK Φ 𝒰 E _ K _ e p he
  have : IsLocallyNoetherian Φ.X := LocallyOfFiniteType.isLocallyNoetherian (Φ.π ≫ Φ.b)
  have : CompactSpace Φ.X := QuasiCompact.compactSpace_of_compactSpace (Φ.π ≫ Φ.b)
  have : IsNoetherian Φ.X := {}
  have hV := hK.val_fld_1774
  obtain ⟨q, h1, h2⟩ := hK.val_fld_406 Φ.X 𝒰 E K e p he
  have heq : ∀ w w', e w = e w' ↔ ∀ᶠ k in 𝒰, w k = w' k := fun w w' => by
    rw [← sub_eq_zero, ← map_sub, he.2]
    simp only [Pi.sub_apply, sub_eq_zero]
  have h3 : ∀ U : Φ.X.Opens, (∀ᶠ k in 𝒰, sum_eq_lem_44 (p k) ∈ U) → sum_eq_lem_44 q ∈ U := fun U hU => by
    obtain ⟨V, hA, hq, -⟩ := TopologicalSpace.Opens.isBasis_iff_nbhd.mp Φ.X.isBasis_affineOpens
      (show sum_eq_lem_44 q ∈ (⊤ : Φ.X.Opens) from trivial)
    have hg : genericPoint Φ.X ∈ V := ((genericPoint_spec Φ.X).mem_open_set_iff V.isOpen).2 ⟨_, trivial, hq⟩
    obtain ⟨s, hs, hf, hc⟩ := (TopologicalSpace.NoetherianSpace.isCompact
      ((U : Set Φ.X) ∩ V)).elim_finite_subcover_image
      (b := {g : Γ(Φ.X, V) | Φ.X.basicOpen g ≤ U}) (fun g _ => (Φ.X.basicOpen g).isOpen) fun x hx => by
        obtain ⟨g, hg, hx'⟩ := IsAffineOpen.exists_basicOpen_le hA ⟨x, hx.1⟩ hx.2
        exact Set.mem_biUnion hg hx'
    obtain ⟨g, hgs, matrix_linear_eq_of_mvpoly_poly_lem_12⟩ := (Ultrafilter.finite_biUnion_mem_iff (f := 𝒰)
      (s := fun g => {k | sum_eq_lem_44 (p k) ∈ Φ.X.basicOpen g}) hf).1 ((hU.and (h1 V hq)).mono fun k hk =>
        let ⟨g, g1, g2⟩ := Set.mem_iUnion₂.1 (hc hk)
        Set.mem_iUnion₂.2 ⟨g, g1, g2⟩)
    have hu := (hK.val_fld_3774 Φ.X).2.2 V hg g
    obtain ⟨z, hz⟩ := schemes_curves_exists_lem_34 (hu _ hq).1
    obtain ⟨w, rfl, hw⟩ := h2 _ z hz
    refine hs hgs ((hu _ hq).2.1 ((schemes_curves_iff_lem_148 hV hz).1 fun h0 => ?_))
    obtain ⟨k, hk⟩ := ((hw.and ((he.2 w).1 h0)).and matrix_linear_eq_of_mvpoly_poly_lem_12).exists
    exact (schemes_curves_iff_lem_148 hV hk.1.1).2 ((hu _ (Φ.X.basicOpen_le g hk.2)).2.2 hk.2) hk.1.2
  refine ⟨q, fun U => ⟨h1 U, h3 U⟩, fun f w => ⟨fun h => ?_, fun h => ?_⟩⟩
  · obtain ⟨w', e1, e2⟩ := h2 f _ h
    exact (e2.and ((heq _ _).1 e1)).mono fun k hk => hk.2 ▸ hk.1
  · obtain ⟨z, hz⟩ := schemes_curves_exists_lem_34 (h3 ⟨_, ((hK.val_fld_3774 Φ.X).1 f).1⟩ (h.mono fun k ⟨a, ha, _⟩ => ⟨a, ha⟩))
    obtain ⟨w', rfl, e2⟩ := h2 f z hz
    rwa [(heq w w').2 ((h.and e2).mono fun k hk => schemes_curves_eq_of_scheme_lem_404 hV hk.1 hk.2)]

end Arithmetic2.SmoothCurve.SchemesCurvesNs12
