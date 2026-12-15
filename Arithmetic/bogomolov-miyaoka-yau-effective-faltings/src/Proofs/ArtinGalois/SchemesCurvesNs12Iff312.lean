import Proofs.CoreArithmetic.SchemesCurvesNs12CoreArithmeticStruct526

noncomputable section
namespace Arithmetic2.SmoothCurve.SchemesCurvesNs12
open CategoryTheory AlgebraicGeometry IntermediateField AbelianHeightsStateNs

private theorem val_iff_lem_312 {L L' : Type} [Field L] [Field L'] (ψ : L →+* L') (W : ValuationSubring L') (x : L) :
    (W.comap ψ).valuation x < 1 ↔ W.valuation (ψ x) < 1 := by
  simp only [← ValuationSubring.mem_nonunits_iff, ValuationSubring.mem_nonunits_iff_or, ValuationSubring.mem_comap,
    map_inv₀, map_eq_zero]

private theorem artin_galois_eq_lem_642 {K L K' L' : Type} [Field K] [Field L] [Algebra K L] [Field K'] [Field L'] [Algebra K' L']
    {σ : K →+* K'} {ψ : L →+* L'} (c : ψ.comp (algebraMap K L) = (algebraMap K' L').comp σ) {s : Set L} {s' : Set L'}
    (h : adjoin K s = ⊤) (h' : adjoin K' (Set.range ψ) = ⊤) (m : Set.MapsTo ψ s s') : adjoin K' s' = ⊤ := by
  refine eq_top_iff.2 (h' ▸ adjoin_le_iff.2 (Set.range_subset_iff.2 fun x => ?_))
  refine (Subfield.closure_le (t := (adjoin K' s').toSubfield.comap ψ)).2 ?_ (h ▸ mem_top : x ∈ adjoin K s)
  rintro y (⟨a, rfl⟩ | hy)
  exacts [(congrArg (· ∈ adjoin K' s') (RingHom.congr_fun c a)).mpr ((adjoin K' s').algebraMap_mem (σ a)),
    subset_adjoin _ _ (m hy)]

theorem artin_galois_eq_lem_928 : IsCoreArithmeticEqPred440 := fun b f Φ _ K L _ _ _ _ q W p h K' L' _ _ _ σ ψ W' c top tr hW => by
  have polynomialRingsDef_1212 := (b.val_fld_1774 Φ.X L q).2.2 L' ψ
  have vp (j) := (b.val_fld_1774 Φ.X K (p j)).2.2 K' σ
  have := (f K K' σ).1
  obtain ⟨h1, h2, -, h4⟩ := h.generic
  refine ⟨⟨?_, artin_galois_eq_lem_642 c h2 top fun w ⟨g, hg⟩ => ⟨g, (polynomialRingsDef_1212.2 _ _).2 ⟨w, hg, rfl⟩⟩, tr, ?_⟩, fun j => ?_,
    fun j l e => h.injective ((cancel_epi _).1 e), fun j => ⟨(hW j).1, fun g _ hg => ?_⟩, fun j => (vp _).1 ▸ h.mem j⟩
  · simp only [Category.assoc, h1, ← Spec.map_comp_assoc, ← CommRingCat.ofHom_comp, c]
  · exact (congrArg (fun y => Φ.IsSchemesCurvesEqPred384 (Φ.π y)) (vp 0).1).mpr h4
  · rw [Category.assoc, Category.assoc, h.base]
  · obtain ⟨a, ha, rfl⟩ := ((vp j).2 _ _).1 hg
    obtain ⟨w, hw, l⟩ := (h.mvpoly_poly_eq_lem_874 j).2 g a ha
    rw [← (hW j).2, val_iff_lem_312, map_sub] at l
    exact ⟨ψ w, (polynomialRingsDef_1212.2 _ _).2 ⟨w, hw, rfl⟩, (RingHom.congr_fun c a : ψ _ = algebraMap K' L' _) ▸ l⟩

end Arithmetic2.SmoothCurve.SchemesCurvesNs12
