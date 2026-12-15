import Proofs.CoreArithmetic.SchemesCurvesNs12CoreArithmeticStruct526

noncomputable section
namespace Arithmetic2.SmoothCurve.SchemesCurvesNs12
open CategoryTheory AlgebraicGeometry IntermediateField AbelianHeightsStateNs

private theorem schemes_curves_eq_of_scheme_lem_772 (b : CoreArithmeticStruct526) {X : Scheme.{0}} [IsIntegral X] {L : Type} [Field L]
    (σ : X.functionField →+* L) {p : Spec (.of L) ⟶ X} {f z} (h : Value2 p f z) (e : p = spec σ ≫ schemeDef_124 X) :
    σ f = z := by
  have v := ((b.val_fld_1774 X X.functionField (schemeDef_124 X)).2.2 L σ).2 f z
  erw [← e] at v
  obtain ⟨_, ⟨a, rfl, rfl⟩, rfl⟩ := v.1 h
  exact congrArg (fun φ => σ (φ.hom a)) (X.stalkClosedPointTo_fromSpecStalk (genericPoint X)).symm

private theorem polynomial_rings_eq_lem_64 {F : Type} [Field F] {C C' : SmoothCurve F} (e : C'.field ≃ₐ[F] C.field) {f : C.X ⟶ C'.X}
    {g : C'.X ⟶ C.X} (hf : f ≫ C'.hom = C.hom) (hg : g ≫ C.hom = C'.hom)
    (hf' : schemeDef_124 _ ≫ f = spec (e : C'.field →+* C.field) ≫ schemeDef_124 _)
    (hg' : schemeDef_124 _ ≫ g = spec (e.symm : C.field →+* C'.field) ≫ schemeDef_124 _) : f ≫ g = 𝟙 _ := by
  have : IsDominant (schemeDef_124 C.X) := ⟨(dense_iff_closure_eq.2 (genericPoint_spec C.X)).mono
    (Set.singleton_subset_iff.2 ⟨_, Scheme.fromSpecStalk_closedPoint⟩)⟩
  refine ext_of_isDominant_of_isSeparated C.hom (by simp [hf, hg]) (schemeDef_124 C.X) ?_
  rw [reassoc_of% hf', hg', ← Spec.map_comp_assoc, ← CommRingCat.ofHom_comp,
    show (e : C'.field →+* C.field).comp e.symm = .id _ from RingHom.ext e.apply_symm_apply]
  simp

theorem ArtinGaloisNs676 : IsMatrixLinearEqPred822 := fun b F _ C C' e => by
  obtain ⟨f, hf, hf'⟩ := b.witt_subspace_eq_lem_804 F C C' e
  obtain ⟨g, hg, hg'⟩ := b.witt_subspace_eq_lem_804 F C' C e.symm
  refine ⟨⟨f, g, polynomial_rings_eq_lem_64 e hf hg hf' hg', polynomial_rings_eq_lem_64 e.symm hg hf hg' hf'⟩, hf, fun x x' h => ?_⟩
  obtain ⟨r, hr⟩ := b.core_arithmetic_eq_lem_24812 F C'
  let y : C'.CoreArithmeticNs62 := ⟨x.1 ≫ f, by rw [Category.assoc, hf, x.2]⟩
  have m (x : C'.CoreArithmeticNs62) (u) : u ∈ (r x).1 ↔ u ∈ localRing x.polynomial_rings_prop_lem_22 := hr x ▸ Iff.rfl
  have l (u) (hu : u ∈ (r y).1) : e u ∈ localRing x.polynomial_rings_prop_lem_22 ∧ (IsUnitAt x.polynomial_rings_prop_lem_22 (e u) ↔ IsUnitAt y.polynomial_rings_prop_lem_22 u) := by
    obtain ⟨u', h1, h2, h3, -⟩ := (b.val_fld_3546 C.X C'.X f).2 x.polynomial_rings_prop_lem_22 u ((m y u).1 hu)
    obtain rfl := schemes_curves_eq_of_scheme_lem_772 b (e : C'.field →+* C.field) h1 hf'
    exact ⟨h2, h3⟩
  refine congrArg Subtype.val (r.injective (Subtype.ext (le_antisymm (fun u hu => (m _ _).2 ((h u).1 (l u hu).1))
    fun u hu => ((r y).1.mem_or_inv_mem u).elim id fun i => ?_)) : y = x')
  rcases eq_or_ne u 0 with rfl | u0
  · exact zero_mem _
  · simpa [m] using ((l _ i).2.1 ⟨by simpa, (l _ i).1, by simpa using (h u).2 ((m _ _).1 hu)⟩).2.2

end Arithmetic2.SmoothCurve.SchemesCurvesNs12
