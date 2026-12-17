import Proofs.General.AuxDefs36

noncomputable section
namespace aux_sym_5167.AuxNs2369.aux_sym_126
open CategoryTheory AlgebraicGeometry IntermediateField AuxNs409

private theorem eq_of_scheme_ring_hom_lem_6 (b : AuxStruct341) {X : Scheme.{0}} [IsIntegral X] {L : Type} [Field L]
    (σ : X.functionField →+* L) {p : Spec (.of L) ⟶ X} {f z} (h : algHomDef_4 p f z) (e : p = spec σ ≫ schemeDef_143 X) :
    σ f = z := by
  have v := ((b.fld_782 X X.functionField (schemeDef_143 X)).2.2 L σ).2 f z
  erw [← e] at v
  obtain ⟨_, ⟨a, rfl, rfl⟩, rfl⟩ := v.1 h
  exact congrArg (fun φ => σ (φ.hom a)) (X.stalkClosedPointTo_fromSpecStalk (genericPoint X)).symm

private theorem aux_eq_lem_160 {F : Type} [Field F] {C C' : AuxNs2369 F} (e : C'.field ≃ₐ[F] C.field) {f : C.X ⟶ C'.X}
    {g : C'.X ⟶ C.X} (hf : f ≫ C'.hom = C.hom) (hg : g ≫ C.hom = C'.hom)
    (hf' : schemeDef_143 _ ≫ f = spec (e : C'.field →+* C.field) ≫ schemeDef_143 _)
    (hg' : schemeDef_143 _ ≫ g = spec (e.symm : C.field →+* C'.field) ≫ schemeDef_143 _) : f ≫ g = 𝟙 _ := by
  have : IsDominant (schemeDef_143 C.X) := ⟨(dense_iff_closure_eq.2 (genericPoint_spec C.X)).mono
    (Set.singleton_subset_iff.2 ⟨_, Scheme.fromSpecStalk_closedPoint⟩)⟩
  refine ext_of_isDominant_of_isSeparated C.hom (by simp [hf, hg]) (schemeDef_143 C.X) ?_
  rw [reassoc_of% hf', hg', ← Spec.map_comp_assoc, ← CommRingCat.ofHom_comp,
    show (e : C'.field →+* C.field).comp e.symm = .id _ from RingHom.ext e.apply_symm_apply]
  simp

theorem AuxNs1656 : auxDef_6017 := fun b F _ C C' e => by
  obtain ⟨f, hf, hf'⟩ := b.aux_sym_2684 F C C' e
  obtain ⟨g, hg, hg'⟩ := b.aux_sym_2684 F C' C e.symm
  refine ⟨⟨f, g, aux_eq_lem_160 e hf hg hf' hg', aux_eq_lem_160 e.symm hg hf hg' hf'⟩, hf, fun x x' h => ?_⟩
  obtain ⟨r, hr⟩ := b.aux_sym_10606 F C'
  let y : C'.AuxStruct13 := ⟨x.1 ≫ f, by rw [Category.assoc, hf, x.2]⟩
  have m (x : C'.AuxStruct13) (u) : u ∈ (r x).1 ↔ u ∈ aux_sym_5398 x.aux_decl_415 := hr x ▸ Iff.rfl
  have l (u) (hu : u ∈ (r y).1) : e u ∈ aux_sym_5398 x.aux_decl_415 ∧ (AuxNs5534 x.aux_decl_415 (e u) ↔ AuxNs5534 y.aux_decl_415 u) := by
    obtain ⟨u', h1, h2, h3, -⟩ := (b.fld_1574 C.X C'.X f).2 x.aux_decl_415 u ((m y u).1 hu)
    obtain rfl := eq_of_scheme_ring_hom_lem_6 b (e : C'.field →+* C.field) h1 hf'
    exact ⟨h2, h3⟩
  refine congrArg Subtype.val (r.injective (Subtype.ext (le_antisymm (fun u hu => (m _ _).2 ((h u).1 (l u hu).1))
    fun u hu => ((r y).1.mem_or_inv_mem u).elim id fun i => ?_)) : y = x')
  rcases eq_or_ne u 0 with rfl | u0
  · exact zero_mem _
  · simpa [m] using ((l _ i).2.1 ⟨by simpa, (l _ i).1, by simpa using (h u).2 ((m _ _).1 hu)⟩).2.2

end aux_sym_5167.AuxNs2369.aux_sym_126
