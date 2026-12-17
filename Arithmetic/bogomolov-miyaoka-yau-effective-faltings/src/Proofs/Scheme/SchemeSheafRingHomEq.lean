import Proofs.General.AuxDefs37

noncomputable section

namespace aux_sym_5167.AuxNs2369.AuxNs409



namespace AuxNs5715
open CategoryTheory AlgebraicGeometry

lemma eq_of_scheme_lem_433 (Y : Scheme.{0}) [IsIntegral Y] : aux_sym_234 (schemeDef_143 Y) = genericPoint Y :=
  Scheme.fromSpecStalk_closedPoint

lemma alg_hom_iff_lem_11 {X : Scheme.{0}} [IsIntegral X] (y : X) (a : X.presheaf.stalk y) :
    AuxNs5534 y (algebraMap _ X.functionField a) ↔ IsUnit a := by
  have hinj := IsFractionRing.injective (X.presheaf.stalk y) X.functionField
  constructor
  · rintro ⟨h0, -, hb⟩
    obtain ⟨b, hb⟩ := RingHom.mem_range.mp hb
    refine isUnit_iff_exists_inv'.mpr ⟨b, hinj ?_⟩
    rw [map_mul, hb, map_one, inv_mul_cancel₀ h0]
  · rintro ⟨u, rfl⟩
    have h1 : algebraMap _ X.functionField (↑u⁻¹ : X.presheaf.stalk y) *
        algebraMap _ X.functionField (u : X.presheaf.stalk y) = 1 := by
      rw [← map_mul, Units.inv_mul, map_one]
    refine ⟨right_ne_zero_of_mul_eq_one h1,
      RingHom.mem_range.mpr ⟨_, rfl⟩,
      RingHom.mem_range.mpr ⟨(↑u⁻¹ : X.presheaf.stalk y), ?_⟩⟩
    exact eq_inv_of_mul_eq_one_left h1

lemma scheme_alg_hom_lem_4 {Y X : Scheme.{0}} [IsIntegral X] {L : Type} [Field L] (i : Y ⟶ X)
    (p : Spec (.of L) ⟶ Y) (z : Y) (h : aux_sym_234 p ⤳ z) (a : X.presheaf.stalk (i z)) :
    algHomDef_4 (p ≫ i) (algebraMap _ X.functionField a)
      (Scheme.stalkClosedPointTo p (Y.presheaf.stalkSpecializes h (i.stalkMap z a))) := by
  refine ⟨X.presheaf.stalkSpecializes (i.base.hom.map_specializes h) a, ?_, ?_⟩
  · simp only [RingHom.algebraMap_toAlgebra]
    exact DFunLike.congr_fun
      (CommRingCat.hom_ext_iff.mp (TopCat.Presheaf.stalkSpecializes_comp X.presheaf _ _)) a
  · rw [Scheme.stalkClosedPointTo_comp]
    exact congrArg (Scheme.stalkClosedPointTo p).hom
      (Scheme.Hom.stalkSpecializes_stalkMap_apply i _ z h a)

lemma scheme_alg_hom_lem_2 {Y : Scheme.{0}} [IsIntegral Y] (z : Y) (h : aux_sym_234 (schemeDef_143 Y) ⤳ z)
    (b : Y.presheaf.stalk z) :
    Scheme.stalkClosedPointTo (schemeDef_143 Y) (Y.presheaf.stalkSpecializes h b) =
      algebraMap _ Y.functionField b := by
  simp only [schemeDef_143, Scheme.stalkClosedPointTo_fromSpecStalk,
    TopCat.Presheaf.stalkCongr_hom, RingHom.algebraMap_toAlgebra]
  exact DFunLike.congr_fun
    (CommRingCat.hom_ext_iff.mp (TopCat.Presheaf.stalkSpecializes_comp Y.presheaf _ _)) b

end AuxNs5715

theorem AuxNs5715 : auxDef_7701 := by
  intro _ _ _ Y X _ _ i
  have hη : aux_sym_234 (schemeDef_143 Y) = genericPoint Y := AuxNs5715.eq_of_scheme_lem_433 Y
  refine ⟨?_, ?_⟩
  · show i (aux_sym_234 (schemeDef_143 Y)) = _
    rw [hη]
  · intro z f hf
    obtain ⟨a, rfl⟩ := RingHom.mem_range.mp hf
    have hz : aux_sym_234 (schemeDef_143 Y) ⤳ z := hη ▸ (genericPoint_spec Y).specializes trivial
    refine ⟨algebraMap _ Y.functionField (i.stalkMap z a), ?_, RingHom.mem_range.mpr ⟨_, rfl⟩,
      ?_, ?_⟩
    · have := AuxNs5715.scheme_alg_hom_lem_4 i (schemeDef_143 Y) z hz a
      rwa [AuxNs5715.scheme_alg_hom_lem_2] at this
    · rw [AuxNs5715.alg_hom_iff_lem_11, AuxNs5715.alg_hom_iff_lem_11]
      exact isUnit_map_iff (i.stalkMap z).hom a
    · intro L _ p c hp
      subst hp
      constructor
      · rintro ⟨a', ha', rfl⟩
        have := IsFractionRing.injective (X.presheaf.stalk (i (aux_sym_234 p))) X.functionField ha'
        subst this
        refine ⟨i.stalkMap _ a', rfl, ?_⟩
        rw [AlgebraicGeometry.Scheme.stalkClosedPointTo_comp]
        rfl
      · rintro ⟨b', hb', rfl⟩
        have := IsFractionRing.injective (Y.presheaf.stalk (aux_sym_234 p)) Y.functionField hb'
        subst this
        exact ⟨a, rfl, by rw [AlgebraicGeometry.Scheme.stalkClosedPointTo_comp]; rfl⟩

end aux_sym_5167.AuxNs2369.AuxNs409
