module
public import Proofs.Polynomial.PolyMatrixAlgHom6

@[expose] public section

noncomputable section
namespace aux_sym_5167.AuxNs6785.AuxStruct209
open Polynomial IntermediateField

namespace AuxNs2060

abbrev polyLocalizationAlgHomDef (G : ℚ[X][X]) : (FractionRing ℚ[X])[X] := G.map (algebraMap ℚ[X] (FractionRing ℚ[X]))

abbrev polyAlgHomDef_5 (G : ℚ[X][X]) : AdjoinRoot (polyLocalizationAlgHomDef G) := algebraMap ℚ[X] _ X

theorem of_poly_lem_204 {G : ℚ[X][X]} (hG : Irreducible G) (hpos : 0 < G.natDegree) :
    Irreducible (polyLocalizationAlgHomDef G) :=
  (hG.isPrimitive hpos.ne').irreducible_iff_irreducible_map_fraction_map.mp hG

theorem poly_alg_hom_eq_lem_28 (G : ℚ[X][X]) (p : ℚ[X]) : aeval (polyAlgHomDef_5 G) p = algebraMap ℚ[X] _ p := by
  rw [polyAlgHomDef_5, aeval_algebraMap_apply, aeval_X_left_apply]


theorem of_poly_lem_281 (G : ℚ[X][X]) [Fact (Irreducible (polyLocalizationAlgHomDef G))] : Transcendental ℚ (polyAlgHomDef_5 G) := by
  have hinj : Function.Injective (algebraMap ℚ[X] (AdjoinRoot (polyLocalizationAlgHomDef G))) := by
    rw [IsScalarTower.algebraMap_eq ℚ[X] (FractionRing ℚ[X]) (AdjoinRoot (polyLocalizationAlgHomDef G))]
    exact (algebraMap (FractionRing ℚ[X]) _).injective.comp (IsFractionRing.injective ℚ[X] (FractionRing ℚ[X]))
  rw [polyAlgHomDef_5, transcendental_algebraMap_iff hinj]
  exact transcendental_X ℚ

theorem poly_alg_hom_eq_zero_lem_4 (G : ℚ[X][X]) :
    G.eval₂ (aeval (polyAlgHomDef_5 G) : ℚ[X] →ₐ[ℚ] _).toRingHom (AdjoinRoot.root (polyLocalizationAlgHomDef G)) = 0 := by
  have h : (aeval (polyAlgHomDef_5 G) : ℚ[X] →ₐ[ℚ] _).toRingHom =
      (AdjoinRoot.of (polyLocalizationAlgHomDef G)).comp (algebraMap ℚ[X] (FractionRing ℚ[X])) := by
    ext p
    · exact DFunLike.congr_fun (RingHom.ext_rat _ _) p
    · simp [polyAlgHomDef_5, IsScalarTower.algebraMap_apply ℚ[X] (FractionRing ℚ[X]) (AdjoinRoot (polyLocalizationAlgHomDef G))]
  rw [h, ← eval₂_map, AdjoinRoot.eval₂_root]

theorem poly_localization_iff_lem (G : ℚ[X][X]) [Fact (Irreducible (polyLocalizationAlgHomDef G))] (z : AdjoinRoot (polyLocalizationAlgHomDef G)) :
    z ∈ ℚ⟮polyAlgHomDef_5 G⟯ ↔ ∃ f, algebraMap (FractionRing ℚ[X]) _ f = z := by
  constructor
  · intro hz
    have hle : ℚ⟮polyAlgHomDef_5 G⟯ ≤ (IsScalarTower.toAlgHom ℚ (FractionRing ℚ[X]) (AdjoinRoot (polyLocalizationAlgHomDef G))).fieldRange :=
      adjoin_simple_le_iff.mpr ⟨algebraMap ℚ[X] _ X,
        (IsScalarTower.algebraMap_apply ℚ[X] (FractionRing ℚ[X]) (AdjoinRoot (polyLocalizationAlgHomDef G)) X).symm⟩
    exact hle hz
  · rintro ⟨f, rfl⟩
    obtain ⟨a, b, -, rfl⟩ := IsFractionRing.div_surjective ℚ[X] f
    have hmem (p : ℚ[X]) : algebraMap (FractionRing ℚ[X]) (AdjoinRoot (polyLocalizationAlgHomDef G))
        (algebraMap ℚ[X] _ p) ∈ ℚ⟮polyAlgHomDef_5 G⟯ := by
      rw [← IsScalarTower.algebraMap_apply, ← poly_alg_hom_eq_lem_28]
      exact algebra_adjoin_le_adjoin ℚ _ (aeval_mem_adjoin_singleton ℚ (polyAlgHomDef_5 G))
    rw [map_div₀]
    exact div_mem (hmem a) (hmem b)

theorem poly_finrank_eq_lem_4 (G : ℚ[X][X]) [Fact (Irreducible (polyLocalizationAlgHomDef G))] :
    G.natDegree = Module.finrank ℚ⟮polyAlgHomDef_5 G⟯ (AdjoinRoot (polyLocalizationAlgHomDef G)) := by
  let i : FractionRing ℚ[X] ≃+* ℚ⟮polyAlgHomDef_5 G⟯ := RingEquiv.ofBijective
    ((algebraMap (FractionRing ℚ[X]) _).codRestrict ℚ⟮polyAlgHomDef_5 G⟯
      fun f => (poly_localization_iff_lem G _).mpr ⟨f, rfl⟩)
    ⟨fun f g h => (algebraMap (FractionRing ℚ[X]) (AdjoinRoot (polyLocalizationAlgHomDef G))).injective
      (congrArg Subtype.val h),
     fun z => by
      obtain ⟨f, hf⟩ := (poly_localization_iff_lem G z).mp z.2
      exact ⟨f, Subtype.ext hf⟩⟩
  have aux_sym_8036 : polyLocalizationAlgHomDef G ≠ 0 := (Fact.out : Irreducible (polyLocalizationAlgHomDef G)).ne_zero
  rw [← Algebra.finrank_eq_of_equiv_equiv i (RingEquiv.refl _) (RingHom.ext fun _ => rfl),
    (AdjoinRoot.powerBasis aux_sym_8036).finrank, AdjoinRoot.powerBasis_dim,
    natDegree_map_eq_of_injective (IsFractionRing.injective ℚ[X] (FractionRing ℚ[X]))]

theorem aux_sym_5582 (G : ℚ[X][X]) [Fact (Irreducible (polyLocalizationAlgHomDef G))] :
    ℚ⟮polyAlgHomDef_5 G, AdjoinRoot.root (polyLocalizationAlgHomDef G)⟯ = ⊤ := by
  refine eq_top_iff.mpr fun z _ => AdjoinRoot.induction_on _ z fun p => ?_
  have hcoeff (f : FractionRing ℚ[X]) : algebraMap (FractionRing ℚ[X]) _ f ∈
      ℚ⟮polyAlgHomDef_5 G, AdjoinRoot.root (polyLocalizationAlgHomDef G)⟯ :=
    adjoin.mono ℚ _ _ (Set.singleton_subset_iff.mpr (Set.mem_insert _ _))
      ((poly_localization_iff_lem G _).mpr ⟨f, rfl⟩)
  have aux_sym_5102 : AdjoinRoot.root (polyLocalizationAlgHomDef G) ∈ ℚ⟮polyAlgHomDef_5 G, AdjoinRoot.root (polyLocalizationAlgHomDef G)⟯ :=
    subset_adjoin ℚ _ (Set.mem_insert_of_mem _ rfl)
  rw [← AdjoinRoot.aeval_eq, aeval_eq_sum_range]
  exact sum_mem fun i _ => by
    rw [Algebra.smul_def]
    exact mul_mem (hcoeff _) (pow_mem aux_sym_5102 _)

end AuxNs2060

open AuxNs2060 in
theorem aux_lem_1762 : AuxNs2060 := by
  intro G hG hpos
  have : Fact (Irreducible (polyLocalizationAlgHomDef G)) := ⟨of_poly_lem_204 hG hpos⟩
  exact ⟨AdjoinRoot (polyLocalizationAlgHomDef G), inferInstance, inferInstance, polyAlgHomDef_5 G, AdjoinRoot.root (polyLocalizationAlgHomDef G),
    { transcendental := of_poly_lem_281 G
      adjoin_eq := aux_sym_5582 G
      root := poly_alg_hom_eq_zero_lem_4 G
      natDegree_pos := hpos
      natDegree_eq := poly_finrank_eq_lem_4 G }⟩

end aux_sym_5167.AuxNs6785.AuxStruct209
