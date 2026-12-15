module
public import Proofs.PolynomialRings.CoreArithmeticNs2430CombinatoricsGraphNs722

@[expose] public section

noncomputable section
namespace Arithmetic2.TorusFourierNs28.CoreArithmeticNs2430
open Polynomial IntermediateField

namespace ArtinGaloisNs862

abbrev artinGaloisDef_746 (G : ℚ[X][X]) : (FractionRing ℚ[X])[X] := G.map (algebraMap ℚ[X] (FractionRing ℚ[X]))

abbrev IsIrredNatDegLtPred (G : ℚ[X][X]) : AdjoinRoot (artinGaloisDef_746 G) := algebraMap ℚ[X] _ X

theorem irred_prop_of_nat_deg_lem_4 {G : ℚ[X][X]} (hG : Irreducible G) (hpos : 0 < G.natDegree) :
    Irreducible (artinGaloisDef_746 G) :=
  (hG.isPrimitive hpos.ne').irreducible_iff_irreducible_map_fraction_map.mp hG

theorem irred_eq_lem_12 (G : ℚ[X][X]) (p : ℚ[X]) : aeval (IsIrredNatDegLtPred G) p = algebraMap ℚ[X] _ p := by
  rw [IsIrredNatDegLtPred, aeval_algebraMap_apply, aeval_X_left_apply]


theorem inj_eq_of_irred_lem (G : ℚ[X][X]) [Fact (Irreducible (artinGaloisDef_746 G))] : Transcendental ℚ (IsIrredNatDegLtPred G) := by
  have hinj : Function.Injective (algebraMap ℚ[X] (AdjoinRoot (artinGaloisDef_746 G))) := by
    rw [IsScalarTower.algebraMap_eq ℚ[X] (FractionRing ℚ[X]) (AdjoinRoot (artinGaloisDef_746 G))]
    exact (algebraMap (FractionRing ℚ[X]) _).injective.comp (IsFractionRing.injective ℚ[X] (FractionRing ℚ[X]))
  rw [IsIrredNatDegLtPred, transcendental_algebraMap_iff hinj]
  exact transcendental_X ℚ

theorem artin_galois_eq_zero_lem_426 (G : ℚ[X][X]) :
    G.eval₂ (aeval (IsIrredNatDegLtPred G) : ℚ[X] →ₐ[ℚ] _).toRingHom (AdjoinRoot.root (artinGaloisDef_746 G)) = 0 := by
  have h : (aeval (IsIrredNatDegLtPred G) : ℚ[X] →ₐ[ℚ] _).toRingHom =
      (AdjoinRoot.of (artinGaloisDef_746 G)).comp (algebraMap ℚ[X] (FractionRing ℚ[X])) := by
    ext p
    · exact DFunLike.congr_fun (RingHom.ext_rat _ _) p
    · simp [IsIrredNatDegLtPred, IsScalarTower.algebraMap_apply ℚ[X] (FractionRing ℚ[X]) (AdjoinRoot (artinGaloisDef_746 G))]
  rw [h, ← eval₂_map, AdjoinRoot.eval₂_root]

theorem artin_galois_iff_of_irred_lem (G : ℚ[X][X]) [Fact (Irreducible (artinGaloisDef_746 G))] (z : AdjoinRoot (artinGaloisDef_746 G)) :
    z ∈ ℚ⟮IsIrredNatDegLtPred G⟯ ↔ ∃ f, algebraMap (FractionRing ℚ[X]) _ f = z := by
  constructor
  · intro hz
    have hle : ℚ⟮IsIrredNatDegLtPred G⟯ ≤ (IsScalarTower.toAlgHom ℚ (FractionRing ℚ[X]) (AdjoinRoot (artinGaloisDef_746 G))).fieldRange :=
      adjoin_simple_le_iff.mpr ⟨algebraMap ℚ[X] _ X,
        (IsScalarTower.algebraMap_apply ℚ[X] (FractionRing ℚ[X]) (AdjoinRoot (artinGaloisDef_746 G)) X).symm⟩
    exact hle hz
  · rintro ⟨f, rfl⟩
    obtain ⟨a, b, -, rfl⟩ := IsFractionRing.div_surjective ℚ[X] f
    have hmem (p : ℚ[X]) : algebraMap (FractionRing ℚ[X]) (AdjoinRoot (artinGaloisDef_746 G))
        (algebraMap ℚ[X] _ p) ∈ ℚ⟮IsIrredNatDegLtPred G⟯ := by
      rw [← IsScalarTower.algebraMap_apply, ← irred_eq_lem_12]
      exact algebra_adjoin_le_adjoin ℚ _ (aeval_mem_adjoin_singleton ℚ (IsIrredNatDegLtPred G))
    rw [map_div₀]
    exact div_mem (hmem a) (hmem b)

theorem finrank_nat_deg_eq_of_irred_lem_2 (G : ℚ[X][X]) [Fact (Irreducible (artinGaloisDef_746 G))] :
    G.natDegree = Module.finrank ℚ⟮IsIrredNatDegLtPred G⟯ (AdjoinRoot (artinGaloisDef_746 G)) := by
  let i : FractionRing ℚ[X] ≃+* ℚ⟮IsIrredNatDegLtPred G⟯ := RingEquiv.ofBijective
    ((algebraMap (FractionRing ℚ[X]) _).codRestrict ℚ⟮IsIrredNatDegLtPred G⟯
      fun f => (artin_galois_iff_of_irred_lem G _).mpr ⟨f, rfl⟩)
    ⟨fun f g h => (algebraMap (FractionRing ℚ[X]) (AdjoinRoot (artinGaloisDef_746 G))).injective
      (congrArg Subtype.val h),
     fun z => by
      obtain ⟨f, hf⟩ := (artin_galois_iff_of_irred_lem G z).mp z.2
      exact ⟨f, Subtype.ext hf⟩⟩
  have coeff_ne_zero_of_val_lem : artinGaloisDef_746 G ≠ 0 := (Fact.out : Irreducible (artinGaloisDef_746 G)).ne_zero
  rw [← Algebra.finrank_eq_of_equiv_equiv i (RingEquiv.refl _) (RingHom.ext fun _ => rfl),
    (AdjoinRoot.powerBasis coeff_ne_zero_of_val_lem).finrank, AdjoinRoot.powerBasis_dim,
    natDegree_map_eq_of_injective (IsFractionRing.injective ℚ[X] (FractionRing ℚ[X]))]

theorem artin_galois_eq_lem_5068 (G : ℚ[X][X]) [Fact (Irreducible (artinGaloisDef_746 G))] :
    ℚ⟮IsIrredNatDegLtPred G, AdjoinRoot.root (artinGaloisDef_746 G)⟯ = ⊤ := by
  refine eq_top_iff.mpr fun z _ => AdjoinRoot.induction_on _ z fun p => ?_
  have hcoeff (f : FractionRing ℚ[X]) : algebraMap (FractionRing ℚ[X]) _ f ∈
      ℚ⟮IsIrredNatDegLtPred G, AdjoinRoot.root (artinGaloisDef_746 G)⟯ :=
    adjoin.mono ℚ _ _ (Set.singleton_subset_iff.mpr (Set.mem_insert _ _))
      ((artin_galois_iff_of_irred_lem G _).mpr ⟨f, rfl⟩)
  have witt_subspace_prop_of_mvpoly_poly_lem_138 : AdjoinRoot.root (artinGaloisDef_746 G) ∈ ℚ⟮IsIrredNatDegLtPred G, AdjoinRoot.root (artinGaloisDef_746 G)⟯ :=
    subset_adjoin ℚ _ (Set.mem_insert_of_mem _ rfl)
  rw [← AdjoinRoot.aeval_eq, aeval_eq_sum_range]
  exact sum_mem fun i _ => by
    rw [Algebra.smul_def]
    exact mul_mem (hcoeff _) (pow_mem witt_subspace_prop_of_mvpoly_poly_lem_138 _)

end ArtinGaloisNs862

open ArtinGaloisNs862 in
theorem irred_eq_lem_6 : ArtinGaloisNs862 := by
  intro G hG hpos
  have : Fact (Irreducible (artinGaloisDef_746 G)) := ⟨irred_prop_of_nat_deg_lem_4 hG hpos⟩
  exact ⟨AdjoinRoot (artinGaloisDef_746 G), inferInstance, inferInstance, IsIrredNatDegLtPred G, AdjoinRoot.root (artinGaloisDef_746 G),
    { transcendental := inj_eq_of_irred_lem G
      adjoin_eq := artin_galois_eq_lem_5068 G
      root := artin_galois_eq_zero_lem_426 G
      natDegree_pos := hpos
      natDegree_eq := finrank_nat_deg_eq_of_irred_lem_2 G }⟩

end Arithmetic2.TorusFourierNs28.CoreArithmeticNs2430
