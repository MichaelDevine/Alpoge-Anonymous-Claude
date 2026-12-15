import Proofs.ArtinGalois.ArtinGaloisNs2750ArtinGaloisLe
import Proofs.PolynomialRings.ArtinGaloisNs2274MatrixLinearEq
import Proofs.ArtinGalois.ArtinGaloisNs1020LinIndepEq

set_option autoImplicit false
noncomputable section
namespace UniformBounds.ArtinGaloisNs2750
open IntermediateField GT Set
open DynamicalSetting (ArtinGaloisStruct462)

theorem convexMeasureDef_26 (q : Type) {Ω R : Type} [Field q] [Field Ω] [Field R] [Algebra q Ω] [Algebra Ω R] (f : ArtinGaloisNs Ω R) (polynomial_rings_eq_lem_2166 : CoreArithmeticNs184 Ω R) :
    ∃ (Ω₀ : IntermediateField q Ω) (R₀ : IntermediateField Ω₀ R), WittSubspaceNs64 Ω R₀.val ∧ ArtinGaloisNs q Ω₀ ∧ ArtinGaloisNs Ω₀ R₀ ∧ CoreArithmeticNs184 Ω₀ R₀ := by
  let _ : Algebra q R := ((algebraMap Ω R).comp (algebraMap q Ω)).toAlgebra
  have : IsScalarTower q Ω R := .of_algebraMap_eq fun _ => rfl
  obtain ⟨s, G, fs, mvpolyPolyAbsDef_50, -, top, tr⟩ := ArtinGaloisNs2274.finrank_exists_of_card_abs_lem f finite_empty
  obtain ⟨R₁, f₁, hs, hG⟩ : ∃ R₁ : IntermediateField q R, R₁.FG ∧ (∀ x ∈ s, algebraMap Ω R x ∈ R₁) ∧ ∀ a ∈ G, a ∈ R₁ :=
    ⟨adjoin q (algebraMap Ω R '' s ∪ G), fg_adjoin_of_finite ((fs.image _).union mvpolyPolyAbsDef_50), fun x m => subset_adjoin _ _ (.inl ⟨x, m, rfl⟩), fun a m => subset_adjoin _ _ (.inr m)⟩
  obtain ⟨Ω₀, h₀⟩ : ∃ Ω₀ : IntermediateField q Ω, ∀ x, x ∈ Ω₀ ↔ algebraMap Ω R x ∈ R₁ := ⟨R₁.comap (IsScalarTower.toAlgHom q Ω R), fun _ => Iff.rfl⟩
  refine ⟨Ω₀, adjoin Ω₀ G, ⟨top_unique (top.ge.trans (adjoin.mono _ _ _ fun a m => ⟨⟨a, subset_adjoin _ _ m⟩, rfl⟩)), tr Ω₀ fun x m => ⟨⟨x, (h₀ x).2 (hs x m)⟩, rfl⟩⟩,
    ?_, ArtinGaloisNs2274.polynomial_rings_eq_lem_5500 mvpolyPolyAbsDef_50, fun a al => ?_⟩
  · have l : Ω₀.map (IsScalarTower.toAlgHom q Ω R) ≤ R₁ := by
      rintro _ ⟨x, m, rfl⟩
      exact (h₀ x).1 m
    have := essFiniteType_iff.2 (GT.ArtinGaloisNs1020.artin_galois_eq_lem_6846 l f₁)
    exact fg_top_iff.2 (Algebra.EssFiniteType.of_surjective (Ω₀.equivMap (IsScalarTower.toAlgHom q Ω R)).symm.toAlgHom (AlgEquiv.surjective _))
  · obtain ⟨x, hx⟩ := mem_bot.1 (polynomial_rings_eq_lem_2166 a ((al.algebraMap (A := R)).tower_top Ω))
    have m : (a : R) ∈ R₁ := artin_galois_le_lem_1782 (RingHom.id R) R₁.toSubfield (fun c => (h₀ c.1).1 c.2) hG a.2
    exact mem_bot.2 ⟨⟨x, (h₀ x).2 (hx.symm ▸ m)⟩, Subtype.ext hx⟩

theorem gen (matrixLinearDef_1116 : MvpolyPolyCoeffStruct60) (sub : IsMatrixLinearEqPred912) (down : MatrixLinearNs2428) (sum_iff_lem_44 : MatrixLinearStruct144) (pow : ArtinGaloisStruct596) (cmp : IsMatrixLinearEqPred1446) (galois_mem_lem_4 : CoreArithmeticNs4000) (sum_le_lem_864 : IsMatrixLinearExistsPred568) (q : Type) {k Ω R : Type} [Field q] [Field k] [Field Ω] [Field R] [CharZero q]
    [Algebra q ArtinGaloisStruct462] [Algebra.IsAlgebraic q ArtinGaloisStruct462] [Algebra q k] [Algebra k Ω] [Algebra Ω R] (polynomial_rings_eq_lem_2166 : CoreArithmeticNs184 Ω R) (g : GeneralType Ω R) :
    ∃ n₀, ∀ n ≥ n₀, IsMatrixLinearPropPred30 k Ω R (Fin n) fun L _ _ _ _ _ => ∃ W : IntermediateField k L, GeneralType k W ∧ Algebra.IsAlgebraic (adjoin Ω (W : Set L)) L := by
  let _ : Algebra q Ω := ((algebraMap k Ω).comp (algebraMap q k)).toAlgebra
  obtain ⟨Ω₀, R₀, fr, f, f₀, h_step_hyp_46284⟩ := convexMeasureDef_26 q g.1 polynomial_rings_eq_lem_2166
  have e (x : q) : algebraMap Ω₀ Ω (algebraMap q Ω₀ x) = algebraMap k Ω (algebraMap q k x) := (IsScalarTower.algebraMap_apply q Ω₀ Ω x).symm
  exact fin (q := q) (k := k) (Ω₀ := Ω₀) (R₀ := R₀) matrixLinearDef_1116 sub down sum_iff_lem_44 pow galois_mem_lem_4 sum_le_lem_864 cmp e R₀.val fr f f₀ h_step_hyp_46284 polynomial_rings_eq_lem_2166 g

theorem artin_galois_eq_lem_2490 : UniformBounds.IsMatrixLinearEqPred1120 := by
  intro matrixLinearDef_1116 sub down sum_iff_lem_44 pow cmp galois_mem_lem_4 sum_le_lem_864 k Ω R _ _ _ _ _ _ _ _ polynomial_rings_eq_lem_2166 g
  have : Algebra.IsAlgebraic ℚ ArtinGaloisStruct462 := AlgebraicClosure.isAlgebraic ℚ
  exact gen (k := k) matrixLinearDef_1116 sub down sum_iff_lem_44 pow cmp galois_mem_lem_4 sum_le_lem_864 ℚ polynomial_rings_eq_lem_2166 g
end UniformBounds.ArtinGaloisNs2750
