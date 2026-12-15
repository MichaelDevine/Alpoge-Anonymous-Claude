import Proofs.WittSubspace.ArtinGaloisNs928ArtinGaloisNs2818
import Proofs.MatrixLinear.UniformBoundsMvpolyPolyStruct118

set_option autoImplicit false
noncomputable section
namespace ArtinGaloisNs928
open IntermediateField PolynomialRingsNs UniformBounds GT Set
def IsMvpolyPolyTotDegExistsPred8 : Prop := MatrixLinearStruct36 fun k Ω _ _ _ => ∀ q (t : Fin q → Ω) C, AlgebraicIndependent k t → ∀ c ∈ adjoin k (range t),
  (∀ i, ∃ (F E : Type) (_ : Field F) (_ : Field E) (_ : Algebra F E) (s : Ω →+* E), Transcendental F (s (t i)) ∧ FiniteDimensional F⟮s (t i)⟯ E ∧
    (∀ a ∈ adjoin k (t '' {i}ᶜ), s a ∈ range (algebraMap F E)) ∧ deg_ne_lem F (s c) ≤ C) →
  ∃ A B : MvPolynomial (Fin q) k, A.totalDegree ≤ q * C ∧ B.totalDegree ≤ q * C ∧ c = MvPolynomial.aeval t A / MvPolynomial.aeval t B
def WittSubspaceNs42 {k Ω : Type} [Field k] [Field Ω] [Algebra k Ω] (U : Submodule k Ω) (w : Ω) : Prop := ∃ a ∈ U, ∃ b ∈ U, w = a / b
def MvpolyPolyTotDegStruct32 : Prop := PolynomialRingsNs2322 fun k Ω R _ _ _ _ _ _ => ArtinGaloisNs k Ω → GeneralType Ω R → ∀ Y : Finset R, ∃ (G : Finset R) (U : Submodule k Ω), U.FG ∧
  ∀ p : R → Ω, ArtinGaloisNs1088 Ω G p → ∀ y ∈ Y, WittSubspaceNs42 U (p y)
def IsPolynomialRingsEqPred162 : Prop := PolynomialRingsNs2322 fun k Ω R _ _ _ _ _ _ => IsAlgClosed k → ∀ (Y : Finset R) (U : Submodule k Ω) (p : Finset R → R → Ω), adjoin Ω (Y : Set R) = ⊤ → U.FG →
  (∀ G, ArtinGaloisNs1088 Ω G (p G) ∧ ∀ y ∈ Y, WittSubspaceNs42 U (p G y)) → ∃ (T L : Type) (_ : Field T) (_ : Field L) (_ : Algebra k T) (_ : Algebra Ω L) (_ : Algebra k L) (_ : IsScalarTower k Ω L)
    (j : T →ₐ[k] L) (α : R →ₐ[Ω] L), ArtinGaloisNs k T ∧ WittSubspaceNs64 Ω j ∧ ∀ a, α a ∈ range j → ∃ G, p G a ∈ range (algebraMap k Ω)
def IsTendstoEventuallyPred2 : Prop := PolynomialRingsNs2322 fun k Ω R _ _ _ _ _ _ => IsAlgClosed k → ArtinGaloisNs k Ω → GeneralType Ω R → ∀ K K' : IntermediateField k R, K.FG → K'.FG →
  WittSubspaceNs64 Ω K.val → WittSubspaceNs64 Ω K'.val → K = K'
def IsArtinGaloisEqPred1530 : Prop := MatrixLinearStruct144 → IsMatrixLinearEqPred912 → MatrixLinearNs2428 → IsMvpolyPolyMemPred14 → MvpolyPolyTotDegStruct32 → IsPolynomialRingsEqPred162 → IsTendstoEventuallyPred2 → BombieriLang
theorem core_arithmetic_prop_lem_3326 (matrixLinearDef_1116 : MvpolyPolyCoeffStruct60) (sub : IsMatrixLinearEqPred912) (sum_iff_lem_44 : MatrixLinearStruct144) (deriv_norm_integral_le_lem_2 : MatrixLinearNs2428) (lin_indep_exists_lem : IsArtinGaloisExistsPred78) (convex_measure_eq_lem_4656 : IsMvpolyPolyMemPred14) (val_prod_le_lem_4 : IsSumLePred30) (vj : IsSumLePred2) (hy : IsWittSubspaceExistsPred244) (h_step_hyp_14568 : IsWittSubspaceIffPred6) (gen : PolynomialRingsNs1888) (core_arithmetic_lt_lem_330 : MvpolyPolyTotDegStruct32) (core_arithmetic_eq_lem_18562 : IsPolynomialRingsEqPred162) (schemes_curves_eq_lem_2204 : IsTendstoEventuallyPred2)
    (a : IsWittSubspaceEqPred1388) (u : MatrixStruct62) (c : IsMatrixLinearEqPred1916) (b : IsArtinGaloisEqPred1530) : Quantitative :=
  ⟨(a val_prod_le_lem_4).1 vj, (a val_prod_le_lem_4).2 hy, u sub lin_indep_exists_lem h_step_hyp_14568 hy, c matrixLinearDef_1116 ((a val_prod_le_lem_4).1 vj), b sum_iff_lem_44 sub deriv_norm_integral_le_lem_2 convex_measure_eq_lem_4656 core_arithmetic_lt_lem_330 core_arithmetic_eq_lem_18562 schemes_curves_eq_lem_2204, gen, fun Ω R ι _ _ _ _ _ _ x => h_step_hyp_14568 Ω R ι x⟩
end ArtinGaloisNs928
