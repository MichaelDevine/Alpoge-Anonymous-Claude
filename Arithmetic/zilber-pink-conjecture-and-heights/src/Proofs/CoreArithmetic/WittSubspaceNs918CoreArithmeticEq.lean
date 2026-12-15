import Proofs.WittSubspace.MixedShimuraArtinGaloisDvd

set_option autoImplicit false
namespace WittSubspaceNs918
open PureShimura MixedShimura MixedShimura.CoreArithmeticNs3622 MatrixLinearNs2372.F
def IsCoreArithmeticEqPred834 (k : ℕ) : Prop := IsWittSubspaceDvdPred k fun _ r M _ _ B _ _ θ => ∀ (l : B.L r) x, ArtinGaloisNs1668 l x →
  Subvariety (B.X r) (polynomial_rings_iff_lem_218 (artin_galois_exists_lem_240 (OptimalSubvarieties.co M) θ)) (abelian_heights_le_lem_94 M (submoduleAbsDef l x)) ∧ dim (B.X r) (polynomial_rings_iff_lem_218 (artin_galois_exists_lem_240 (OptimalSubvarieties.co M) θ)) (abelian_heights_le_lem_94 M (submoduleAbsDef l x)) = finrankDef_12 l x
structure SchemesCurvesNs450 (k : ℕ) : Prop where
  (lb : MatrixLinearNs380 k) (mod : IsArtinGaloisIffPred40 k) (core_arithmetic_eq_lem_23704 : IsWittSubspaceIffPred12 k) (cl : IsAbsMemPred24 k) (polynomial_rings_eq_lem_1206 : IsWittSubspaceEqPred1074 k) (alg : IsMatrixLinearEqPred1630 k) (polynomial_rings_mem_lem_68 : IsCoreArithmeticEqPred834 k) (matrix_linear_eq_lem_10468 : IsMvpolyPolyMatrixExistsPred34 k) (as : IsArtinGaloisExistsPred542 k)
  (jump : IsWittSubspaceMemPred10 k) (val_fld_6344 : IsAbsMemPred60 k) (matrix_linear_eq_lem_6474 : ∀ S, IsWittSubspaceExistsPred40 k S) (spec : ∀ S, IsArtinGaloisExistsPred122 k S) (core_arithmetic_eq_lem_3772 : IsMatrixExistsPred140 k) (polynomial_rings_eq_lem_776 : IsWittSubspaceEqPred1246 k) (core_arithmetic_eq_lem_18220 : IsCardExistsPred104 k) (abelian_heights_le_lem_94 : IsArtinGaloisEqPred130 k)
structure MatrixLinearNs2076 (k : ℕ) : Prop extends SchemesCurvesNs450 k where
  (rel : IsWittSubspaceDvdPred6 k) (matrix_linear_prop_lem_2552 : IsWittSubspaceExistsPred98 k)
def CoreArithmeticNs1604 (k : ℕ) (S : WittSubspaceNs1120) : Prop := ∀ g, ArtinGaloisNs298.PolynomialRingsNs256 k g fun M => ∀ a : MatrixLinearNs1568 g M, Nonempty (CoreArithmeticNs1898 S a)
theorem primeCardDef {k g M : ℕ} (l : ArtinGaloisNs298.ConvexMeasureSitesNs k g M) : 3 ∣ M :=
  l.core_arithmetic_le_lem_20 (by norm_num) (CoreArithmeticNs1418.core_arithmetic_le_lem_5026 k (by omega))
end WittSubspaceNs918
