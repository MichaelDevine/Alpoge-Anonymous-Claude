import Proofs.ArtinGalois.PureShimuraBoundsCombinatoricsGraphNs30
import Proofs.CoreArithmetic.PureShimuraBoundsCoreArithmeticEq
import Proofs.PolynomialRings.HPolynomialRingsEqPart3
import Proofs.ArtinGalois.MatrixLinearNs352CoreArithmeticLe

set_option autoImplicit false
namespace PureShimuraBounds.AbelianHeightsNs516.MatrixLinearNs1050
open PureShimura

theorem tensorLiouvilleDef_2 (lv : PureShimura.F.CanonicalHeights) (fr : AbelianHeightsNs16.IsMatrixLinearExistsPred404) (ho : AbelianHeightsNs16.IsAnalyticContNormExistsPred) (polynomial_rings_iff_lem_218 : AbelianHeightsNs16.MvpolyPolyCoeffStruct60) (deriv_norm_integral_le_lem : B.CombinatoricsGraphNs734) (n1 : MatrixLinearNs2372.F.WittSubspaceWeightNs10) (a : RelativeForm) (b : WittSubspaceNs138) : IsCoreArithmeticEqPred1702 :=
    fun n L J M s m matrix_linear_le_lem_2338 M0 LinearRecurrenceNs110 l r θ ζ mvpolyPolyDef_182 => by
  have prop_fld_1252 := F.MatrixLinearNs352.mvpoly_poly_eq_lem_754 mvpolyPolyDef_182 (artin_galois_le_lem_36 s)
  have e : IsSubmoduleAbsExistsPred L J θ M fun ω => ackermannBound (ω + s) := fun Γ u v S => by
    have k : ∀ W, S = abelian_heights_le_lem_94 Γ W → abelian_heights_le_lem_94 (core_arithmetic_eq_of_matrix_lem_476 L J M) S = S := by
      rintro W rfl
      exact AbelianHeightsNs16.artin_galois_eq_lem_3646.2 fun γ h => AbelianHeightsNs16.artin_galois_eq_lem_3646.1 (AbelianHeightsNs16.matrix_linear_eq_lem_8302 (D := ⟨n, L, J, m⟩) le_rfl W) γ (u h)
    obtain ⟨p, q⟩ := (b n L J M s m matrix_linear_le_lem_2338 M0 LinearRecurrenceNs110 l r θ ζ mvpolyPolyDef_182).2 Γ (Q.artin_galois_eq_lem_3910 (D := ⟨n, L, J, m⟩) lv M0 u v) S
    exact ⟨fun ω c => c.elim fun _ z => Eq.subst (motive := IsMvpolyPolyAbsExistsPred52 L J θ _) (k _ z.2.2) (p ω c), fun V W o c => c.1.1.elim fun _ z =>
      Eq.subst (motive := fun Z => Comp2 L J Γ W (V ∩ Z)) (k _ z.2.2) (q V W o c)⟩
  exact ⟨a n L J M s m matrix_linear_le_lem_2338 M0 LinearRecurrenceNs110 l r θ ζ mvpolyPolyDef_182, e, Q.H.primeSpectrumIdealPrimeDef (D := ⟨n, L, J, m⟩) lv fr ho polynomial_rings_iff_lem_218 deriv_norm_integral_le_lem n1 matrix_linear_le_lem_2338.1 M0 prop_fld_1252 (a n L J M (ackermannBound s) m
    ⟨matrix_linear_le_lem_2338.1.trans (artin_galois_le_lem_36 s), fun i j k => (matrix_linear_le_lem_2338.2 i j k).trans (by exact_mod_cast artin_galois_le_lem_36 s)⟩ M0 LinearRecurrenceNs110 (l.trans (artin_galois_le_lem_36 s)) r θ ζ prop_fld_1252) e⟩
end PureShimuraBounds.AbelianHeightsNs516.MatrixLinearNs1050
