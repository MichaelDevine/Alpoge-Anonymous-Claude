import Proofs.WittSubspace.OneWittPrime22

noncomputable section
namespace Arithmetic2.Flat.One
open PlacedTensorLiouville PlacedTensorLiouville.MatrixLinearNs1650.WittSubspaceNs1048 MvPolynomial WittSubspaceNs70 Arithmetic2.AllDegreesForm
open PlacedTensorLiouville.MatrixLinearNs370 (AlgClosureLoc6)

namespace WittSubspaceNs228

variable {p : ℕ} [Fact p.Prime] {r m : ℕ}

theorem witt_eq_lem_96 (f : WittSubspaceNs76 r) :
    Flat.symbol p (m + 1) f.mvpolyPolyAbsDef_2 =
      threeSiteGhzOrWittVar p (wittPrimeDef_22 (CoreArithmeticNs2806 r) m) (AlgClosureLoc6 p) (.inr (f, 2)) *
              (threeSiteGhzOrWittVar p (wittPrimeDef_22 (CoreArithmeticNs2806 r) m) (AlgClosureLoc6 p) (.inl 1) -
                (matrix_linear_exists_of_poly_lem f.1 : WittVector p (ConvexMeasureNs280 p (m + 1) (CoreArithmeticNs2806 r))) * threeSiteGhzOrWittVar p (wittPrimeDef_22 (CoreArithmeticNs2806 r) m) (AlgClosureLoc6 p) (.inl 0)) -
        threeSiteGhzOrWittVar p (wittPrimeDef_22 (CoreArithmeticNs2806 r) m) (AlgClosureLoc6 p) (.inr (f, 0)) ^ f.e * threeSiteGhzOrWittVar p (wittPrimeDef_22 (CoreArithmeticNs2806 r) m) (AlgClosureLoc6 p) (.inr (f, 1)) := by
  rw [Flat.symbol, ← coe_eval₂Hom]
  simp only [WittSubspaceNs76.mvpolyPolyAbsDef_2, poly_eq_lem_2, map_sub, map_mul, map_pow, map_intCast, eval₂Hom_X']

theorem abs_eq_lem_1370 (f : WittSubspaceNs76 r) : f.e * f.mvpolyPolyIdealDef 0 + f.mvpolyPolyIdealDef 1 = f.mvpolyPolyIdealDef 2 + 1 := by
  obtain ⟨j, _ | i⟩ := f
  · show r * 1 + 2 = r + 1 + 1
    omega
  · show (i + 1 : ℕ) * 4 + (8 * (i + 1 : ℕ) + 9) = 12 * (i + 1 : ℕ) + 8 + 1
    omega

theorem witt_teichmuller_coeff_prop_lem_4 (f : WittSubspaceNs76 r) (w : WittVector p (ConvexMeasureNs280 p (m + 1) (CoreArithmeticNs2806 r)))
    (hw : WittVector.truncate (m + 1) (threeSiteGhzOrWittVar p (wittPrimeDef_22 (CoreArithmeticNs2806 r) m) (AlgClosureLoc6 p) (.inr (f, 2)) * w) =
      WittVector.truncate (m + 1)
        (WittVector.teichmuller p ((threeSiteGhzOrWittVar p (wittPrimeDef_22 (CoreArithmeticNs2806 r) m) (AlgClosureLoc6 p) (.inr (f, 2))).coeff 0 ^ (m + 1)))) :
    WittVector.truncate (m + 1)
        (WittVector.teichmuller p ((threeSiteGhzOrWittVar p (wittPrimeDef_22 (CoreArithmeticNs2806 r) m) (AlgClosureLoc6 p) (.inr (f, 2))).coeff 0 ^ (m + 1)) *
          threeSiteGhzOrWittVar p (wittPrimeDef_22 (CoreArithmeticNs2806 r) m) (AlgClosureLoc6 p) (.inl 1)) =
      WittVector.truncate (m + 1)
        (WittVector.map C (matrix_linear_exists_of_poly_lem f.1 : WittVector p (AlgClosureLoc6 p)) *
            (WittVector.teichmuller p ((threeSiteGhzOrWittVar p (wittPrimeDef_22 (CoreArithmeticNs2806 r) m) (AlgClosureLoc6 p) (.inr (f, 2))).coeff 0 ^ (m + 1)) *
              threeSiteGhzOrWittVar p (wittPrimeDef_22 (CoreArithmeticNs2806 r) m) (AlgClosureLoc6 p) (.inl 0)) +
          threeSiteGhzOrWittVar p (wittPrimeDef_22 (CoreArithmeticNs2806 r) m) (AlgClosureLoc6 p) (.inr (f, 0)) ^ f.e *
            (threeSiteGhzOrWittVar p (wittPrimeDef_22 (CoreArithmeticNs2806 r) m) (AlgClosureLoc6 p) (.inr (f, 1)) * w) +
          Flat.symbol p (m + 1) f.mvpolyPolyAbsDef_2 * w) := by
  rw [witt_eq_lem_96, map_intCast]
  simp only [map_add, map_mul, map_sub, map_pow] at hw ⊢
  rw [← hw]
  ring

end WittSubspaceNs228
end Arithmetic2.Flat.One
