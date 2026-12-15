import Proofs.CoreArithmetic.ArtinGaloisNs1838NormIffPred2
import Proofs.ArtinGalois.CoreArithmeticNs3352PolyIffInj
import Proofs.CoreArithmetic.CoreArithmeticNs1734CoreArithmeticNs3068
set_option synthInstance.maxSize 9999
set_option exponentiation.threshold 999
set_option linter.all false
variable [PureShimuraBounds.CoreArithmeticNs3352.MvpolyPolyStruct20]
set_option autoImplicit false
noncomputable section
namespace PureShimura.ArtinGaloisNs1838
open Matrix MvPowerSeries CoreArithmeticNs1734
open Lie (MatrixLinearNs34)
def IsCoreArithmeticMemPred2 : Prop := CoreArithmeticNs3068 (h_step_hyp_11836 := (PureShimuraBounds.Y.convex_measure_le_lem_54 5)) (Sₜ := PureShimuraBounds.Y.CoreArithmeticNs2664.top) fun {p} e r _ => ∀ m (R R' : Type) [CommRing R] [CommRing R'] (a : CoreArithmeticNs812 _ m R) (a' : CoreArithmeticNs812 _ m R') (U V : SchemesCurvesNs794 p e.W m) N
  (I : PolynomialRingsNs1006 p e.H e.μ e.artinGaloisDef_1360 (4 * N + 1) a U) (I' : PolynomialRingsNs1006 p e.H e.μ e.artinGaloisDef_1360 (4 * N + 1) a V) π, ∀ x ∈ AbelianHeightsNs22 p e.H e.μ e.artinGaloisDef_1360 N,
  ∀ (y : R' →+* V.S) g G' (f : U.S →+* MatrixLinearNs1250 1 e.W) (F : V.S →+* r.O), a.ConvexMeasureSitesNs2 p e.H e.μ ⊤ → a'.ConvexMeasureSitesNs2 p e.H e.μ ⊤ → a'.CoreArithmeticNs3798 p → I.MatrixLinearNs760 I' π →
    MatrixLinearNs34 e.H.L g → CoreArithmeticNs3732 e.H e.μ g → (∀ d, IsSumEqPred30 e.H I'.c a' d (RingHom.id _) y (g * x.map V.j)) → CoreArithmeticNs2796 p e.H a' I'.c.φ y G' →
    ConvexMeasureCellNs6 I'.c.φ I'.c.G G' (g * x.map V.j) → f.comp U.j = C → F.comp π = r.ι.comp f → MatrixLinearNs1276 r.ρ (F.comp y) →
    (∀ i, IsAlgebraic r.ι.range (F (y (a'.t i)))) → (∀ i j, IsAlgebraic r.ι.range (F (g i j))) →
      PolynomialRingsNs922 π (constantCoeff.comp f) (Set.range y ∪ {u | ∃ i j, u = g i j})
end PureShimura.ArtinGaloisNs1838
