import Proofs.ArtinGalois.CoreArithmeticNs3352PolyIffInj
import Proofs.MatrixLinear.MatrixLinearNs2294Measurable2

set_option autoImplicit false
namespace PureShimuraBounds.CoreArithmeticNs3352
open PureShimura PureShimura.CoreArithmeticNs1734 PureShimuraBounds.Y
theorem core_arithmetic_prop_of_prime_lem_42 [MvpolyPolyStruct20] {S : CoreArithmeticNs2664} {j k : ℕ} {X : Prop} {P : ∀ {D : PolynomialRingsNs280} {C : D.LinearRecurrenceNs6} {p : ℕ} [Fact p.Prime], ConvexMeasureNs1330 D C p → ℕ → Prop} {e : X = IsPrimePrimeExistsPred P}
    (o : X) (h : MatrixLinearNs1452.MatrixLinearNs2224 (MatrixLinearNs1452.PolynomialRingsNs922 · j) X e) [Le 3 k] (a : j ≤ 16384 := by decide) : ∀ (D : PolynomialRingsNs280) (C : D.LinearRecurrenceNs6) (g : CoreArithmeticNs3436 D C), Top.IsMvpolyPolyMvpolyExistsPred18 D →
    WittSubspaceNs304 ((CoreArithmeticNs3798 D).core_arithmetic_eq_lem_264 ((CoreArithmeticNs3798 C).core_arithmetic_eq_lem_264 ((CoreArithmeticNs3798 g).core_arithmetic_eq_lem_264 S))) k CoreArithmeticNs3798 fun c => 0 < c ∧ ∀ (p : ℕ) [Fact p.Prime] (e : ConvexMeasureNs1330 D C p), e.toCoreArithmeticNs3436 = g → c < p → P e c :=
  fun D C g s => mvpoly_poly_coeff_ne_zero_lem 1 ((e ▸ o) D C g s) fun R b t => (h D C g s R ⟨b, t.2.2.1.1, t.2.2.1.2.1, t.2.2.1.2.2.1⟩).imp fun _ h =>
    ⟨h.1.trans (PolynomialRingsNs274.mvpoly_poly_le_lem_174 b a), h.2⟩
end PureShimuraBounds.CoreArithmeticNs3352
