import Proofs.CoreArithmetic.GModWittSubspaceNs122Part3
import Proofs.ConvexMeasure.MatrixLinearNs1650CombinatoricsGraphNs34
import Proofs.ConvexMeasure.MatrixLinearNs1650PrimeConvexMeasure1186

open Filter Topology MeasureTheory
open scoped NNReal BigOperators
noncomputable section
namespace Arithmetic2.G
open PlacedTensorLiouville PlacedTensorLiouville.Heights
open PlacedTensorLiouville.MatrixLinearNs1650 (ArtinGaloisJoinNs WittSubspaceNs304 CoreArithmeticNs3364 finrankSubmoduleDef_6)
open PlacedTensorLiouville.MatrixLinearNs1650.ConvexMeasureNs1770 (ArtinGaloisNs2300 ConvexMeasureNs860 ConvexMeasureNs1122 TensorLiouvilleNs16 PrimeStruct artinGaloisDef_1574 InjSurjStruct polynomial_rings_prop_of_mvpoly_poly_lem_412 finrank_abs_le_lem_20 witt_subspace_eq_lem_3394 convex_measure_eventually_lem_60 convex_measure_nonempty_of_prime_lem absDef_456 abs_le_lem_2314
  abs_exists_lem_324)

structure PrimeZmodStruct : Prop where
  zmod_eq_lem_286 : ∀ {ι : Type} [Fintype ι] [DecidableEq ι] {dep : ι → ℕ} {p : ℕ} [Fact p.Prime] [NeZero p]
    {W : MatrixLinearNs370.primeZmodDef_40 p} {n : ℕ} {ζ : Heights.SchemesCurvesNs758 W n} {κ : ℝ} {E : MatrixLinearNs1586 dep → MatrixLinearNs370.towerBound → ZMod (p ^ n)}
    (d : ArtinGaloisNs2300 ζ κ (artinGaloisDef_1574 dep) E) {σ : ℝ} {s : CoreArithmeticNs3364} {P : ConvexMeasureNs1122}, Nonempty (WittSubspaceNs122 dep) → P.A = s.A * σ →
      (CoreArithmeticNs3364.M dep s (V := ι → ZMod (p ^ n))).eval (primeZmodDef_38 ζ E σ) = d.polynomial_rings_eq_lem_2166.M P
  measurable_abs_zmod_exists_lem : ∀ {ι : Type} [Fintype ι] [DecidableEq ι] {dep : ι → ℕ} {p : ℕ} [Fact p.Prime] [NeZero p]
    {W : MatrixLinearNs370.primeZmodDef_40 p} {n : ℕ} {ζ : Heights.SchemesCurvesNs758 W n} {κ : ℝ} {E : MatrixLinearNs1586 dep → MatrixLinearNs370.towerBound → ZMod (p ^ n)}
    (d : ArtinGaloisNs2300 ζ κ (artinGaloisDef_1574 dep) E) {σ : ℝ} {s : CoreArithmeticNs3364} {P : ConvexMeasureNs1122}, Nonempty (WittSubspaceNs122 dep) → P.A = s.A * σ → P.N = s.N * σ →
      P.Δ = s.ε * P.N →
      (CoreArithmeticNs3364.CoreArithmeticNs16 dep s (V := ι → ZMod (p ^ n))).eval (primeZmodDef_38 ζ E σ) = d.polynomial_rings_eq_lem_2166.CoreArithmeticNs16 P
  card_eq_of_zmod_lem_24 : ∀ {ι : Type} [Fintype ι] [DecidableEq ι] {dep : ι → ℕ} {p : ℕ} [Fact p.Prime] [NeZero p]
    {W : MatrixLinearNs370.primeZmodDef_40 p} {n : ℕ} {ζ : Heights.SchemesCurvesNs758 W n} {κ : ℝ} {E : MatrixLinearNs1586 dep → MatrixLinearNs370.towerBound → ZMod (p ^ n)}
    (d : ArtinGaloisNs2300 ζ κ (artinGaloisDef_1574 dep) E) {σ : ℝ} {s : CoreArithmeticNs3364} {P : ConvexMeasureNs1122}, Nonempty (WittSubspaceNs122 dep) → P.A = s.A * σ → P.N = s.N * σ →
      P.Δ = s.ε * P.N →
    ∀ (z : ι → ZMod (p ^ n)) (T : Finset ι) (θ : ℝ),
      (CoreArithmeticNs3364.S dep s (.t z T θ)).eval (primeZmodDef_38 ζ E σ) =
        d.polynomial_rings_eq_lem_2166.M P ⊓ d.polynomial_rings_eq_lem_2166.Y (fun β => ((z β.1.1).val : ℤ)) (polynomial_rings_prop_of_mvpoly_poly_lem_412 (InjSurjStruct dep T)) 0
          ((InjSurjStruct dep T).card * P.A - θ * P.N) ⊔ d.polynomial_rings_eq_lem_2166.CoreArithmeticNs16 P
  convex_measure_prop_lem_432 : ∀ {ι : Type} [Fintype ι] [DecidableEq ι] {dep : ι → ℕ} {p : ℕ} [Fact p.Prime] [NeZero p]
    {W : MatrixLinearNs370.primeZmodDef_40 p} {n : ℕ} {ζ : Heights.SchemesCurvesNs758 W n} {κ : ℝ} {E : MatrixLinearNs1586 dep → MatrixLinearNs370.towerBound → ZMod (p ^ n)}
    (d : ArtinGaloisNs2300 ζ κ (artinGaloisDef_1574 dep) E) {σ : ℝ} {s : CoreArithmeticNs3364} {P : ConvexMeasureNs1122}, Nonempty (WittSubspaceNs122 dep) → P.A = s.A * σ → P.N = s.N * σ →
      P.Δ = s.ε * P.N →
    ∀ (ω : ι → ℝ≥0) (γ : ℝ),
      (CoreArithmeticNs3364.S dep s (V := ι → ZMod (p ^ n)) (.c ω γ)).eval (primeZmodDef_38 ζ E σ) =
        d.polynomial_rings_eq_lem_2166.M P ⊓ d.polynomial_rings_eq_lem_2166.Y 0 0 (fun β => ω β.1.1) (γ * P.N) ⊔ d.polynomial_rings_eq_lem_2166.CoreArithmeticNs16 P
  zmod_eq_lem_72 : ∀ {ι : Type} [Fintype ι] [DecidableEq ι] {dep : ι → ℕ} {p : ℕ} [Fact p.Prime] {n : ℕ},
    (∀ l, dep l ≤ n) → ∀ (y : ι → ℤ) (w : ι → ℝ) (θ : ℝ),
      MatrixLinearNs1650.WittSubspaceNs1048.submoduleDef_36 dep (MatrixLinearNs370.AlgClosureLoc6 p) (MatrixLinearNs1650.WittSubspaceNs1048.wittDef_82 p (MatrixLinearNs370.AlgClosureLoc6 p) y) w θ =
        MatrixLinearNs1650.WittSubspaceNs1048.submoduleDef_36 dep (MatrixLinearNs370.AlgClosureLoc6 p)
          (MatrixLinearNs1650.WittSubspaceNs1048.wittDef_82 p (MatrixLinearNs370.AlgClosureLoc6 p) fun l => (((y l : ZMod (p ^ n))).val : ℤ)) w θ

section Prime
variable {ι : Type} [Fintype ι] [DecidableEq ι] {dep : ι → ℕ}
  {p : ℕ} [Fact p.Prime] [NeZero p] {W : MatrixLinearNs370.primeZmodDef_40 p} {n : ℕ} {ζ : Heights.SchemesCurvesNs758 W n} {κ : ℝ}
  {E : MatrixLinearNs1586 dep → MatrixLinearNs370.towerBound → ZMod (p ^ n)} (d : ArtinGaloisNs2300 ζ κ (artinGaloisDef_1574 dep) E) {P : ConvexMeasureNs1122}

variable (ok : P.ConvexMeasureSitesNs2 (artinGaloisDef_1574 dep) κ) (h_eq_hyp_4572 : P.R + P.Δ + 3 ≤ p) {D : ℕ} {m : TensorLiouvilleNs16 d.polynomial_rings_eq_lem_2166 P D}
  (h : PrimeStruct p (dep := dep) m.a.T D P.N)
abbrev IsZmodLePred14 : ConvexMeasureNs860 dep := ⟨p, W.M, κ, d.polynomial_rings_eq_lem_2166, P, ok, D, m, h_eq_hyp_4572, h⟩

end Prime

end Arithmetic2.G
