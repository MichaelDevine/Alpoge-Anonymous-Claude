module

public import Proofs.CoreArithmetic.CombinatoricsGraphNs618CoreArithmeticLePart16
public import Proofs.CoreArithmetic.CombinatoricsGraphNs618CoreArithmeticNs3832
public import Proofs.ConvexMeasure.MatrixLinearNs370ConvexMeasureExistsPart16
public import Proofs.CoreArithmetic.CombinatoricsGraphNs618DisjointExists24

namespace PlacedTensorLiouville.CombinatoricsGraphNs618
end PlacedTensorLiouville.CombinatoricsGraphNs618
open PlacedTensorLiouville.CombinatoricsGraphNs618

@[expose] public section

noncomputable section
open scoped NNReal
namespace AnalyticZeroFree
open PlacedTensorLiouville CoreArithmeticNs3666 PlacedTensorLiouville.MatrixLinearNs370

variable {A : MatrixLinearNs110} {Γ Δ : Type}

theorem core_arithmetic_eq_zero_of_prime_lem (hI : IsArtinGaloisEqPred1330 A) (ℓ : Nat.Primes) {Z : towerBound → Γ} {Z' : towerBound → Δ} (IsConvexMeasureExistsPred82 : Indep Z Z')
    {p : ConvexMeasureNs406 CombinatoricsGraphNs16} (hp : p.CombinatoricsGraphNs34) (hu : ConvexMeasureConeNs2 Z (A.F p)) {x : A.M.F} (hx : ConvexMeasureConeNs2 Z' x) (hx0 : x.integrable_integral_eq_of_tendsto_lem = 0) :
    defect (A.pl ℓ) (A.F p) x = 0 := by
  have hu0 : (A.F p).integrable_integral_eq_of_tendsto_lem = 0 := (A.toConvexMeasureNs210.convex_measure_eq_zero_lem_364 hp).1
  have hip : tensorLiouvilleDef_126 (A.F p) x = 0 := convex_measure_eq_zero_lem_192 IsConvexMeasureExistsPred82 (convex_measure_eq_lem_858 hp) hu hx
  have hnn := prime_le_lem_114 (A.pl ℓ) hu0 hx0
  have hb := artin_galois_le_lem_2376 hI ℓ IsConvexMeasureExistsPred82 hp hu hx hx0
  unfold defect at hnn ⊢
  rw [hip] at hnn ⊢
  linarith

theorem core_arithmetic_le_of_prime_lem_84 (hI : IsArtinGaloisEqPred1330 A) (ℓ : Nat.Primes) {Z : towerBound → Γ} {Z' : towerBound → Δ} (IsConvexMeasureExistsPred82 : Indep Z Z')
    {p : ConvexMeasureNs406 CombinatoricsGraphNs16} (hp : p.CombinatoricsGraphNs34) (hu : ConvexMeasureConeNs2 Z (A.F p)) {x : A.M.F} (hx : ConvexMeasureConeNs2 Z' x) (hx0 : x.integrable_integral_eq_of_tendsto_lem = 0)
    {y : A.M.F} (hy : y.integrable_integral_eq_of_tendsto_lem = 0) :
    (A.pl ℓ).b y ((A.pl ℓ).nu_2 x) + tensorLiouvilleDef_126 y (A.F p) ≤ (A.pl ℓ).b y ((A.pl ℓ).nu_2 (x ⊞₂ A.F p)) := by
  have hd := core_arithmetic_eq_zero_of_prime_lem hI ℓ IsConvexMeasureExistsPred82 hp hu hx hx0
  have h := core_arithmetic_le_lem_4506 (A.pl ℓ) hy hx0 (A.toConvexMeasureNs210.convex_measure_eq_zero_lem_364 hp).1
  rw [hd, mul_zero, Real.sqrt_zero, mul_zero, sub_zero] at h
  exact h

end AnalyticZeroFree
