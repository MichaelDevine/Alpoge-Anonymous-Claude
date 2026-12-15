import Proofs.CoreArithmetic.CoreArithmeticNs2854Over
import Proofs.CoreArithmetic.CoreArithmeticNs2854CoreArithmetic992Part2
import Proofs.CoreArithmetic.Bounded2CoreArithmeticEqPart3
import Proofs.CoreArithmetic.CoreArithmeticNs3914PrimeCoreArithmetic50Part4

namespace Arithmetic2.AllDegreesForm.CoreArithmeticNs2854.Bounded2
def polynomialRingsDef_530 (n : ℕ) : ℕ := 12000 * n * (E.CoreArithmeticNs3914.coreArithmeticDef_50 n * 530) ^ 2
def polynomialRingsDef_912 (n m : ℕ) : ℕ := (200 * m ^ 3) ^ polynomialRingsDef_530 n
end Arithmetic2.AllDegreesForm.CoreArithmeticNs2854.Bounded2

open scoped NNReal BigOperators
noncomputable section
namespace Arithmetic2.AllDegreesForm.CoreArithmeticNs2854.Bounded2
open PlacedTensorLiouville PlacedTensorLiouville.Heights NumberField Module
open Arithmetic2.E (ConvexMeasureNs412 CombinatoricsGraphNs ContainsSpecialLinear coreArithmeticDef_1512)

def finrankLogDef_10 (E C : ℕ) (F : Type) [Field F] [NumberField F] : ℝ :=
  C * (discrFinrankLogDef_4 F + (1 + Real.log (finrank ℚ F)) ^ E)
abbrev CoreArithmeticStruct (F : Type) [Field F] [NumberField F] (n U : ℕ) : Type :=
  ExpAbsStruct6 F n (U ^ 13) (logDef_54 F n (U ^ 13)) (coreArithmeticDef_722 F n)
structure FinrankLogStruct (F : Type) [Field F] [NumberField F] (n Q V U p j₀ : ℕ) (J t : ℝ) : Prop where
  prop_fld_278 : 100 ≤ Q ∧ 0 < n ∧ n ≤ Q ∧ 8 ≤ V ∧ (U : ℝ) ^ 60 ≤ t
  depth : 4 * U ^ 4 ≤ 2 ^ p ∧ 2 ^ p ≤ 8 * U ^ 4 ∧ Q ^ 42 ≤ 2 ^ j₀ ∧ 2 ^ j₀ ≤ 2 * Q ^ 42 ∧ j₀ ≤ Q ^ 2
  count : ∀ r : ℕ, r ≤ 40 * n * zmod_eq_of_measurable_lem F → Q ^ 100 * V * ((p + 1) ^ n * (r + 1) ^ n) ≤ U
  degree : zmod_eq_of_measurable_lem F ≤ U ∧ finrankLogDef_6 F ≤ t
  size : 4 * logDef_54 F n (U ^ 13) ≤ V * J ∧ 0 ≤ logDef_62 F ∧ discrFinrankLogDef_4 F ≤ finrankLogDef_16 F ∧
    (Q : ℝ) ^ 100 * (logDef_62 F + finrankLogDef_16 F + coreArithmeticDef_722 F n) ≤ J
  level : 10 ^ 6 * ((coreArithmeticDef_1512 2000 n : ℝ) + 1) ^ 3 ≤ t ∧ t ^ (E.CoreArithmeticNs3914.coreArithmeticDef_50 n * 530) ≤ J ∧
    5 * (2 * Real.log J + 4) ^ n ≤ √t
open Classical in
def coreArithmeticDef_1568 (p r : ℕ) (J ℓ t : ℝ) : Finset ℝ :=
  insert (t ^ 2) (insert (3 * t ^ 2)
    ((Finset.range (r + 1)).biUnion fun i : ℕ =>
        CoreArithmeticGeneratorsNs.core_arithmetic_prop_lem_3652 (t ^ 2) p (J - (ℓ + 4 * t ^ 2) * i)))
variable {A : ConvexMeasureReductionNs} {n : ℕ}
def expDef_8 (S : CoreArithmeticNs106 A n) (V U : ℕ) (J t : ℝ) : CoreArithmeticGeneratorsNs A n :=
  ⟨S, V * J, U, Real.exp (-10 * t), t ^ 2, t, J ^ (11 / 2 : ℝ), 2 ^ (U + 2)⟩
def coreArithmeticDef_2936 (S : CoreArithmeticNs106 A n) (Q V U j₀ : ℕ) (J t : ℝ) (Ω : IsMvpolyPolySumExistsPred A.F) : CoreArithmeticNs104 A n where
  S := S
  r := Ω.r
  mon := Ω.mon
  prop_fld_1396 := Ω.one
  x := 0
  J := J
  Q := Q
  π := Real.exp (-10 * t)
  μ := J ^ 6
  D₀ := J ^ 2
  D₁ := J ^ (5 / 4 : ℝ)
  val_fld_6270 := t ^ 2
  val_fld_610 := J / (Q : ℝ) ^ 12 + 3 * t ^ 2
  ρ := ⌊J ^ (1 / 10 : ℝ)⌋₊
  ρ₀ := Q ^ 45 * (expDef_8 S V U J t).ρ
  ρ₁ := (expDef_8 S V U J t).ρ
  k := Q ^ 122
  j₀ := j₀
structure CoreArithmeticNs228 (S₀ : ConvexMeasureNs412 A.d₀ n) (S : CoreArithmeticNs106 A n) (b C Q V U p j₀ : ℕ) (J t : ℝ)
    (G : CoreArithmeticStruct A.F n U) (Ω : IsMvpolyPolySumExistsPred A.F) :
    Prop where
  par : FinrankLogStruct A.F n Q V U p j₀ J t
  num : CombinatoricsGraphNs S₀ b J t
  matrix_linear_mem_of_mvpoly_poly_lem_134 : ContainsSpecialLinear n b C S₀.c₀ J t
  above : Over S₀ S
  sizes : S₀.sizes = coreArithmeticDef_1568 p G.r (V * J) G.ℓ t
  core_arithmetic_eq_lem_20108 : PrimeCoprimeStruct A 2000

def CoreArithmeticStruct116 : Prop := ∀ (F : Type) [Field F] [NumberField F] (n m : ℕ) (J : ℝ), 0 < n → n ≤ m →
  finrankLogDef_10 (polynomialRingsDef_530 n) (polynomialRingsDef_912 n m) F ≤ J →
  (100 * m ^ 3) ^ 13 ≤ polynomialRingsDef_912 n m ∧ ∃ V U p j₀ t, FinrankLogStruct F n (100 * m ^ 3) V U p j₀ J t
def IsCardLePred26 : Prop := ∀ (F : Type) [Field F] [NumberField F] (n Q V U p j₀ : ℕ) (J t : ℝ)
    (G : CoreArithmeticStruct F n U),
  FinrankLogStruct F n Q V U p j₀ J t → (∀ z ∈ coreArithmeticDef_1568 p G.r (V * J) G.ℓ t, t ^ 2 ≤ z ∧ z ≤ 2 * J ∧ z ≤
      V * J / (U : ℝ) ^ 4) ∧
    100 * (n : ℝ) * (coreArithmeticDef_1568 p G.r (V * J) G.ℓ t).card ≤ t ^ 3
def IsExpLePred20 : Prop := ∀ {A : ConvexMeasureReductionNs} {n : ℕ} {S₀ : ConvexMeasureNs412 A.d₀ n} {S : CoreArithmeticNs106 A n} {b C Q V U p j₀ : ℕ}
    {J t : ℝ}
  {G : CoreArithmeticStruct A.F n U} {Ω : IsMvpolyPolySumExistsPred A.F}, CoreArithmeticNs228 S₀ S b C Q V U p j₀ J t G Ω →
  t ^ 20 ≤ (S.lam : ℝ) ∧ (S.lam : ℝ) * t ^ 29 ≤ J ^ (1 / 10 : ℝ) ∧ Real.exp (-t) ≤ J⁻¹ ∧
    (Q ^ 100 * V ≤ U ∧ G.r + 1 ≤ U ∧ Ω.r ≤ U) ∧ S.coreArithmeticDef_2634 ≤ J ^ (3 / 5 : ℝ) ∧ 0 ≤ S.coreArithmeticDef_1400 ∧ S.coreArithmeticDef_1400 ≤
        24 * J ^ 5 ∧ S.mvpoly_poly_eq_lem_4 ≤ 1 / t ∧
    J ^ 8 ≤ S.card ∧ J ^ (1 / 5 : ℝ) ≤ S.CombinatoricsGraphNs470 ∧ (S.CombinatoricsGraphNs470 : ℝ) ≤ J ^ (1 / 4 : ℝ) ∧ 11 * n + 20 ≤ t
def IsCoreArithmeticEqPred94 : Prop := ∀ {A : ConvexMeasureReductionNs} {n : ℕ} {S₀ : ConvexMeasureNs412 A.d₀ n} {S : CoreArithmeticNs106 A n} {b C Q V U p j₀ : ℕ}
    {J t : ℝ}
  {G : CoreArithmeticStruct A.F n U} {Ω : IsMvpolyPolySumExistsPred A.F}, CoreArithmeticNs228 S₀ S b C Q V U p j₀ J t G Ω →
      (expDef_8 S V U J t).WittSubspaceNs36
def IsCoreArithmeticMemPred32 : Prop := ∀ {A : ConvexMeasureReductionNs} {n : ℕ} {S₀ : ConvexMeasureNs412 A.d₀ n} {S : CoreArithmeticNs106 A n} {b C Q V U p j₀ : ℕ}
    {J t : ℝ}
  {G : CoreArithmeticStruct A.F n U} {Ω : IsMvpolyPolySumExistsPred A.F}, CoreArithmeticNs228 S₀ S b C Q V U p j₀ J t G Ω →
  ∀ z ∈ coreArithmeticDef_1568 p G.r (V * J) G.ℓ t, (expDef_8 S V U J t).Base z
def IsCoreArithmeticEqPred722 : Prop := ∀ {A : ConvexMeasureReductionNs} {n : ℕ} {S₀ : ConvexMeasureNs412 A.d₀ n} {S : CoreArithmeticNs106 A n}
    {b C Q V U p j₀ : ℕ} {J t : ℝ}
  {G : CoreArithmeticStruct A.F n U} {Ω : IsMvpolyPolySumExistsPred A.F}, CoreArithmeticNs228 S₀ S b C Q V U p j₀ J t G Ω →
  MatrixLinearNs364 (expDef_8 S V U J t) G (6 * n * (p + 1) ^ n)
def CoreArithmeticNs1764 : Prop := ∀ {A : ConvexMeasureReductionNs} {n : ℕ} {S₀ : ConvexMeasureNs412 A.d₀ n} {S : CoreArithmeticNs106 A n} {b C Q V U p j₀ : ℕ}
    {J t : ℝ}
  {G : CoreArithmeticStruct A.F n U} {Ω : IsMvpolyPolySumExistsPred A.F}, CoreArithmeticNs228 S₀ S b C Q V U p j₀ J t G Ω →
      (coreArithmeticDef_2936 S Q V U j₀ J t Ω).CoreArithmeticNs1444
def IsCoreArithmeticEqPred468 : Prop := ∀ {A : ConvexMeasureReductionNs} {n : ℕ} {S₀ : ConvexMeasureNs412 A.d₀ n} {S : CoreArithmeticNs106 A n} {b C Q V U p j₀ : ℕ}
    {J t : ℝ}
  {G : CoreArithmeticStruct A.F n U} {Ω : IsMvpolyPolySumExistsPred A.F}, CoreArithmeticNs228 S₀ S b C Q V U p j₀ J t G Ω →
  (coreArithmeticDef_2936 S Q V U j₀ J t Ω).IsCoreArithmeticExistsPred502 ∧ (coreArithmeticDef_2936 S Q V U j₀ J t Ω).ExpCardAbsStruct
def CoreArithmeticNs910 : Prop := ∀ (F : Type) [Field F] [NumberField F] (T : WittSubspaceNs848) (s : MatrixLinearNs1650.CoreArithmeticNs3364)
    (m : ℕ) (J : ℝ),
  E.CoreArithmeticNs2322.MatrixLinearNs104 T s m → IsWittSubspaceLePred48 T → finrankLogDef_10 (polynomialRingsDef_530 T.n) (polynomialRingsDef_912 T.n m) F ≤ J →
    IsPrimeExistsPred130 F T s m (polynomialRingsDef_912 T.n m) J

end Arithmetic2.AllDegreesForm.CoreArithmeticNs2854.Bounded2
