import Proofs.CoreArithmetic.CoreArithmeticNs2854CoreArithmeticEqPart3

namespace Arithmetic2.AllDegreesForm.CoreArithmeticNs2854
def core_arithmetic_lt_lem_562 (m : ℕ) : ℕ := (200 * m ^ 3) ^ (6000 * m * E.coreArithmeticDef_1440 2000 m ^ 2)
end Arithmetic2.AllDegreesForm.CoreArithmeticNs2854

open scoped NNReal BigOperators
noncomputable section
namespace Arithmetic2.AllDegreesForm.CoreArithmeticNs2854
open PlacedTensorLiouville PlacedTensorLiouville.Heights NumberField
open Arithmetic2.E (ConvexMeasureNs412 CombinatoricsGraphNs ContainsSpecialLinear coreArithmeticDef_1512 coreArithmeticDef_1440)

structure FinrankLogStruct (F : Type) [Field F] [NumberField F] (n Q U p j₀ : ℕ) (J t : ℝ) : Prop where
  prop_fld_278 : 100 ≤ Q ∧ 0 < n ∧ n ≤ Q ∧ Q ^ 100 ≤ U ∧ (U : ℝ) ^ 60 ≤ t
  depth : 4 * U ^ 4 ≤ 2 ^ p ∧ 2 ^ p ≤ 8 * U ^ 4 ∧ Q ^ 42 ≤ 2 ^ j₀ ∧ 2 ^ j₀ ≤ 2 * Q ^ 42 ∧ j₀ ≤ Q ^ 2
  count : ∀ r : ℕ, (r : ℝ) ≤ 20 * n ^ 2 * (1 + Real.log (Module.finrank ℚ F)) → 30 * (r + 1) ^ n * (p + 1) ^ n ≤ U
  size : (U : ℝ) ^ 36 * (finrankLogDef_4 F n (U ^ 13) + t ^ 2) ≤ J ∧ finrankLogDef_16 F ≤ finrankLogDef_4 F n (U ^ 13) ∧
    1 ≤ finrankLogDef_4 F n (U ^ 13) ∧ discrFinrankLogDef_4 F ≤ J
  level : 10 ^ 6 * ((coreArithmeticDef_1512 2000 n : ℝ) + 1) ^ 3 ≤ t ∧ t ^ coreArithmeticDef_1440 2000 n ≤ J ∧ Real.log J ≤ t
def coreArithmeticDef_2824 (Q r : ℕ) (J t : ℝ) : ℝ := J / (Q : ℝ) ^ 12 + 3 * t ^ 2 + 2 * t ^ 2 * r
open Classical in
def coreArithmeticDef_1568 (Q p r : ℕ) (J t : ℝ) : Finset ℝ :=
  insert (t ^ 2 + 2 * t ^ 2 * r) ((Finset.range (Q ^ 13 + 2)).biUnion fun i : ℕ =>
    (CoreArithmeticGeneratorsNs.core_arithmetic_prop_lem_3652 (t ^ 2) p (coreArithmeticDef_2824 Q r J t + i * (J / (Q : ℝ) ^ 13))).biUnion fun z =>
      (Finset.range (r + 1)).image fun c : ℕ => z + 2 * t ^ 2 * c)
variable {A : ConvexMeasureReductionNs} {n : ℕ}
structure Over (S₀ : ConvexMeasureNs412 A.d₀ n) (S : CoreArithmeticNs106 A n) : Prop where
  mem : ∀ P ∈ S.W, P.1 ∈ S₀.W
  card : S₀.W.card - 3 * discrFinrankLogDef_4 A.F ≤ S.card
  eq : S.c₀ = 2000 ∧ S.pmin = S₀.pmin ∧ S.artinGaloisDef_1300 = S₀.artinGaloisDef_1300 ∧ S.lam = S₀.lam ∧ S.κ = S₀.κ' ∧ S.CombinatoricsGraphNs470 = S₀.CombinatoricsGraphNs470 ∧ S.AbelianHeightsNs490 = S₀.AbelianHeightsNs490 ∧ S.η = S₀.η
  zeta : S.ζ = S₀.ζ'
def expDef_8 (S : CoreArithmeticNs106 A n) (U r : ℕ) (J t : ℝ) : CoreArithmeticGeneratorsNs A n :=
  ⟨S, J, U, Real.exp (-10 * t), t ^ 2, finrankLogDef_4 A.F n (U ^ 13), J ^ (11 / 2 : ℝ), 2 * 2 ^ r⟩
def coreArithmeticDef_2936 (S : CoreArithmeticNs106 A n) (Q U j₀ : ℕ) (J t : ℝ) (G : IsMatrixComputableCardExistsPred2 A.F n (U ^ 13) (finrankLogDef_4 A.F n (U ^ 13))) : CoreArithmeticNs104 A n where
  S := S
  r := G.r
  s := G.s
  x := t ^ 2
  J := J
  Q := Q
  π := Real.exp (-10 * t)
  μ := J ^ 6
  D₀ := J ^ 2
  D₁ := J ^ (5 / 4 : ℝ)
  val_fld_6270 := t ^ 2
  val_fld_610 := coreArithmeticDef_2824 Q G.r J t
  ρ := ⌊J ^ (1 / 10 : ℝ)⌋₊
  ρ₀ := Q ^ 45 * (expDef_8 S U G.r J t).ρ
  ρ₁ := (expDef_8 S U G.r J t).ρ
  k := Q ^ 122
  j₀ := j₀
structure CoreArithmeticNs228 (S₀ : ConvexMeasureNs412 A.d₀ n) (S : CoreArithmeticNs106 A n) (b C Q U p j₀ r : ℕ) (J t : ℝ) : Prop where
  par : FinrankLogStruct A.F n Q U p j₀ J t
  num : CombinatoricsGraphNs S₀ b J t
  matrix_linear_mem_of_mvpoly_poly_lem_134 : ContainsSpecialLinear n b C S₀.c₀ J t
  above : Over S₀ S
  sizes : S₀.sizes = coreArithmeticDef_1568 Q p r J t
  count : 30 * (r + 1) ^ n * (p + 1) ^ n ≤ U

def IsCardLePred26 : Prop := ∀ (F : Type) [Field F] [NumberField F] (n Q U p j₀ r : ℕ) (J t : ℝ), FinrankLogStruct F n Q U p j₀ J t →
  30 * (r + 1) ^ n * (p + 1) ^ n ≤ U → (∀ z ∈ coreArithmeticDef_1568 Q p r J t, t ^ 2 ≤ z ∧ z ≤ 2 * J ∧ z ≤ J / (U : ℝ) ^ 4) ∧
    100 * (n : ℝ) * (coreArithmeticDef_1568 Q p r J t).card ≤ t ^ 3
def IsPrimeExistsPred232 : Prop := ∀ {A : ConvexMeasureReductionNs} {n : ℕ} (S₀ : ConvexMeasureNs412 A.d₀ n) (ξ : ∀ P : Nat.Primes, MatrixZmodStruct10 (p := P) (A.A₀.res P) n),
  CoreArithmeticNs134 A 2000 → 0 ≤ S₀.κ' → (∀ P ∈ S₀.W, WittSubspaceNs702 (S₀.ζ' P) (ξ P) S₀.κ' S₀.lam) → ∃ S : CoreArithmeticNs106 A n, Over S₀ S
def IsExpLePred20 : Prop := ∀ {A : ConvexMeasureReductionNs} {n : ℕ} (S₀ : ConvexMeasureNs412 A.d₀ n) (S : CoreArithmeticNs106 A n) (b C Q U p j₀ r : ℕ) (J t : ℝ),
  CoreArithmeticNs228 S₀ S b C Q U p j₀ r J t → t ^ 20 ≤ (S.lam : ℝ) ∧ (S.lam : ℝ) * t ^ 29 ≤ J ^ (1 / 10 : ℝ) ∧ Real.exp (-t) ≤ J⁻¹ ∧
    r + 1 ≤ U ∧ S.coreArithmeticDef_2634 ≤ J ^ (3 / 5 : ℝ) ∧ 0 ≤ S.coreArithmeticDef_1400 ∧ S.coreArithmeticDef_1400 ≤ 24 * J ^ 5 ∧ S.mvpoly_poly_eq_lem_4 ≤ 1 / t ∧ J ^ 8 ≤ S.card ∧
    J ^ (1 / 5 : ℝ) ≤ S.CombinatoricsGraphNs470 ∧ (S.CombinatoricsGraphNs470 : ℝ) ≤ J ^ (1 / 4 : ℝ) ∧ 11 * n + 20 ≤ t
def IsCoreArithmeticEqPred2124 : Prop := ∀ {A : ConvexMeasureReductionNs} {n : ℕ} (S₀ : ConvexMeasureNs412 A.d₀ n) (S : CoreArithmeticNs106 A n) (b C Q U p j₀ r : ℕ) (J t : ℝ),
  CoreArithmeticNs228 S₀ S b C Q U p j₀ r J t → (expDef_8 S U r J t).CoreArithmeticNs1444
def IsCoreArithmeticMemPred32 : Prop := ∀ {A : ConvexMeasureReductionNs} {n : ℕ} (S₀ : ConvexMeasureNs412 A.d₀ n) (S : CoreArithmeticNs106 A n) (b C Q U p j₀ r : ℕ) (J t : ℝ),
  CoreArithmeticNs228 S₀ S b C Q U p j₀ r J t → ∀ z ∈ coreArithmeticDef_1568 Q p r J t, (expDef_8 S U r J t).Base z
def CoreArithmeticNs1764 : Prop := ∀ {A : ConvexMeasureReductionNs} {n : ℕ} (S₀ : ConvexMeasureNs412 A.d₀ n) (S : CoreArithmeticNs106 A n) (b C Q U p j₀ : ℕ) (J t : ℝ)
  (G : IsMatrixComputableCardExistsPred2 A.F n (U ^ 13) (finrankLogDef_4 A.F n (U ^ 13))), CoreArithmeticNs228 S₀ S b C Q U p j₀ G.r J t → (coreArithmeticDef_2936 S Q U j₀ J t G).CoreArithmeticNs1444
def IsCoreArithmeticEqPred468 : Prop := ∀ {A : ConvexMeasureReductionNs} {n : ℕ} (S₀ : ConvexMeasureNs412 A.d₀ n) (S : CoreArithmeticNs106 A n) (b C Q U p j₀ : ℕ) (J t : ℝ)
  (G : IsMatrixComputableCardExistsPred2 A.F n (U ^ 13) (finrankLogDef_4 A.F n (U ^ 13))), CoreArithmeticNs228 S₀ S b C Q U p j₀ G.r J t →
  (coreArithmeticDef_2936 S Q U j₀ J t G).IsCoreArithmeticExistsPred502 ∧ (coreArithmeticDef_2936 S Q U j₀ J t G).ExpCardAbsStruct

end Arithmetic2.AllDegreesForm.CoreArithmeticNs2854
