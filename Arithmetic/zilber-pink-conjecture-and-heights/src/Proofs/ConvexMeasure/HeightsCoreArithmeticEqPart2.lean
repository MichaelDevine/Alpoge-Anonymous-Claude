module

public import Proofs.ConvexMeasure.HeightsConvexMeasure686Part2

@[expose] public section

open Filter Topology Asymptotics MeasureTheory
open scoped NNReal BigOperators
noncomputable section

namespace PlacedTensorLiouville.Heights

open CoreArithmeticNs3666
namespace ConvexMeasureNs30
variable {R : ConvexMeasureNs2052} (S : ConvexMeasureNs30 R)
def X : Type := S.ArtinGaloisNs2378
instance : ConvexMeasureNs1358 S.X := ConvexMeasureNs1358.convexMeasureDef S.ArtinGaloisNs2378 S.convex_measure_mem_lem_268 S.convex_measure_mem_lem_140 S.convex_measure_mem_lem_368
instance : MulAction ProjectiveVarieties S.X where
  smul g x := ⟨S.convexMeasureDef_390 g x.1, S.convex_measure_mem_lem_78 g x.1 x.2⟩
  one_smul x := Subtype.ext (S.convex_measure_eq_lem_5824 x.1)
  mul_smul g h x := Subtype.ext (S.convex_measure_eq_lem_6962 g h x.1)
def D (x : S.X) : ℝ := S.IsPrimeAbsExistsPred2 x.1
def core_arithmetic_eq_lem_244 (a : ℝ≥0) : Set S.X := {x | x.1 ∈ S.ConvexMeasureCalculusNs a}
def convex_measure_le_lem_8 (a : ℝ≥0) (x : S.X) : S.X := ⟨S.convexMeasureDef_188 a x.1, ConvexMeasureCalculusNs.core_arithmetic_prop_of_prime_lem_8 (S.convex_measure_mem_lem_234 a x.1 x.2)⟩
def rep (x : S.X) : ℕ → S.A.M.F := x.2.1.choose
theorem prime_eq_lem_232 (x : S.X) : S.CoreArithmeticNs42 (S.rep x) x.1 := x.2.1.choose_spec

def PolynomialRingsNs6 (x : S.X) (w : ∀ p : ℕ × Nat.Primes, (S.A.res p.2).M.F) : Prop := IsPrimeExistsPred196 S.d R S.lam x.1 w
open Classical in
def K {σ : Type} [Fintype σ] (Z : σ → convexMeasureDef_416) (a : σ × Fin R.n → ℝ≥0) : S.X :=
  if h : (∀ α i, Loc (Z α i)) ∧ ∃ x : S.X, ∃ E, R.ConvexMeasureNs1482 Z E ∧ S.PolynomialRingsNs6 x fun p => S.ζ p (E p) a then
    h.2.choose
  else 0
def det_eq_lem_342 (x y z : S.A.M.F) : S.A.M.F := IsPrimeExistsPred2 S.A.mass (MatrixLinearNs1366 ℚ) ![x, y, z] (0, 1)
def CoreArithmeticNs3092 (x y z : S.X) : ℝ :=
  tendstoDef_26 R.U fun i => CoreArithmeticNs3666.norm_integral_eq_of_measurable_lem (S.det_eq_lem_342 (S.rep x i) (S.rep y i) (S.rep z i)) / S.lam i
def convexMeasureDef_136 (v : ℕ → ℕ) (y z : S.X) : ℝ :=
  tendstoDef_26 R.U fun i => S.A.wittSubspaceDef_534 (v i) (S.rep y i) (S.rep z i) / ((S.lam i : ℝ) ^ 2 * R.J i)

structure ConvexMeasureNs1254 : Type 1 where
  B : Type
  [coreArithmeticDef_2210 : MetricSpace B]
  [artinGaloisDef_92 : CoreArithmeticNs176 B]
  [core_arithmetic_mem_lem_248 : MulAction ProjectiveVarieties B]
  [abs_mem_lem_250 : IsIsometricSMul ProjectiveVarieties B]
  ν : S.X → B
  convexMeasureDef_398 : S.X → B → ℝ
attribute [instance] ConvexMeasureNs1254.coreArithmeticDef_2210 ConvexMeasureNs1254.artinGaloisDef_92 ConvexMeasureNs1254.core_arithmetic_mem_lem_248 ConvexMeasureNs1254.abs_mem_lem_250
variable {S}
structure ConvexMeasureNs1254.CoreArithmeticNs134 (v : S.ConvexMeasureNs1254) : Prop where
  prop_fld_1510 : ∀ (g : ProjectiveVarieties) x, v.ν (g • x) = g • v.ν x
  prop_fld_1490 : ∀ x y, dist (v.ν x) (v.ν y) ≤ dist x y
  prop_fld_1890 : ∀ x, dist (v.ν x) (v.ν 0) = norm_integral_eq_of_measurable_lem x
  abs_le_lem_368 : ∀ x, CoreArithmeticNs176.IsConvexMeasureLePred68 (v.convexMeasureDef_398 x)
  core_arithmetic_eq_zero_lem_512 : ∀ x, v.convexMeasureDef_398 x (v.ν 0) = 0
  convex_measure_eq_lem_1024 : ∀ (t : ℝ≥0) x p, v.convexMeasureDef_398 (t • x) p = t * v.convexMeasureDef_398 x p
  prop_fld_1394 : ∀ (g : ProjectiveVarieties) x p, v.convexMeasureDef_398 (g • x) (g • p) = v.convexMeasureDef_398 x p
  core_arithmetic_le_lem_1526 : ∀ x y p q, (v.convexMeasureDef_398 x p - v.convexMeasureDef_398 y p) - (v.convexMeasureDef_398 x q - v.convexMeasureDef_398 y q) ≤ dist x y * dist p q
  core_arithmetic_le_lem_6208 : ∀ x z, tensorLiouvilleDef_126 x z ≤ v.convexMeasureDef_398 x (v.ν z)
  prop_fld_1284 : ∀ x p, dist p (v.ν x) ^ 2 ≤ dist p (v.ν 0) ^ 2 + norm_integral_eq_of_measurable_lem x ^ 2 - 2 * v.convexMeasureDef_398 x p
variable (S)
def coreArithmeticDef_100 (m : ℕ) : Finset Nat.Primes := (m.primeFactors.subtype Nat.Prime :)
abbrev PolynomialRingsNs1702 := ℕ → ∀ ℓ, S.A.X ℓ
def logSumDef_10 (u : ℕ → ℕ) (n n' : S.PolynomialRingsNs1702) (i : ℕ) : ℝ :=
  (∑ ℓ ∈ coreArithmeticDef_100 (u i), Real.log ℓ / (u i).factorization ℓ * dist (n i ℓ) (n' i ℓ) ^ 2) /
    (Real.log (u i) * (S.lam i : ℝ) ^ 2)
def ConvexMeasureNs1742 (u : ℕ → ℕ) (n : S.PolynomialRingsNs1702) : Prop :=
  (∀ i ℓ, (S.A.pl ℓ).convex_measure_eq_lem_7024 (n i ℓ) = 0) ∧
    ∃ C, ∀ᶠ i in (R.U : Filter ℕ), S.logSumDef_10 u n (fun _ _ => Chain2.o) i ≤ C
variable {S}
structure TendstoStruct6 (u : ℕ → ℕ) (v : S.ConvexMeasureNs1254) (pt : S.PolynomialRingsNs1702 → v.B) : Prop where
  surj : ∀ p, ∃ n, S.ConvexMeasureNs1742 u n ∧ pt n = p
  tensor_liouville_eq_lem_822 : ∀ n n', S.ConvexMeasureNs1742 u n → S.ConvexMeasureNs1742 u n' →
    Tendsto (S.logSumDef_10 u n n') (R.U : Filter ℕ) (𝓝 (dist (pt n) (pt n') ^ 2))
  matrix_linear_exists_lem_1284 : ∀ (g : ProjectiveVarieties) n, S.ConvexMeasureNs1742 u n →
    S.ConvexMeasureNs1742 u (fun i ℓ => g i • n i ℓ) ∧ g • pt n = pt fun i ℓ => g i • n i ℓ
  prop_fld_658 : ∀ (x : S.X) y, S.CoreArithmeticNs42 y x.1 →
    S.ConvexMeasureNs1742 u (fun i ℓ => (S.A.pl ℓ).nu_2 (((u i).factorization ℓ : ℝ≥0) • y i)) ∧
    v.ν x = pt fun i ℓ => (S.A.pl ℓ).nu_2 (((u i).factorization ℓ : ℝ≥0) • y i)
  tendsto_eq_fld_4 : ∀ (x : S.X) y n, S.CoreArithmeticNs42 y x.1 → S.ConvexMeasureNs1742 u n → Tendsto (fun i =>
    (∑ ℓ ∈ coreArithmeticDef_100 (u i), Real.log ℓ * (S.A.pl ℓ).b (y i) (n i ℓ)) /
      (Real.log (u i) * (S.lam i : ℝ) ^ 2))
    (R.U : Filter ℕ) (𝓝 (v.convexMeasureDef_398 x (pt n)))
structure TendstoLogAbsStruct (u : ℕ → ℕ) (v : S.ConvexMeasureNs1254) : Prop where
  logAbsSumDef_2 : ∀ (x z : S.X) y y' (ρ ρ' : ℕ → ℕ) (c : ℝ) (t : ℕ → ℚ) (ξ : ℝ≥0),
    S.CoreArithmeticNs42 y x.1 → S.CoreArithmeticNs42 y' z.1 →
    (∀ᶠ i in (R.U : Filter ℕ), ConvexMeasureNs2026.ConvexMeasureNs836 (y i) (ρ i) ∧ ConvexMeasureNs2026.ConvexMeasureNs836 (y' i) (ρ' i) ∧
      (ρ i : ℝ) ≤ c * S.lam i ∧ (ρ' i : ℝ) ≤ c * S.lam i ∧ 1 ≤ |t i|) →
    Tendsto (fun i => Real.log |(t i : ℝ)| / Real.log (u i)) (R.U : Filter ℕ) (𝓝 ξ) →
    Tendsto (fun i =>
        S.d.logAbsSumDef_2 (y i) (y' i) (ρ i) (ρ' i) (t i) / ((S.lam i : ℝ) ^ 2 * Real.log (u i)))
      (R.U : Filter ℕ) (𝓝 (v.convexMeasureDef_398 x (v.ν (ξ • z))))
  col : ∀ (x z : S.X) y y' (c : ℕ) (e : ℝ), S.CoreArithmeticNs42 y x.1 → S.CoreArithmeticNs42 y' z.1 →
    (∀ᶠ i in (R.U : Filter ℕ), ConvexMeasureNs2026.ConvexMeasureNs836 (y i) (c * S.lam i) ∧ ConvexMeasureNs2026.ConvexMeasureNs836 (y' i) (c * S.lam i) ∧
      S.d.logPrimeSumDef_4 (y i) (y' i) ≤ e * ((S.lam i : ℝ) ^ 2 * Real.log (u i))) →
    ∀ n, v.convexMeasureDef_398 x n + v.convexMeasureDef_398 z n - e ≤ v.convexMeasureDef_398 (x ⊞ z) n
end ConvexMeasureNs30

end PlacedTensorLiouville.Heights
