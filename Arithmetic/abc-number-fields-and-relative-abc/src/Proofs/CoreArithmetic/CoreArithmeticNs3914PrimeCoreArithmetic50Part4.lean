import Proofs.CoreArithmetic.CoreArithmeticNs4020DefsMatrixLinearNs1420Part2
import Proofs.CoreArithmetic.CoreArithmeticNs4020TowerPart3
import Proofs.ConvexMeasure.ConvexMeasureBoxNsMonoEq2Part3
import Proofs.CoreArithmetic.ECoreArithmeticLePart4

open Filter
open scoped NNReal BigOperators
noncomputable section
namespace Arithmetic2.E.CoreArithmeticNs3914
open PlacedTensorLiouville PlacedTensorLiouville.MatrixLinearNs370 CoreArithmeticNs3666
open PlacedTensorLiouville.MatrixLinearNs370.ConvexMeasureNs64 (coreArithmeticDef_22 convexMeasureDef_462)
open Arithmetic2.ConvexMeasureBoxNs (ConvexMeasureSitesNs coeff_abs_eq_zero_lem IsConvexMeasureLePred coreArithmeticDef_1504 MatrixLinearNs108)
open Arithmetic2.E.CoreArithmeticNs4020 (IsCoreArithmeticExistsPred474)

def coreArithmeticDef_50 (n : ℕ) : ℕ := 84 * n + 94 + coreArithmeticDef_1512 2000 n

def IsLogLePred56 : Prop := ∀ {A : MatrixLinearNs110} (d : ConvexMeasureNs62 A), d.IsLogLePred30 2000 →
    ∀ (n : ℕ) (J t : ℝ), 0 < n →
  10 ^ 6 * ((coreArithmeticDef_1512 2000 n : ℝ) + 1) ^ 3 ≤ t → t ^ (coreArithmeticDef_50 n * 530) ≤ J →
      5 * (2 * Real.log J + 4) ^ n ≤ √t →
  ConvexMeasureBoxNs.ArtinGaloisNs1272 d (fun p _ _ _ 𝒥 => MatrixLinearNs1650.CoreArithmeticPrimeNs (p := p) 𝒥) n 10 2 (coreArithmeticDef_50 n)
      (coreArithmeticDef_50 n * 530) J t

def sum_exists_lem_32 (t : ℝ) : ℕ := ⌈t ^ 7⌉₊
def tendstoCardNcardDef {k : ℕ} (v : Fin k) : ℝ≥0 := if (v : ℕ) < 2 then 1 else 1 / 2
def matrix_linear_eq_lem_60 (t : ℝ) : ℝ≥0 := 2 + sum_exists_lem_32 t / 2
def coreArithmeticDef_1446 (η l : ℝ) : ℝ := lo η l * (polynomial_rings_prop_lem_12 η l - lo η l)
def coreArithmeticDef_2300 (η l : ℝ) (j : ℕ) : ℝ := lo η l * √((2 * j + 1) * absDef_16 η)
def coreArithmeticDef_262 (t η l ν e r : ℝ) : ℝ := coreArithmeticDef_1446 η l / (ν - 1) + 4 * e + sum_exists_lem_32 t * e ^ 2 / ν + r *
    (sum_exists_lem_32 t + 2)
def coreArithmeticDef_1102 (t : ℝ) : ℝ := t⁻¹ ^ 5 / √t

structure ConvexMeasureNs326 (p n : ℕ) (t η l : ℝ) : Prop where
  par : MatrixLinearNs370.ConvexMeasureNs1122 p η l
  width : η = t⁻¹ ^ 2
  matrix_linear_mem_of_mvpoly_poly_lem_134 : 10 ^ 6 ≤ t
  order : (n : ℝ) ≤ t
  pow : t ^ 20 ≤ l

section Prime
variable {p : ℕ} [Fact p.Prime] [NeZero p]

def IsZmodEqZeroPred2 (V : primeZmodDef_40 p) (t η l ν : ℝ) (q : ℤ → V.M.F) : Prop :=
  ∀ σ, norm_integral_eq_of_measurable_lem (q σ) = ν ∧ (q σ).integrable_integral_eq_of_tendsto_lem = 0 ∧
  ∀ g, g = IsConvexMeasureExistsPred82 p (fun v : Fin ⌈l⌉₊ => ((v : ℕ) : ℤ) + 1) (fun v => q (((v : ℕ) : ℤ) + 1)) σ →
    (⌈l⌉₊ * ν) ^ 2 - 2 * ⌈l⌉₊ * coreArithmeticDef_1446 η l ≤ norm_integral_eq_of_measurable_lem g ^ 2 ∧ dist g ((⌈l⌉₊ : ℝ≥0) • q σ) ≤ 3 * l / t

def poly_eq_lem_2 {W : primeZmodDef_40 p} {n : ℕ} {l η : ℝ} (T : TowerConstants W n l η) (j : ℕ) (E₁ E₂ : towerBound → ZMod (p ^ n))
    (σ : ℤ) : W.M.F :=
  convexMeasureDef_462 T j 1 (mvpolyPolyDef_42 E₁ E₂ σ) E₂
end Prime

def CoreArithmeticNs3130 : Prop := ∀ {p : ℕ} [Fact p.Prime] [NeZero p] {V : primeZmodDef_40 p} (x y : V.M.F)
    (e c : ℝ), dist y x ≤ e →
  0 < c → c / 2 + e ≤ norm_integral_eq_of_measurable_lem x → norm_integral_eq_of_measurable_lem y / 2 - e ^ 2 / c ≤ norm_integral_eq_of_measurable_lem x - dist ((1 / 2 : ℝ≥0) • y) x

def IsPrimeSumExistsPred8 : Prop := ∀ {p : ℕ} [Fact p.Prime] [NeZero p] {V : primeZmodDef_40 p} {n : ℕ} {t η l ν : ℝ}
    {q : ℤ → V.M.F},
  ConvexMeasureNs326 p n t η l → 2 ≤ ν → IsZmodEqZeroPred2 V t η l ν q → ∃ (γ : ℤ → V.M.F) (μ : ℝ), ∀ σ, norm_integral_eq_of_measurable_lem (γ σ) = μ ∧
    dist (γ σ) (q σ) ≤ 3 / t ∧ ∀ a : Fin (sum_exists_lem_32 t + 2) → V.M.F, (∀ v, (a v).integrable_integral_eq_of_tendsto_lem = 0) →
      μ * (∑ v, (μ - dist (a v) (γ (coreArithmeticDef_22 _ v))) - coreArithmeticDef_1446 η l / (ν - 1)) ≤
          tensorLiouvilleDef_126 (IsConvexMeasureExistsPred82 p (coreArithmeticDef_22 _) a σ) (γ σ)

def IsPrimeSumEqZeroPred2 : Prop := ∀ {p : ℕ} [Fact p.Prime] [NeZero p] {V : primeZmodDef_40 p} {n : ℕ}
    {t η l ν r e r₀ : ℝ} {q : ℤ → V.M.F}
  (y a : Fin (sum_exists_lem_32 t + 2) → V.M.F) (σ : ℤ), ConvexMeasureNs326 p n t η l → 10 ≤ ν → IsZmodEqZeroPred2 V t η l ν q →
      e ≤ ν / 5 →
  (∀ v, norm_integral_eq_of_measurable_lem (y v) = r ∧ dist (y v) (q (coreArithmeticDef_22 _ v)) ≤ e - 1 ∧ (a v).integrable_integral_eq_of_tendsto_lem = 0 ∧
      dist (a v) (tendstoCardNcardDef v • y v) ≤ r₀) →
  ∑ v, norm_integral_eq_of_measurable_lem (a v) - norm_integral_eq_of_measurable_lem (IsConvexMeasureExistsPred82 p (coreArithmeticDef_22 _) a σ) ≤ coreArithmeticDef_262 t η l ν e (2 * r₀)

def CombinatoricsGraphFieldNs6 : Prop := ∀ {p : ℕ} [Fact p.Prime] [NeZero p] {V : primeZmodDef_40 p} {k : ℕ}
    (z : Fin (k + 2) → V.M.F) (r : ℝ)
  (σ : ℤ), k + 2 ≤ p → (∀ v : Fin (k + 2), 2 ≤ (v : ℕ) → norm_integral_eq_of_measurable_lem (z v) ≤ r) →
      dist (IsConvexMeasureExistsPred82 p (coreArithmeticDef_22 _) z σ) (z 0 ⊞₂ z 1) ≤ k * r

def IsPrimeZmodLtPred8 : Prop := ∀ {p : ℕ} [Fact p.Prime] [NeZero p] {CoreArithmeticNs632 : primeZmodDef_40 p} {n j : ℕ} {t η l : ℝ}
    (S : ConvexMeasureIncNs CoreArithmeticNs632 n l η)
  {E₁ E₂ : towerBound → ZMod (p ^ n)}, ConvexMeasureNs326 p n t η l → j < n → MatrixLinearNs1134 (mvpoly_poly_eq_lem_28 E₁ E₂) →
  IsZmodEqZeroPred2 S.W t η l (coreArithmeticDef_2300 η l j) (poly_eq_lem_2 S.T j E₁ E₂) ∧
    IsZmodEqZeroPred2 CoreArithmeticNs632 t η l (coreArithmeticDef_2300 η l j) fun σ => S.convexMeasureDef_4 (poly_eq_lem_2 S.T j E₁ E₂ σ)

def CoreArithmeticNs80 : Prop := ∀ {p : ℕ} [Fact p.Prime] [NeZero p] {CoreArithmeticNs632 : primeZmodDef_40 p} {n j : ℕ} {η l : ℝ}
    (S : ConvexMeasureIncNs CoreArithmeticNs632 n l η),
  MatrixLinearNs370.ConvexMeasureNs1122 p η l → IsCoreArithmeticExistsPred474 S → j < n → Le (S.T.G j) (S.T.G (j + 1)) ∧
    (ConvexMeasureStruct116 fun E => S.T.G (j + 1) E ⊞₂ S.T.G j E) ∧
    Le (fun E => S.T.G (j + 1) E ⊞₂ S.T.G j E) fun E => S.T.G (j + 1) E ⊞₂ S.T.G j E

def IsPrimeZmodLtPred2 : Prop := ∀ {p : ℕ} [Fact p.Prime] [NeZero p] {CoreArithmeticNs632 : primeZmodDef_40 p} {n j : ℕ} {η l : ℝ}
    (S : ConvexMeasureIncNs CoreArithmeticNs632 n l η)
  {E₁ E₂ : towerBound → ZMod (p ^ n)} (σ : ℤ), MatrixLinearNs370.ConvexMeasureNs1122 p η l → IsCoreArithmeticExistsPred474 S → j < n →
      MatrixLinearNs1134 (mvpoly_poly_eq_lem_28 E₁ E₂) →
  tensorLiouvilleDef_126 (poly_eq_lem_2 S.T j E₁ E₂ σ) (poly_eq_lem_2 S.T j E₁ E₂ 0 ⊞₂ poly_eq_lem_2 S.T j E₁ E₂ (-1)) =
           2 * coreArithmeticDef_2300 η l j ^ 2 - lo η l ^ 2 * absDef_16 η ∧
    dist (poly_eq_lem_2 S.T j E₁ E₂ 0 ⊞₂ poly_eq_lem_2 S.T j E₁ E₂ (-1)) ((2 : ℝ≥0) • poly_eq_lem_2 S.T j E₁ E₂ σ) ^ 2 =
        2 * lo η l ^ 2 * absDef_16 η

def IsPrimeZmodLePred8 : Prop := ∀ {p : ℕ} [Fact p.Prime] [NeZero p] {CoreArithmeticNs632 : primeZmodDef_40 p} {n j : ℕ} {t η l : ℝ}
    (S : ConvexMeasureIncNs CoreArithmeticNs632 n l η)
  {E₁ E₂ : towerBound → ZMod (p ^ n)} (σ : ℤ), ConvexMeasureNs326 p n t η l → IsCoreArithmeticExistsPred474 S → j < n → MatrixLinearNs1134 (mvpoly_poly_eq_lem_28 E₁ E₂) →
  dist ((matrix_linear_eq_lem_60 t)⁻¹ • IsConvexMeasureExistsPred82 p (coreArithmeticDef_22 (sum_exists_lem_32 t + 2)) (fun v => tendstoCardNcardDef v • poly_eq_lem_2 S.T j E₁ E₂ (coreArithmeticDef_22 _ v)) σ)
    (poly_eq_lem_2 S.T j E₁ E₂ σ) ≤ 3 * lo η l * (coreArithmeticDef_1102 t + t⁻¹ ^ 8)

def IsCoreArithmeticLePred166 : Prop := ∀ {p n j : ℕ} {t η l ε : ℝ}, ConvexMeasureNs326 p n t η l → j < n → 0 ≤ ε → ε ≤
    2 * t⁻¹ ^ 5 →
  10 ≤ coreArithmeticDef_2300 η l j ∧ lo η l * ε + 6 ≤ coreArithmeticDef_2300 η l j / 5 ∧
    (coreArithmeticDef_2300 η l j + lo η l * ε + 14) * coreArithmeticDef_262 t η l (coreArithmeticDef_2300 η l j) (lo η l * ε + 6) 9 ≤
      (1 + 3 / √t) * lo η l ^ 2 * absDef_16 η

structure ArtinGaloisNs1314 [K : ConvexMeasureSitesNs] (n : ℕ) (s : Sc) : Prop where
  order : 1 ≤ n
  exponent : 20 ≤ K.al
  ok : ConvexMeasureSitesNs.ConvexMeasureSitesNs2 s

def IsCoreArithmeticEqPred1024 : Prop := ∀ [ConvexMeasureSitesNs] {n : ℕ} {s : Sc} [ConvexMeasureBoxNs.AbelianHeightsNs314 (n : ℝ)] [ConvexMeasureBoxNs.AbelianHeightsNs314 ((10 : ℕ) : ℝ)],
    ArtinGaloisNs1314 n s →
  ∀ p : PolynomialRingsNs922 10 s.J, ConvexMeasureNs326 p.1 n (coeff_abs_eq_zero_lem s) (IsConvexMeasureLePred s) s.lam

def CoreArithmeticNs3340 : Prop := ∀ [ConvexMeasureSitesNs] {A : MatrixLinearNs110} {d : ConvexMeasureNs62 A} {C : ℝ} {n j : ℕ} {s : Sc}
    [ConvexMeasureBoxNs.AbelianHeightsNs314 (n : ℝ)]
  [ConvexMeasureBoxNs.AbelianHeightsNs314 ((10 : ℕ) : ℝ)] [ConvexMeasureBoxNs.AbelianHeightsNs314 C] {𝒮 : Arithmetic2.ConvexMeasureBoxNs.ConvexMeasureNs1988 A n 10 s} {ε₁ ε₂ D₁ D₂ : ℝ}
  (U : Arithmetic2.ConvexMeasureBoxNs.ConvexMeasureNs30 d 𝒮 j (sum_exists_lem_32 (coeff_abs_eq_zero_lem s) + 2) 1 ε₁ ε₂ D₁ D₂), d.IsLogLePred30 C →
      ArtinGaloisNs1314 n s → j < n →
  D₁ ≤ s.J ^ 2 / 2 → D₂ ≤ s.J ^ 2 / 2 → ∃ (y z : Fin (sum_exists_lem_32 (coeff_abs_eq_zero_lem s) + 2) → A.M.F) (R : ℕ) (r : ℝ),
      (R : ℝ) ≤ s.lam ^ 2 ∧
    (∀ v, A.ConvexMeasureReductionNs2 (z v) ∧ ConvexMeasureNs2026.ConvexMeasureNs836 (z v) R ∧ |(z v).integrable_integral_eq_of_tendsto_lem| ≤ 2 ∧ norm_integral_eq_of_measurable_lem (y v) = r ∧
        dist (z v) (tendstoCardNcardDef v • y v) ≤ 2 ∧
      dist (z v).matrix_linear_eq_lem_3254 (tendstoCardNcardDef v • y v) ≤ 2) ∧
    ∑ v, d.D (z v) ≤ matrix_linear_eq_lem_60 (coeff_abs_eq_zero_lem s) * (lo (IsConvexMeasureLePred s) s.lam * (D₁ + D₂ + s.lam ^ 5)) ∧
    ConvexMeasureNs2124 (ε₁ + ε₂ + s.convexMeasureDef_126 1) fun p => ∀ v,
      dist (A.primeDef_126 p.1 (y v)) ((𝒮 p).convexMeasureDef_4 (U.x p v)) ≤ lo (IsConvexMeasureLePred s) s.lam * (ε₁ + ε₂) + 5

def IsLogSumLePred14 : Prop := ∀ [ConvexMeasureSitesNs] {A : MatrixLinearNs110} {d : ConvexMeasureNs62 A} {C : ℝ} {s : Sc}
    [ConvexMeasureBoxNs.AbelianHeightsNs314 ((10 : ℕ) : ℝ)] [ConvexMeasureBoxNs.AbelianHeightsNs314 C]
  {k : ℕ} (z : Fin k → A.M.F) (R Q : ℕ) (hf : ∀ v, A.ConvexMeasureReductionNs2 (z v)) (hz : ∀ v, ConvexMeasureNs2026.ConvexMeasureNs836 (z v) R),
      d.IsLogLePred30 C →
  ConvexMeasureSitesNs.ConvexMeasureSitesNs2 s → 1 ≤ Q → (k : ℝ) ≤ s.lam → (R : ℝ) ≤ s.lam ^ 2 → Real.log Q ≤ 2 * s.J → ∑ v, d.D (z v) ≤
      s.J ^ 4 →
  ConvexMeasureNs2124 (2 * s.convexMeasureDef_126 1) fun p : PolynomialRingsNs922 10 s.J => ∀ x : Fin k → (A.res p.1).M.F,
    dist (A.primeDef_126 p.1 ((ConvexMeasureNs64.convexMeasureDef_222 z R hf hz).convex_measure_eq_lem_120 (primeDef (Q, 1))))
      (IsConvexMeasureExistsPred82 (K := AlgebraicClosure (ZMod p.1)) p.1 (coreArithmeticDef_22 k) x Q) ≤ ∑ v,
               dist (A.primeDef_126 p.1 (z v)) (x v) + 1

def IsLogExistsPred42 : Prop := ∀ [ConvexMeasureSitesNs] {A : MatrixLinearNs110} {d : ConvexMeasureNs62 A} {C : ℝ} {n j Q : ℕ} {s : Sc}
    [ConvexMeasureBoxNs.AbelianHeightsNs314 (n : ℝ)]
  [ConvexMeasureBoxNs.AbelianHeightsNs314 ((10 : ℕ) : ℝ)] [ConvexMeasureBoxNs.AbelianHeightsNs314 C] {𝒮 : Arithmetic2.ConvexMeasureBoxNs.ConvexMeasureNs1988 A n 10 s} {ε₁ ε₂ D₁ D₂ : ℝ}
  (U : Arithmetic2.ConvexMeasureBoxNs.ConvexMeasureNs30 d 𝒮 j (sum_exists_lem_32 (coeff_abs_eq_zero_lem s) + 2) 1 ε₁ ε₂ D₁ D₂), d.IsLogLePred30 C → ArtinGaloisNs1314 n s →
      j < n → 1 ≤ Q →
  Real.log Q ≤ 2 * s.J → ε₁ ≤ coreArithmeticDef_1504 s 5 → ε₂ ≤ coreArithmeticDef_1504 s 5 → D₁ ≤ s.J ^ 2 / 2 → D₂ ≤ s.J ^ 2 / 2 → ∃ h,
    IsRat d h (s.lam ^ 4) (matrix_linear_eq_lem_60 (coeff_abs_eq_zero_lem s) * lo (IsConvexMeasureLePred s) s.lam *
        (D₁ + D₂ + MatrixLinearNs108 s * Real.log Q + s.lam ^ 21)) ∧
    ConvexMeasureNs2124 (ε₁ + ε₂ + 3 * s.convexMeasureDef_126 1) fun p => dist (A.primeDef_126 p.1 h)
      ((𝒮 p).convexMeasureDef_4 (IsConvexMeasureExistsPred82 p.1 (coreArithmeticDef_22 _) (fun v => tendstoCardNcardDef v • U.x p v) Q)) ≤
          matrix_linear_eq_lem_60 (coeff_abs_eq_zero_lem s) * (lo (IsConvexMeasureLePred s) s.lam * (ε₁ + ε₂) + 14)

def IsLogExistsPred20 : Prop := ∀ [ConvexMeasureSitesNs] {A : MatrixLinearNs110} {d : ConvexMeasureNs62 A} {C : ℝ} {n j Q : ℕ} {s : Sc}
    [ConvexMeasureBoxNs.AbelianHeightsNs314 (n : ℝ)]
  [ConvexMeasureBoxNs.AbelianHeightsNs314 ((10 : ℕ) : ℝ)] [ConvexMeasureBoxNs.AbelianHeightsNs314 C] {𝒮 : Arithmetic2.ConvexMeasureBoxNs.ConvexMeasureNs1988 A n 10 s} {ε₁ ε₂ D₁ D₂ : ℝ}
  (U : Arithmetic2.ConvexMeasureBoxNs.ConvexMeasureNs30 d 𝒮 j (sum_exists_lem_32 (coeff_abs_eq_zero_lem s) + 2) 1 ε₁ ε₂ D₁ D₂), d.IsLogLePred30 C → ArtinGaloisNs1314 n s →
  (∀ p, IsCoreArithmeticExistsPred474 (𝒮 p)) → j < n → 1 ≤ Q → Real.log Q ≤ 2 * s.J → ε₁ ≤ coreArithmeticDef_1504 s 5 → ε₂ ≤ coreArithmeticDef_1504 s 5 → D₁ ≤
      s.J ^ 2 / 2 →
  D₂ ≤ s.J ^ 2 / 2 → ∃ w, IsRat d w (s.lam ^ 4) (D₁ + D₂ + MatrixLinearNs108 s * Real.log Q + s.lam ^ 21) ∧
    ConvexMeasureNs2124 (ε₁ + ε₂ + 3 * s.convexMeasureDef_126 1) fun p => dist (A.primeDef_126 p.1 w) ((𝒮 p).convexMeasureDef_4
      ((𝒮 p).T.PolynomialRingsNs2238 j 1 (mvpolyPolyDef_42 (U.E₁ p) (U.E₂ p) Q) ⊞₂ (𝒮 p).T.G j (U.E₂ p))) ≤
          ε₁ + ε₂ + 7 / 2 * coreArithmeticDef_1102 (coeff_abs_eq_zero_lem s)

def IsCoreArithmeticLePred : Prop := ∀ [ConvexMeasureSitesNs] {A : MatrixLinearNs110} {d : ConvexMeasureNs62 A} {C : ℝ} {n j : ℕ} {s : Sc}
    [ConvexMeasureBoxNs.AbelianHeightsNs314 (n : ℝ)]
  [ConvexMeasureBoxNs.AbelianHeightsNs314 ((10 : ℕ) : ℝ)] [ConvexMeasureBoxNs.AbelianHeightsNs314 C] (𝒮 : Arithmetic2.ConvexMeasureBoxNs.ConvexMeasureNs1988 A n 10 s) (z ε₁ ε₂ D₁ D₂ : ℝ),
      d.IsLogLePred30 C →
  ArtinGaloisNs1314 n s → (∀ p, IsCoreArithmeticExistsPred474 (𝒮 p)) → j < n → 30 * s.CoreArithmeticNs2686 n 10 ≤ z → z ≤ 2 * s.J → ε₁ ≤ coreArithmeticDef_1504 s 5 →
      ε₂ ≤ coreArithmeticDef_1504 s 5 →
  D₁ ≤ s.J ^ 2 / 2 → D₂ ≤ s.J ^ 2 / 2 →
  Arithmetic2.ConvexMeasureBoxNs.IsZmodPropPred26 d 𝒮 (fun p => (𝒮 p).T.G (j + 1)) (z / 2 + s.CoreArithmeticNs2686 n 10) ε₁ D₁ →
  Arithmetic2.ConvexMeasureBoxNs.IsZmodPropPred26 d 𝒮 (fun p => (𝒮 p).T.G j) (z - Real.log (IsLogExpEventuallyPred z)) ε₂ D₂ →
  Arithmetic2.ConvexMeasureBoxNs.IsZmodPropPred26 d 𝒮 (fun p => (𝒮 p).T.G (j + 1)) z (ε₁ + ε₂ + 4 * coreArithmeticDef_1102 (coeff_abs_eq_zero_lem s))
    (D₁ + D₂ + MatrixLinearNs108 s * Real.log (IsLogExpEventuallyPred z) + s.lam ^ 219)

def IsCoreArithmeticLePred186 : Prop := ∀ [K : ConvexMeasureSitesNs] {A : MatrixLinearNs110} {d : ConvexMeasureNs62 A} {C : ℝ} {n : ℕ} {s : Sc}
    [ConvexMeasureBoxNs.AbelianHeightsNs314 (n : ℝ)]
  [ConvexMeasureBoxNs.AbelianHeightsNs314 ((10 : ℕ) : ℝ)] [ConvexMeasureBoxNs.AbelianHeightsNs314 C] (𝒮 : Arithmetic2.ConvexMeasureBoxNs.ConvexMeasureNs1988 A n 10 s), d.IsLogLePred30 C →
      CoreArithmeticNs4020.MatrixLinearNs106 n 6 s →
  (∀ p, IsCoreArithmeticExistsPred474 (𝒮 p)) → ∀ j ≤ n, ∀ z : ℝ, s.CoreArithmeticNs2686 n 10 ≤ z → z ≤ 30 * s.CoreArithmeticNs2686 n 10 →
  Arithmetic2.ConvexMeasureBoxNs.IsZmodPropPred26 d 𝒮 (fun p => (𝒮 p).T.G j) z (2 * coreArithmeticDef_1504 s 6) (s.lam ^ 256)

def IsLogLePred20 : Prop := ∀ [K : ConvexMeasureSitesNs] {A : MatrixLinearNs110} {d : ConvexMeasureNs62 A} {C : ℝ} {n : ℕ} {s : Sc}
    [ConvexMeasureBoxNs.AbelianHeightsNs314 (n : ℝ)]
  [ConvexMeasureBoxNs.AbelianHeightsNs314 ((10 : ℕ) : ℝ)] [ConvexMeasureBoxNs.AbelianHeightsNs314 C] (𝒮 : Arithmetic2.ConvexMeasureBoxNs.ConvexMeasureNs1988 A n 10 s), d.IsLogLePred30 C →
      CoreArithmeticNs4020.MatrixLinearNs106 n 6 s →
  (∀ p, IsCoreArithmeticExistsPred474 (𝒮 p)) → 5 * (2 * Real.log s.J + 4) ^ n ≤ √(coeff_abs_eq_zero_lem s) → ∀ j ≤ n, ∀ z : ℝ,
      10 * s.CoreArithmeticNs2686 n 10 ≤ z →
  z ≤ 2 * s.J → Arithmetic2.ConvexMeasureBoxNs.IsZmodPropPred26 d 𝒮 (fun p => (𝒮 p).T.G j) z
    ((5 * (2 * Real.log s.J + 4) ^ j - 4) * coreArithmeticDef_1102 (coeff_abs_eq_zero_lem s))
    (MatrixLinearNs108 s * j * z + (2 * (2 * Real.log s.J + 4) ^ j - 1) * s.lam ^ 256)

def CombinatoricsGraphNs304 : Prop := IsPrimeSumExistsPred8 → CoreArithmeticNs3130 → IsPrimeSumEqZeroPred2
def CoreArithmeticConeNs4 : Prop := CoreArithmeticNs80 → IsPrimeZmodLtPred2
def CombinatoricsGraphConeNs : Prop := IsPrimeSumExistsPred8 → CoreArithmeticNs3130 → CombinatoricsGraphFieldNs6 → IsPrimeZmodLtPred8 → IsPrimeZmodLtPred2 → IsPrimeZmodLePred8
def CombinatoricsGraphNs686 : Prop := IsCoreArithmeticEqPred1024 → CoreArithmeticNs3340 → IsLogSumLePred14 → IsPrimeZmodLtPred8 → IsPrimeSumEqZeroPred2 → IsCoreArithmeticLePred166 →
    IsLogExistsPred42
def CoreArithmeticNs2204 : Prop := IsCoreArithmeticEqPred1024 → IsLogExistsPred42 → IsPrimeZmodLePred8 → IsLogExistsPred20
def IsCoreArithmeticEqPred788 : Prop := IsLogExistsPred20 → IsCoreArithmeticLePred
def CoreArithmeticNs1286 : Prop :=
  CoreArithmeticNs4020.IsCoreArithmeticLePred426 → CoreArithmeticNs4020.IsCoreArithmeticLePred92 → CoreArithmeticNs4020.IsCoreArithmeticLePred458 → CoreArithmeticNs4020.IsAbsExistsPred244 → IsCoreArithmeticLePred186
def IsCoreArithmeticEqPred2502 : Prop := IsCoreArithmeticLePred186 → IsCoreArithmeticLePred → IsLogLePred20

theorem core_arithmetic_prop_lem_2946 (num : CoreArithmeticNs4020.IsCoreArithmeticLePred426) (zero : CoreArithmeticNs4020.IsCoreArithmeticLePred92) (succ : CoreArithmeticNs4020.IsCoreArithmeticLePred458)
    (small : CoreArithmeticNs4020.IsAbsExistsPred244) (det_eq_lem_278 : CoreArithmeticNs3130) (test : IsPrimeSumExistsPred8) (two : CombinatoricsGraphFieldNs6)
    (lines : IsPrimeZmodLtPred8)
    (cons : CoreArithmeticNs80) (h_step_hyp_57180 : IsCoreArithmeticLePred166) (exp_eventually_lem_18 : IsCoreArithmeticEqPred1024) (IsConvexMeasureExistsPred58 : CoreArithmeticNs3340)
    (red : IsLogSumLePred14)
    (defect : CombinatoricsGraphNs304) (zmodZmodDef_70 : CoreArithmeticConeNs4) (schemes_curves_prop_lem_482 : CombinatoricsGraphConeNs) (polynomial_rings_mem_of_has_deriv_deriv_lem : CombinatoricsGraphNs686)
    (fibre : CoreArithmeticNs2204)
    (matrixDef_316 : IsCoreArithmeticEqPred788) (least : CoreArithmeticNs1286) (sizes : IsCoreArithmeticEqPred2502) : IsLogLePred20 :=
  sizes (least num zero succ small) (matrixDef_316
      (fibre exp_eventually_lem_18 (polynomial_rings_mem_of_has_deriv_deriv_lem exp_eventually_lem_18 IsConvexMeasureExistsPred58 red lines (defect test det_eq_lem_278) h_step_hyp_57180)
    (schemes_curves_prop_lem_482 test det_eq_lem_278 two lines (zmodZmodDef_70 cons))))

end Arithmetic2.E.CoreArithmeticNs3914
