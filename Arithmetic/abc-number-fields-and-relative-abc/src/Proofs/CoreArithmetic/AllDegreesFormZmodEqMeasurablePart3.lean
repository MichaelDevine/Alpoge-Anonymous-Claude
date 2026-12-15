import Proofs.MatrixLinear.AllDegreesFormFieldSubmoduleExistsPred112Part2

noncomputable section
namespace Arithmetic2.AllDegreesForm
open NumberField Module

section ConvexMeasureNs2232
variable (F : Type) [Field F] [NumberField F]
def zmod_eq_of_measurable_lem : ℕ := Nat.clog 2 (finrank ℚ F) + 2
def logDef_62 : ℝ := Real.log (3 * finrankExpDef_4 F) + discrFinrankLogDef_4 F
end ConvexMeasureNs2232

def value_2 {R : Type} [CommRing R] {r : ℕ} (s : Fin r → R) (c : Finset (Fin r) → ℤ) : R :=
  ∑ J, (c J : R) * absProdMatrixDef s ∅ J

structure ExpAbsStruct14 {F : Type} [Field F] [NumberField F] {r : ℕ} (s : Fin r → 𝓞 F) (Λ : ℝ) :
    Prop where
  lift : ∀ x : 𝓞 F, ∃ c, value_2 s c = x ∧ ∀ J, |(c J : ℝ)| ≤ Real.exp Λ * (1 + house (x : F))
  sum_ne_zero_of_abs_lem : ∀ x : Finset (Fin r) → ℝ, (∀ φ : F →+* ℂ, ∑ J,
      (x J : ℂ) * absProdMatrixDef (fun i => φ (s i)) ∅ J = 0) →
    ∃ c, value_2 s c = 0 ∧ ∀ J, |x J - c J| ≤ Real.exp Λ

def MatrixExpStruct : Prop := ∀ (F : Type) [Field F] [NumberField F],
    ∃ (r : ℕ) (s : Fin r → 𝓞 F), r ≤ 7 * zmod_eq_of_measurable_lem F ∧
  (∀ i, house ((s i : 𝓞 F) : F) ≤ Real.exp (200 * zmod_eq_of_measurable_lem F * logDef_62 F)) ∧
  ExpAbsStruct14 s (10 ^ 5 * zmod_eq_of_measurable_lem F ^ 2 * logDef_62 F)

def matrixDef_302 {R : Type} [CommRing R] {r m : ℕ} (s : Fin r → R)
    (g : Matrix (CardStruct74 m r) (CardStruct74 m r) R) (I : CardStruct74 m r)
    (c : Finset (Fin r) → ℤ) : R := ∑ I', g I I' * ∑ J, (c J : R) * absProdMatrixDef s I'.1 J

def PolynomialRingsNs1378 {r : ℕ} (ℓ : ℝ) (c : Finset (Fin r) → ℤ) (B : ℝ) : Prop :=
  ∀ J, |(c J : ℝ)| * Real.exp (ℓ * J.card) ≤ B

structure MatrixDetStruct22 {F : Type} [Field F] [NumberField F] {r : ℕ} (s : Fin r → 𝓞 F) (m : ℕ)
    (ℓ H E : ℝ) where
  g : Matrix (CardStruct74 m r) (CardStruct74 m r) (𝓞 F)
  unit : IsUnit g.det
  adapted : ∀ I I', g I I' ≠ 0 → I'.1.card ≤ I.1.card
  rank : CardStruct74 m r → ℕ
  rank_inj : Function.Injective rank
  step : CardStruct74 m r → 𝓞 F
  core_arithmetic_ne_lem_160 : ∀ I, step I ≠ 0 ∧ house ((step I : 𝓞 F) : F) ≤ Real.exp H
  wt : CardStruct74 m r → ℝ
  core_arithmetic_le_lem_4040 : ∀ I, |wt I| ≤ H
  shift : ∀ I (N : ℤ), ∃ c, value_2 s c = 0 ∧ matrixDef_302 s g I c = N * step I ∧
      (∀ I', rank I < rank I' → matrixDef_302 s g I' c = 0) ∧
    PolynomialRingsNs1378 ℓ c (|(N : ℝ)| * Real.exp (wt I) + Real.exp H)
  total : ∑ I, ((m : ℝ) - I.1.card) * (wt I - ℓ * I.1.card) ≤ E

structure ExpAbsStruct6 (F : Type) [Field F] [NumberField F] (n K : ℕ) (H T : ℝ) where
  r : ℕ
  r_le : r ≤ 40 * n * zmod_eq_of_measurable_lem F
  s : Fin r → 𝓞 F
  ℓ : ℝ
  inf_place_exp_le_lem_6 : ∀ i, house ((s i : 𝓞 F) : F) ≤ Real.exp ℓ
  weight : 0 ≤ ℓ ∧ ℓ * r ≤ H
  off : ∀ i (v : ℤ), |v| ≤ K → s i ≠ v
  lift : ∀ x : 𝓞 F, ∃ c, value_2 s c = x ∧ PolynomialRingsNs1378 ℓ c (Real.exp T * house (x : F) + Real.exp H)
  flag : ∀ m, m ≤ n → MatrixDetStruct22 s m ℓ H (n ^ 5 * logDef_62 F + T)

def logDef_54 (F : Type) [Field F] [NumberField F] (n K : ℕ) : ℝ :=
  10 ^ 12 * n ^ 6 * zmod_eq_of_measurable_lem F ^ 2 * (logDef_62 F + Real.log (K + 1))
def coreArithmeticDef_722 (F : Type) [Field F] [NumberField F] (n : ℕ) : ℝ := (100 * n * zmod_eq_of_measurable_lem F) ^ (n + 3)

def CoreArithmeticStruct464 : Prop := ∀ (F : Type) [Field F] [NumberField F] (n K : ℕ), 0 < n →
  Nonempty (ExpAbsStruct6 F n K (logDef_54 F n K) (coreArithmeticDef_722 F n))

end Arithmetic2.AllDegreesForm
