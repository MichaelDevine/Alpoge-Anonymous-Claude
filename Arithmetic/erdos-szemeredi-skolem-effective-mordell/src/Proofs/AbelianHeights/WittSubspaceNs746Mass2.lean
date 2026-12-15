module
public import Proofs.MatrixLinear.WittSubspaceNs746LinIndepNorm

@[expose] public section

noncomputable section
namespace Corollaries.WittSubspaceNs746
open Finset NumberField IsDedekindDomain

section IsMvpolyPolyLogHeightExistsPred22
variable {K ι : Type} [Fintype ι]

def mass_2 (b : K → ℝ) (Y : Finset K) : ℝ := ∑ u ∈ Y, b u ^ 2

def matrix_linear_eq_lem_60 (b : ι → K → ℝ) (Y : Finset K) : ℝ := ∑ i, mass_2 (b i) Y

def mvpolyPolyIdealDef (b : ι → K → ℝ) (Z : Finset (ι → K)) : ℝ := ∑ z ∈ Z, ∏ i, b i (z i)

def ConvexMeasureNs12 (A : Finset K) (b : ι → K → ℝ) : Prop := ∀ i, (∀ u, 0 ≤ b i u) ∧ mass_2 (b i) A ≤ 1

def CoreArithmeticNs2390 (A : Finset K) (Z : Finset (ι → K)) (L : ℝ) : Prop :=
  ∀ b : ι → K → ℝ, (∀ i u, 0 ≤ b i u) → mvpolyPolyIdealDef b Z ≤ L * ∏ i, √(mass_2 (b i) A)

variable [AddCommGroup K]

def IsSumEqZeroPred18 (A : Finset K) (Z : Finset (ι → K)) : Prop := ∀ z ∈ Z, (∀ i, z i ∈ A) ∧ ∑ i, z i = 0

def ConvexMeasureNs48 (n : ℕ) (A : Finset K) (M : ℝ) : Prop :=
  0 ≤ M ∧ ∀ (ι : Type) [Fintype ι], Fintype.card ι = n → ∀ Z : Finset (ι → K), IsSumEqZeroPred18 A Z → CoreArithmeticNs2390 A Z M

open Classical in
def core_arithmetic_eq_lem_212 (A : Finset K) (b : ι → K → ℝ) (s : K) : ℝ :=
  mvpolyPolyIdealDef b {x ∈ Fintype.piFinset fun _ => A | ∑ i, x i = s}

def IsSumNeZeroPred18 (l : ℕ) (z : ι → K) : Prop := ∀ τ : Finset ι, #τ = l → ∑ i ∈ τ, z i ≠ 0

end IsMvpolyPolyLogHeightExistsPred22

def sumDef_158 {α C : Type} [Fintype C] (ω : C → ℝ) (χ : C → α → Bool) (u u' : α) : ℝ := ∑ c with χ c u ≠ χ c u', ω c

def artinGaloisDef_268 (f : ℝ → ℝ → ℂ) (ξ : ℤ × ℤ) : ℂ := ∫ x in (0 : ℝ)..1, ∫ y in (0 : ℝ)..1,
  f x y * Complex.exp (-(2 * Real.pi * Complex.I * (ξ.1 * x + ξ.2 * y)))

variable {K : Type} [Field K]

def nat_deg_exists_lem (v : Valuation K (WithZero (Multiplicative ℤ))) (x : K) : ℤ := -WithZero.log (v x)

def convex_measure_eq_lem_1400 (v : Valuation K (WithZero (Multiplicative ℤ))) (t t' : K) : ℤ :=
  max 0 (max (nat_deg_exists_lem v (t - 1)) (nat_deg_exists_lem v (t' - 1)))

structure AbelianHeightsNs12 (K : Type) [Field K] : Type 1 where
  P : Type
  [fintype : Fintype P]
  val : P → Valuation K (WithZero (Multiplicative ℤ))
  w : P → ℝ
  w_nonneg : ∀ p, 0 ≤ w p
  IsPolynomialRingsExistsPred102 : K →+* K
  Γ : Set K
  prop_fld_1862 : ∀ u ∈ Γ, u * IsPolynomialRingsExistsPred102 u = 1
  div_mem : ∀ u ∈ Γ, ∀ u' ∈ Γ, u / u' ∈ Γ

attribute [instance] AbelianHeightsNs12.fintype

namespace AbelianHeightsNs12
variable (X : AbelianHeightsNs12 K)

def size (u : K) : ℝ := ∑ p, (|nat_deg_exists_lem (X.val p) u| : ℤ) * X.w p

def computable_eq_lem_26 {ι : Type} [Fintype ι] (z : ι → K) : ℝ := ∑ i, X.size (z i)

def MatrixLinearNs2798 {ι : Type} [Fintype ι] (o : K) (z : ι → K) : ℝ := ∑ i, X.size (z i / o)

open Classical in
def wittSubspaceDef_534 (S : Finset X.P) (σ u : K) (p : X.P) : ℤ :=
  convex_measure_eq_lem_1400 (X.val p) (u / σ) (u * X.IsPolynomialRingsExistsPred102 σ) -
    if p ∉ S ∧ nat_deg_exists_lem (X.val p) σ = 0 ∧ nat_deg_exists_lem (X.val p) (X.IsPolynomialRingsExistsPred102 σ) = 0 ∧
      (nat_deg_exists_lem (X.val p) u ≠ 0 ∨ convex_measure_eq_lem_1400 (X.val p) (u / σ) (u * X.IsPolynomialRingsExistsPred102 σ) ≠ 0) then 1 else 0

def core_arithmetic_eq_lem_23790 (S : Finset X.P) (σ u : K) : ℝ := ∑ p, X.wittSubspaceDef_534 S σ u p * X.w p

open Classical in
def coreArithmeticDef_2618 {ι : Type} (S : Finset X.P) (I : Finset ι) (z : ι → K) : ℝ :=
  ∑ p with p ∉ S ∧ ∀ i ∈ I, nat_deg_exists_lem (X.val p) (z i) ≠ 0, X.w p

def zmod_eq_of_measurable_lem_2 (A : Finset K) (r : ℕ) (V : ℝ) : Finset K := {u ∈ A | V ≤ r * X.size u ∧ X.size u < 2 * V}

def FewOptimal (q B : ℕ) : Prop := (∀ U : Finset K, (∀ u ∈ U, u ∈ X.Γ ∧ X.size u ≤ q) → #U ≤ B) ∧
  ∀ (V : ℝ) (S : Finset X.P) (ι : Type) (τ : Finset ι) (z : ι → K) (U : Finset K), 1 ≤ V → ∑ p ∈ S, X.w p ≤ q * V →
    #τ ≤ q → (∀ i ∈ τ, z i ∈ X.Γ ∧ X.size (z i) ≤ 2 * V) → ∑ i ∈ τ, z i ≠ 0 →
    (∀ u ∈ U, u ∈ X.Γ ∧ X.size u ≤ 2 * V ∧ (u = ∑ i ∈ τ, z i ∨ V ≤ q * X.core_arithmetic_eq_lem_23790 S (∑ i ∈ τ, z i) u)) → #U ≤ B

structure MatrixLinearNs708 (A : Finset K) (l q B : ℕ) (M M₀ : ℝ) : Prop where
  mem : ∀ u ∈ A, u ∈ X.Γ
  neg : ∀ u ∈ A, -u ∈ A
  two_le : 2 ≤ l
  bound : ConvexMeasureNs48 (2 * l) A M
  lower : ConvexMeasureNs48 (2 * l - 2) A M₀
  abs_sum_le_of_matrix_det_lem : X.FewOptimal q B

end AbelianHeightsNs12

def IsCoreArithmeticLePred478 (n ρ r t q : ℕ) : Prop := 0 < ρ ∧ 4 * ρ * n ^ 5 * 2 ^ n ≤ r ∧ 0 < t ∧ 2 * n * t ^ 2 ≤ q ∧ r ≤ q

def polynomialRingsDef_1244 (n r t B : ℕ) (M M₀ : ℝ) : ℝ := 2 * n ^ 3 * r / t * M + n ^ 3 * 2 ^ n * √(B * M₀ * M)

def logNorm [NumberField K] (p : HeightOneSpectrum (𝓞 K)) : ℝ := Real.log (Ideal.absNorm p.asIdeal)

def primeSpectrumDef_34 [NumberField K] (IsPolynomialRingsExistsPred102 : K →+* K) (Q : Finset (HeightOneSpectrum (𝓞 K))) : AbelianHeightsNs12 K where
  P := Q
  val p := p.1.valuation K
  w p := logNorm p.1
  w_nonneg _ := Real.log_natCast_nonneg _
  IsPolynomialRingsExistsPred102 := IsPolynomialRingsExistsPred102
  Γ := {u | u * IsPolynomialRingsExistsPred102 u = 1 ∧ (∀ v : InfinitePlace K, v u = 1) ∧ ∀ p ∉ Q, p.valuation K u = 1}
  prop_fld_1862 _ h := h.1
  div_mem u h u' h' := ⟨by rw [map_div₀, div_mul_div_comm, h.1, h'.1, div_one],
    fun v => by rw [map_div₀, h.2.1, h'.2.1, div_one], fun p hp => by rw [map_div₀, h.2.2 p hp, h'.2.2 p hp, div_one]⟩

open Classical in
def InfPlaceFinPlaceLogHeightStruct4 [NumberField K] {k : ℕ} (s a : K) (t : Fin k → K) (E : ℝ) : Prop :=
  ∀ Q : Finset (HeightOneSpectrum (𝓞 K)), (∀ p ∉ Q, p.valuation K s = 1 ∧ ∀ j, p.valuation K (t j) = 1) →
    ∑ p ∈ Q, ((∑ j, convex_measure_eq_lem_1400 (p.valuation K) (t j) (a * t j)) - if p.valuation K s ≠ 1 ∨ ∃ j,
      p.valuation K (t j) ≠ 1 ∨ convex_measure_eq_lem_1400 (p.valuation K) (t j) (a * t j) ≠ 0 then 1 else 0 : ℤ) * logNorm p ≤ E

def abelian_heights_le_lem_32 [NumberField K] {k : ℕ} (s a : K) (t : Fin k → K) : ℝ := Height.logHeight₁ s + Height.logHeight₁ a +
  ∑ j, (Height.logHeight₁ (t j) + Height.logHeight₁ (t j - 1) + Height.logHeight₁ (a * t j - 1))

end Corollaries.WittSubspaceNs746
