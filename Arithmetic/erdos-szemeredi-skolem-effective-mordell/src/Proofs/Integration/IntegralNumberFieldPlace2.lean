module
public import Proofs.Integration.IntegralLinIndepComplex

@[expose] public section

noncomputable section
namespace AuxNs3019.AuxNs4405
open Finset NumberField IsDedekindDomain

section auxDef_7069
variable {K ι : Type} [Fintype ι]

def aux_sym_127 (b : K → ℝ) (Y : Finset K) : ℝ := ∑ u ∈ Y, b u ^ 2

def aux_sym_134 (b : ι → K → ℝ) (Y : Finset K) : ℝ := ∑ i, aux_sym_127 (b i) Y

def aux_sym_257 (b : ι → K → ℝ) (Z : Finset (ι → K)) : ℝ := ∑ z ∈ Z, ∏ i, b i (z i)

def AuxNs28 (A : Finset K) (b : ι → K → ℝ) : Prop := ∀ i, (∀ u, 0 ≤ b i u) ∧ aux_sym_127 (b i) A ≤ 1

def AuxNs4074 (A : Finset K) (Z : Finset (ι → K)) (L : ℝ) : Prop :=
  ∀ b : ι → K → ℝ, (∀ i u, 0 ≤ b i u) → aux_sym_257 b Z ≤ L * ∏ i, √(aux_sym_127 (b i) A)

variable [AddCommGroup K]

def finsetSumDef_67 (A : Finset K) (Z : Finset (ι → K)) : Prop := ∀ z ∈ Z, (∀ i, z i ∈ A) ∧ ∑ i, z i = 0

def AuxNs203 (n : ℕ) (A : Finset K) (M : ℝ) : Prop :=
  0 ≤ M ∧ ∀ (ι : Type) [Fintype ι], Fintype.card ι = n → ∀ Z : Finset (ι → K), finsetSumDef_67 A Z → AuxNs4074 A Z M

open Classical in
def aux_decl_317 (A : Finset K) (b : ι → K → ℝ) (s : K) : ℝ :=
  aux_sym_257 b {x ∈ Fintype.piFinset fun _ => A | ∑ i, x i = s}

def finsetSumDef_73 (l : ℕ) (z : ι → K) : Prop := ∀ τ : Finset ι, #τ = l → ∑ i ∈ τ, z i ≠ 0

end auxDef_7069

def sumDef_57 {α C : Type} [Fintype C] (ω : C → ℝ) (χ : C → α → Bool) (u u' : α) : ℝ := ∑ c with χ c u ≠ χ c u', ω c

def aux_sym_1582 (f : ℝ → ℝ → ℂ) (ξ : ℤ × ℤ) : ℂ := ∫ x in (0 : ℝ)..1, ∫ y in (0 : ℝ)..1,
  f x y * Complex.exp (-(2 * Real.pi * Complex.I * (ξ.1 * x + ξ.2 * y)))

variable {K : Type} [Field K]

def aux_sym_61 (v : Valuation K (WithZero (Multiplicative ℤ))) (x : K) : ℤ := -WithZero.log (v x)

def aux_sym_2126 (v : Valuation K (WithZero (Multiplicative ℤ))) (t t' : K) : ℤ :=
  max 0 (max (aux_sym_61 v (t - 1)) (aux_sym_61 v (t' - 1)))

structure AuxNs183 (K : Type) [Field K] : Type 1 where
  P : Type
  [fintype : Fintype P]
  val : P → Valuation K (WithZero (Multiplicative ℤ))
  w : P → ℝ
  w_nonneg : ∀ p, 0 ≤ w p
  aux_sym_2528 : K →+* K
  Γ : Set K
  fld_2351 : ∀ u ∈ Γ, u * aux_sym_2528 u = 1
  div_mem : ∀ u ∈ Γ, ∀ u' ∈ Γ, u / u' ∈ Γ

attribute [instance] AuxNs183.fintype

namespace AuxNs183
variable (X : AuxNs183 K)

def size (u : K) : ℝ := ∑ p, (|aux_sym_61 (X.val p) u| : ℤ) * X.w p

def aux_decl_250 {ι : Type} [Fintype ι] (z : ι → K) : ℝ := ∑ i, X.size (z i)

def aux_sym_10485 {ι : Type} [Fintype ι] (o : K) (z : ι → K) : ℝ := ∑ i, X.size (z i / o)

open Classical in
def aux_sym_5421 (S : Finset X.P) (σ u : K) (p : X.P) : ℤ :=
  aux_sym_2126 (X.val p) (u / σ) (u * X.aux_sym_2528 σ) -
    if p ∉ S ∧ aux_sym_61 (X.val p) σ = 0 ∧ aux_sym_61 (X.val p) (X.aux_sym_2528 σ) = 0 ∧
      (aux_sym_61 (X.val p) u ≠ 0 ∨ aux_sym_2126 (X.val p) (u / σ) (u * X.aux_sym_2528 σ) ≠ 0) then 1 else 0

def aux_sym_10171 (S : Finset X.P) (σ u : K) : ℝ := ∑ p, X.aux_sym_5421 S σ u p * X.w p

open Classical in
def auxDef_12766 {ι : Type} (S : Finset X.P) (I : Finset ι) (z : ι → K) : ℝ :=
  ∑ p with p ∉ S ∧ ∀ i ∈ I, aux_sym_61 (X.val p) (z i) ≠ 0, X.w p

def aux_sym_2265 (A : Finset K) (r : ℕ) (V : ℝ) : Finset K := {u ∈ A | V ≤ r * X.size u ∧ X.size u < 2 * V}

def AuxNs1384 (q B : ℕ) : Prop := (∀ U : Finset K, (∀ u ∈ U, u ∈ X.Γ ∧ X.size u ≤ q) → #U ≤ B) ∧
  ∀ (V : ℝ) (S : Finset X.P) (ι : Type) (τ : Finset ι) (z : ι → K) (U : Finset K), 1 ≤ V → ∑ p ∈ S, X.w p ≤ q * V →
    #τ ≤ q → (∀ i ∈ τ, z i ∈ X.Γ ∧ X.size (z i) ≤ 2 * V) → ∑ i ∈ τ, z i ≠ 0 →
    (∀ u ∈ U, u ∈ X.Γ ∧ X.size u ≤ 2 * V ∧ (u = ∑ i ∈ τ, z i ∨ V ≤ q * X.aux_sym_10171 S (∑ i ∈ τ, z i) u)) → #U ≤ B

structure AuxNs1802 (A : Finset K) (l q B : ℕ) (M M₀ : ℝ) : Prop where
  mem : ∀ u ∈ A, u ∈ X.Γ
  neg : ∀ u ∈ A, -u ∈ A
  two_le : 2 ≤ l
  bound : AuxNs203 (2 * l) A M
  lower : AuxNs203 (2 * l - 2) A M₀
  aux_sym_3750 : X.AuxNs1384 q B

end AuxNs183

def auxDef_13270 (n ρ r t q : ℕ) : Prop := 0 < ρ ∧ 4 * ρ * n ^ 5 * 2 ^ n ≤ r ∧ 0 < t ∧ 2 * n * t ^ 2 ≤ q ∧ r ≤ q

def auxDef_14148 (n r t B : ℕ) (M M₀ : ℝ) : ℝ := 2 * n ^ 3 * r / t * M + n ^ 3 * 2 ^ n * √(B * M₀ * M)

def aux_sym_4393 [NumberField K] (p : HeightOneSpectrum (𝓞 K)) : ℝ := Real.log (Ideal.absNorm p.asIdeal)

def numberFieldPlaceRingHomDef_6 [NumberField K] (aux_sym_2528 : K →+* K) (Q : Finset (HeightOneSpectrum (𝓞 K))) : AuxNs183 K where
  P := Q
  val p := p.1.valuation K
  w p := aux_sym_4393 p.1
  w_nonneg _ := Real.log_natCast_nonneg _
  aux_sym_2528 := aux_sym_2528
  Γ := {u | u * aux_sym_2528 u = 1 ∧ (∀ v : InfinitePlace K, v u = 1) ∧ ∀ p ∉ Q, p.valuation K u = 1}
  fld_2351 _ h := h.1
  div_mem u h u' h' := ⟨by rw [map_div₀, div_mul_div_comm, h.1, h'.1, div_one],
    fun v => by rw [map_div₀, h.2.1, h'.2.1, div_one], fun p hp => by rw [map_div₀, h.2.2 p hp, h'.2.2 p hp, div_one]⟩

open Classical in
def numberFieldSumDef_6 [NumberField K] {k : ℕ} (s a : K) (t : Fin k → K) (E : ℝ) : Prop :=
  ∀ Q : Finset (HeightOneSpectrum (𝓞 K)), (∀ p ∉ Q, p.valuation K s = 1 ∧ ∀ j, p.valuation K (t j) = 1) →
    ∑ p ∈ Q, ((∑ j, aux_sym_2126 (p.valuation K) (t j) (a * t j)) - if p.valuation K s ≠ 1 ∨ ∃ j,
      p.valuation K (t j) ≠ 1 ∨ aux_sym_2126 (p.valuation K) (t j) (a * t j) ≠ 0 then 1 else 0 : ℤ) * aux_sym_4393 p ≤ E

def aux_decl_469 [NumberField K] {k : ℕ} (s a : K) (t : Fin k → K) : ℝ := Height.logHeight₁ s + Height.logHeight₁ a +
  ∑ j, (Height.logHeight₁ (t j) + Height.logHeight₁ (t j - 1) + Height.logHeight₁ (a * t j - 1))

end AuxNs3019.AuxNs4405
