import Mathlib
import Proofs.Weierstrass.WeierstrassNumberFieldPoly
import Proofs.MvPolynomial.MvpolyPolyIdeal13
import Proofs.Derivation.DerivationMvpolyMatrix46

set_option autoImplicit false
set_option maxSynthPendingDepth 3

namespace AuxNs4326

open NumberField IsDedekindDomain

noncomputable section

open Classical in
def numberFieldIdealProdDef (K : Type) [Field K] [NumberField K] {ι : Type} (x : ι → K) : ℝ :=
  ∏ᶠ v : HeightOneSpectrum (𝓞 K),
    if ∃ i j : ι, v.valuation K (x i) ≠ v.valuation K (x j) then (Ideal.absNorm v.asIdeal : ℝ) else 1

def numberFieldFinrankLogDef_22 (K : Type) [Field K] [NumberField K] {ι : Type} (x : ι → K) : ℝ :=
  Real.log (numberFieldIdealProdDef K x) / (Module.finrank ℚ K : ℝ)

def aux_sym_1651 (A : ℝ) (B : ℕ) (K₀ K : Type) [Field K₀] [NumberField K₀] [Field K] [NumberField K]
    {ι : Type} (x : ι → K) : ℝ :=
  A * (numberFieldFinrankLogDef_22 K x + aux_sym_8266.numberFieldFinrankLogDef_31 K) + A * (Module.finrank ℚ K : ℝ) ^ B * (1 + aux_sym_8266.numberFieldFinrankLogDef_31 K₀)

def numberFieldFinrankSumDef : Prop :=
  ∀ m μ : ℕ, ∃ (A : ℝ) (B : ℕ), ∀ (K₀ K : Type) [Field K₀] [NumberField K₀] [Field K] [NumberField K]
    [Algebra K₀ K], Module.finrank K₀ K ≤ μ → ∀ x : Fin (m + 1) → K, (∀ i, x i ≠ 0) →
      ∑ i, x i = 0 → ∃ i j : Fin (m + 1), i ≠ j ∧ aux_sym_8266.aux_decl_372 (x i / x j) ≤ aux_sym_1651 A B K₀ K x

def numberFieldFinrankSumDef_5 : Prop :=
  ∀ m : ℕ, ∃ (A : ℝ) (B : ℕ), ∀ (K : Type) [Field K] [NumberField K] (x : Fin (m + 1) → K),
    (∀ i, x i ≠ 0) → ∑ i, x i = 0 → ∃ i j : Fin (m + 1), i ≠ j ∧
      aux_sym_8266.aux_decl_372 (x i / x j) ≤ A * (numberFieldFinrankLogDef_22 K x + aux_sym_8266.numberFieldFinrankLogDef_31 K + (Module.finrank ℚ K : ℝ) ^ B)

def numberFieldFinrankFinsetDef_3 : Prop :=
  ∀ m μ : ℕ, ∃ (A : ℝ) (B : ℕ), ∀ (K₀ K : Type) [Field K₀] [NumberField K₀] [Field K] [NumberField K]
    [Algebra K₀ K], Module.finrank K₀ K ≤ μ → ∀ x : Fin (m + 1) → K, ∑ i, x i = 0 →
      (∀ S : Finset (Fin (m + 1)), S.Nonempty → S ≠ Finset.univ → ∑ i ∈ S, x i ≠ 0) →
        ∀ i j : Fin (m + 1), aux_sym_8266.aux_decl_372 (x i / x j) ≤ aux_sym_1651 A B K₀ K x

def auxDef_6934 : Prop := numberFieldFinrankFinsetDef_3 → numberFieldFinrankSumDef

def auxDef_3732 : Prop := numberFieldFinrankSumDef_5 → numberFieldFinrankSumDef

def aux_sym_176 {F : Type} [Field F] {n : ℕ} (a : Fin n → ℤ) (x : Fin n → F) : F := ∏ i, x i ^ a i

def AuxNs104 {n : ℕ} (q : Ideal (MvPolynomial (Fin n) ℂ)) : Prop :=
  q.IsPrime ∧ ∀ i : Fin n, MvPolynomial.X i ∉ q

def aux_sym_10817 {n : ℕ} (q : Ideal (MvPolynomial (Fin n) ℂ)) : Set (Fin n → ℂ) :=
  {x | x ∈ aux_sym_1422.mvpolyIdealComplexDef_50 q ∧ ∀ i, x i ≠ 0}

def finrankSubmoduleComplexDef_5 {n : ℕ} (Y : Set (Fin n → ℂ)) : ℕ :=
  Module.finrank ℤ (Submodule.span ℤ {a : Fin n → ℤ | ∀ x ∈ Y, aux_sym_176 a x = 1})

def aux_sym_3781 {n : ℕ} (q : Ideal (MvPolynomial (Fin n) ℂ)) : ℤ :=
  (n : ℤ) - (finrankSubmoduleComplexDef_5 (aux_sym_10817 q) : ℤ) - (aux_sym_2662.mvpolyIdealComplexDef_34 q : ℤ)

def mvpolyFinrankSubmoduleDef_2 : Prop :=
  numberFieldFinrankSumDef → ∀ (n : ℕ) (p : Ideal (MvPolynomial (Fin n) ℂ)), AuxNs104 p →
    ∃ S : Finset (Fin n → ℤ), (∀ a ∈ S, a ≠ 0) ∧
      ∀ (Λ : Submodule ℤ (Fin n → ℤ)) (q : Ideal (MvPolynomial (Fin n) ℂ)), AuxNs104 q → p ≤ q →
        (∀ a ∈ Λ, ∀ x ∈ aux_sym_10817 q, aux_sym_176 a x = 1) →
        aux_sym_2662.mvpolyIdealComplexDef_34 p < aux_sym_2662.mvpolyIdealComplexDef_34 q + Module.finrank ℤ Λ →
          ∃ a ∈ S, ∀ x ∈ aux_sym_10817 q, aux_sym_176 a x = 1

def mvpolyIdealComplexDef_31 : Prop :=
  numberFieldFinrankSumDef → ∀ (n : ℕ) (p : Ideal (MvPolynomial (Fin n) ℂ)), AuxNs104 p → ∀ e : ℤ,
    ∃ Qs : Finset (Ideal (MvPolynomial (Fin n) ℂ)),
      (∀ q ∈ Qs, AuxNs104 q ∧ p ≤ q ∧ aux_sym_3781 q < e) ∧
        ∀ q : Ideal (MvPolynomial (Fin n) ℂ), AuxNs104 q → p ≤ q → aux_sym_3781 q < e → ∃ q' ∈ Qs, q' ≤ q

def auxDef_11480 : Prop :=
  numberFieldFinrankSumDef → ∀ (n : ℕ) (p : Ideal (MvPolynomial (Fin n) ℂ)), AuxNs104 p →
    {q : Ideal (MvPolynomial (Fin n) ℂ) | AuxNs104 q ∧ p ≤ q ∧
      ∀ q' : Ideal (MvPolynomial (Fin n) ℂ), AuxNs104 q' → p ≤ q' → q' < q →
        aux_sym_3781 q < aux_sym_3781 q'}.Finite

theorem aux_lem_20259 (n : ℕ) : AuxNs104 (⊥ : Ideal (MvPolynomial (Fin n) ℂ)) :=
  ⟨Ideal.isPrime_bot, fun i h => MvPolynomial.X_ne_zero i (Ideal.mem_bot.1 h)⟩

theorem aux_eq_lem_2993 {F : Type} [Field F] {n : ℕ} (a b : Fin n → ℤ) (x : Fin n → F) (hx : ∀ i, x i ≠ 0) :
    aux_sym_176 (a + b) x = aux_sym_176 a x * aux_sym_176 b x := by
  unfold aux_sym_176
  rw [← Finset.prod_mul_distrib]
  exact Finset.prod_congr rfl fun i _ => zpow_add₀ (hx i) _ _

theorem aux_lem_11527 {F : Type} [Field F] {n : ℕ} (x : Fin n → F) : aux_sym_176 0 x = 1 := by
  simp [aux_sym_176]

end

end AuxNs4326
