import Mathlib
import Proofs.AbelianHeights.AbelianHeightsNs446AffineHeight
import Proofs.PolynomialRings.PolynomialRingsNs360AlgebraicNumbers
import Proofs.ComplexAnalytic.TensorLiouvilleNs66MvpolyPolyMvpoly

set_option autoImplicit false
set_option maxSynthPendingDepth 3

namespace PolynomialRingsNs1492

open NumberField IsDedekindDomain

noncomputable section

open Classical in
def IsPrimeSpectrumIdealNormIdealExistsPred12 (K : Type) [Field K] [NumberField K] {ι : Type} (x : ι → K) : ℝ :=
  ∏ᶠ v : HeightOneSpectrum (𝓞 K),
    if ∃ i j : ι, v.valuation K (x i) ≠ v.valuation K (x j) then (Ideal.absNorm v.asIdeal : ℝ) else 1

def finrankLogDef (K : Type) [Field K] [NumberField K] {ι : Type} (x : ι → K) : ℝ :=
  Real.log (IsPrimeSpectrumIdealNormIdealExistsPred12 K x) / (Module.finrank ℚ K : ℝ)

def abelianHeightsDef_144 (A : ℝ) (B : ℕ) (K₀ K : Type) [Field K₀] [NumberField K₀] [Field K] [NumberField K]
    {ι : Type} (x : ι → K) : ℝ :=
  A * (finrankLogDef K x + AbelianHeightsNs446.discrFinrankLogDef K) + A * (Module.finrank ℚ K : ℝ) ^ B * (1 + AbelianHeightsNs446.discrFinrankLogDef K₀)

def IsFinrankSumExistsPred2 : Prop :=
  ∀ m μ : ℕ, ∃ (A : ℝ) (B : ℕ), ∀ (K₀ K : Type) [Field K₀] [NumberField K₀] [Field K] [NumberField K]
    [Algebra K₀ K], Module.finrank K₀ K ≤ μ → ∀ x : Fin (m + 1) → K, (∀ i, x i ≠ 0) →
      ∑ i, x i = 0 → ∃ i j : Fin (m + 1), i ≠ j ∧ AbelianHeightsNs446.affineHeight (x i / x j) ≤ abelianHeightsDef_144 A B K₀ K x

def IsFinrankSumExistsPred8 : Prop :=
  ∀ m : ℕ, ∃ (A : ℝ) (B : ℕ), ∀ (K : Type) [Field K] [NumberField K] (x : Fin (m + 1) → K),
    (∀ i, x i ≠ 0) → ∑ i, x i = 0 → ∃ i j : Fin (m + 1), i ≠ j ∧
      AbelianHeightsNs446.affineHeight (x i / x j) ≤ A * (finrankLogDef K x + AbelianHeightsNs446.discrFinrankLogDef K + (Module.finrank ℚ K : ℝ) ^ B)

def IsFinrankSumExistsPred4 : Prop :=
  ∀ m μ : ℕ, ∃ (A : ℝ) (B : ℕ), ∀ (K₀ K : Type) [Field K₀] [NumberField K₀] [Field K] [NumberField K]
    [Algebra K₀ K], Module.finrank K₀ K ≤ μ → ∀ x : Fin (m + 1) → K, ∑ i, x i = 0 →
      (∀ S : Finset (Fin (m + 1)), S.Nonempty → S ≠ Finset.univ → ∑ i ∈ S, x i ≠ 0) →
        ∀ i j : Fin (m + 1), AbelianHeightsNs446.affineHeight (x i / x j) ≤ abelianHeightsDef_144 A B K₀ K x

def IsAbelianHeightsEqPred584 : Prop := IsFinrankSumExistsPred4 → IsFinrankSumExistsPred2

def IsAbelianHeightsEqPred306 : Prop := IsFinrankSumExistsPred8 → IsFinrankSumExistsPred2

def prod_eq_lem_2 {F : Type} [Field F] {n : ℕ} (a : Fin n → ℤ) (x : Fin n → F) : F := ∏ i, x i ^ a i

def WittSubspaceNs24 {n : ℕ} (q : Ideal (MvPolynomial (Fin n) ℂ)) : Prop :=
  q.IsPrime ∧ ∀ i : Fin n, MvPolynomial.X i ∉ q

def artinGaloisDef_1596 {n : ℕ} (q : Ideal (MvPolynomial (Fin n) ℂ)) : Set (Fin n → ℂ) :=
  {x | x ∈ PolynomialRingsNs360.mvpolyPolyDef_1024 q ∧ ∀ i, x i ≠ 0}

def mvpolyPolyIdealDef_108 {n : ℕ} (Y : Set (Fin n → ℂ)) : ℕ :=
  Module.finrank ℤ (Submodule.span ℤ {a : Fin n → ℤ | ∀ x ∈ Y, prod_eq_lem_2 a x = 1})

def defect {n : ℕ} (q : Ideal (MvPolynomial (Fin n) ℂ)) : ℤ :=
  (n : ℤ) - (mvpolyPolyIdealDef_108 (artinGaloisDef_1596 q) : ℤ) - (TensorLiouvilleNs66.mvpolyPolyMvpolyDef_206 q : ℤ)

def IsMvpolyPolyIdealExistsPred176 : Prop :=
  IsFinrankSumExistsPred2 → ∀ (n : ℕ) (p : Ideal (MvPolynomial (Fin n) ℂ)), WittSubspaceNs24 p →
    ∃ S : Finset (Fin n → ℤ), (∀ a ∈ S, a ≠ 0) ∧
      ∀ (Λ : Submodule ℤ (Fin n → ℤ)) (q : Ideal (MvPolynomial (Fin n) ℂ)), WittSubspaceNs24 q → p ≤ q →
        (∀ a ∈ Λ, ∀ x ∈ artinGaloisDef_1596 q, prod_eq_lem_2 a x = 1) →
        TensorLiouvilleNs66.mvpolyPolyMvpolyDef_206 p < TensorLiouvilleNs66.mvpolyPolyMvpolyDef_206 q + Module.finrank ℤ Λ →
          ∃ a ∈ S, ∀ x ∈ artinGaloisDef_1596 q, prod_eq_lem_2 a x = 1

def IsMvpolyPolyIdealExistsPred86 : Prop :=
  IsFinrankSumExistsPred2 → ∀ (n : ℕ) (p : Ideal (MvPolynomial (Fin n) ℂ)), WittSubspaceNs24 p → ∀ e : ℤ,
    ∃ Qs : Finset (Ideal (MvPolynomial (Fin n) ℂ)),
      (∀ q ∈ Qs, WittSubspaceNs24 q ∧ p ≤ q ∧ defect q < e) ∧
        ∀ q : Ideal (MvPolynomial (Fin n) ℂ), WittSubspaceNs24 q → p ≤ q → defect q < e → ∃ q' ∈ Qs, q' ≤ q

def IsMvpolyPolyIdealLePred22 : Prop :=
  IsFinrankSumExistsPred2 → ∀ (n : ℕ) (p : Ideal (MvPolynomial (Fin n) ℂ)), WittSubspaceNs24 p →
    {q : Ideal (MvPolynomial (Fin n) ℂ) | WittSubspaceNs24 q ∧ p ≤ q ∧
      ∀ q' : Ideal (MvPolynomial (Fin n) ℂ), WittSubspaceNs24 q' → p ≤ q' → q' < q →
        defect q < defect q'}.Finite

theorem mvpoly_poly_ideal_ne_zero_lem_12 (n : ℕ) : WittSubspaceNs24 (⊥ : Ideal (MvPolynomial (Fin n) ℂ)) :=
  ⟨Ideal.isPrime_bot, fun i h => MvPolynomial.X_ne_zero i (Ideal.mem_bot.1 h)⟩

theorem matrix_linear_eq_lem_2398 {F : Type} [Field F] {n : ℕ} (a b : Fin n → ℤ) (x : Fin n → F) (hx : ∀ i, x i ≠ 0) :
    prod_eq_lem_2 (a + b) x = prod_eq_lem_2 a x * prod_eq_lem_2 b x := by
  unfold prod_eq_lem_2
  rw [← Finset.prod_mul_distrib]
  exact Finset.prod_congr rfl fun i _ => zpow_add₀ (hx i) _ _

theorem matrix_linear_eq_lem_4824 {F : Type} [Field F] {n : ℕ} (x : Fin n → F) : prod_eq_lem_2 0 x = 1 := by
  simp [prod_eq_lem_2]

end

end PolynomialRingsNs1492
