module
public import Proofs.AbelianHeights.CorollariesAbelianHeightsNs90Part2
public import Proofs.PolynomialRings.CorollariesHelpersPolynomialRingsIff
public import Proofs.AbelianHeights.CorollariesAbelianHeights192Part2
public import Proofs.PolynomialRings.CorollariesPolyIdealSum
public import Proofs.CoreArithmetic.CorollariesCoreArithmeticEqPart13
public import Proofs.MatrixLinear.CorollariesSumEqZero
public import Proofs.AbelianHeights.CorollariesHelpersDetZmodEq
public import Proofs.AbelianHeights.CorollariesZmodNeZeroPart5
public import Proofs.AbelianHeights.CorollariesSumEq40Part3

@[expose] public section

namespace Corollaries

open AbcStatement IsDedekindDomain NumberField Real Module UpperHalfPlane Matrix
open scoped MatrixGroups Classical

private lemma det_eq_of_matrix_lem_46 {p : ℕ} (g : SL(2, ℤ)) : (g.1.map ((↑) : ℤ → ZMod p)).det = 1 := by
  have h := (Int.castRingHom (ZMod p)).map_det g.1
  rw [g.2, map_one] at h
  exact h.symm

private lemma abelian_heights_eq_of_matrix_det_lem_6 {p : ℕ} {ε : ZMod p} (hε : ε = 1 ∨ ε = -1)
    {M : Matrix (Fin 2) (Fin 2) (ZMod p)} (hM : M.det = 1) : (ε • M)⁻¹ = ε • M⁻¹ := by
  have hu : IsUnit M.det := by rw [hM]; exact isUnit_one
  have h_step_hyp_15482 : ε * ε = 1 := by rcases hε with rfl | rfl <;> ring
  refine Matrix.inv_eq_left_inv ?_
  rw [Matrix.smul_mul, Matrix.mul_smul, smul_smul, h_step_hyp_15482, one_smul, Matrix.nonsing_inv_mul _ hu]

variable {F L : Type} [Field F] [NumberField F] [Field L] [NumberField L] [Algebra F L]
  [FiniteDimensional F L] [IsGalois F L]

theorem abelian_heights_prop_of_prime_lem_8
    (h_mem_hyp_660 : IsPrimeZmodEqPred4) (h_le_hyp_7008 : IsPrimeZmodExistsPred2) (h_eq_hyp_5290 : IsPrimeZmodNeZeroPred2) (val_fld_4384 : IsPrimeZmodEqPred12)
    (h_step_hyp_20798 : IsPrimeZmodExistsPred22) (h_step_hyp_22306 : IsMvpolyPolySumExistsPred4) (h_step_hyp_9506 : IsMatrixPrimeCardExistsPred) (h_mem_hyp_3164 : IsAbelianHeightsIffPred10)
    (h_mem_hyp_1868 : IsAnalyticOrderEqZeroPred) (matrix_eq_zero_lem_168 : IsAbelianHeightsEqPred250) (h_subset_hyp_124 : MvpolyPolyCoeffStruct14) (h_step_hyp_9322 : PolyIdealHasSumStruct2)
    (h_lt_hyp_898 : PolyIdealHasSumStruct) (h_le_hyp_5894 : MvpolyPolyIdealStruct30)
    {W₁ W₂ : WeierstrassCurve F} (hΔ₁ : W₁.Δ ≠ 0) (h_ne_zero_hyp_408 : W₂.Δ ≠ 0) {p : ℕ} [Fact p.Prime]
    (hp : 1000 ≤ p) {ι : L →+* ℂ} {ζ : L} (hζ : IsPrimitiveRoot ζ p) (P₁ : IsMvpolyPolyInfPlaceExistsPred4 F L W₁ p ι ζ)
    (P₂ : IsMvpolyPolyInfPlaceExistsPred4 F L W₂ p ι ζ) {t : ZMod p} {N A r : ℕ} {b : Fin r → ℍ → ℂ}
    {β : Fin r → ℕ → matrixZmodPrimeDef p} {n : ℕ}
    {m : Matrix (Fin 2) (Fin 2) (ZMod p) → Fin r → Fin r → matrixZmodPrimeDef p}
    {R : Matrix (Fin 2) (Fin 2) (ZMod p) → ℍ → ℍ → ℂ} (hR : ConvexMeasureNs256 t N A r b β n m R)
    (ψ : Matrix (Fin 2) (Fin 2) (ZMod p)) (hψ : ψ.det = t) (ρ : L) (hρ : ι ρ = R ψ P₁.τ P₂.τ)
    {w : HeightOneSpectrum (𝓞 L)} {v : HeightOneSpectrum (𝓞 F)} (hwv : IsPrimeSpectrumIdealPrimeSpectrumEqPred w v)
    (h_le_hyp_9886 : valPrimeSpectrumDef_6 v (6 * p : F) = 0)
    (h₁ : 0 < -valPrimeSpectrumDef_6 v (jInv W₁) ∧ -valPrimeSpectrumDef_6 v (jInv W₁) < p)
    (h₂ : 0 < -valPrimeSpectrumDef_6 v (jInv W₂) ∧ -valPrimeSpectrumDef_6 v (jInv W₂) < p)
    {Ω : Type} [Field Ω] [IsAlgClosed Ω] [Algebra L Ω] (ν : AddValuation Ω (WithTop ℝ))
    (hν : ∀ y : L, y ≠ 0 → ν (algebraMap L Ω y) = ((valPrimeSpectrumDef_6 w y : ℝ) : WithTop ℝ))
    (κ : matrixZmodPrimeDef p →+* L) (hκ : ∀ z, ι (κ z) = z) (Λ : ℝ) :
    ∃ Λ' : ℝ, ∀ (x₁ x₂ : Ω) (g₁ g₂ : SL(2, ℤ)),
      ν x₁ = (((primeSpectrumIdealPrimeSpectrumDef (F := F) w : ℝ) * (-valPrimeSpectrumDef_6 v (jInv W₁) : ℤ) / p : ℝ) :
        WithTop ℝ) →
      ν x₂ = (((primeSpectrumIdealPrimeSpectrumDef (F := F) w : ℝ) * (-valPrimeSpectrumDef_6 v (jInv W₂) : ℤ) / p : ℝ) :
        WithTop ℝ) →
      AbelianHeightsNs90 P₁.e ν κ x₁ g₁ Λ' → AbelianHeightsNs90 P₂.e ν κ x₂ g₂ Λ' →
      ∃ D₀ : ℕ, ∀ D, D₀ ≤ D → ((Λ : ℝ) : WithTop ℝ) ≤
        ν (algebraMap L Ω ((n : L) * ρ) * x₁ ^ A * x₂ ^ A -
          primeDef_46 ((algebraMap L Ω).comp κ) (fun a b' => ∑ i, ∑ i',
            m (g₂.1.map ((↑) : ℤ → ZMod p) * ψ * (g₁.1.map ((↑) : ℤ → ZMod p))⁻¹) i i' *
              β i a * β i' b') x₁ x₂ D) := by
  obtain ⟨c, -, hc⟩ := core_arithmetic_eq_lem_14348
  obtain ⟨h_step_hyp_34694, hB₁⟩ := abelian_heights_prop_of_prime_spectrum_prime_lem_8 h_le_hyp_7008 h_step_hyp_9506 hΔ₁ hp P₁ h_le_hyp_9886 h₁.1 ν hν
    κ ((primeSpectrumIdealPrimeSpectrumDef (F := F) w : ℝ) * (-valPrimeSpectrumDef_6 v (jInv W₁) : ℤ) / p)
  obtain ⟨h_step_hyp_13960, hB₂⟩ := abelian_heights_prop_of_prime_spectrum_prime_lem_8 h_le_hyp_7008 h_step_hyp_9506 h_ne_zero_hyp_408 hp P₂ h_le_hyp_9886 h₂.1 ν hν
    κ ((primeSpectrumIdealPrimeSpectrumDef (F := F) w : ℝ) * (-valPrimeSpectrumDef_6 v (jInv W₂) : ℤ) / p)
  obtain ⟨h_step_hyp_40736, hJt⟩ := abelian_heights_prop_of_matrix_prime_lem h_mem_hyp_660 h_le_hyp_7008 matrix_eq_zero_lem_168 h_le_hyp_5894 hΔ₁ h_ne_zero_hyp_408 hp P₁ P₂ hR ψ hψ ρ hρ hwv
    h_le_hyp_9886 h₁ h₂ ν hν κ hκ hc (max Λ (max h_step_hyp_34694 h_step_hyp_13960))
  obtain ⟨Λ₁, hJ₁⟩ := abelian_heights_prop_of_prime_spectrum_prime_lem_24 h_le_hyp_7008 val_fld_4384 h_step_hyp_20798 matrix_eq_zero_lem_168 hΔ₁ hp P₁ hwv h_le_hyp_9886 h₁ ν hν κ hc h_step_hyp_40736
  obtain ⟨Λ₂, h_le_hyp_5118⟩ := abelian_heights_prop_of_prime_spectrum_prime_lem_24 h_le_hyp_7008 val_fld_4384 h_step_hyp_20798 matrix_eq_zero_lem_168 h_ne_zero_hyp_408 hp P₂ hwv h_le_hyp_9886 h₂ ν hν κ hc h_step_hyp_40736
  refine ⟨max (max Λ₁ Λ₂) (max h_step_hyp_34694 h_step_hyp_13960), fun x₁ x₂ g₁ g₂ hx₁ hx₂ hm₁ hm₂ => ?_⟩
  obtain ⟨k₁, k₂, hk₁, hk₂, D₀, hD⟩ := hJt x₁ x₂ hx₁ hx₂
    (hJ₁ x₁ g₁ hx₁ (hm₁.mono (le_trans (le_max_left _ _) (le_max_left _ _))))
    (h_le_hyp_5118 x₂ g₂ hx₂ (hm₂.mono (le_trans (le_max_right _ _) (le_max_left _ _))))
  obtain ⟨ε₁, hε₁, he₁⟩ := hB₁ x₁ g₁ k₁ hx₁
    (hm₁.mono (le_trans (le_max_left _ _) (le_max_right _ _)))
    (hk₁.mono (le_trans (le_max_left _ _) (le_max_right _ _)))
  obtain ⟨ε₂, hε₂, he₂⟩ := hB₂ x₂ g₂ k₂ hx₂
    (hm₂.mono (le_trans (le_max_right _ _) (le_max_right _ _)))
    (hk₂.mono (le_trans (le_max_right _ _) (le_max_right _ _)))
  set G₁ := g₁.1.map ((↑) : ℤ → ZMod p) with hG₁
  set G₂ := g₂.1.map ((↑) : ℤ → ZMod p) with hG₂
  have hψ' : (G₂ * ψ * G₁⁻¹).det = t := by
    rw [Matrix.det_mul, Matrix.det_mul, Matrix.det_nonsing_inv, hG₁, hG₂, det_eq_of_matrix_lem_46,
      det_eq_of_matrix_lem_46, Ring.inverse_one, hψ, one_mul, mul_one]
  have h_eq_hyp_8270 : k₂.1.map ((↑) : ℤ → ZMod p) * ψ * (k₁.1.map ((↑) : ℤ → ZMod p))⁻¹ =
      G₂ * ψ * G₁⁻¹ ∨
      k₂.1.map ((↑) : ℤ → ZMod p) * ψ * (k₁.1.map ((↑) : ℤ → ZMod p))⁻¹ = -(G₂ * ψ * G₁⁻¹) := by
    rw [he₁, he₂, abelian_heights_eq_of_matrix_det_lem_6 (M := G₁) hε₁ (det_eq_of_matrix_lem_46 g₁)]
    rcases hε₁ with rfl | rfl <;> rcases hε₂ with rfl | rfl
    · left
      simp
    · right
      simp
    · right
      simp
    · left
      simp
  refine ⟨D₀, fun D h_eq_hyp_3386 => le_trans (WithTop.coe_le_coe.2 (le_max_left Λ (max h_step_hyp_34694 h_step_hyp_13960))) ?_⟩
  have hΛ := hD D h_eq_hyp_3386
  rcases h_eq_hyp_8270 with h_eq_hyp_8270 | h_eq_hyp_8270
  · rwa [h_eq_hyp_8270] at hΛ
  · rw [h_eq_hyp_8270] at hΛ
    simpa only [hR.sum_eq_of_matrix_det_lem_22 hψ'] using hΛ

end Corollaries
