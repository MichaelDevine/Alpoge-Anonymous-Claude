import Proofs.MatrixLinear.CoreArithmeticNs2522CoreArithmeticLe
import Proofs.ArtinGalois.CoreArithmeticNs2522ArtinGaloisIff
import Proofs.AbelianHeights.AbelianHeightsNs168
import Proofs.MatrixLinear.AbelianHeightsMvpolyPolyMatrix

namespace Arithmetic2.AbelianHeights

open CoreArithmeticNs2522 Module NumberField

theorem polynomial_rings_dvd_lem_54 : IsMatrixLtPred8 := by
  intro g M hM hd
  have hL : coreArithmeticDef_1530 g ∣ M := (dvd_mul_right _ _).trans hd
  have h₄ : 4 ∣ M :=
    (Dvd.dvd.mul_right (pow_dvd_pow 2 (show 2 ≤ g + 4 by omega)) _).trans hL
  obtain ⟨δ, hδ⟩ := polynomial_rings_exists_lem_836 hM (Nat.le_of_dvd hM hL) h₄
  refine ⟨matrix_linear_eq_lem_12384 hM.ne' hd,
    fun τ h L _ _ i y hy hζ _ F _ _ ρ hρ s τ' σ ε h' hε ker k ⟨c, hc⟩ => ?_⟩
  exact artin_galois_mem_of_ideal_lem_2 hM h hρ (matrix_linear_eq_lem_12384 hM.ne' hd τ h L i y hy hζ).1
    (artin_galois_prop_of_norm_lem_12 hM (even_iff_two_dvd.2 (.trans (by decide) h₄))
      (hδ τ h L i y hy F ρ hρ) h' hε ker hc)

theorem matrix_exists_lem_288 (g : ℕ) : 0 < polynomialRingsDef_48 g := by
  unfold polynomialRingsDef_48 coreArithmeticDef_1530 polynomialRingsDef_776
  positivity

theorem polynomial_rings_prop_of_matrix_lem_24 {g M : ℕ} (hM : 0 < M) (hd : polynomialRingsDef_48 g ∣ M)
    {τ : Matrix (Fin g) (Fin g) ℂ} (hτ : Siegel τ) (L : Type) [Field L] [NumberField L]
    (i : L →+* ℂ) (y : CoreArithmeticNs3768 g M → L) (hy : IsAbelianHeightsExistsPred10 i (matrixDef_668 M τ) y)
    (hζ : ∃ ζ : L, IsPrimitiveRoot ζ (M ^ 2)) : IsMatrixPropPred16 L i τ M :=
  ((polynomial_rings_dvd_lem_54 g M hM hd).1 τ hτ L i y hy hζ).1

theorem polynomial_rings_prop_lem_82 {g M : ℕ} (hM : 0 < M) (hd : polynomialRingsDef_48 g ∣ M) :
    IsMvpolyPolyMatrixExistsPred18 g M hM :=
  (polynomial_rings_dvd_lem_54 g M hM hd).2

def IsMvpolyPolyFinrankExistsPred70 : Prop :=
  ∀ (g : ℕ) (ε : ℝ), 0 < ε → ∃ M₀ : ℕ, 0 < M₀ ∧ ∀ M : ℕ, ∀ hM : 0 < M, M₀ ∣ M → ∀ d : ℕ,
    ∃ C : ℝ, ∀ τ : Matrix (Fin g) (Fin g) ℂ, Siegel τ →
    ∀ (L : Type) [Field L] [NumberField L] (i : L →+* ℂ) (y : CoreArithmeticNs3768 g M → L),
      finrank ℚ L = d → IsAbelianHeightsExistsPred10 i (matrixDef_668 M τ) y →
      (∃ ζ : L, IsPrimitiveRoot ζ (M ^ 2)) →
      ∀ (F : Type) [Field F] [Algebra L F] (ρ : MvPolynomial (CoreArithmeticNs3768 g M) L →ₐ[L] F),
        IsMvpolyPolyPropPred40 L i τ M F ρ → ∀ m : AbelianHeightsNs168 L (mvpolyPolyDef_804 hM ρ) g, m.Regular2 →
          m.mvpolyPolyIdealDef_80 ≤ (((g + ε) * Real.log |(discr L : ℝ)| + C : ℝ) : EReal)

theorem polynomial_rings_prop_lem_1566 (h : IsMvpolyPolyFinrankExistsPred100) :
    IsMvpolyPolyFinrankExistsPred70 := by
  intro g ε hε
  obtain ⟨M₀, h_step_hyp_8892, hM⟩ := h g ε hε
  refine ⟨M₀ * polynomialRingsDef_48 g, Nat.mul_pos h_step_hyp_8892 (matrix_exists_lem_288 g), fun M hM' hd d => ?_⟩
  obtain ⟨C, hC⟩ := hM M hM' ((dvd_mul_right _ _).trans hd) d
  exact ⟨C, fun τ hτ L _ _ i y IsPolyCoeffNatDegLePred6 hy hζ F _ _ ρ hρ m hm =>
    hC τ hτ L i y IsPolyCoeffNatDegLePred6 hy hζ
      (polynomial_rings_prop_of_matrix_lem_24 hM' ((dvd_mul_left _ _).trans hd) hτ L i y hy hζ)
      F ρ hρ m hm⟩


theorem polynomial_rings_eq_lem_7242 : IsMatrixLinearExistsPred394 :=
  fun g => ⟨polynomialRingsDef_48 g, matrix_exists_lem_288 g, fun _ hM hd _ hτ L _ _ i y hy hζ =>
    (polynomial_rings_prop_of_matrix_lem_24 hM hd hτ L i y hy hζ).ge⟩

end Arithmetic2.AbelianHeights

