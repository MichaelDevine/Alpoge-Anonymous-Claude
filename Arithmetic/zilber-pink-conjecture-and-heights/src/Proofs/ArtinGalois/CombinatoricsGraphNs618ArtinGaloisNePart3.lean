module
public import Proofs.ArtinGalois.CombinatoricsGraphNs618SchemesCurvesNs116
public import Proofs.ArtinGalois.CombinatoricsGraphNs618ArtinGaloisExistsPart5

namespace PlacedTensorLiouville.CombinatoricsGraphNs618
end PlacedTensorLiouville.CombinatoricsGraphNs618
open PlacedTensorLiouville.CombinatoricsGraphNs618

@[expose] public section

noncomputable section
open scoped NNReal NumberField
namespace AnalyticZeroFree.Field.Quantitative.ConvexMeasureNs1894
open PlacedTensorLiouville PlacedTensorLiouville.MatrixLinearNs370 CoreArithmeticNs3666 AnalyticZeroFree.Field AnalyticZeroFree.Field.Quantitative

variable {L : Type} [Field L] [NumberField L] [IsGalois ℚ L] {w : CombinatoricsGraphNs232 L} {sc : CoreArithmeticNs3364} {g : CoreArithmeticNs2422} {c : ℕ}
  {σ₀ σ₁ : Type} [Fintype σ₀] [DecidableEq σ₀] [Fintype σ₁] [DecidableEq σ₁]
  {h_step_hyp_47426 h_step_hyp_44734 : Type} [Fintype h_step_hyp_47426] [DecidableEq h_step_hyp_47426] [Fintype h_step_hyp_44734] [DecidableEq h_step_hyp_44734]
  {N : ℕ} [NeZero N] {AlgebraicNumbers : σ₀ ⊕ σ₁ → ℕ} [∀ γ, NeZero (AlgebraicNumbers γ)]

theorem artin_galois_ne_lem_88 (MatrixLinearNs2022 : ArtinGaloisNs2146 w sc g c σ₀ σ₁ h_step_hyp_47426 h_step_hyp_44734 N AlgebraicNumbers) (hc : 1000 ≤ c) {P v : ℕ} (hP : (P : ℝ) ≤ sc.T)
    (core_arithmetic_eq_lem_15176 : v ≤ P) :
    card_abs_prod_le_lem (fun o => w.artinGaloisDef_1058 1 (w.zmodDef_188 1 MatrixLinearNs2022.X (fun o => ((v : ℤ) : 𝓞 L) * w.artinGaloisDef_1058 1 (MatrixLinearNs2022.U (.inr MatrixLinearNs2022.j)) o)) o ≠
      w.artinGaloisDef_1058 1 MatrixLinearNs2022.X o + ((v : ℤ) : 𝓞 L) * w.artinGaloisDef_1058 1 (MatrixLinearNs2022.U (.inr MatrixLinearNs2022.j)) o) ≤ (sc.T ^ 901)⁻¹ := by
  have hT := sc.artin_galois_le_lem_1846
  have val_fld_2864 : 0 < sc.T := by linarith
  have val_fld_5822 : 1 ≤ sc.T := by linarith
  have hv' : |((v : ℤ))| ≤ ((P : ℕ) : ℤ) + 2 := by
    rw [abs_of_nonneg (by positivity)]
    omega
  refine (ArtinGaloisNs3206.card_ne_of_abs_lem_2 MatrixLinearNs2022 (v : ℤ) hv').trans ?_
  have hD : (Fintype.card w.D : ℝ) ≤ sc.T := by
    have h1 : (1 : ℝ) ≤ Fintype.card (Option (σ₀ ⊕ σ₁)) := Nat.one_le_cast.mpr Fintype.card_pos
    have h2 := MatrixLinearNs2022.card
    have h0 : (0 : ℝ) ≤ Fintype.card w.D := Nat.cast_nonneg _
    nlinarith
  have hP2 : (P : ℝ) + 2 ≤ 2 * sc.T := by linarith
  have hN := MatrixLinearNs2022.val_fld_5894.1
  have hc' : 2 * sc.T ^ 2 * sc.T ^ 901 ≤ sc.T ^ c := by
    calc 2 * sc.T ^ 2 * sc.T ^ 901 ≤ sc.T * sc.T ^ 2 * sc.T ^ 901 := by gcongr; linarith
      _ = sc.T ^ 904 := by ring
      _ ≤ sc.T ^ c := pow_le_pow_right₀ val_fld_5822 (by omega)
  have h_le_hyp_1950 : (0 : ℝ) < N := by exact_mod_cast Nat.pos_of_ne_zero (NeZero.ne N)
  have h_prime_mem_hyp_6 : (0 : ℝ) < sc.T ^ 901 := by positivity
  rw [div_le_iff₀ h_le_hyp_1950, inv_mul_eq_div, le_div_iff₀ h_prime_mem_hyp_6]
  push_cast
  have hQ : (0 : ℝ) ≤ AlgebraicNumbers (.inr MatrixLinearNs2022.j) := Nat.cast_nonneg _
  calc (Fintype.card w.D : ℝ) * ((P + 2) * AlgebraicNumbers (.inr MatrixLinearNs2022.j)) * sc.T ^ 901
        = ((Fintype.card w.D : ℝ) * (P + 2)) * sc.T ^ 901 * AlgebraicNumbers (.inr MatrixLinearNs2022.j) := by ring
    _ ≤ (sc.T * (2 * sc.T)) * sc.T ^ 901 * AlgebraicNumbers (.inr MatrixLinearNs2022.j) := by gcongr
    _ = 2 * sc.T ^ 2 * sc.T ^ 901 * AlgebraicNumbers (.inr MatrixLinearNs2022.j) := by ring
    _ ≤ sc.T ^ c * AlgebraicNumbers (.inr MatrixLinearNs2022.j) := by gcongr
    _ = AlgebraicNumbers (.inr MatrixLinearNs2022.j) * sc.T ^ c := by ring
    _ ≤ N := hN

end AnalyticZeroFree.Field.Quantitative.ConvexMeasureNs1894
