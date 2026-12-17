module
public import Proofs.Matrix.MatrixZmodPrime16

public section

namespace aux_sym_5167.AuxNs105.aux_sym_66

open AuxNs3019 Complex Matrix
open UpperHalfPlane hiding I
open scoped MatrixGroups ModularForm Real

variable {p : ℕ} [Fact p.Prime]

private lemma complex_exp_lem_26 (τ : ℍ) (s k : ℕ) (hsk : 3 + s = 2 * k) :
    (-I * (τ : ℂ)) ^ (3 / 2 : ℂ) * Complex.sqrt (τ : ℂ) ^ s * (τ : ℂ) ^ (-(k : ℤ)) =
      exp (log (-I) * (3 / 2)) := by
  have hτ : (τ : ℂ) ≠ 0 := τ.ne_zero
  have hI : (-I : ℂ) ≠ 0 := neg_ne_zero.mpr I_ne_zero
  have h_step_21392 : arg (-I) + arg (τ : ℂ) ∈ Set.Ioc (-π) π := by
    rw [arg_neg_I]
    have h0 : 0 ≤ arg (τ : ℂ) := arg_nonneg_iff.mpr τ.im_pos.le
    have h1 : arg (τ : ℂ) ≤ π := arg_le_pi _
    constructor <;> linarith [Real.pi_pos]
  have hk : (τ : ℂ) ^ k = exp (k * log τ) := by rw [exp_nat_mul, exp_log hτ]
  rw [cpow_def_of_ne_zero (mul_ne_zero hI hτ), log_mul hI hτ h_step_21392, sqrt_eq_exp hτ, ← exp_nat_mul,
    _root_.zpow_neg, zpow_natCast, hk, ← exp_neg, ← exp_add, ← exp_add]
  congr 1
  have h : (3 : ℂ) + s = 2 * k := by exact_mod_cast hsk
  linear_combination (log (τ : ℂ) / 2) * h

private lemma complex_sqrt_lem (τ : ℍ) :
    ModularForm.eta ((ModularGroup.S • τ : ℍ) : ℂ) =
      (Complex.sqrt I)⁻¹ * (Complex.sqrt τ * ModularForm.eta τ) := by
  rw [modular_S_smul]
  simpa [neg_div, inv_neg] using ModularForm.eta_comp_eq_csqrt_I_inv τ.2

private lemma zmod_complex_ne_zero_of_matrix_lem {ρ : SL(2, ZMod p) →* Matrix (ZMod p) (ZMod p) ℂ} (hρ : matrixZmodComplexDef_7 ρ) :
    ∃ c : ℂ, c ≠ 0 ∧ ∀ x y,
      ρ (SpecialLinearGroup.map (Int.castRingHom (ZMod p)) ModularGroup.S) x y =
        c * zmodComplexDef_9 (-2 * x * y) := by
  obtain ⟨c, hc⟩ := hρ.2.2.1 (SpecialLinearGroup.map (Int.castRingHom (ZMod p)) ModularGroup.S)
    (by simp [ModularGroup.coe_S])
  refine ⟨c, fun hc0 => ?_, fun x y => ?_⟩
  swap
  · rw [hc]
    congr 2
    simp [ModularGroup.coe_S]
  have hu := hρ.1 (SpecialLinearGroup.map (Int.castRingHom (ZMod p)) ModularGroup.S)
  have hz : ρ (SpecialLinearGroup.map (Int.castRingHom (ZMod p)) ModularGroup.S) = 0 := by
    ext x y
    simp [hc x y, hc0]
  rw [hz, zero_mul] at hu
  exact zero_ne_one hu

private lemma prod_eq_of_zmod_lem (x y : Fin 3 → ZMod p) :
    ∏ i, zmodComplexDef_9 (-2 * x i * y i) = zmodComplexDef_9 (-2 * (x ⬝ᵥ y)) := by
  simp only [zmodComplexDef_9, Fin.prod_univ_three, dotProduct, Fin.sum_univ_three,
    ← AddChar.map_add_eq_mul]
  congr 1
  ring

theorem aux_lem_23668 (h : zmodPrimeComplexDef_6) : matrixZmodPrimeDef_26 := by
  intro p n s k _ κ ρ hp hθ hκ hρ
  obtain ⟨C₀, hC₀⟩ := h p n κ hp hθ.1 hκ
  obtain ⟨c, hc, h_step_42511⟩ := zmod_complex_ne_zero_of_matrix_lem hρ
  have hsk : 3 + s = 2 * k := by
    rcases hθ.2.2 with ⟨-, rfl, rfl⟩ | ⟨-, rfl, rfl⟩ <;> rfl
  refine ⟨C₀ * exp (log (-I) * (3 / 2)) * (Complex.sqrt I)⁻¹ ^ s / c ^ 3, fun τ x => ?_⟩
  have h_step_32201 : aux_sym_9481 ρ (SpecialLinearGroup.map (Int.castRingHom (ZMod p)) ModularGroup.S)
      (aux_sym_4133 κ s τ) x = c ^ 3 * (ModularForm.eta τ ^ s *
        ∑ y, zmodComplexDef_9 (-2 * (x ⬝ᵥ y)) * aux_sym_5297 κ τ y) := by
    simp only [aux_sym_9481, aux_sym_4133, h_step_42511, Finset.prod_mul_distrib, Finset.prod_const,
      Finset.card_univ, Fintype.card_fin, prod_eq_of_zmod_lem, Finset.mul_sum]
    exact Finset.sum_congr rfl fun y _ => by ring
  have h_step_36715 : ∀ D X : ℂ, D / c ^ 3 * (c ^ 3 * X) = D * X := fun D X => by field_simp
  rw [ModularForm.SL_slash_apply, h_step_32201, h_step_36715]
  simp only [aux_sym_4133]
  rw [hC₀, complex_sqrt_lem, ModularGroup.denom_S, mul_pow, mul_pow]
  linear_combination (C₀ * (∑ y, zmodComplexDef_9 (-2 * (x ⬝ᵥ y)) * aux_sym_5297 κ τ y) *
    (Complex.sqrt I)⁻¹ ^ s * ModularForm.eta τ ^ s) * complex_exp_lem_26 τ s k hsk

end aux_sym_5167.AuxNs105.aux_sym_66
