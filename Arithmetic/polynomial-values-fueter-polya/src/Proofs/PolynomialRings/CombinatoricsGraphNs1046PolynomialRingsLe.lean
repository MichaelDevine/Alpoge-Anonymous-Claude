module

public import Proofs.PolynomialRings.CombinatoricsGraphNs1046MvpolyPolyCard

@[expose] public section

noncomputable section
namespace Arithmetic2.TorusFourierNs28.CombinatoricsGraphNs1046
open MvPolynomial

namespace PolynomialRingsNs2210

theorem polynomial_rings_le_lem_868 {X : ℝ} (hX : 1 ≤ X) (N g : ℕ) :
    (X ^ N) ^ (1 / ((2 * (g + 1) * N : ℕ) + 1 : ℝ)) ≤ X ^ (1 / (2 * (g + 1)) : ℝ) := by
  rw [← Real.rpow_natCast, ← Real.rpow_mul (by linarith)]
  apply Real.rpow_le_rpow_of_exponent_le hX
  have hg : (0 : ℝ) < 2 * ((g : ℝ) + 1) := by positivity
  have hN : (0 : ℝ) ≤ N := Nat.cast_nonneg N
  push_cast
  rw [mul_one_div, div_le_div_iff₀ (by positivity) hg]
  nlinarith

theorem polynomial_rings_eq_lem_3184 {X : ℝ} (hX : 1 ≤ X) (g : ℕ) :
    X ^ (1 / (2 * (g + 1)) : ℝ) * X ^ (1 / (2 * (g + 1)) : ℝ) = X ^ (1 / (g + 1) : ℝ) := by
  rw [← Real.rpow_add (by linarith)]
  congr 1
  have hg : (0 : ℝ) < (g : ℝ) + 1 := by positivity
  field_simp
  ring

end PolynomialRingsNs2210

open PolynomialRingsNs2210 in
theorem coeff_le_lem_38 : PolynomialRingsNs2210 := by
  intro K₀ m N g X S hK hX ⟨D, q, H, φ, hDN, hq, hcoeff, hnot, h0, hH, hS, h_step_hyp_26934⟩
  have h_step_hyp_39138 : 1 ≤ X ^ N := one_le_pow₀ hX
  have h_exists_hyp_264 : D ≤ 2 * (g + 1) * N := hDN.trans (Nat.le_mul_of_pos_left N (by omega))
  have ha : 0 ≤ X ^ (1 / (2 * (g + 1)) : ℝ) := Real.rpow_nonneg (by linarith) _
  have h_det_ne_zero_hyp_38 : (S.card : ℝ) ≤ N * (S.image φ).card := by
    have : S.card ≤ N * (S.image φ).card := by
      rw [Finset.card_eq_sum_card_image φ S]
      calc ∑ w ∈ S.image φ, (S.filter fun x => φ x = w).card ≤ ∑ _w ∈ S.image φ, N :=
            Finset.sum_le_sum fun w _ => h_step_hyp_26934 w
        _ = N * (S.image φ).card := by rw [Finset.sum_const, smul_eq_mul, mul_comm]
    exact_mod_cast this
  have hT : ∀ h ∈ H, (((S.image φ).filter fun w => eval w q = h).card : ℝ) ≤
      K₀ (2 * (g + 1) * N) * X ^ (1 / (2 * (g + 1)) : ℝ) := by
    intro h hh
    refine (hK (2 * (g + 1) * N) D h_exists_hyp_264 (X ^ N) h_step_hyp_39138 q h _ hq (by rintro rfl; exact h0 hh) hcoeff hnot ?_).trans
      (mul_le_mul_of_nonneg_left (polynomial_rings_le_lem_868 hX N g) (Nat.cast_nonneg _))
    intro z hz
    obtain ⟨matrix_linear_eq_lem_13028, hz2⟩ := Finset.mem_filter.1 hz
    obtain ⟨x, hx, rfl⟩ := Finset.mem_image.1 matrix_linear_eq_lem_13028
    exact ⟨(hS x hx).1, hz2⟩
  have h_step_hyp_6472 : S.image φ ⊆ H.biUnion fun h => (S.image φ).filter fun w => eval w q = h := by
    intro w hw
    obtain ⟨x, hx, rfl⟩ := Finset.mem_image.1 hw
    exact Finset.mem_biUnion.2 ⟨_, (hS x hx).2, Finset.mem_filter.2 ⟨hw, rfl⟩⟩
  have himage : ((S.image φ).card : ℝ) ≤ H.card * (K₀ (2 * (g + 1) * N) * X ^ (1 / (2 * (g + 1)) : ℝ)) := by
    calc ((S.image φ).card : ℝ)
        ≤ ∑ h ∈ H, (((S.image φ).filter fun w => eval w q = h).card : ℝ) := by
          exact_mod_cast (Finset.card_le_card h_step_hyp_6472).trans Finset.card_biUnion_le
      _ ≤ ∑ _h ∈ H, K₀ (2 * (g + 1) * N) * X ^ (1 / (2 * (g + 1)) : ℝ) := Finset.sum_le_sum hT
      _ = _ := by rw [Finset.sum_const, nsmul_eq_mul]
  have h_le_hyp_14488 : 0 ≤ (K₀ (2 * (g + 1) * N) : ℝ) * X ^ (1 / (2 * (g + 1)) : ℝ) :=
    mul_nonneg (Nat.cast_nonneg _) ha
  calc (S.card : ℝ) ≤ N * (S.image φ).card := h_det_ne_zero_hyp_38
    _ ≤ N * (H.card * (K₀ (2 * (g + 1) * N) * X ^ (1 / (2 * (g + 1)) : ℝ))) :=
        mul_le_mul_of_nonneg_left himage (Nat.cast_nonneg N)
    _ ≤ N * ((N * X ^ (1 / (2 * (g + 1)) : ℝ)) * (K₀ (2 * (g + 1) * N) * X ^ (1 / (2 * (g + 1)) : ℝ))) :=
        mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_right hH h_le_hyp_14488) (Nat.cast_nonneg N)
    _ = N * (N * K₀ (2 * (g + 1) * N)) * (X ^ (1 / (2 * (g + 1)) : ℝ) * X ^ (1 / (2 * (g + 1)) : ℝ)) := by ring
    _ = N * (N * K₀ (2 * (g + 1) * N)) * X ^ (1 / (g + 1) : ℝ) := by rw [polynomial_rings_eq_lem_3184 hX g]

end Arithmetic2.TorusFourierNs28.CombinatoricsGraphNs1046
