module
public import Proofs.PolynomialRings.CombinatoricsGraphNs1046MvpolyPolyCard

@[expose] public section

noncomputable section
namespace Arithmetic2.TorusFourierNs28.CombinatoricsGraphNs1046

namespace CombinatoricsGraphNs688

theorem polynomial_rings_le_lem_868 {X : ℝ} (hX : 1 ≤ X) (N g : ℕ) :
    (X ^ N) ^ (1 / (((g + 1) * N : ℕ) + 1 : ℝ)) ≤ X ^ (1 / (g + 1 : ℝ)) := by
  have h0 : (0 : ℝ) ≤ X := zero_le_one.trans hX
  rw [← Real.rpow_natCast, ← Real.rpow_mul h0]
  apply Real.rpow_le_rpow_of_exponent_le hX
  push_cast
  have hg : (0 : ℝ) < (g : ℝ) + 1 := by positivity
  have hd : (0 : ℝ) < ((g : ℝ) + 1) * N + 1 := by positivity
  rw [mul_one_div, div_le_div_iff₀ hd hg]
  nlinarith

end CombinatoricsGraphNs688

open CombinatoricsGraphNs688 in
theorem combinatorics_graph_eq_lem_5524 : CombinatoricsGraphNs688 := by
  intro K₁ m N g X S hK hX hP
  obtain ⟨a, b, φ, hd, ha, hb, hS, h_step_hyp_26934⟩ := hP
  have hX' : (1 : ℝ) ≤ X ^ N := one_le_pow₀ hX
  have hcard : S.card ≤ N * (S.image φ).card :=
    Finset.card_le_mul_card_image S N fun w _ => h_step_hyp_26934 w
  have hT := hK ((g + 1) * N) (X ^ N) hX' a b (S.image φ) hd ha hb (by
    intro z hz
    obtain ⟨x, hx, rfl⟩ := Finset.mem_image.mp hz
    exact hS x hx)
  have deriv_coeff_nat_deg_le_lem_6 := polynomial_rings_le_lem_868 hX N g
  calc (S.card : ℝ) ≤ N * (S.image φ).card := by exact_mod_cast hcard
    _ ≤ N * (K₁ ((g + 1) * N) * (X ^ N) ^ (1 / (((g + 1) * N : ℕ) + 1 : ℝ))) := by gcongr
    _ ≤ N * (K₁ ((g + 1) * N) * X ^ (1 / (g + 1 : ℝ))) := by gcongr
    _ = N * K₁ ((g + 1) * N) * X ^ (1 / (g + 1 : ℝ)) := by ring

end Arithmetic2.TorusFourierNs28.CombinatoricsGraphNs1046
