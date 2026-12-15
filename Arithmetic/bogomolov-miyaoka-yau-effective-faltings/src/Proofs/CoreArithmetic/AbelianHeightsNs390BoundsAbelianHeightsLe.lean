module
public import Proofs.AbelianHeights.AbelianHeightsNs390BoundsWittSubspaceMvpoly

@[expose] public section

noncomputable section
namespace Arithmetic2.PolynomialRingsNs264.AbelianHeightsNs390
open Arithmetic2.V.EffectiveForm

theorem abelian_heights_le_of_log_lem_6 {m k g g₁ R : ℕ} {hp hf H S FS d L E C : ℝ} (hd : 1 ≤ d) (hH : 0 ≤ H)
    (hL : 0 ≤ L) (hR : 0 < R) (hE : 0 ≤ E) (hpf : hp ≤ hf)
    (hsum : hf ≤ k * H + FS + m * S + (m + 2) * d * Real.log R)
    (h_mem_hyp_3848 : FS ≤ m * ((1 / (g₁ + 1) : ℝ) * H + E * (1 + L))) (hm : m * (g + 1) ≤ g₁ + 1)
    (hC : m * E + (m + 2) * R ≤ C) :
    hp / d ≤ m * (S / d) + (k + 1 / (g + 1) : ℝ) * (H / d) + C * (1 + L) := by
  have core_arithmetic_exists_lem_828 : 0 < d := by linarith
  have hm' : (m : ℝ) * (g + 1) ≤ g₁ + 1 := by exact_mod_cast hm
  have hg : (0 : ℝ) < g + 1 := by positivity
  have hg₁ : (0 : ℝ) < g₁ + 1 := by positivity
  have h1 : (m : ℝ) * ((1 / (g₁ + 1) : ℝ) * H) ≤ (1 / (g + 1) : ℝ) * H := by
    rw [← mul_assoc]
    apply mul_le_mul_of_nonneg_right _ hH
    rw [mul_one_div, div_le_div_iff₀ hg₁ hg, one_mul]
    exact hm'
  have diff_on_diff_exists_lem_8 : Real.log R ≤ R :=
    (Real.log_le_sub_one_of_pos (by exact_mod_cast hR)).trans (by linarith)
  have hm0 : (0 : ℝ) ≤ m := by positivity
  have h2 : (m : ℝ) * (E * (1 + L)) + (m + 2) * d * Real.log R ≤ C * (1 + L) * d := by
    have hA : (m : ℝ) * (E * (1 + L)) ≤ m * E * (1 + L) * d := by
      have : 0 ≤ (m : ℝ) * E * (1 + L) := by positivity
      nlinarith
    have hB : (m + 2 : ℝ) * d * Real.log R ≤ (m + 2) * R * (1 + L) * d := by
      have h_step_hyp_14068 : (0 : ℝ) ≤ R := by positivity
      have : (m + 2 : ℝ) * d * Real.log R ≤ (m + 2) * d * R :=
        mul_le_mul_of_nonneg_left diff_on_diff_exists_lem_8 (by positivity)
      nlinarith [mul_nonneg (mul_nonneg (by positivity : (0 : ℝ) ≤ m + 2) h_step_hyp_14068)
        (mul_nonneg hL core_arithmetic_exists_lem_828.le)]
    have hC' : ((m : ℝ) * E + (m + 2) * R) * (1 + L) * d ≤ C * (1 + L) * d := by
      apply mul_le_mul_of_nonneg_right _ core_arithmetic_exists_lem_828.le
      exact mul_le_mul_of_nonneg_right hC (by linarith)
    nlinarith
  rw [div_le_iff₀ core_arithmetic_exists_lem_828]
  have e1 : (m * (S / d) + (k + 1 / (g + 1) : ℝ) * (H / d) + C * (1 + L)) * d =
      m * S + k * H + (1 / (g + 1) : ℝ) * H + C * (1 + L) * d := by
    field_simp
    ring
  rw [e1]
  nlinarith

theorem core_arithmetic_le_of_log_lem_32 {m k g g₁ R : ℕ} {hp hf H S FS d L E C : ℝ} (hd : 1 ≤ d) (hH : 0 ≤ H)
    (hR : 0 < R) (hE : 0 ≤ E) (hpf : hp ≤ hf)
    (hsum : hf ≤ k * H + FS + m * S + (m + 2) * d * Real.log R)
    (h_mem_hyp_3848 : FS ≤ m * ((1 / (g₁ + 1) : ℝ) * H + L + E)) (hm : m * (g + 1) ≤ g₁ + 1)
    (hC : m * E + (m + 2) * R ≤ C) :
    hp / d ≤ m * (S / d) + (k + 1 / (g + 1) : ℝ) * (H / d) + (m * (L / d) + C) := by
  have core_arithmetic_exists_lem_828 : 0 < d := by linarith
  have hm' : (m : ℝ) * (g + 1) ≤ g₁ + 1 := by exact_mod_cast hm
  have hg : (0 : ℝ) < g + 1 := by positivity
  have hg₁ : (0 : ℝ) < g₁ + 1 := by positivity
  have h1 : (m : ℝ) * ((1 / (g₁ + 1) : ℝ) * H) ≤ (1 / (g + 1) : ℝ) * H := by
    rw [← mul_assoc]
    apply mul_le_mul_of_nonneg_right _ hH
    rw [mul_one_div, div_le_div_iff₀ hg₁ hg, one_mul]
    exact hm'
  have diff_on_diff_exists_lem_8 : Real.log R ≤ R :=
    (Real.log_le_sub_one_of_pos (by exact_mod_cast hR)).trans (by linarith)
  have hm0 : (0 : ℝ) ≤ m := by positivity
  have h2 : (m : ℝ) * E + (m + 2) * d * Real.log R ≤ C * d := by
    have hA : (m : ℝ) * E ≤ m * E * d := by
      have : 0 ≤ (m : ℝ) * E := mul_nonneg hm0 hE
      nlinarith
    have hB : (m + 2 : ℝ) * d * Real.log R ≤ (m + 2) * R * d := by
      have : (m + 2 : ℝ) * d * Real.log R ≤ (m + 2) * d * R :=
        mul_le_mul_of_nonneg_left diff_on_diff_exists_lem_8 (by positivity)
      linarith
    have hC' : ((m : ℝ) * E + (m + 2) * R) * d ≤ C * d := mul_le_mul_of_nonneg_right hC core_arithmetic_exists_lem_828.le
    nlinarith
  rw [div_le_iff₀ core_arithmetic_exists_lem_828]
  have e1 : (m * (S / d) + (k + 1 / (g + 1) : ℝ) * (H / d) + (m * (L / d) + C)) * d =
      m * S + k * H + (1 / (g + 1) : ℝ) * H + m * L + C * d := by
    field_simp
    ring
  rw [e1]
  have h3 : (m : ℝ) * ((1 / (g₁ + 1) : ℝ) * H + L + E) =
      m * ((1 / (g₁ + 1) : ℝ) * H) + m * L + m * E := by ring
  linarith

section Bounds
variable {G G' : ℕ → ℕ}

theorem abelian_heights_le_lem_130 (hL : Lift G G') (g : ℕ) :
    G (G g) ≤ G' g ∧ G (G (G g + G (G g))) ≤ G' g ∧
      (∀ m R deriv_norm_integral_le_lem_2, m ≤ g → R ≤ G g → m * G (G g + deriv_norm_integral_le_lem_2) + (m + 2) * R ≤ G' (g + deriv_norm_integral_le_lem_2)) ∧
      ∀ m, m ≤ g → m * (g + 1) ≤ G g + 1 := by
  have hG := hL.1
  have top : ∀ i b, i ≤ 99 → G^[i] b ≤ G' b := fun i b hi =>
    (combinatorics_graph_le_lem_1586 hG hi b).trans (hL.2 b)
  refine ⟨top 2 g (by norm_num), ?_, ?_, ?_⟩
  · have h1 : G g ≤ G^[2] g := combinatorics_graph_le_lem_1586 hG (i := 1) (j := 2) (by norm_num) g
    have h2 : G g + G (G g) ≤ G^[3] g := (abelian_heights_le_lem_614 hG h1 le_rfl).1
    exact (abelian_heights_le_lem_2 hG (abelian_heights_le_lem_2 hG h2)).trans (top 5 g (by norm_num))
  · intro m R deriv_norm_integral_le_lem_2 hm hR
    set b := g + deriv_norm_integral_le_lem_2
    have hg : g ≤ G^[0] b := Nat.le_add_right g deriv_norm_integral_le_lem_2
    have hdn : deriv_norm_integral_le_lem_2 ≤ G^[1] b :=
      (Nat.le_add_left deriv_norm_integral_le_lem_2 g).trans (combinatorics_graph_le_lem_1586 hG (Nat.zero_le 1) b)
    have h_le_hyp_724 : G g ≤ G^[1] b := abelian_heights_le_lem_2 hG hg
    have h2 : G g + deriv_norm_integral_le_lem_2 ≤ G^[2] b := (abelian_heights_le_lem_614 hG h_le_hyp_724 hdn).1
    have h3 : G (G g + deriv_norm_integral_le_lem_2) ≤ G^[3] b := abelian_heights_le_lem_2 hG h2
    have prop_fld_212 : m ≤ G^[3] b := (hm.trans hg).trans (combinatorics_graph_le_lem_1586 hG (Nat.zero_le 3) b)
    have h4 : m * G (G g + deriv_norm_integral_le_lem_2) ≤ G^[4] b := (abelian_heights_le_lem_614 hG prop_fld_212 h3).2
    have matrix_linear_eq_zero_lem_508 : m + 2 ≤ G^[1] b := (Nat.add_le_add_right (hm.trans hg) 2).trans (witt_subspace_le_lem_236 hG b)
    have h5 : (m + 2) * R ≤ G^[4] b :=
      (abelian_heights_le_lem_614 hG matrix_linear_eq_zero_lem_508 (hR.trans h_le_hyp_724)).2.trans (combinatorics_graph_le_lem_1586 hG (by norm_num) b)
    exact (abelian_heights_le_lem_614 hG h4 h5).1.trans (top 5 b (by norm_num))
  · intro m hm
    have h2 : (g + 2) ^ 2 ≤ (g + 2) ^ (g + 2) := Nat.pow_le_pow_right (by omega) (by omega)
    have := hG.2 g
    nlinarith

theorem core_arithmetic_le_lem_3332 (hL : Lift G G') (g d : ℕ) :
    G (G g + d) ≤ G' (g + d) ∧ G (G (G g + G (G g + d))) ≤ G' (g + d) ∧
      (∀ m R, m ≤ g → R ≤ G g → m * G (G g + d) + (m + 2) * R ≤ G' (g + d)) ∧
      ∀ m, m ≤ g → m * (g + 1) ≤ G g + d + 1 := by
  have hG := hL.1
  have top : ∀ i b, i ≤ 99 → G^[i] b ≤ G' b := fun i b hi =>
    (combinatorics_graph_le_lem_1586 hG hi b).trans (hL.2 b)
  have hw := abelian_heights_le_lem_130 hL g
  set b := g + d
  have hg : g ≤ G^[0] b := Nat.le_add_right g d
  have hd : d ≤ G^[1] b := (Nat.le_add_left d g).trans (combinatorics_graph_le_lem_1586 hG (Nat.zero_le 1) b)
  have h_le_hyp_724 : G g ≤ G^[1] b := abelian_heights_le_lem_2 hG hg
  have h2 : G g + d ≤ G^[2] b := (abelian_heights_le_lem_614 hG h_le_hyp_724 hd).1
  have h3 : G (G g + d) ≤ G^[3] b := abelian_heights_le_lem_2 hG h2
  refine ⟨h3.trans (top 3 b (by norm_num)), ?_, fun m R hm hR => hw.2.2.1 m R d hm hR, ?_⟩
  · have h_le_hyp_6308 : G g ≤ G^[3] b := h_le_hyp_724.trans (combinatorics_graph_le_lem_1586 hG (by norm_num) b)
    have h4 : G g + G (G g + d) ≤ G^[4] b := (abelian_heights_le_lem_614 hG h_le_hyp_6308 h3).1
    exact (abelian_heights_le_lem_2 hG (abelian_heights_le_lem_2 hG h4)).trans (top 6 b (by norm_num))
  · intro m hm
    have := hw.2.2.2 m hm
    omega

end Bounds

end Arithmetic2.PolynomialRingsNs264.AbelianHeightsNs390
