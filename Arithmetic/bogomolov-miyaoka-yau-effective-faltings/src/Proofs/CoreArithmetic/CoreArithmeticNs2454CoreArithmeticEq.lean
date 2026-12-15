import Proofs.AbelianHeights.CoreArithmeticNs2454ArtinGalois10
import Proofs.ArtinGalois.PlaneModelArtinGaloisEqPart3

noncomputable section
namespace Arithmetic2.CoreArithmeticNs2454
open NumberField PlaneModel

theorem core_arithmetic_eq_lem_11062 : IsMvpolyPolyFinrankExistsPred82 :=
  combinatorics_graph_eq_lem_3434 core_arithmetic_eq_lem_4178 artin_galois_eq_lem_5300
    (artin_galois_eq_lem_6078 artin_galois_eq_lem_6956 core_arithmetic_eq_lem_10388 (poly_exists_lem_20 core_arithmetic_eq_lem_10388) artin_galois_eq_lem_5300 mvpolyPolyMvpolyDef_170)
    artin_galois_eq_lem_1656 mvpolyPolyDerivDef_4 polynomial_rings_eq_lem_5766

theorem CombinatoricsGraphNs350 : Plane := by
  intro d δ K _ _ i G H hd hG h_step_hyp_34190 hH P hP j
  obtain ⟨N, h_le_hyp_2556, G', α, β, lam, hD, hS, matrix_linear_exists_lem_288⟩ := core_arithmetic_eq_lem_11062 δ K i G H hG h_step_hyp_34190 hH
  rw [hd] at hS matrix_linear_exists_lem_288
  have hT := mvpolyPolySuppDef_28 (28 * δ ^ 9) N d K hd G' α β lam hD
  have core_arithmetic_eq_lem_3242 : 1 ≤ d := hd ▸ Module.finrank_pos
  have hδ : (2 : ℝ) ≤ δ := by exact_mod_cast hD.N2.trans h_le_hyp_2556
  have hdR : (1 : ℝ) ≤ d := by exact_mod_cast core_arithmetic_eq_lem_3242
  have h_ne_zero_hyp_280 : 0 ≤ H := (log_height_le_lem_88 _).trans (hH 0)
  have hL := discr_log_abs_le_lem_36 K
  have h_step_hyp_18116 : (δ : ℝ) ≤ δ * d := le_mul_of_one_le_right (by positivity) hdR
  have hX : (2 : ℝ) ≤ 15 * δ * d := by linarith
  have hc : ((δ : ℝ) * d + 2) ^ 200 ≤ (15 * δ * d : ℝ) ^ 200 := pow_le_pow_left₀ (by positivity) (by linarith) _
  have hc' : ((δ : ℝ) + 2) ^ 6 ≤ (15 * δ * d : ℝ) ^ 200 :=
    (pow_le_pow_left₀ (by positivity) (by linarith) _).trans (pow_le_pow_right₀ (by linarith) (by norm_num))
  have hsize : (15 * ((28 * δ ^ 9 : ℕ) : ℝ) * N * d : ℝ) ≤ (15 * δ * d : ℝ) ^ 10 := by
    have : 15 * (28 * δ ^ 9) * N * d ≤ (15 * δ * d) ^ 10 :=
      calc 15 * (28 * δ ^ 9) * N * d ≤ 15 * (28 * δ ^ 9) * δ * d := by gcongr
        _ = 420 * δ ^ 10 * d := by ring
        _ ≤ 15 ^ 10 * δ ^ 10 * d ^ 10 :=
          Nat.mul_le_mul (Nat.mul_le_mul_right _ (by norm_num)) (Nat.le_self_pow (by norm_num) d)
        _ = (15 * δ * d) ^ 10 := by ring
    exact_mod_cast this
  have he : 10 * (7 * 10 ^ 15 * d) + 2 * 200 + 2 ≤ 10 ^ 17 * d := by omega
  generalize 7 * 10 ^ 15 * d = e at hT he
  generalize 10 ^ 17 * d = e' at he ⊢
  have h_mem_hyp_3916 : (0 : ℝ) ≤ 15 * ((28 * δ ^ 9 : ℕ) : ℝ) * N * d := by positivity
  have hY := (pow_le_pow_left₀ h_mem_hyp_3916 hsize e).trans_eq (pow_mul _ _ _).symm
  generalize ((δ : ℝ) * d + 2) ^ 200 = c at hc hS matrix_linear_exists_lem_288
  generalize ((δ : ℝ) + 2) ^ 6 = c' at hc' matrix_linear_exists_lem_288
  generalize (15 * ((28 * δ ^ 9 : ℕ) : ℝ) * N * d : ℝ) = Y at hT hY h_mem_hyp_3916
  generalize (15 * δ * d : ℝ) = X at hX hc hc' hY ⊢
  rcases matrix_linear_exists_lem_288 P hP j with h | ⟨s, t, hst, h⟩
  · exact h.trans (mul_le_mul (hc.trans (pow_le_pow_right₀ (by linarith) (by omega))) (by linarith) (by linarith)
      (by positivity))
  · exact transfer hX h_ne_zero_hyp_280 hL (pow_nonneg h_mem_hyp_3916 e) hY he
      (hS.trans (mul_le_mul hc (by linarith) (by linarith) (by positivity))) ((hT s t hst).trans_eq (by ring))
      (h.trans (mul_le_mul hc' (by linarith) (by linarith [log_height_le_lem_88 t]) (by positivity)))

end Arithmetic2.CoreArithmeticNs2454
