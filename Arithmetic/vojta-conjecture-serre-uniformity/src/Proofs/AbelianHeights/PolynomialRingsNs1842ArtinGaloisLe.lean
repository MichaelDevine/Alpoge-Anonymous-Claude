module
public import Proofs.PolynomialRings.DualPolynomialRings1658
import Proofs.AbelianHeights.PolynomialRingsNs264AbelianHeightsLe

@[expose] public section

noncomputable section
namespace Arithmetic2.PolynomialRingsNs1842
open AbcStatement NumberField Height MvPolynomial Module Arithmetic2.V Arithmetic2.V.EffectiveForm Arithmetic2.V.MatrixLinearNs768 Arithmetic2.V.SchemeSetting Arithmetic2.CompleteVarieties
  Arithmetic2.PolynomialRingsNs264 Arithmetic2.DivisorialModels
open Arithmetic2.PolynomialRingsNs264.AbelianHeightsNs390 (matrixLinearDef_160 artin_galois_prop_lem_3028 abelian_heights_prop_lem_648 polynomial_rings_eq_lem_4206 discr_abs_le_lem_22)

namespace AbelianHeightsNs368

theorem artin_galois_le_lem_590 {g s : ℕ} {G : ℕ → ℕ} (hG : ArtinGaloisNs2378 (g + 1) G) (hs : G^[(2 * G (G g) + 1) * G g] g ≤ s) :
    2 * G (G g) * (4 * g + 2) ≤ s := by
  have h1 := hG.log_le_lem_14 g
  have h2 := hG.log_le_lem_14 (G g)
  have hx : G (G g) ≤ g + 1 + G^[2] g := Nat.le_add_left _ _
  have hy : 4 * g + 2 ≤ g + 1 + G^[2] g := by
    change 4 * g + 2 ≤ g + 1 + G (G g)
    omega
  have h3 := hG.abelian_heights_le_lem_614 hx hy
  have h4 : G^[2 + 1] g ≤ G^[(2 * G (G g) + 1) * G g] g :=
    hG.combinatorics_graph_le_lem_1586 ((show 2 + 1 ≤ G g by omega).trans (Nat.le_mul_of_pos_left _ (by omega))) le_rfl
  have h5 : 2 * G (G g) * (4 * g + 2) ≤ 4 * (G (G g) * (4 * g + 2) + G (G g) + (4 * g + 2) + 1) := by
    nlinarith [Nat.zero_le (G (G g) * g)]
  exact h5.trans (h3.trans (h4.trans hs))

end AbelianHeightsNs368

theorem abelian_heights_eq_lem_3146 : PolynomialRingsNs1842.AbelianHeightsNs368 := by
  intro hS s N e err hC h_sum_hyp_8 h_eq_hyp_2758 g P T m f hB hQ hind F _ _ y hy
  obtain ⟨G, hG, h_step_hyp_36616, hHG, h_step_hyp_18126, hs⟩ := hC g
  have hK := AbelianHeightsNs368.artin_galois_le_lem_590 hG hs
  have ideal_iff_lem_88 : m ≤ g := by have := hB.2.1; omega
  rcases Dual.core_arithmetic_eventually_of_abs_lem hS h_eq_hyp_2758 hB hQ F y hy with hE | ⟨b, δ, z, hδ, hT, hD, hB', hF', hzy, hz⟩
  · exact Or.inl hE
  right
  subst hzy
  have hA := (h_step_hyp_36616 g (matrixLinearDef_160 P b) T m 0 _ _ hT hB' hD).1
  have h_le_hyp_6126 : G (G g) ≤ s g := le_trans (by nlinarith) hK
  have h_le_hyp_13138 : g ≤ G g := by have := hG.log_le_lem_14 g; omega
  have h_inj_hyp_40 : AlgebraicIndependent ℚ fun i : Fin P.n => f i.succ / δ ^ m / (f 0 / δ ^ m) := by
    simpa only [div_div_div_cancel_right₀ (pow_ne_zero m hδ)] using hind
  have h_step_hyp_21262 : logHeight (z.val ∘ P.x) ≤
      G (G g) * (finrank ℚ F + logHeight (z.val ∘ fun i => f i / δ ^ m)) :=
    h_step_hyp_18126 (G g) (matrixLinearDef_160 P b) T (fun i => f i / δ ^ m) hT (abelian_heights_prop_lem_648 h_le_hyp_13138 hB.1) hA h_inj_hyp_40 F z
      (fun x hx => hz.generic x (artin_galois_prop_lem_3028 h_le_hyp_6126 hx))
  have h_le_hyp_4022 := discr_abs_le_lem_22 F
  have h_step_hyp_4904 := h_sum_hyp_8 g (finrank ℚ F) _ h_le_hyp_4022
  have val_fld_4070 : 0 ≤ Real.log ((N g : ℕ) : ℝ) := Real.log_natCast_nonneg _
  have hd : (1 : ℝ) ≤ finrank ℚ F := by exact_mod_cast Module.finrank_pos
  have core_arithmetic_exists_lem_828 : (0 : ℝ) < finrank ℚ F := by linarith
  have ht := AbelianHeightsNs32.abelian_heights_le_lem_446 P (z.val ∘ P.x)
  have infPlaceFinPlaceDiscrDef : 0 ≤ logHeight (z.val ∘ P.x) / finrank ℚ F := div_nonneg (logHeight_nonneg _) core_arithmetic_exists_lem_828.le
  have h_tot_deg_le_hyp_34 : 0 ≤ err g (finrank ℚ F) (Real.log |(discr F : ℝ)|) / finrank ℚ F := div_nonneg h_step_hyp_4904 core_arithmetic_exists_lem_828.le
  have linear_recurrence_eq_lem_486 : (2 * G (G g) * m : ℝ) ≤ s g := by exact_mod_cast (show 2 * G (G g) * m ≤ s g by nlinarith)
  have linear_recurrence_eq_lem_500 : (4 * G (G g) : ℝ) ≤ s g := by exact_mod_cast (show 4 * G (G g) ≤ s g by nlinarith)
  have linear_recurrence_eq_lem_320 : (2 * G (G g) * (4 * m + 2) : ℝ) ≤ s g := by
    exact_mod_cast (show 2 * G (G g) * (4 * m + 2) ≤ s g by nlinarith)
  have h_ne_zero_hyp_1368 : (0 : ℝ) ≤ G (G g) := Nat.cast_nonneg _
  have hS0 : (0 : ℝ) ≤ s g := Nat.cast_nonneg _
  have key : logHeight (z.val ∘ P.x) / finrank ℚ F ≤ 2 * G (G g) * (1 + m * P.IsPrimeSpectrumIdealNormIdealLtPred4 (z.val ∘ P.x) +
      (m * err g (finrank ℚ F) (Real.log |(discr F : ℝ)|) / finrank ℚ F + (4 * m + 2) * Real.log ((N g : ℕ) : ℝ) +
        1)) := by
    have e1 : logHeight (z.val ∘ P.x) / finrank ℚ F ≤
        G (G g) + G (G g) * (logHeight (z.val ∘ fun i => f i / δ ^ m) / finrank ℚ F) := by
      rw [div_le_iff₀ core_arithmetic_exists_lem_828]
      calc logHeight (z.val ∘ P.x) ≤ _ := h_step_hyp_21262
        _ = (G (G g) + G (G g) * (logHeight (z.val ∘ fun i => f i / δ ^ m) / finrank ℚ F)) * finrank ℚ F := by
          rw [add_mul, mul_assoc, div_mul_cancel₀ _ core_arithmetic_exists_lem_828.ne']
          ring
    by_cases h0 : (fun i => f i / δ ^ m) = 0
    · have abs_sum_le_lem_246 : z.val 0 = 0 := by
        rw [polynomial_rings_eq_lem_4206 z z.A.zero_mem]
        exact map_zero z.φ
      have hX : (z.val ∘ fun i => f i / δ ^ m) = 0 := by
        funext i
        change z.val (f i / δ ^ m) = 0
        rw [show f i / δ ^ m = 0 from congrFun h0 i, abs_sum_le_lem_246]
      rw [hX, logHeight_zero, zero_div, mul_zero, add_zero] at e1
      have c1 : 0 ≤ (m : ℝ) * P.IsPrimeSpectrumIdealNormIdealLtPred4 (z.val ∘ P.x) := mul_nonneg (Nat.cast_nonneg _) ht
      have c2 : 0 ≤ (m : ℝ) * err g (finrank ℚ F) (Real.log |(discr F : ℝ)|) / finrank ℚ F :=
        div_nonneg (mul_nonneg (Nat.cast_nonneg _) h_step_hyp_4904) core_arithmetic_exists_lem_828.le
      have matrix_linear_eq_lem_12938 : 0 ≤ (4 * m + 2 : ℝ) * Real.log ((N g : ℕ) : ℝ) := mul_nonneg (by positivity) val_fld_4070
      nlinarith
    have hH : logHeight (z.val ∘ fun i => f i / δ ^ m) / finrank ℚ F ≤ m * P.IsPrimeSpectrumIdealNormIdealLtPred4 (z.val ∘ P.x) +
        (((0 : ℕ) : ℝ) + 1 / (((2 * G (G g) : ℕ) : ℝ) + 1)) * (logHeight (z.val ∘ P.x) / finrank ℚ F) +
          (m * err g (finrank ℚ F) (Real.log |(discr F : ℝ)|) / finrank ℚ F +
            (4 * m + 2) * Real.log ((N g : ℕ) : ℝ) + 1) :=
      hHG g (2 * G (G g)) (s g) (N g) _ (matrixLinearDef_160 P b) T m 0 _ _ hT hB' hD hF' h0 hs F z hz
    push_cast at hH
    have h_step_hyp_34548 : (G (G g) : ℝ) * (0 + 1 / (2 * G (G g) + 1)) ≤ 1 / 2 := by
      rw [zero_add, mul_one_div, div_le_iff₀ (by positivity)]
      linarith
    have e2 := mul_le_mul_of_nonneg_left hH h_ne_zero_hyp_1368
    have matrix_linear_eq_lem_9940 := mul_le_mul_of_nonneg_right h_step_hyp_34548 infPlaceFinPlaceDiscrDef
    nlinarith
  beta_reduce
  have f1 := mul_le_mul_of_nonneg_right linear_recurrence_eq_lem_486 ht
  have f2 := mul_le_mul_of_nonneg_right linear_recurrence_eq_lem_320 val_fld_4070
  have linear_recurrence_eq_lem_228 : (2 * G (G g) * m : ℝ) * (err g (finrank ℚ F) (Real.log |(discr F : ℝ)|) / finrank ℚ F) ≤
      s g * (err g (finrank ℚ F) (Real.log |(discr F : ℝ)|) / finrank ℚ F) := mul_le_mul_of_nonneg_right linear_recurrence_eq_lem_486 h_tot_deg_le_hyp_34
  have linear_recurrence_eq_lem_836 : (m : ℝ) * err g (finrank ℚ F) (Real.log |(discr F : ℝ)|) / finrank ℚ F =
      m * (err g (finrank ℚ F) (Real.log |(discr F : ℝ)|) / finrank ℚ F) := mul_div_assoc _ _ _
  rw [linear_recurrence_eq_lem_836] at key
  nlinarith

end Arithmetic2.PolynomialRingsNs1842
