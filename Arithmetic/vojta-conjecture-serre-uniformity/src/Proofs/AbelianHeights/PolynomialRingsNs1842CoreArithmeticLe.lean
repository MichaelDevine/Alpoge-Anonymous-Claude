module
public import Proofs.PolynomialRings.DualPolynomialRings1658
import Proofs.AbelianHeights.PolynomialRingsNs264AbelianHeightsLe

@[expose] public section

noncomputable section
namespace Arithmetic2.PolynomialRingsNs1842
open AbcStatement NumberField Height MvPolynomial Module Arithmetic2.V Arithmetic2.V.EffectiveForm Arithmetic2.V.MatrixLinearNs768 Arithmetic2.V.SchemeSetting Arithmetic2.CompleteVarieties
  Arithmetic2.PolynomialRingsNs264 Arithmetic2.DivisorialModels
open Arithmetic2.PolynomialRingsNs264.AbelianHeightsNs390 (matrixLinearDef_160 artin_galois_prop_lem_3028 polynomial_rings_eq_lem_4206 artin_galois_mem_lem_24 polynomial_rings_mem_of_mvpoly_poly_lem_264 log_height_le_lem_92
  discr_abs_le_lem_22)

namespace AbelianHeightsNs390

theorem core_arithmetic_le_lem_4114 {g s : ℕ} {G : ℕ → ℕ} (hG : ArtinGaloisNs2378 (g + 1) G) (hs : G^[(2 * G (G g) + 1) * G g] g ≤ s) :
    G^[(g + 1) * G g] g ≤ s ∧ G (G g) ≤ s := by
  have h1 := hG.log_le_lem_14 g
  have h2 := hG.log_le_lem_14 (G g)
  refine ⟨(hG.combinatorics_graph_le_lem_1586 (Nat.mul_le_mul_right _ (by omega)) le_rfl).trans hs, ?_⟩
  have h3 : G^[2] g ≤ G^[(2 * G (G g) + 1) * G g] g :=
    hG.combinatorics_graph_le_lem_1586 ((show 2 ≤ G g by omega).trans (Nat.le_mul_of_pos_left _ (by omega))) le_rfl
  exact h3.trans hs

end AbelianHeightsNs390

theorem abelian_heights_eq_lem_1670 : PolynomialRingsNs1842.AbelianHeightsNs390 := by
  intro hS s N e err hC h_sum_hyp_8 h_eq_hyp_2758 g P T m k r f p q hB hF _ hq F _ _ y hy
  obtain ⟨G, hG, h_step_hyp_36616, hHG, -, hs⟩ := hC g
  obtain ⟨hsj, hss⟩ := AbelianHeightsNs390.core_arithmetic_le_lem_4114 hG hs
  have ideal_iff_lem_88 : m ≤ g := by have := hB.2.1; omega
  have h_le_hyp_4022 := discr_abs_le_lem_22 F
  have h_step_hyp_4904 := h_sum_hyp_8 g (finrank ℚ F) _ h_le_hyp_4022
  have val_fld_4070 : 0 ≤ Real.log ((N g : ℕ) : ℝ) := Real.log_natCast_nonneg _
  have diff_on_diff_exists_lem_8 : (4 * m + 2 : ℝ) * Real.log ((N g : ℕ) : ℝ) ≤ (4 * g + 2 : ℝ) * Real.log ((N g : ℕ) : ℝ) :=
    mul_le_mul_of_nonneg_right (by have : (m : ℝ) ≤ g := (by exact_mod_cast ideal_iff_lem_88); linarith) val_fld_4070
  have h_step_hyp_43500 : (0 : ℝ) ≤ m * err g (finrank ℚ F) (Real.log |(discr F : ℝ)|) / finrank ℚ F :=
    div_nonneg (mul_nonneg (Nat.cast_nonneg _) h_step_hyp_4904) (Nat.cast_nonneg _)
  by_cases hf : f = 0
  · right
    have witt_subspace_eq_zero_lem_174 : (fun i => aeval y (p i)) = 0 := funext fun i => hy _ (by rw [← hq i, hf, Pi.zero_apply, mul_zero])
    rw [witt_subspace_eq_zero_lem_174, logHeight_zero, zero_div]
    have h1 := AbelianHeightsNs32.abelian_heights_le_lem_446 P y
    have h2 : (0 : ℝ) ≤ (k + 1 / (g + 1) : ℝ) * (logHeight y / finrank ℚ F) :=
      mul_nonneg (by positivity) (div_nonneg (logHeight_nonneg y) (Nat.cast_nonneg _))
    have h3 : (0 : ℝ) ≤ m * P.IsPrimeSpectrumIdealNormIdealLtPred4 y := mul_nonneg (Nat.cast_nonneg _) h1
    have h4 : (0 : ℝ) ≤ (4 * g + 2 : ℝ) * Real.log ((N g : ℕ) : ℝ) := mul_nonneg (by positivity) val_fld_4070
    beta_reduce
    linarith
  rcases Dual.core_arithmetic_eventually_of_abs_lem hS h_eq_hyp_2758 hB hF F y hy with hE | ⟨b, δ, z, hδ, hT, hD, hB', hF', hzy, hz⟩
  · exact Or.inl hE
  right
  subst hzy
  obtain ⟨i₀, hi₀⟩ := Function.ne_iff.mp hf
  have hf₀ : f i₀ / δ ^ m ≠ 0 := div_ne_zero hi₀ (pow_ne_zero _ hδ)
  have hf' : (fun i => f i / δ ^ m) ≠ 0 := fun h => hf₀ (congrFun h i₀)
  have hH : logHeight (z.val ∘ fun i => f i / δ ^ m) / finrank ℚ F ≤ m * P.IsPrimeSpectrumIdealNormIdealLtPred4 (z.val ∘ P.x) +
      (k + 1 / (g + 1) : ℝ) * (logHeight (z.val ∘ P.x) / finrank ℚ F) +
        (m * err g (finrank ℚ F) (Real.log |(discr F : ℝ)|) / finrank ℚ F + (4 * m + 2) * Real.log ((N g : ℕ) : ℝ) + 1) :=
    hHG g g (s g) (N g) _ (matrixLinearDef_160 P b) T m k r _ hT hB' hD hF' hf' hsj F z hz
  have hA := (h_step_hyp_36616 g (matrixLinearDef_160 P b) T m k r _ hT hB' hD).1
  have hgs : g ≤ s g := le_trans (hG.core_arithmetic_le_lem_262 2 g) hss
  have hxA : ∀ c, P.x c ∈ z.A := fun c => hz.generic _ (artin_galois_prop_lem_3028 hgs (hB.1.2.2.1 c))
  have hmem : ∀ i, f i / δ ^ m ∈ z.A :=
    fun i => hz.generic _ (artin_galois_prop_lem_3028 ((hG.core_arithmetic_le_lem_262 1 _).trans hss) (hA i))
  have hw : (z.val ∘ fun i => f i / δ ^ m) ≠ 0 := by
    intro h0
    have h1 := hG.polynomial_rings_ne_zero_lem_4 hB.1.2.1 hss hz.generic (hA i₀) hf₀
    have h2 : z.val (f i₀ / δ ^ m) = 0 := congrFun h0 i₀
    rw [h2, zero_mul] at h1
    exact zero_ne_one h1
  have hp : logHeight (fun i => aeval (z.val ∘ P.x) (p i)) ≤ logHeight (z.val ∘ fun i => f i / δ ^ m) := by
    refine log_height_le_lem_92 hw fun i j => ?_
    have hK : aeval P.x (p i) * (f j / δ ^ m) = aeval P.x (p j) * (f i / δ ^ m) := by
      rw [← hq i, ← hq j]
      ring
    have hi := polynomial_rings_mem_of_mvpoly_poly_lem_264 z P.x hxA (p i)
    have hj := polynomial_rings_mem_of_mvpoly_poly_lem_264 z P.x hxA (p j)
    simp only [Function.comp_apply]
    rw [show (fun c => z.val (P.x c)) = z.val ∘ P.x from rfl] at hi hj
    rw [← hi.2, ← hj.2, ← artin_galois_mem_lem_24 z hi.1 (hmem j), ← artin_galois_mem_lem_24 z hj.1 (hmem i), hK]
  have hp' := div_le_div_of_nonneg_right hp (Nat.cast_nonneg (finrank ℚ F))
  beta_reduce
  linarith

end Arithmetic2.PolynomialRingsNs1842
