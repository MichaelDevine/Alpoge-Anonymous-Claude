module
public import Proofs.WittSubspace.MatrixLinearNs768MatrixLinearNs82
public import Proofs.CoreArithmetic.EffectiveFormWittSubspaceLe
public import Proofs.ArtinGalois.MatrixLinearNs2526ArtinGalois394
public import Proofs.CoreArithmetic.WittSubspaceNs58CoreArithmeticEq
public import Proofs.AbelianHeights.CoreArithmeticNs1714LogHeightLe

@[expose] public section

noncomputable section
namespace Arithmetic2.V.MatrixLinearNs768
open Arithmetic2.V.EffectiveForm Arithmetic2.Variants.PolynomialRingsNs966.CoreArithmeticNs1714

private theorem matrix_linear_le_lem_1124 {G G₁ H G' : ℕ → ℕ} (hA : IsWittSubspaceLePred52 G G₁ H G') {i b x : ℕ} (hx : x ≤ G^[i] b)
    (hi : i ≤ 99) : x ≤ H b ∧ x ≤ H^[99] b ∧ x ≤ G' b := by
  have h₁ : x ≤ H b := (hA.1.le hx hi).trans (hA.2.1 b)
  have h₂ : x ≤ H^[99] b :=
    h₁.trans (by simpa using hA.2.2.1.core_arithmetic_le_lem_2330 (i := 1) (j := 99) (by norm_num) (le_refl b))
  exact ⟨h₁, h₂, h₂.trans (hA.2.2.2 b)⟩

private theorem matrix_linear_le_lem_1678 {G G₁ H G' : ℕ → ℕ} (hA : IsWittSubspaceLePred52 G G₁ H G') {X : ComplexAnalyticNs64} {g : ℕ} {J : ℝ}
    (hd : X.IsMatrixLinearPropPred40 G' g J) {i x : ℕ} (hx : x ≤ G^[i] g) (hi : i ≤ 99) : (x : ℝ) ≤ J := by
  obtain ⟨-, -, g', hg', h_step_hyp_30148, -⟩ := hd
  have h₁ : x ≤ H^[99] g := (matrix_linear_le_lem_1124 hA hx hi).2.1
  have h₂ : H^[99] g ≤ H^[99] g' := hA.2.2.1.core_arithmetic_le_lem_2330 le_rfl hg'
  exact (Nat.cast_le.mpr (h₁.trans (h₂.trans (hA.2.2.2 g')))).trans h_step_hyp_30148.1

private theorem matrix_linear_le_lem_2336 (X : ComplexAnalyticNs64) {g r : ℕ} {v : Fin r → Derivation ℚ X.K X.K} (core_arithmetic_eq_lem_15176 : X.MatrixLinearNs220 g v) :
    r ≤ X.s := by
  classical
  have matrix_linear_eq_lem_5150 := (Arithmetic2.V.MatrixLinearNs1664.WittSubspaceNs58.schemes_curves_eq_lem_3662 Arithmetic2.V.MatrixLinearNs2526.artin_galois_eq_lem_1400).1
  have h_sum_hyp_218 : Arithmetic2.V.MatrixLinearNs2526.TorusFourierNs6 X.κ X.D X.T := ⟨fun i x hx => X.vertical i x hx, X.dual⟩
  have h_mem_hyp_2074 : ∀ a, v a ∈ Submodule.span X.K ((Finset.univ.image X.D : Finset _) : Set _) := by
    intro a
    rw [matrix_linear_eq_lem_5150 X.K X.κ X.s X.T X.D X.basis h_sum_hyp_218 (v a) (core_arithmetic_eq_lem_15176.1 a)]
    exact Submodule.sum_mem _ fun j _ => Submodule.smul_mem _ _ (Submodule.subset_span (by simp))
  have h := linearIndependent_le_span_aux' v core_arithmetic_eq_lem_15176.2.1 _ (by rintro _ ⟨a, rfl⟩; exact h_mem_hyp_2074 a)
  simp only [Fintype.card_fin, Finset.coe_sort_coe, Fintype.card_coe] at h
  exact h.trans (Finset.card_image_le.trans (by simp))

private theorem abelian_heights_le_lem_248 {G : ℕ → ℕ} (hG : CoreArithmeticNs3170 G) (g : ℕ) :
    8 * (g + 1) ^ 2 ≤ G^[3] g ∧ 8 * (g + 1) ^ 2 + 1 ≤ G^[4] g ∧ G (8 * (g + 1) ^ 2) ≤ G^[4] g ∧
      (8 * (g + 1) ^ 2 + 1) * G (G (8 * (g + 1) ^ 2)) ≤ G^[6] g := by
  have a₁ : g + 1 ≤ G^[1] g := by simpa using hG.core_arithmetic_le_lem_36 g
  have a₂ : 8 ≤ G^[2] g := le_trans (by norm_num) (hG.core_arithmetic_le_lem_2840 g)
  have a₃ : 8 * (g + 1) ^ 2 ≤ G^[3] g := by
    rw [sq]; exact hG.tensor_liouville_le_lem_8 a₂ (hG.tensor_liouville_le_lem_8 a₁ a₁)
  have a₄ : 8 * (g + 1) ^ 2 + 1 ≤ G^[4] g :=
    hG.log_le_lem_14 a₃ (le_trans (by norm_num) (hG.up a₂ (by norm_num)))
  have a₅ : G (8 * (g + 1) ^ 2) ≤ G^[4] g := hG.abelian_heights_le_lem_2 a₃
  have a₆ : G (G (8 * (g + 1) ^ 2)) ≤ G^[5] g := hG.abelian_heights_le_lem_2 a₅
  exact ⟨a₃, a₄, a₅, hG.tensor_liouville_le_lem_8 (hG.up a₄ (by norm_num)) a₆⟩

private theorem core_arithmetic_le_lem_5614 (g : ℕ) {J : ℝ} (matrix_eq_zero_lem_168 : 0 ≤ J) :
    (2 * g + 5) * (J / ((8 * (g + 1) ^ 2 : ℕ) + 1)) ≤ J / (g + 1) := by
  have hp : (0 : ℝ) < (8 * (g + 1) ^ 2 : ℕ) + 1 := by positivity
  have hq : (0 : ℝ) < g + 1 := by positivity
  rw [← mul_div_assoc, div_le_div_iff₀ hp hq]
  have h : ((2 * g + 5) * (g + 1) : ℝ) ≤ (8 * (g + 1) ^ 2 : ℕ) + 1 := by
    push_cast; nlinarith
  nlinarith [mul_le_mul_of_nonneg_left h matrix_eq_zero_lem_168]

theorem matrix_linear_eq_lem_8672 : IsWittSubspaceEqPred1466 := by
  intro mono n G G₁ H G' hA values polynomial_rings_ne_of_card_lem polynomial_rings_le_lem_1924 core_arithmetic_prop_lem_3652 space step below X E Φ r g v J hr h_le_hyp_13234 hΦ core_arithmetic_eq_lem_15176
  have hG : CoreArithmeticNs3170 G := hA.1.1
  have hH : CoreArithmeticNs3170 H := hA.2.2.1
  have hGG' : ∀ i ≤ 99, ∀ b, G^[i] b ≤ G' b := fun i hi b => (matrix_linear_le_lem_1124 hA le_rfl hi).2.2
  have matrix_eq_zero_lem_168 : 0 ≤ J := by
    obtain ⟨-, -, g', -, h_step_hyp_30148, -⟩ := h_le_hyp_13234
    exact ComplexAnalyticNs64.abelian_heights_le_lem_174 X h_step_hyp_30148
  rcases Nat.lt_succ_iff_lt_or_eq.mp hr with hlt | rfl
  · exact below X E Φ r g v J hlt
      (mono G G' X g g 0 J hG le_rfl le_rfl (fun b _ => hGG' 3 (by norm_num) b) h_le_hyp_13234) hΦ core_arithmetic_eq_lem_15176
  by_contra hgt
  rw [not_le] at hgt
  obtain ⟨b₃, b₄, h_le_hyp_11920, b₆⟩ := abelian_heights_le_lem_248 hG g
  set g₂ := 8 * (g + 1) ^ 2 with hg₂
  set g₃ := G g₂ with hg₃
  have h_le_hyp_8380 : g ≤ g₂ := by rw [hg₂]; nlinarith
  have h_le_hyp_5618 : g₂ ≤ g₃ := (hG.core_arithmetic_le_lem_36 g₂).le
  have h_le_hyp_1518 : g ≤ g₃ := h_le_hyp_8380.trans h_le_hyp_5618
  have h_step_hyp_61974 : X.SchemesCurvesNs180 g₂ (G g₂) J :=
    ComplexAnalyticNs64.abelian_heights_prop_lem_410 X mono values hG (k := 3) h_le_hyp_8380 b₃ (fun b _ => hGG' _ (by norm_num) b) h_le_hyp_13234
  have h_step_hyp_27940 : X.SchemesCurvesNs180 g₃ (G g₃) J :=
    ComplexAnalyticNs64.abelian_heights_prop_lem_410 X mono values hG (k := 4) h_le_hyp_1518 h_le_hyp_11920 (fun b _ => hGG' _ (by norm_num) b) h_le_hyp_13234
  have h_step_hyp_47292 : X.IsMatrixLinearPropPred40 H g₃ J := by
    refine mono H G' X g g₃ 1 J hH h_le_hyp_1518 (by simpa using (matrix_linear_le_lem_1124 hA h_le_hyp_11920 (by norm_num)).1) ?_ h_le_hyp_13234
    intro b _
    exact (hH.core_arithmetic_le_lem_2330 (i := 1 + 3) (j := 99) (by norm_num) le_rfl).trans (hA.2.2.2 b)
  have h_step_hyp_25534 : X.IsMatrixLinearPropPred40 G g₃ J :=
    mono G G' X g g₃ 4 J hG h_le_hyp_1518 h_le_hyp_11920 (fun b _ => hGG' _ (by norm_num) b) h_le_hyp_13234
  have h_step_hyp_53530 : r ≤ g := by
    have h := h_le_hyp_13234.1.card_le
    have := matrix_linear_le_lem_2336 X core_arithmetic_eq_lem_15176.1
    omega
  set u := J / ((g₂ : ℝ) + 1) with hu
  have hu0 : 0 ≤ u := by positivity
  have hp₂ : (0 : ℝ) < (g₂ : ℝ) + 1 := by positivity
  have h_det_hyp_70 : (G g₃ : ℝ) ≤ u := by
    rw [hu, le_div_iff₀ hp₂, mul_comm]
    exact_mod_cast matrix_linear_le_lem_1678 hA h_le_hyp_13234 b₆ (by norm_num)
  have h_le_hyp_10248 : (2 * g + 5) * u ≤ J / (g + 1) := core_arithmetic_le_lem_5614 g matrix_eq_zero_lem_168
  have h_step_hyp_54368 : J / ((g₃ : ℝ) + 1) ≤ u :=
    div_le_div_of_nonneg_left matrix_eq_zero_lem_168 hp₂ (by exact_mod_cast Nat.succ_le_succ h_le_hyp_5618)
  have hint : X.IsMatrixLinearExistsPred284 (G g₂) v := by
    refine core_arithmetic_prop_lem_3652 X E Φ r g₂ v J h_step_hyp_61974 (ComplexAnalyticNs64.abelian_heights_le_lem_194 X hΦ h_le_hyp_8380) (ComplexAnalyticNs64.abelian_heights_prop_lem_456 X core_arithmetic_eq_lem_15176 h_le_hyp_8380) ?_
    intro Φ' h_step_hyp_48670 hsub
    rcases polynomial_rings_ne_of_card_lem X E Φ' r g₃ v (-2 * u) J h_step_hyp_27940 h_step_hyp_48670 (ComplexAnalyticNs64.combinatorics_graph_prop_lem_842 X core_arithmetic_eq_lem_15176.1 h_le_hyp_1518) with sumDef_264 | hbasis
    · exfalso
      have hΛ : -(g₃ * J) ≤ -2 * u := by
        have h₁ : u ≤ J := div_le_self matrix_eq_zero_lem_168 (by linarith [(Nat.cast_nonneg g₂ : (0 : ℝ) ≤ g₂)])
        have h₂ : (2 : ℝ) ≤ g₃ := by exact_mod_cast le_trans (by omega) (hG.witt_subspace_le_lem_236 g₂)
        nlinarith
      obtain ⟨X', h_step_hyp_3940, r', g₁, v', hr', hg₁, h_lt_hyp_994, h_step_hyp_55744, hv', hex⟩ :=
        step X E Φ' r g₃ v (-2 * u) J h_step_hyp_47292 h_step_hyp_48670 (ComplexAnalyticNs64.abelian_heights_prop_lem_456 X core_arithmetic_eq_lem_15176 h_le_hyp_1518) hΛ sumDef_264
      have h₁ := below X' E h_step_hyp_3940 r' g₁ v' J hr' h_lt_hyp_994 h_step_hyp_55744 hv'
      have h₂ := polynomial_rings_le_lem_1924 X E Φ Φ' r g₃ v J h_step_hyp_27940 (ComplexAnalyticNs64.abelian_heights_le_lem_194 X hΦ h_le_hyp_1518) h_step_hyp_48670 hsub
        (ComplexAnalyticNs64.combinatorics_graph_prop_lem_842 X core_arithmetic_eq_lem_15176.1 h_le_hyp_1518)
      have h₃ : ((g : ℝ) + 1) * (-2 * u) ≤ min (-2 * u) (r * (-2 * u)) := by
        have hr' : (r : ℝ) ≤ g := by exact_mod_cast h_step_hyp_53530
        exact le_min (by nlinarith [(Nat.cast_nonneg g : (0 : ℝ) ≤ g)]) (by nlinarith)
      have h₄ : J / ((g₁ : ℝ) + 1) ≤ J / ((g₃ : ℝ) + 1) :=
        div_le_div_of_nonneg_left matrix_eq_zero_lem_168 (by positivity) (by exact_mod_cast Nat.succ_le_succ hg₁)
      nlinarith
    · exact ComplexAnalyticNs64.abelian_heights_prop_of_prime_lem_32 X hbasis (by linarith)
  have h := space X E Φ r g₃ v J h_step_hyp_25534 (ComplexAnalyticNs64.abelian_heights_le_lem_194 X hΦ h_le_hyp_1518) (ComplexAnalyticNs64.combinatorics_graph_prop_lem_842 X core_arithmetic_eq_lem_15176.1 h_le_hyp_1518) hint
  have h' : J / ((g₃ : ℝ) + 1) ≤ J / ((g : ℝ) + 1) :=
    div_le_div_of_nonneg_left matrix_eq_zero_lem_168 (by positivity) (by exact_mod_cast Nat.succ_le_succ h_le_hyp_1518)
  linarith

end Arithmetic2.V.MatrixLinearNs768
