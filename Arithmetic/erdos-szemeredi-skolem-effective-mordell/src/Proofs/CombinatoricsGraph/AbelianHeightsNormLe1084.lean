module
public import Proofs.CombinatoricsGraph.AbelianHeightsCombinatoricsGraph102
public import Proofs.CombinatoricsGraph.AbelianHeightsExpAbsSum

@[expose] public section

noncomputable section

namespace Arithmetic2.AbelianHeights

open Matrix Complex

variable {g : ℕ}

open Arithmetic2.PolynomialRingsNs260

private theorem norm_le_lem_1084 {c C C' : ℝ} {D D' : ℕ} {F : combinatoricsGraphDef_64 g}
    (h : ∀ x : absDef_104 g, CombinatoricsGraphNs200 c (matrixDef_182 x.1) → ‖F.1 x‖ ≤ C * (1 + ‖x.1 none‖) ^ D)
    (hC : C ≤ C') (hC' : 0 ≤ C') (hD : D ≤ D') :
    ∀ x : absDef_104 g, CombinatoricsGraphNs200 c (matrixDef_182 x.1) → ‖F.1 x‖ ≤ C' * (1 + ‖x.1 none‖) ^ D' := by
  intro x hx
  have h1 : (1 : ℝ) ≤ 1 + ‖x.1 none‖ := le_add_of_nonneg_right (norm_nonneg _)
  have hp : (0 : ℝ) ≤ (1 + ‖x.1 none‖) ^ D := by positivity
  calc ‖F.1 x‖ ≤ C * (1 + ‖x.1 none‖) ^ D := h x hx
    _ ≤ C' * (1 + ‖x.1 none‖) ^ D := mul_le_mul_of_nonneg_right hC hp
    _ ≤ C' * (1 + ‖x.1 none‖) ^ D' := mul_le_mul_of_nonneg_left (pow_le_pow_right₀ h1 hD) hC'

private theorem combinatorics_graph_eq_lem_5938 (r : ℚ) (x : absDef_104 g) :
    (algebraMap ℚ (combinatoricsGraphDef_64 g) r).1 x = (r : ℂ) := by
  have h : algebraMap ℚ (combinatoricsGraphDef_64 g) = (algebraMap ℂ (combinatoricsGraphDef_64 g)).comp (algebraMap ℚ ℂ) :=
    RingHom.ext_rat _ _
  rw [h]
  rfl

private theorem combinatorics_graph_eq_lem_1194 (s : Multiset (Fin g)) (M : ℕ) (c : CoreArithmeticNs3768 g M) (x : absDef_104 g) :
    (combinatoricsGraphDef_456 s M c).1 x = matrixSumMatrixDef_30 s (matrixDef_182 x.1) (fun j => ((c.1 j : ℕ) : ℝ) / M)
      fun j => ((((c.2 j : ℕ) : ℝ) / M : ℝ) : ℂ) := by
  show matrixDef_900 s M (matrixDef_182 x.1) 0 c = _
  unfold matrixDef_900
  congr 1
  funext j
  push_cast
  simp

theorem norm_le_lem_870 {M : ℕ} {F : combinatoricsGraphDef_64 g} (hF : F ∈ combinatoricsGraphDef_102 g M) {c : ℝ}
    (hc : 0 < c) : ∃ (C : ℝ) (D : ℕ), ∀ x : absDef_104 g, CombinatoricsGraphNs200 c (matrixDef_182 x.1) →
      ‖F.1 x‖ ≤ C * (1 + ‖x.1 none‖) ^ D := by
  unfold combinatoricsGraphDef_102 at hF
  induction hF using Algebra.adjoin_induction with
  | mem F hF =>
    rcases hF with rfl | rfl | ⟨p, rfl⟩
    · refine ⟨‖matrixLinearDef_1310 M‖, 0, fun x _ => ?_⟩
      have h : (algebraMap ℂ (combinatoricsGraphDef_64 g) (matrixLinearDef_1310 M)).1 x = matrixLinearDef_1310 M := rfl
      rw [h, pow_zero, mul_one]
    · refine ⟨1, 1, fun x _ => ?_⟩
      have h : (combinatoricsGraphDef_670 g).1 x = x.1 none := rfl
      rw [h, pow_one, one_mul]
      linarith
    · obtain ⟨C, hC⟩ := norm_le_of_matrix_lem_6 p.1 hc
      refine ⟨C, 0, fun x hx => ?_⟩
      rw [combinatorics_graph_eq_lem_1194, pow_zero, mul_one]
      exact hC _ hx _ _
  | algebraMap r =>
    refine ⟨‖(r : ℂ)‖, 0, fun x _ => ?_⟩
    rw [combinatorics_graph_eq_lem_5938, pow_zero, mul_one]
  | add F G _ _ hF hG =>
    obtain ⟨C₁, D₁, h₁⟩ := hF
    obtain ⟨C₂, D₂, h₂⟩ := hG
    have h₁' := norm_le_lem_1084 h₁ (le_max_left C₁ 0) (le_max_right C₁ 0) (le_max_left D₁ D₂)
    have h₂' := norm_le_lem_1084 h₂ (le_max_left C₂ 0) (le_max_right C₂ 0) (le_max_right D₁ D₂)
    refine ⟨max C₁ 0 + max C₂ 0, max D₁ D₂, fun x hx => ?_⟩
    have h : (F + G).1 x = F.1 x + G.1 x := rfl
    rw [h, add_mul]
    exact (norm_add_le _ _).trans (add_le_add (h₁' x hx) (h₂' x hx))
  | mul F G _ _ hF hG =>
    obtain ⟨C₁, D₁, h₁⟩ := hF
    obtain ⟨C₂, D₂, h₂⟩ := hG
    refine ⟨C₁ * C₂, D₁ + D₂, fun x hx => ?_⟩
    have h : (F * G).1 x = F.1 x * G.1 x := rfl
    rw [h, norm_mul, pow_add]
    calc ‖F.1 x‖ * ‖G.1 x‖ ≤ (C₁ * (1 + ‖x.1 none‖) ^ D₁) * (C₂ * (1 + ‖x.1 none‖) ^ D₂) :=
          mul_le_mul (h₁ x hx) (h₂ x hx) (norm_nonneg _) ((norm_nonneg _).trans (h₁ x hx))
      _ = C₁ * C₂ * ((1 + ‖x.1 none‖) ^ D₁ * (1 + ‖x.1 none‖) ^ D₂) := by ring

end Arithmetic2.AbelianHeights
