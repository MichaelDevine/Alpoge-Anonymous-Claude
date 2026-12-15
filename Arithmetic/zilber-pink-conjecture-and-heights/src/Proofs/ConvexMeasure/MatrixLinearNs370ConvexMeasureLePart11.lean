module

public import Proofs.ConvexMeasure.MatrixLinearNs370ConvexMeasureEqPart51
public import Proofs.ConvexMeasure.MatrixLinearNs370CoreArithmeticIffPart2
import Proofs.ConvexMeasure.MatrixLinearNs370TowerPart2
import Proofs.ConvexMeasure.MatrixLinearNs370ConvexMeasure1532Part2
import Proofs.ConvexMeasure.MatrixLinearNs370CoreArithmeticLePart3

@[expose] public section

open Filter Topology MeasureTheory
open scoped NNReal ENNReal BigOperators
noncomputable section
namespace PlacedTensorLiouville.MatrixLinearNs370
open CoreArithmeticNs3666
variable {A : MatrixLinearNs110} {d : ConvexMeasureNs62 A} {C : ℝ} {n C₀ : ℕ}

private theorem convex_measure_le_lem_1086 {a a' c c' : ℕ} (ha : a' ≤ a) (hc : c ≤ c') : ∀ᶠ s : Sc in val_eq_lem_8,
    s.coreArithmeticDef_1504 a ≤ s.coreArithmeticDef_1504 a' ∧ s.lam ^ c ≤ s.lam ^ c' := by
  filter_upwards [convex_measure_lt_lem_288, convex_measure_le_lem_2518] with s h₁ h₂
  exact ⟨h₁.2.1 ha, pow_le_pow_right₀ (by linarith [h₂.1, h₂.2.1]) hc⟩

private theorem ConvexMeasureNs1472.mono {j a a' c c' : ℕ} (h : ConvexMeasureNs1472 d n C₀ j a c) (ha : a' ≤ a) (hc : c ≤ c') : ConvexMeasureNs1472 d n C₀ j a' c' := by
  filter_upwards [h, convex_measure_le_lem_1086 ha hc] with s H m 𝒮 V hV hb
  obtain ⟨y, hy, hl⟩ := H 𝒮 V hV hb
  exact ⟨y, hy.mono le_rfl m.2, hl.mono m.1 m.1⟩

private theorem CoreArithmeticNs128.mono {j a c c' : ℕ} (h : CoreArithmeticNs128 d n C₀ j a c) (hc : c ≤ c') : CoreArithmeticNs128 d n C₀ j a c' := by
  filter_upwards [h, convex_measure_le_lem_1086 (le_refl a) hc] with s H m 𝒮
  obtain ⟨l, y, hy, hl⟩ := H 𝒮
  exact ⟨l, y, hy.mono le_rfl m.2, hl⟩

private theorem ConvexMeasureNs136.mono {C₁ : ℝ} {j a c c' : ℕ} (h : ConvexMeasureNs136 d n C₀ C₁ j a c) (hc : c ≤ c') : ConvexMeasureNs136 d n C₀ C₁ j a c' := by
  filter_upwards [h, convex_measure_le_lem_1086 (le_refl a) hc] with s H m 𝒮 z h₁ h₂ L hL
  obtain ⟨y, hy, hl⟩ := H 𝒮 z h₁ h₂ L hL
  exact ⟨y, hy.mono le_rfl (by linarith [m.2]), hl⟩

private theorem convex_measure_le_lem_872 (hA : IsLogLePred30 d C) (h₀ : 10 ≤ C₀) : ∀ j ≤ n, ∀ a, ∃ c, ConvexMeasureNs1472 d n C₀ j a c := by
  intro j
  induction j with
  | zero => exact fun _ a => ⟨0, convex_measure_eq_lem_3770 hA h₀ a⟩
  | succ j ih =>
    intro hj a₅
    obtain ⟨a₄, h₅⟩ := convex_measure_prop_lem_1400 hA h₀ hj a₅
    obtain ⟨a₃, h₄⟩ := convex_measure_prop_lem_550 hA h₀ hj a₄
    obtain ⟨a₂, h₃⟩ := convex_measure_prop_lem_1390 hA h₀ hj a₃
    obtain ⟨a₁, h₂⟩ := convex_measure_prop_lem_1532 hA h₀ hj a₂
    obtain ⟨c, hc⟩ := ih (Nat.le_of_lt hj) (max a₁ a₃)
    obtain ⟨c₂, k₂⟩ := h₂ c
    obtain ⟨c₃, k₃⟩ := h₃ c₂
    obtain ⟨c₄, k₄⟩ := h₄ (max c c₃)
    obtain ⟨h_step_hyp_20200, h_le_hyp_6352⟩ := h₅ c₄
    exact ⟨h_step_hyp_20200, h_le_hyp_6352 (k₄ ((k₃ (k₂ (hc.mono (le_max_left _ _) le_rfl))).mono (le_max_right _ _))
      (hc.mono (le_max_right _ _) (le_max_left _ _)))⟩

private theorem convex_measure_le_lem_3738 (hA : IsLogLePred30 d C) (h₀ : 10 ≤ C₀) (C₁ : ℝ) : ∀ j ≤ n, ∀ a, ∃ c, ConvexMeasureNs136 d n C₀ C₁ j a c := by
  intro j
  induction j with
  | zero => exact fun _ a => ⟨0, convex_measure_eq_lem_3430 hA h₀ C₁ a⟩
  | succ j ih =>
    intro hj a'
    obtain ⟨a, h⟩ := matrix_linear_eq_lem_13162 hA h₀ C₁ hj a'
    obtain ⟨c₁, h₁⟩ := convex_measure_le_lem_872 hA h₀ (j + 1) hj a
    obtain ⟨c₂, h₂⟩ := ih (Nat.le_of_lt hj) a
    obtain ⟨c, hc⟩ := h (max c₁ c₂)
    exact ⟨c, hc (h₁.mono le_rfl (le_max_left _ _)) (h₂.mono (le_max_right _ _))⟩

private theorem convex_measure_le_lem_1092 (hA : IsLogLePred30 d C) (h₀ : 10 ≤ C₀) (C₁ : ℝ) : ∃ c : ℕ, ∀ᶠ s : Sc in val_eq_lem_8, ∀ j : Fin n,
    ∀ (𝒮 : ConvexMeasureNs1988 A n C₀ s) (z : ℝ), 10 * s.CoreArithmeticNs2686 n C₀ ≤ z → z ≤ C₁ * s.J →
      IsZmodPropPred26 d 𝒮 (fun p => (𝒮 p).T.G (j + 1)) z (s.coreArithmeticDef_1504 5) (s.MatrixLinearNs108 * ((j : ℕ) + 1 : ℕ) * z + s.lam ^ c) := by
  choose c hc using fun j : Fin n => convex_measure_le_lem_3738 hA h₀ C₁ (j + 1) j.2 5
  exact ⟨Finset.univ.sup c, eventually_all.2 fun j => (hc j).mono (Finset.le_sup (Finset.mem_univ j))⟩

end PlacedTensorLiouville.MatrixLinearNs370
