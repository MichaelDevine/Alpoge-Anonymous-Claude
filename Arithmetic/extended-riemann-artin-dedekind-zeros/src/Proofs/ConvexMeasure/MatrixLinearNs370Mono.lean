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

private theorem ConvexMeasureNs1472.mono {j a a' c c' : ℕ} (h : ConvexMeasureNs1472 d n C₀ j a c) (ha : a' ≤ a)
    (hc : c ≤ c') : ConvexMeasureNs1472 d n C₀ j a' c' := by
  filter_upwards [h, convex_measure_lt_lem_288, convex_measure_eventually_lem_46 1] with s h he hl 𝒮 V hV hs
  obtain ⟨y, hy, hL⟩ := h 𝒮 V hV hs
  refine ⟨y, hy.mono le_rfl (pow_le_pow_right₀ hl hc), ?_⟩
  unfold ConvexMeasureNs256 at hL ⊢
  exact hL.mono (he.2.1 ha) fun p hp E hE => (hp E hE).trans (he.2.1 ha)
private theorem CoreArithmeticNs128.mono {j a c c' : ℕ} (h : CoreArithmeticNs128 d n C₀ j a c) (hc : c ≤ c') :
    CoreArithmeticNs128 d n C₀ j a c' := by
  filter_upwards [h, convex_measure_eventually_lem_46 1] with s h hl 𝒮
  obtain ⟨l, y, hy, hm⟩ := h 𝒮
  exact ⟨l, y, hy.mono le_rfl (pow_le_pow_right₀ hl hc), hm⟩
private theorem ConvexMeasureNs136.mono {C₁ : ℝ} {j a c c' : ℕ} (h : ConvexMeasureNs136 d n C₀ C₁ j a c)
    (hc : c ≤ c') : ConvexMeasureNs136 d n C₀ C₁ j a c' := by
  filter_upwards [h, convex_measure_eventually_lem_46 1] with s h hl 𝒮 z hz hzJ L hL
  obtain ⟨y, hy, hl'⟩ := h 𝒮 z hz hzJ L hL
  exact ⟨y, hy.mono le_rfl (by linarith [pow_le_pow_right₀ hl hc]), hl'⟩
private theorem convex_measure_le_lem_872 (hA : IsLogLePred30 d C) (h₀ : 10 ≤ C₀) :
    ∀ j ≤ n, ∀ a, ∃ c, ConvexMeasureNs1472 d n C₀ j a c := by
  intro j
  induction j with
  | zero => exact fun _ a => ⟨0, convex_measure_eq_lem_3770 hA h₀ a⟩
  | succ j ih =>
    intro hj a
    obtain ⟨a₅, h₅⟩ := convex_measure_prop_lem_1400 hA h₀ hj a
    obtain ⟨a₄, h₄⟩ := convex_measure_prop_lem_550 hA h₀ hj a₅
    obtain ⟨a₃, h₃⟩ := convex_measure_prop_lem_1390 hA h₀ hj a₄
    obtain ⟨a₂, h₂⟩ := convex_measure_prop_lem_1532 hA h₀ hj a₃
    obtain ⟨c₂, t₂⟩ := ih (by omega) a₂
    obtain ⟨c₄, t₄⟩ := ih (by omega) a₄
    obtain ⟨C₂, e₂⟩ := h₂ c₂
    obtain ⟨C₃, e₃⟩ := h₃ C₂
    obtain ⟨C₄, e₄⟩ := h₄ (max C₃ c₄)
    exact (h₅ C₄).imp fun _ e =>
      e (e₄ ((e₃ (e₂ t₂)).mono (le_max_left _ _)) (t₄.mono le_rfl (le_max_right _ _)))
private theorem convex_measure_le_lem_3738 (hA : IsLogLePred30 d C) (h₀ : 10 ≤ C₀) (C₁ : ℝ) :
    ∀ j ≤ n, ∀ a, ∃ c, ConvexMeasureNs136 d n C₀ C₁ j a c := by
  intro j
  induction j with
  | zero => exact fun _ a => ⟨0, convex_measure_eq_lem_3430 hA h₀ C₁ a⟩
  | succ j ih =>
    intro hj a
    obtain ⟨b, h⟩ := matrix_linear_eq_lem_13162 hA h₀ C₁ hj a
    obtain ⟨c₁, t₁⟩ := convex_measure_le_lem_872 hA h₀ (j + 1) hj b
    obtain ⟨c₂, t₂⟩ := ih (by omega) b
    exact (h (max c₁ c₂)).imp fun _ e =>
      e (t₁.mono le_rfl (le_max_left _ _)) (t₂.mono (le_max_right _ _))
private theorem convex_measure_le_lem_1092 (hA : IsLogLePred30 d C) (h₀ : 10 ≤ C₀) (C₁ : ℝ) :
    ∃ c : ℕ, ∀ᶠ s : Sc in val_eq_lem_8, ∀ j : Fin n,
    ∀ (𝒮 : ConvexMeasureNs1988 A n C₀ s) (z : ℝ), 10 * s.CoreArithmeticNs2686 n C₀ ≤ z → z ≤ C₁ * s.J →
      IsZmodPropPred26 d 𝒮 (fun p => (𝒮 p).T.G (j + 1)) z (s.coreArithmeticDef_1504 5)
        (s.MatrixLinearNs108 * ((j : ℕ) + 1 : ℕ) * z + s.lam ^ c) := by
  choose c hc using fun j : Fin n => convex_measure_le_lem_3738 hA h₀ C₁ (j + 1) j.2 5
  exact ⟨_, Filter.eventually_all.2 fun j => (hc j).mono (Finset.le_sup (Finset.mem_univ j))⟩
end PlacedTensorLiouville.MatrixLinearNs370
