module

public import Proofs.Measure.MeasureIntegrableIntegral104
public import Proofs.Measure.MeasureZmodPrime136
import Proofs.Measure.MeasurePrimeFilter10
import Proofs.Measure.MeasureFilterEnnrealExists2
import Proofs.Measure.MeasureEventuallyFilter27

@[expose] public section

open Filter Topology MeasureTheory
open scoped NNReal ENNReal BigOperators
noncomputable section
namespace aux_sym_4249.aux_sym_1256
open aux_sym_10020
variable {A : aux_sym_279} {d : AuxNs273 A} {C : ℝ} {n C₀ : ℕ}

private theorem eventually_le_lem_23 {a a' c c' : ℕ} (ha : a' ≤ a) (hc : c ≤ c') : ∀ᶠ s : Sc in aux_decl_282,
    s.aux_sym_5656 a ≤ s.aux_sym_5656 a' ∧ s.lam ^ c ≤ s.lam ^ c' := by
  filter_upwards [eventually_lt_lem_7, eventually_lem_13] with s h₁ h₂
  exact ⟨h₁.2.1 ha, pow_le_pow_right₀ (by linarith [h₂.1, h₂.2.1]) hc⟩

private theorem AuxNs4656.mono {j a a' c c' : ℕ} (h : AuxNs4656 d n C₀ j a c) (ha : a' ≤ a) (hc : c ≤ c') : AuxNs4656 d n C₀ j a' c' := by
  filter_upwards [h, eventually_le_lem_23 ha hc] with s H m 𝒮 V hV hb
  obtain ⟨y, hy, hl⟩ := H 𝒮 V hV hb
  exact ⟨y, hy.mono le_rfl m.2, hl.mono m.1 m.1⟩

private theorem AuxNs258.mono {j a c c' : ℕ} (h : AuxNs258 d n C₀ j a c) (hc : c ≤ c') : AuxNs258 d n C₀ j a c' := by
  filter_upwards [h, eventually_le_lem_23 (le_refl a) hc] with s H m 𝒮
  obtain ⟨l, y, hy, hl⟩ := H 𝒮
  exact ⟨l, y, hy.mono le_rfl m.2, hl⟩

private theorem AuxNs606.mono {C₁ : ℝ} {j a c c' : ℕ} (h : AuxNs606 d n C₀ C₁ j a c) (hc : c ≤ c') : AuxNs606 d n C₀ C₁ j a c' := by
  filter_upwards [h, eventually_le_lem_23 (le_refl a) hc] with s H m 𝒮 z h₁ h₂ L hL
  obtain ⟨y, hy, hl⟩ := H 𝒮 z h₁ h₂ L hL
  exact ⟨y, hy.mono le_rfl (by linarith [m.2]), hl⟩

private theorem aux_le_lem_2082 (hA : aux_decl_646 d C) (h₀ : 10 ≤ C₀) : ∀ j ≤ n, ∀ a, ∃ c, AuxNs4656 d n C₀ j a c := by
  intro j
  induction j with
  | zero => exact fun _ a => ⟨0, aux_lem_16889 hA h₀ a⟩
  | succ j ih =>
    intro hj a₅
    obtain ⟨a₄, h₅⟩ := aux_exists_lem_465 hA h₀ hj a₅
    obtain ⟨a₃, h₄⟩ := aux_exists_lem_189 hA h₀ hj a₄
    obtain ⟨a₂, h₃⟩ := aux_exists_lem_459 hA h₀ hj a₃
    obtain ⟨a₁, h₂⟩ := aux_exists_lem_498 hA h₀ hj a₂
    obtain ⟨c, hc⟩ := ih (Nat.le_of_lt hj) (max a₁ a₃)
    obtain ⟨c₂, k₂⟩ := h₂ c
    obtain ⟨c₃, k₃⟩ := h₃ c₂
    obtain ⟨c₄, k₄⟩ := h₄ (max c c₃)
    obtain ⟨h_step_17870, h_step_22847⟩ := h₅ c₄
    exact ⟨h_step_17870, h_step_22847 (k₄ ((k₃ (k₂ (hc.mono (le_max_left _ _) le_rfl))).mono (le_max_right _ _))
      (hc.mono (le_max_right _ _) (le_max_left _ _)))⟩

private theorem aux_le_lem_9082 (hA : aux_decl_646 d C) (h₀ : 10 ≤ C₀) (C₁ : ℝ) : ∀ j ≤ n, ∀ a, ∃ c, AuxNs606 d n C₀ C₁ j a c := by
  intro j
  induction j with
  | zero => exact fun _ a => ⟨0, aux_lem_15166 hA h₀ C₁ a⟩
  | succ j ih =>
    intro hj a'
    obtain ⟨a, h⟩ := aux_lem_31249 hA h₀ C₁ hj a'
    obtain ⟨c₁, h₁⟩ := aux_le_lem_2082 hA h₀ (j + 1) hj a
    obtain ⟨c₂, h₂⟩ := ih (Nat.le_of_lt hj) a
    obtain ⟨c, hc⟩ := h (max c₁ c₂)
    exact ⟨c, hc (h₁.mono le_rfl (le_max_left _ _)) (h₂.mono (le_max_right _ _))⟩

private theorem eventually_le_lem_24 (hA : aux_decl_646 d C) (h₀ : 10 ≤ C₀) (C₁ : ℝ) : ∃ c : ℕ, ∀ᶠ s : Sc in aux_decl_282, ∀ j : Fin n,
    ∀ (𝒮 : AuxStruct302 A n C₀ s) (z : ℝ), 10 * s.AuxNs4597 n C₀ ≤ z → z ≤ C₁ * s.J →
      zmodDef_297 d 𝒮 (fun p => (𝒮 p).T.G (j + 1)) z (s.aux_sym_5656 5) (s.AuxNs336 * ((j : ℕ) + 1 : ℕ) * z + s.lam ^ c) := by
  choose c hc using fun j : Fin n => aux_le_lem_9082 hA h₀ C₁ (j + 1) j.2 5
  exact ⟨Finset.univ.sup c, eventually_all.2 fun j => (hc j).mono (Finset.le_sup (Finset.mem_univ j))⟩

end aux_sym_4249.aux_sym_1256
