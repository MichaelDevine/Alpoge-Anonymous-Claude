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

private theorem AuxNs4656.mono {j a a' c c' : ℕ} (h : AuxNs4656 d n C₀ j a c) (ha : a' ≤ a)
    (hc : c ≤ c') : AuxNs4656 d n C₀ j a' c' := by
  filter_upwards [h, eventually_lt_lem_7, eventually_le_lem_19 1] with s h he hl 𝒮 V hV hs
  obtain ⟨y, hy, hL⟩ := h 𝒮 V hV hs
  refine ⟨y, hy.mono le_rfl (pow_le_pow_right₀ hl hc), ?_⟩
  unfold AuxNs1031 at hL ⊢
  exact hL.mono (he.2.1 ha) fun p hp E hE => (hp E hE).trans (he.2.1 ha)
private theorem AuxNs258.mono {j a c c' : ℕ} (h : AuxNs258 d n C₀ j a c) (hc : c ≤ c') :
    AuxNs258 d n C₀ j a c' := by
  filter_upwards [h, eventually_le_lem_19 1] with s h hl 𝒮
  obtain ⟨l, y, hy, hm⟩ := h 𝒮
  exact ⟨l, y, hy.mono le_rfl (pow_le_pow_right₀ hl hc), hm⟩
private theorem AuxNs606.mono {C₁ : ℝ} {j a c c' : ℕ} (h : AuxNs606 d n C₀ C₁ j a c)
    (hc : c ≤ c') : AuxNs606 d n C₀ C₁ j a c' := by
  filter_upwards [h, eventually_le_lem_19 1] with s h hl 𝒮 z hz hzJ L hL
  obtain ⟨y, hy, hl'⟩ := h 𝒮 z hz hzJ L hL
  exact ⟨y, hy.mono le_rfl (by linarith [pow_le_pow_right₀ hl hc]), hl'⟩
private theorem aux_le_lem_2082 (hA : aux_decl_646 d C) (h₀ : 10 ≤ C₀) :
    ∀ j ≤ n, ∀ a, ∃ c, AuxNs4656 d n C₀ j a c := by
  intro j
  induction j with
  | zero => exact fun _ a => ⟨0, aux_lem_16889 hA h₀ a⟩
  | succ j ih =>
    intro hj a
    obtain ⟨a₅, h₅⟩ := aux_exists_lem_465 hA h₀ hj a
    obtain ⟨a₄, h₄⟩ := aux_exists_lem_189 hA h₀ hj a₅
    obtain ⟨a₃, h₃⟩ := aux_exists_lem_459 hA h₀ hj a₄
    obtain ⟨a₂, h₂⟩ := aux_exists_lem_498 hA h₀ hj a₃
    obtain ⟨c₂, t₂⟩ := ih (by omega) a₂
    obtain ⟨c₄, t₄⟩ := ih (by omega) a₄
    obtain ⟨C₂, e₂⟩ := h₂ c₂
    obtain ⟨C₃, e₃⟩ := h₃ C₂
    obtain ⟨C₄, e₄⟩ := h₄ (max C₃ c₄)
    exact (h₅ C₄).imp fun _ e =>
      e (e₄ ((e₃ (e₂ t₂)).mono (le_max_left _ _)) (t₄.mono le_rfl (le_max_right _ _)))
private theorem aux_le_lem_9082 (hA : aux_decl_646 d C) (h₀ : 10 ≤ C₀) (C₁ : ℝ) :
    ∀ j ≤ n, ∀ a, ∃ c, AuxNs606 d n C₀ C₁ j a c := by
  intro j
  induction j with
  | zero => exact fun _ a => ⟨0, aux_lem_15166 hA h₀ C₁ a⟩
  | succ j ih =>
    intro hj a
    obtain ⟨b, h⟩ := aux_lem_31249 hA h₀ C₁ hj a
    obtain ⟨c₁, t₁⟩ := aux_le_lem_2082 hA h₀ (j + 1) hj b
    obtain ⟨c₂, t₂⟩ := ih (by omega) b
    exact (h (max c₁ c₂)).imp fun _ e =>
      e (t₁.mono le_rfl (le_max_left _ _)) (t₂.mono (le_max_right _ _))
private theorem eventually_le_lem_24 (hA : aux_decl_646 d C) (h₀ : 10 ≤ C₀) (C₁ : ℝ) :
    ∃ c : ℕ, ∀ᶠ s : Sc in aux_decl_282, ∀ j : Fin n,
    ∀ (𝒮 : AuxStruct302 A n C₀ s) (z : ℝ), 10 * s.AuxNs4597 n C₀ ≤ z → z ≤ C₁ * s.J →
      zmodDef_297 d 𝒮 (fun p => (𝒮 p).T.G (j + 1)) z (s.aux_sym_5656 5)
        (s.AuxNs336 * ((j : ℕ) + 1 : ℕ) * z + s.lam ^ c) := by
  choose c hc using fun j : Fin n => aux_le_lem_9082 hA h₀ C₁ (j + 1) j.2 5
  exact ⟨_, Filter.eventually_all.2 fun j => (hc j).mono (Finset.le_sup (Finset.mem_univ j))⟩
end aux_sym_4249.aux_sym_1256
