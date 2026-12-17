module
public import Proofs.General.Sum9

@[expose] public section

noncomputable section
namespace aux_sym_5167.aux_sym_9420.aux_sym_5258

namespace AuxNs655

variable {W A I : Type} [Fintype W] (wt : W → ℝ) (L : A → I → W → ℝ) (μ : I → W → ℝ) (c R : A → W → ℝ)
  (m : A → ℝ)


def auxDef_2116 (a : A) (i : I) (w : W) : ℝ := (R a w - c a w) / m a - (L a i w - μ i w)

omit [Fintype W] in
theorem aux_le_lem_10269 {a : A} {i : I} {w : W} (hm : 0 < m a) (h : c a w + m a * (L a i w - μ i w) ≤ R a w) :
    0 ≤ auxDef_2116 L μ c R m a i w := by
  unfold auxDef_2116
  rw [sub_nonneg, le_div_iff₀ hm]
  linarith [mul_comm (m a) (L a i w - μ i w)]

theorem sum_eq_lem_376 (a : A) (i : I) (hc : ∑ w, wt w * c a w = 0) (hL : ∑ w, wt w * L a i w = 0) :
    ∑ w, wt w * auxDef_2116 L μ c R m a i w = (∑ w, wt w * R a w) / m a + ∑ w, wt w * μ i w := by
  have aux_sym_2202 : ∀ w, wt w * auxDef_2116 L μ c R m a i w =
      (m a)⁻¹ * (wt w * R a w) - (m a)⁻¹ * (wt w * c a w) - wt w * L a i w + wt w * μ i w := by
    intro w
    unfold auxDef_2116
    ring
  rw [Finset.sum_congr rfl (fun w _ => aux_sym_2202 w)]
  simp only [Finset.sum_add_distrib, Finset.sum_sub_distrib, ← Finset.mul_sum]
  rw [hc, hL]
  ring

end AuxNs655

open AuxNs655 in
theorem aux_lem_13030 : AuxNs655 := by
  intro W A I _ _ _ wt L μ c R m hwt hm hc hL h a a₀ i o
  have aux_sym_2202 : ∀ w, wt w * max 0 (L a i w - L a o w - L a₀ i w + L a₀ o w) ≤
      wt w * auxDef_2116 L μ c R m a o w + wt w * auxDef_2116 L μ c R m a₀ i w := by
    intro w
    rw [← mul_add]
    apply mul_le_mul_of_nonneg_left _ (hwt w)
    have h1 := aux_le_lem_10269 L μ c R m (hm a) (h a o w)
    have h2 := aux_le_lem_10269 L μ c R m (hm a₀) (h a₀ i w)
    have h3 := aux_le_lem_10269 L μ c R m (hm a) (h a i w)
    have h4 := aux_le_lem_10269 L μ c R m (hm a₀) (h a₀ o w)
    refine max_le (add_nonneg h1 h2) ?_
    unfold auxDef_2116 at h1 h2 h3 h4 ⊢
    linarith
  calc ∑ w, wt w * max 0 (L a i w - L a o w - L a₀ i w + L a₀ o w)
      ≤ ∑ w, (wt w * auxDef_2116 L μ c R m a o w + wt w * auxDef_2116 L μ c R m a₀ i w) :=
        Finset.sum_le_sum fun w _ => aux_sym_2202 w
    _ = (∑ w, wt w * R a w) / m a + (∑ w, wt w * R a₀ w) / m a₀ + ∑ w, wt w * μ i w +
          ∑ w, wt w * μ o w := by
        rw [Finset.sum_add_distrib, sum_eq_lem_376 wt L μ c R m a o (hc a) (hL a o),
          sum_eq_lem_376 wt L μ c R m a₀ i (hc a₀) (hL a₀ i)]
        ring

end aux_sym_5167.aux_sym_9420.aux_sym_5258
