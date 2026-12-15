import Proofs.CoreArithmetic.LinearRecurrenceNs130LinearRecurrenceEq

noncomputable section

open Set Filter Topology Metric Polynomial
open scoped LaurentSeries

namespace Arithmetic2.MilnorWood.LinearRecurrenceNs130
open Genus

theorem linear_recurrence_prop_of_separable_lem (dl : CoreArithmeticNs412) (matrix_linear_le_of_matrix_lem_2 : IsNcardEventuallyPred) {k d γ : ℕ} {A B : Subalgebra ℂ ℂ⸨X⸩} (i : A ≤ B)
    (hB : CoreArithmeticEchelonNs B γ) (hn : IsIntegrallyClosed B) (hk : 0 < k) {φ f : A} {u : Plane k d} (hu : MatrixLinearNs1476 φ f u) {β : ℂ}
    (b : ℂ × ℂ → Fin k → ℂ) (h : Fin k → A)
    (hb : ∀ w : A →ₐ[ℂ] ℂ, (u.F (w φ)).Separable → ∀ a, b (w φ, w f) a = w (h a)) {c : ℝ} (hc : 0 < c)
    (hs : ∀ᶠ r in 𝓝[>] (0 : ℝ), ∀ z ∈ u.polynomial_rings_mem_of_has_deriv_deriv_lem (ball β r \ {β}), ∀ z' ∈ u.polynomial_rings_mem_of_has_deriv_deriv_lem (ball β r \ {β}), z'.1 = z.1 →
      z' ∉ connectedComponentIn (u.polynomial_rings_mem_of_has_deriv_deriv_lem (ball β r \ {β})) z → c ≤ ‖b z' - b z‖)
    {x x' : B →ₐ[ℂ] ℂ} (hx : x (Subalgebra.inclusion i φ) = β)
    (he : x.comp (Subalgebra.inclusion i) = x'.comp (Subalgebra.inclusion i)) : x = x' := by
  by_contra coeff_ne_zero_of_val_lem
  set ι := Subalgebra.inclusion i
  have hφ : CoreArithmeticEchelonNs2 k (ι φ).1 := hu.1
  have hf : CoreArithmeticEchelonNs2 (k + 1) (ι f).1 := hu.2.1
  have hq : coeff_tot_deg_le_of_abs_lem u.1 (ι φ) (ι f) = 0 := core_arithmetic_eq_zero_lem_146 i hu.2.2.1
  obtain ⟨D, ⟨-, hD⟩, -⟩ := (dl B γ k _ _ hB hk hφ hf).1
  have hA : ∀ y : A, x (ι y) = x' (ι y) := fun y => DFunLike.congr_fun he y
  have hx' : x' (ι φ) = β := (hA φ).symm.trans hx
  have h₁ := (matrix_linear_le_of_matrix_lem_2 B γ k d _ _ u D β hB hk hφ hf hq hn hD).2.2 x hx x' hx' coeff_ne_zero_of_val_lem (fun a => ι (h a)) (c / 2) (half_pos hc)
  obtain ⟨r, hr, w, w', h₀, hw, hw', hcc, hε⟩ := (hs.and h₁).exists
  have h₂ := hr _ hw _ hw' h₀ hcc
  refine absurd h₂ (not_le.2 ((pi_norm_lt_iff hc).2 fun a => ?_))
  have e : b (w (ι φ), w (ι f)) a = w (ι (h a)) := hb (w.comp ι) hw.2.1 a
  have e' : b (w' (ι φ), w' (ι f)) a = w' (ι (h a)) := hb (w'.comp ι) hw'.2.1 a
  rw [Pi.sub_apply, e, e']
  calc ‖w' (ι (h a)) - w (ι (h a))‖ = ‖(w' (ι (h a)) - x' (ι (h a))) - (w (ι (h a)) - x (ι (h a)))‖ := by
        rw [hA, sub_sub_sub_cancel_right]
    _ ≤ _ := norm_sub_le _ _
    _ < c / 2 + c / 2 := add_lt_add (hε a).2 (hε a).1
    _ = c := add_halves c

end Arithmetic2.MilnorWood.LinearRecurrenceNs130
