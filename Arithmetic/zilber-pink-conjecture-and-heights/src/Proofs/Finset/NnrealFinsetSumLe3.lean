module

public import Proofs.Metric.DistNnrealFinsetEq14

namespace aux_sym_4249.aux_sym_6157
end aux_sym_4249.aux_sym_6157
open aux_sym_4249.aux_sym_6157

@[expose] public section

noncomputable section
open scoped NNReal
namespace aux_sym_9833.Field
open aux_sym_4249 aux_sym_10020 aux_sym_10033

theorem aux_le_lem_6980 {𝔽 : Type} [Field 𝔽] {M : aux_sym_3844.{0} 𝔽} (hM : M.aux_sym_127 = 1) {z : M.F} {R : ℕ}
    (h : AuxNs2652 z R) : aux_sym_2804 z ≤ R := by
  have hsq := h.aux_sym_9005
  set g : ℝ → ℝ := fun a => aux_sym_3844.aux_sym_6360 (z.step a) with hg
  have hanti : ∀ a b : ℝ, a ≤ b → g b ≤ g a := fun a b hab =>
    aux_sym_3844.aux_sym_4351.monotone (z.anti hab)
  have hS : ∑ i ∈ Finset.range (2 * R), (2 * (R - i : ℝ) - 1) * aux_sym_3844.aux_sym_6360 (z.step (R - i)) ≤ 0 := by
    have hrefl := Finset.sum_range_reflect
      (fun i : ℕ => (2 * (R - i : ℝ) - 1) * aux_sym_3844.aux_sym_6360 (z.step (R - i))) (2 * R)
    have h2 : 2 * ∑ i ∈ Finset.range (2 * R), (2 * (R - i : ℝ) - 1) * aux_sym_3844.aux_sym_6360 (z.step (R - i)) =
        ∑ i ∈ Finset.range (2 * R), ((2 * (R - i : ℝ) - 1) * aux_sym_3844.aux_sym_6360 (z.step (R - i)) +
          (2 * (R - ((2 * R - 1 - i : ℕ) : ℝ)) - 1) * aux_sym_3844.aux_sym_6360 (z.step (R - ((2 * R - 1 - i : ℕ) : ℝ)))) := by
      rw [Finset.sum_add_distrib, hrefl]; ring
    have h_step_12338 : ∀ i ∈ Finset.range (2 * R), ((2 * (R - i : ℝ) - 1) * aux_sym_3844.aux_sym_6360 (z.step (R - i)) +
          (2 * (R - ((2 * R - 1 - i : ℕ) : ℝ)) - 1) * aux_sym_3844.aux_sym_6360 (z.step (R - ((2 * R - 1 - i : ℕ) : ℝ)))) ≤ 0 := by
      intro i hi
      have hi' : i < 2 * R := Finset.mem_range.1 hi
      have hc : (((2 * R - 1 - i : ℕ)) : ℝ) = 2 * R - 1 - i := by
        rw [Nat.cast_sub (by omega), Nat.cast_sub (by omega)]; push_cast; ring
      rw [hc]
      have key : ∀ a b : ℝ, (a - b) * (g a - g b) ≤ 0 := by
        intro a b
        rcases le_total a b with hab | hab
        · exact mul_nonpos_of_nonpos_of_nonneg (by linarith) (by linarith [hanti a b hab])
        · exact mul_nonpos_of_nonneg_of_nonpos (by linarith) (by linarith [hanti b a hab])
      have := key (R - i) (R - (2 * R - 1 - i))
      simp only [hg] at this
      nlinarith [this]
    linarith [Finset.sum_nonpos h_step_12338]
  rw [hM, mul_one] at hsq
  have h0 : (0 : ℝ) ≤ R := Nat.cast_nonneg R
  nlinarith [aux_sym_6881 z, sq_nonneg (aux_sym_2804 z - R), sq_nonneg (aux_sym_2804 z + R)]

theorem aux_le_lem_10559 {𝔽 : Type} [Field 𝔽] {M : aux_sym_3844.{0} 𝔽} (hM : M.aux_sym_127 = 1) {z : M.F} {R : ℕ}
    (h : AuxNs2652 z R) : aux_sym_2804 z.aux_sym_2728 ≤ R :=
  (aux_sym_6440.aux_le_lem_2853 (by rw [aux_sym_3844.aux_sym_10508]; exact hM) z).trans (aux_le_lem_6980 hM h)

end aux_sym_9833.Field
