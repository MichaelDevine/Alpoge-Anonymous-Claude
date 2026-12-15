module
public import Proofs.MatrixLinear.MatrixLinearNs24LinIndepStruct12

@[expose] public section

namespace Arithmetic2.AbelianHeights.MatrixLinearNs24

variable {p g n n' : ℕ} {ι B S R K : Type} [CommRing B] [CommRing S] [CommRing R] [CommRing K]
  [Algebra B S] [Algebra R K]

private theorem core_arithmetic_mem_lem_972 (𝒟 : SchemesCurvesNs262 g n n' ι B S R K) {e : K} {η : S → K}
    (hη : CoreArithmeticNs1076 p 𝒟.red e η) {c c' : ι} (hreg : ∀ w ∈ 𝒟.matrixLinearDef_612 c', η w ∈ 𝒟.artin_galois_eq_lem_7100 c')
    {v : S} (core_arithmetic_eq_lem_15176 : v ∈ 𝒟.matrixLinearDef_612 c) : η v ∈ 𝒟.overlap c c' := by
  obtain ⟨τ, hτ, h_step_hyp_32584, θ, hθ, h_step_hyp_10252⟩ := 𝒟.prop_fld_1754 c c' v core_arithmetic_eq_lem_15176
  have key : η v = θ ^ p * (η (τ * v) - 𝒟.red v ^ p * η τ) := by
    rw [hη.map_mul, add_sub_cancel_right, ← mul_assoc, ← mul_pow, h_step_hyp_10252, one_pow, one_mul]
  rw [key]
  exact mul_mem (pow_mem hθ p) (sub_mem (𝒟.prop_fld_1638 c c' (hreg _ h_step_hyp_32584))
    (mul_mem (pow_mem (𝒟.prop_fld_320 c c' (𝒟.prop_fld_2044 c v core_arithmetic_eq_lem_15176)) p)
      (𝒟.prop_fld_1638 c c' (hreg τ hτ))))

theorem core_arithmetic_eq_lem_9326 : IsMatrixLinearEqPred362 := by
  intro hloc matrix_linear_eq_lem_5150 p _ g n n' ι B S R K _ _ _ _ _ _ _ 𝒟 ε δ hδ
  choose h_step_hyp_36564 h_step_hyp_60002 using hloc p g n n' ι B S R K 𝒟 ε δ hδ
  set o := 𝒟.origin
  have h_eq_hyp_5496 : ∀ c, CoreArithmeticNs1076 p 𝒟.red 0 fun v => h_step_hyp_36564 c v - h_step_hyp_36564 o v := fun c => by
    have := (h_step_hyp_60002 c).1.core_arithmetic_prop_lem_12 (h_step_hyp_60002 o).1
    rwa [sub_self] at this
  choose k hk h_sum_hyp_218 using fun c => matrix_linear_eq_lem_5150 p g n n' ι B S R K K 𝒟 𝒟.red _ (h_eq_hyp_5496 c) fun b => by
    rw [(h_step_hyp_60002 c).2.1, (h_step_hyp_60002 o).2.1, sub_self]
  have h_step_hyp_48378 : ∀ a c c', k c a - k c' a ∈ 𝒟.overlap c c' := fun a c c' => by
    obtain ⟨m, u, v, huv, hu⟩ := 𝒟.dual c a
    rw [h_sum_hyp_218 c a m u v hu, h_sum_hyp_218 c' a m u v hu, ← Finset.sum_sub_distrib]
    refine sum_mem fun i _ => ?_
    rw [← mul_sub, sub_sub_sub_cancel_right]
    exact mul_mem (pow_mem (𝒟.prop_fld_320 c c' (𝒟.prop_fld_2044 c _ (huv i).1)) p)
      (sub_mem (𝒟.prop_fld_320 c c' ((h_step_hyp_60002 c).2.2 _ (huv i).2))
        (core_arithmetic_mem_lem_972 𝒟 (h_step_hyp_60002 c').1 (h_step_hyp_60002 c').2.2 (huv i).2))
  choose z hz using fun a => 𝒟.cech (fun c => k c a) fun c c' => h_step_hyp_48378 a c c'
  refine ⟨fun v => h_step_hyp_36564 o v + ∑ a, z a * 𝒟.red (𝒟.val_fld_3152 a v) ^ p, ⟨?_, fun b => ?_, ?_⟩⟩
  · have := (h_step_hyp_60002 o).1.add (CoreArithmeticNs1076.core_arithmetic_prop_lem_8 Finset.univ z (fun _ => 0) _ fun a _ =>
      core_arithmetic_eq_of_prime_lem_30 𝒟.red (𝒟.val_fld_3152 a))
    simpa only [mul_zero, Finset.sum_const_zero, add_zero] using this
  · simp [(h_step_hyp_60002 o).2.1, (Fact.out : p.Prime).ne_zero]
  · intro c v core_arithmetic_eq_lem_15176
    have e : 𝒟.pole c ^ n * (h_step_hyp_36564 o v + ∑ a, z a * 𝒟.red (𝒟.val_fld_3152 a v) ^ p) =
        𝒟.pole c ^ n * h_step_hyp_36564 c v -
          ∑ a, 𝒟.red (𝒟.val_fld_3152 a v) ^ p * (𝒟.pole c ^ n * (k c a - z a)) := by
      have hsum : ∑ a, 𝒟.red (𝒟.val_fld_3152 a v) ^ p * (𝒟.pole c ^ n * (k c a - z a)) =
          𝒟.pole c ^ n * (∑ a, 𝒟.red (𝒟.val_fld_3152 a v) ^ p * k c a -
            ∑ a, z a * 𝒟.red (𝒟.val_fld_3152 a v) ^ p) := by
        rw [← Finset.sum_sub_distrib, Finset.mul_sum]
        exact Finset.sum_congr rfl fun a _ => by ring
      rw [hsum, ← hk c v]
      ring
    rw [e]
    refine sub_mem (mul_mem (pow_mem (𝒟.polynomial_rings_mem_lem_22 c) n) ((h_step_hyp_60002 c).2.2 v core_arithmetic_eq_lem_15176)) (sum_mem fun a _ => ?_)
    refine mul_mem (pow_mem ?_ p) (hz a c)
    rw [← 𝒟.prop_fld_162]
    exact 𝒟.prop_fld_2400 a c _ (𝒟.prop_fld_2044 c v core_arithmetic_eq_lem_15176)

end Arithmetic2.AbelianHeights.MatrixLinearNs24
