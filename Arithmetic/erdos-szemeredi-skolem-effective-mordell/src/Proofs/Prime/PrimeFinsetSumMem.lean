module
public import Proofs.Derivation.DerivationMvpolyMatrix54

@[expose] public section

namespace aux_sym_5167.aux_sym_6953.AuxNs60

variable {p g n n' : ℕ} {ι B S R K : Type} [CommRing B] [CommRing S] [CommRing R] [CommRing K]
  [Algebra B S] [Algebra R K]

private theorem aux_mem_lem_2004 (𝒟 : aux_sym_2482 g n n' ι B S R K) {e : K} {η : S → K}
    (hη : AuxNs1965 p 𝒟.red e η) {c c' : ι} (hreg : ∀ w ∈ 𝒟.aux_sym_4269 c', η w ∈ 𝒟.aux_sym_7565 c')
    {v : S} (aux_sym_6589 : v ∈ 𝒟.aux_sym_4269 c) : η v ∈ 𝒟.overlap c c' := by
  obtain ⟨τ, hτ, h_step_28715, θ, hθ, h_step_9025⟩ := 𝒟.fld_2215 c c' v aux_sym_6589
  have key : η v = θ ^ p * (η (τ * v) - 𝒟.red v ^ p * η τ) := by
    rw [hη.map_mul, add_sub_cancel_right, ← mul_assoc, ← mul_pow, h_step_9025, one_pow, one_mul]
  rw [key]
  exact mul_mem (pow_mem hθ p) (sub_mem (𝒟.fld_2070 c c' (hreg _ h_step_28715))
    (mul_mem (pow_mem (𝒟.fld_421 c c' (𝒟.aux_sym_9511 c v aux_sym_6589)) p)
      (𝒟.fld_2070 c c' (hreg τ hτ))))

theorem aux_lem_12059 : auxDef_2950 := by
  intro hloc aux_sym_4200 p _ g n n' ι B S R K _ _ _ _ _ _ _ 𝒟 ε δ hδ
  choose h_step_32269 h_step_53108 using hloc p g n n' ι B S R K 𝒟 ε δ hδ
  set o := 𝒟.origin
  have h_step_31635 : ∀ c, AuxNs1965 p 𝒟.red 0 fun v => h_step_32269 c v - h_step_32269 o v := fun c => by
    have := (h_step_53108 c).1.aux_sym_60 (h_step_53108 o).1
    rwa [sub_self] at this
  choose k hk h_step_35907 using fun c => aux_sym_4200 p g n n' ι B S R K K 𝒟 𝒟.red _ (h_step_31635 c) fun b => by
    rw [(h_step_53108 c).2.1, (h_step_53108 o).2.1, sub_self]
  have h_step_42802 : ∀ a c c', k c a - k c' a ∈ 𝒟.overlap c c' := fun a c c' => by
    obtain ⟨m, u, v, huv, hu⟩ := 𝒟.dual c a
    rw [h_step_35907 c a m u v hu, h_step_35907 c' a m u v hu, ← Finset.sum_sub_distrib]
    refine sum_mem fun i _ => ?_
    rw [← mul_sub, sub_sub_sub_cancel_right]
    exact mul_mem (pow_mem (𝒟.fld_421 c c' (𝒟.aux_sym_9511 c _ (huv i).1)) p)
      (sub_mem (𝒟.fld_421 c c' ((h_step_53108 c).2.2 _ (huv i).2))
        (aux_mem_lem_2004 𝒟 (h_step_53108 c').1 (h_step_53108 c').2.2 (huv i).2))
  choose z hz using fun a => 𝒟.cech (fun c => k c a) fun c c' => h_step_42802 a c c'
  refine ⟨fun v => h_step_32269 o v + ∑ a, z a * 𝒟.red (𝒟.derivation_fld a v) ^ p, ⟨?_, fun b => ?_, ?_⟩⟩
  · have := (h_step_53108 o).1.add (AuxNs1965.aux_sym_39 Finset.univ z (fun _ => 0) _ fun a _ =>
      of_derivation_ring_hom_lem_4 𝒟.red (𝒟.derivation_fld a))
    simpa only [mul_zero, Finset.sum_const_zero, add_zero] using this
  · simp [(h_step_53108 o).2.1, (Fact.out : p.Prime).ne_zero]
  · intro c v aux_sym_6589
    have e : 𝒟.pole c ^ n * (h_step_32269 o v + ∑ a, z a * 𝒟.red (𝒟.derivation_fld a v) ^ p) =
        𝒟.pole c ^ n * h_step_32269 c v -
          ∑ a, 𝒟.red (𝒟.derivation_fld a v) ^ p * (𝒟.pole c ^ n * (k c a - z a)) := by
      have hsum : ∑ a, 𝒟.red (𝒟.derivation_fld a v) ^ p * (𝒟.pole c ^ n * (k c a - z a)) =
          𝒟.pole c ^ n * (∑ a, 𝒟.red (𝒟.derivation_fld a v) ^ p * k c a -
            ∑ a, z a * 𝒟.red (𝒟.derivation_fld a v) ^ p) := by
        rw [← Finset.sum_sub_distrib, Finset.mul_sum]
        exact Finset.sum_congr rfl fun a _ => by ring
      rw [hsum, ← hk c v]
      ring
    rw [e]
    refine sub_mem (mul_mem (pow_mem (𝒟.aux_sym_622 c) n) ((h_step_53108 c).2.2 v aux_sym_6589)) (sum_mem fun a _ => ?_)
    refine mul_mem (pow_mem ?_ p) (hz a c)
    rw [← 𝒟.fld_181]
    exact 𝒟.fld_2992 a c _ (𝒟.aux_sym_9511 c v aux_sym_6589)

end aux_sym_5167.aux_sym_6953.AuxNs60
