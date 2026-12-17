import Mathlib
import Proofs.MvPolynomial.MvpolyDetFinrank

set_option autoImplicit false
set_option maxSynthPendingDepth 3

namespace AuxNs6402.H

open Filter Topology Finset
open ContinuousLinearMap (proj)

theorem aux_lem_10665 : auxDef_9754 := by
  intro ι _ _ g aux_sym_5591 P δ aux_sym_10448 aux_sym_6713 δ0 h
  have dg : Differentiable ℝ g := (aux_sym_10448 1).differentiable (by simp)
  have dp : ∀ i, Differentiable ℝ (aux_decl_266 i g) := fun i =>
    (((aux_sym_10448 2).fderiv_right (m := 1) (by norm_num)).clm_apply contDiff_const).differentiable (by simp)
  obtain ⟨Q, hQ⟩ : ∃ Q : (ι → ℝ) →L[ℝ] ι → ℝ, ∀ ξ i, Q ξ i = if i ∈ aux_sym_5591 then 0 else ξ i :=
    ⟨.pi fun i => if i ∈ aux_sym_5591 then 0 else proj i, fun ξ i => by rw [ContinuousLinearMap.pi_apply]; split_ifs <;> rfl⟩
  have aux_sym_4884 : ∀ ξ, (∀ i ∈ aux_sym_5591, ξ i = 0) → Q ξ = ξ := fun ξ a => funext fun i => by rw [hQ]; split_ifs with b; exacts [(a i b).symm, rfl]
  obtain ⟨π, h_step_31248, h_step_20213⟩ : ∃ π : (ι → ℝ) → (ι → ℝ) → ι → ℝ, (∀ p x, HasFDerivAt (π p) Q x) ∧ ∀ p x i, π p x i = if i ∈ aux_sym_5591 then p i else x i :=
    ⟨fun p x => Q x + (p - Q p), fun p x => Q.hasFDerivAt.add_const _, fun p x i => by
      simp only [Pi.add_apply, Pi.sub_apply, hQ]; split_ifs <;> simp⟩
  obtain ⟨D, hD⟩ : ∃ D : (ι → ℝ) → (ι → ℝ) →L[ℝ] ι → ℝ, D = fun q => .pi fun i => if i ∈ aux_sym_5591 then proj i else (fderiv ℝ (aux_decl_266 i g) q).comp Q :=
    ⟨_, rfl⟩
  have s1 : ∀ᵐ c : ι → ℝ, ∀ p ∈ P, c ∉ (fun x i => if i ∈ aux_sym_5591 then x i else aux_decl_266 i g (π p x)) '' {x | (D (π p x)).det = 0} :=
    (eventually_all_finset P).2 fun p _ => MeasureTheory.measure_eq_zero_iff_ae_notMem.1
      (MeasureTheory.addHaar_image_eq_zero_of_det_fderivWithin_eq_zero _ (f' := fun x => D (π p x)) (fun x _ => by
        rw [hD]
        refine (hasFDerivAt_pi.2 fun i => ?_).hasFDerivWithinAt
        split_ifs
        exacts [hasFDerivAt_apply i x, (dp i _).hasFDerivAt.comp x (h_step_31248 p x)]) fun _ a => a)
  have s2 : ∀ᶠ c : ι → ℝ in 𝓝 0, ∀ p ∈ P, ∃ q, dist q p < δ ∧ (∀ i ∈ aux_sym_5591, q i = p i) ∧ ∀ i ∉ aux_sym_5591, aux_decl_266 i g q = c i :=
    (eventually_all_finset P).2 fun p hp => by
      obtain ⟨r, aux_sym_6612, hr⟩ := Metric.nhds_basis_closedBall.eventually_iff.1 ((h p hp).2.and (Metric.ball_mem_nhds p δ0))
      have cl : IsClosed {x : ι → ℝ | ∀ i ∈ aux_sym_5591, x i = p i} := by
        simp only [Set.setOf_forall]
        exact isClosed_iInter fun i => isClosed_iInter fun _ => isClosed_eq (continuous_apply i) continuous_const
      have aux_sym_1771 : Continuous fun z : (ι → ℝ) × (ι → ℝ) => g z.2 - ∑ i, z.1 i * (z.2 i - p i) := (dg.continuous.comp continuous_snd).sub (by fun_prop)
      refine (((isCompact_sphere p r).inter_right cl).eventually_forall_of_forall_eventually (P := fun c x => 0 < g x - ∑ i, c i * (x i - p i))
        fun x a => aux_sym_1771.continuousAt.eventually (lt_mem_nhds ?_)).mono fun c hc => ?_
      · simpa using (aux_sym_6713 x).lt_of_ne' fun e => aux_sym_6612.ne (by simpa [(hr (Metric.sphere_subset_closedBall a.1)).1 e a.2] using a.1)
      obtain ⟨q, aux_sym_1323, aux_sym_1492⟩ := ((isCompact_closedBall p r).inter_right cl).exists_isMinOn ⟨p, Metric.mem_closedBall_self aux_sym_6612.le, fun _ _ => rfl⟩
        (f := fun x => g x - ∑ i, c i * (x i - p i)) (aux_sym_1771.comp (Continuous.prodMk_right c)).continuousOn
      have aux_sym_4257 : dist q p < r := lt_of_le_of_ne aux_sym_1323.1 fun e => (hc q ⟨e, aux_sym_1323.2⟩).not_ge
        (le_of_le_of_eq (aux_sym_1492 ⟨Metric.mem_closedBall_self aux_sym_6612.le, fun _ _ => rfl⟩) (by simp [(h p hp).1]))
      have e : π p q = q := funext fun i => by rw [h_step_20213]; split_ifs with b; exacts [(aux_sym_1323.2 i b).symm, rfl]
      have m : IsLocalMin ((fun x => g x - ∑ i, c i * (x i - p i)) ∘ π p) q := ((h_step_31248 p q).continuousAt.eventually
        (Metric.closedBall_mem_nhds_of_mem (e.symm ▸ aux_sym_4257))).mono fun x a => by
          rw [Function.comp_apply, e]; exact aux_sym_1492 ⟨a, fun i b => by rw [h_step_20213, if_pos b]⟩
      refine ⟨q, (hr aux_sym_1323.1).2, aux_sym_1323.2, fun i b => ?_⟩
      have := DFunLike.congr_fun (m.hasFDerivAt_eq_zero (((dg _).hasFDerivAt.fun_sub (HasFDerivAt.fun_sum fun j _ =>
        ((hasFDerivAt_apply j _).sub_const (p j)).const_mul (c j))).comp q (h_step_31248 p q))) (Pi.single i 1)
      rw [ContinuousLinearMap.comp_apply, aux_sym_4884 _ fun j a => Pi.single_eq_of_ne (by rintro rfl; exact b a) _, e] at this
      simpa [aux_decl_266, Pi.single_apply, sub_eq_zero] using this
  obtain ⟨c, c1, c2⟩ := ((mem_closure_iff_frequently.1 (MeasureTheory.Measure.dense_of_ae s1 0)).and_eventually s2).exists
  choose! pt p1 p2 aux_sym_838 using c2
  refine ⟨c, pt, fun p hp => ⟨p1 p hp, aux_sym_838 p hp, fun ξ a => not_not.1 fun b => ?_⟩⟩
  have e : π p (fun i => if i ∈ aux_sym_5591 then c i else pt p i) = pt p := funext fun i => by
    rw [h_step_20213]; split_ifs with b; exacts [(p2 p hp i b).symm, rfl]
  have z : ∀ i ∈ aux_sym_5591, ξ i = 0 := fun i b => by
    have := a i
    simp only [if_pos b] at this
    rwa [(hasFDerivAt_apply i _).fderiv] at this
  refine c1 p hp ⟨fun i => if i ∈ aux_sym_5591 then c i else pt p i, LinearMap.det_eq_zero_iff_ker_ne_bot.2 ((Submodule.ne_bot_iff _).2
    ⟨ξ, funext fun i => ?_, b⟩), funext fun i => ?_⟩
  · have := a i
    rw [e, hD]
    by_cases d : i ∈ aux_sym_5591
    · simpa [d] using z i d
    · simpa [d, aux_sym_4884 ξ z, fderiv_sub_const] using this
  · simp only [e]; split_ifs with d; exacts [rfl, aux_sym_838 p hp i d]

end AuxNs6402.H
