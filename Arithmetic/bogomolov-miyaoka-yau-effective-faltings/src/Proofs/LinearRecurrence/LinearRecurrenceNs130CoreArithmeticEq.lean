import Proofs.LinearRecurrence.LinearRecurrenceNs130SumMem1314
import Proofs.LinearRecurrence.LinearRecurrenceNs130WittSubspaceExists

noncomputable section

open Set Filter Topology Metric Polynomial
open scoped LaurentSeries

namespace Arithmetic2.MilnorWood.LinearRecurrenceNs130
open Genus

theorem core_arithmetic_eq_lem_22934 : AbelianHeightsNs200 := by
  intro cl convexMeasureDef_662 fl dl norm_le_lem_972 fa g k d C a u β φ f hk hg ⟨r, hr, hd, core_arithmetic_eq_lem_15176⟩ hφ hf
  have h₀ : (0 : ℂ) ∈ ball 0 r := mem_ball_self hr
  have hp := (core_arithmetic_eq_lem_15176 0 h₀).2.2 φ f hφ hf
  have hA := convexMeasureDef_662.1 g _ (core_arithmetic_eq_lem_15176 0 h₀).2.1
  obtain ⟨⟨h, hh⟩, -, -, h_step_hyp_26934⟩ := fl _ g k φ f hA hk hp.1 hp.2.1
  obtain ⟨χ, E, P, H, han, h_step_hyp_334, hH⟩ :=
    sum_mem_lem_1314 cl norm_le_lem_972 fa d h₀ hd (fun s hs => ⟨(core_arithmetic_eq_lem_15176 s hs).1, (core_arithmetic_eq_lem_15176 s hs).2.1⟩) hk hg a h
  have h_step_hyp_33166 := (hH 0 h₀).2 φ f h (u 0) hφ hf (fun i => (h_step_hyp_334 i).symm) hp
  refine ⟨fun z i => (∑ j, P i j (z.1, z.2.1) * z.2.2 ^ (j : ℕ)) / E (z.1, z.2.1), h,
    ⟨χ, (han (0, β) h₀).1.continuousAt, ?_, ?_⟩, fun w hw i => ?_⟩
  · obtain ⟨c, hc, h_step_hyp_41072⟩ := (dl _ g k φ f hA hk hp.1 hp.2.1).2.2.1 _ h hp.2.2.2 hh
    refine core_arithmetic_ne_zero_of_cont_lem (χ := fun T => χ (0, T)) (deg_nat_deg_eq_lem_16 (u 0).2).ne_zero hc
      ((han (0, β) h₀).1.continuousAt.comp (Continuous.prodMk_right (0 : ℂ)).continuousAt) ?_
    filter_upwards [(h_step_hyp_26934 d (u 0) hp.2.2.1).1] with T hT
    obtain ⟨-, IsPolyCoeffNatDegLePred6, hb⟩ := (h_step_hyp_26934 d (u 0) hp.2.2.1).2 T
    rw [← h_step_hyp_41072 T (ncard_eq_of_separable_nat_deg_lem hT IsPolyCoeffNatDegLePred6 (hb hT)), (h_step_hyp_33166 T hT).1]
  · filter_upwards [isOpen_ball.mem_nhds h₀] with s hs
    obtain ⟨-, hC, matrix_linear_eq_lem_8968⟩ := core_arithmetic_eq_lem_15176 s hs
    let φ' : (C s).ring := ⟨_, (((cl g ℂ _ hC).2.2.2.1 k hg _).2 ⟨a, rfl⟩).1⟩
    let f' : (C s).ring := ⟨(C s).f (k + 1), Algebra.subset_adjoin ⟨k + 1, rfl⟩⟩
    let h' : Fin k → (C s).ring := fun i => ⟨H s i, (hH s hs).1 i⟩
    have hp' := matrix_linear_eq_lem_8968 φ' f' rfl rfl
    have key := (hH s hs).2 φ' f' h' (u s) rfl rfl (fun _ => rfl) hp'
    obtain ⟨⟨b', hb'⟩, -, -, h_step_hyp_57926⟩ := fl _ g k φ' f' (convexMeasureDef_662.1 g _ hC) hk hp'.1 hp'.2.1
    have hbij := (h_step_hyp_57926 d (u s) hp'.2.2.1).2
    have hx : ∀ T, ((u s).F T).Separable → ∀ x ∈ matrix_linear_nonempty_lem_12 φ' T, ∀ i,
        (∑ j, P i j (s, T) * x f' ^ (j : ℕ)) / E (s, T) = x (h' i) := fun T hT x hx i => by
      rw [← (key T hT).2.2 x hx i, mul_div_cancel_left₀ _ (key T hT).2.1]
    refine ⟨fun z hz => sum_eq_lem_174 z.2 (han (s, z.1) hs).2.1 (han (s, z.1) hs).2.2 (key z.1 hz.2.1).2.1, ?_,
      fun T hT => ?_⟩
    · choose M hM using fun i => hb'.witt_subspace_exists_lem_6 (h' i) β 1
      refine ⟨∑ i, |M i|, fun z hz => (pi_norm_le_iff_of_nonneg (by positivity)).2 fun i => ?_⟩
      obtain ⟨x, h_step_hyp_16180, hxz⟩ := ((hbij z.1).2.2 hz.2.1).surjOn
        (mem_rootSet.2 ⟨(hbij z.1).1.ne_zero, by simpa using hz.2.2⟩)
      have hxi := hx z.1 hz.2.1 x h_step_hyp_16180 i
      simp only at hxz ⊢
      rw [← hxz, hxi]
      exact ((hM i x (h_step_hyp_16180.symm ▸ hz.1)).trans (le_abs_self _)).trans
        (Finset.single_le_sum (fun j _ => abs_nonneg (M j)) (Finset.mem_univ i))
    · rw [← (key T hT).1]
      exact matrix_det_eq_of_separable_lem hT ((hbij T).2.2 hT) h'
        (fun Y i => (∑ j, P i j (s, T) * Y ^ (j : ℕ)) / E (s, T)) (hx T hT)
  · simp only
    rw [← (h_step_hyp_33166 _ hw).2.2 w rfl i, mul_div_cancel_left₀ _ (h_step_hyp_33166 _ hw).2.1]

end Arithmetic2.MilnorWood.LinearRecurrenceNs130
