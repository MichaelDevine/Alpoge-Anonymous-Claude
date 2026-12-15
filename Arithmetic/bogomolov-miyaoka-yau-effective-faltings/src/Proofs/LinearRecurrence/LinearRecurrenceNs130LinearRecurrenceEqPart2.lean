import Proofs.CoreArithmetic.LinearRecurrenceNs130IdealIdealScheme
import Proofs.LinearRecurrence.LinearRecurrenceNs130SeparableEventuallyDiff
import Proofs.LinearRecurrence.LinearRecurrenceNs130ContMem8

noncomputable section

open Set Filter Topology Metric Polynomial
open scoped LaurentSeries

namespace Arithmetic2.MilnorWood.LinearRecurrenceNs130
open Genus

theorem linear_recurrence_eq_lem_950 : IsArtinGaloisEqPred394 := by
  intro cl convexMeasureDef_662 pf sc nm sp matrix_linear_eq_lem_2250 g k d N e C C' a y hg hd hM hb hy
  obtain ⟨hN, r, hr, hc, hC', Φ, hΦ, hiso⟩ := hM
  have hk : 0 < k := by omega
  have hg' : 2 * g ≤ k := by omega
  have hO : IsOpen (ball (0 : ℂ) r \ {0}) := isOpen_ball.sdiff isClosed_singleton
  have matrix_linear_eq_of_mvpoly_poly_lem_12 : ∀ᶠ s in 𝓝[≠] (0 : ℂ), s ∈ ball (0 : ℂ) r \ {0} := by
    filter_upwards [mem_nhdsWithin_of_mem_nhds (ball_mem_nhds 0 hr), self_mem_nhdsWithin] with s h₁ h₂
    exact ⟨h₁, h₂⟩
  obtain ⟨s₀, hs₀⟩ := matrix_linear_eq_of_mvpoly_poly_lem_12.exists
  have hμ : ∀ n : ℤ, ContinuousOn (fun s : ℂ => s ^ n) (ball 0 r \ {0}) := fun n =>
    continuousOn_id.zpow₀ n fun s hs => Or.inl hs.2
  have hI : ∀ s ∈ ball (0 : ℂ) r \ {0}, ∃ μ : ℂˣ, μ = s ^ e ∧ (C (s ^ N)).MatrixLinearNs62 (C' s) μ (Φ s) := fun s hs =>
    ⟨_, Units.val_zpow_eq_zpow_val _ e, hiso (Units.mk0 s hs.2) (mem_ball_zero_iff.1 hs.1)⟩
  have hyp : ∀ s, LinearRecurrenceNs156 (C s) a 0 (y s) := fun s φ f hφ hf => (hy s).2.2 φ f hφ (hf.trans (convex_measure_eq_lem_4136 _ _))
  have hκ : ∀ s ∈ ball (0 : ℂ) r \ {0}, s ^ (-e) ≠ 0 := fun s hs => zpow_ne_zero _ hs.2
  have line := cont_mem_lem_8 pf hk hg' hd hO ⟨s₀, hs₀⟩ (C := C') (G := (C' 0).card_le_of_prime_lem_16)
    (fun s hs => (hC' s hs.1).symm) (fun j w => (hc j w).continuousOn.mono sdiff_subset)
    (cont_eq_of_coeff_lem (C := fun s => C (s ^ N)) hΦ (hμ e) a)
    (cont_eq_of_coeff_lem (C := fun s => C (s ^ N)) hΦ (hμ e) (0 : Fin (k + 1) → ℂ))
  have start : ∀ s ∈ ball (0 : ℂ) r \ {0}, ∀ v : Plane k d, LinearRecurrenceNs156 (C' s)
      (idealIdealSchemeDef_32 (Φ s) (s ^ e) k (shift (C (s ^ N)) k a))
      (idealIdealSchemeDef_32 (Φ s) (s ^ e) (k + 1) (shift (C (s ^ N)) (k + 1) 0)) v →
        v.tensorLiouvilleDef_6 (s ^ (-e)) = y (s ^ N) ∧ (coeff_le_lem_2 v.2).Separable := fun s hs v core_arithmetic_eq_lem_15176 => by
    obtain ⟨μ, hμ, hI⟩ := hI s hs
    have h := LinearRecurrenceNs156.core_arithmetic_prop_lem_1360 cl sc (hy _).1 (hC' s hs.1).2 hI hk hg' (hμ ▸ core_arithmetic_eq_lem_15176)
    have h₁ : v.tensorLiouvilleDef_6 (s ^ (-e)) = y (s ^ N) := by
      rw [zpow_neg, ← hμ]
      exact LinearRecurrenceNs156.convex_measure_mem_lem_14 cl pf (hy _).1 hk hg' hd h (hyp _)
    refine ⟨h₁, (sc k d _ v (hκ s hs) hk).1.1 ?_⟩
    rw [h₁]
    exact (hy _).2.1.2
  obtain ⟨v₀, hv₀⟩ := line a
  have h₀ := (hv₀ s₀ hs₀ 0).2
  simp only [sub_zero, one_smul, zero_smul, add_zero] at h₀
  obtain ⟨b, u, hu, hcusp, mvpoly_poly_ideal_exists_lem_42, hsep⟩ :=
    linear_recurrence_prop_of_diff_on_diff_lem cl convexMeasureDef_662 pf sp matrix_linear_eq_lem_2250 hg hd hr hc hC' hb hs₀.1 h₀ (start s₀ hs₀ _ h₀).2
  obtain ⟨v, core_arithmetic_eq_lem_15176⟩ := line b
  refine ⟨u, ⟨hN, hu, fun p => (v p).tensorLiouvilleDef_6 (p.1 ^ (-e)), ?_⟩, hcusp,
    (mvpoly_poly_ideal_exists_lem_42 0 (mem_ball_self hr)).linear_recurrence_iff_lem cl convexMeasureDef_662 nm (hC' 0 (mem_ball_self hr)).2 hk hg'⟩
  filter_upwards [matrix_linear_eq_of_mvpoly_poly_lem_12, hsep] with s hs hsep
  have zmodDef_48 := (hC' s hs.1).2
  have hn : IsIntegrallyClosed (C' s).ring := (core_arithmetic_iff_lem_552 (hI s hs).choose_spec.2).1
    (((hyp _).linear_recurrence_iff_lem cl convexMeasureDef_662 nm (hy _).1 hk hg').1 (hy _).2.1.1)
  have hnorm : ∀ l, ((v (s, l)).tensorLiouvilleDef_6 (s ^ (-e))).PolynomialRingsNs74 := fun l =>
    (sc k d _ _ (hκ s hs) hk).2.1.2 (((core_arithmetic_eq_lem_15176 s hs l).2.linear_recurrence_iff_lem cl convexMeasureDef_662 nm zmodDef_48 hk hg').2 hn)
  have h₀ := (core_arithmetic_eq_lem_15176 s hs 0).2
  have h₁ := (core_arithmetic_eq_lem_15176 s hs 1).2
  simp only [sub_zero, sub_self, one_smul, zero_smul, add_zero, zero_add] at h₀ h₁
  refine ⟨fun l => ⟨cont_eq_lem_114 ?_ (core_arithmetic_eq_lem_15176 s hs l).1, hnorm l⟩, ?_, (start s hs _ h₀).1, ?_,
    ((mvpoly_poly_ideal_exists_lem_42 s hs.1).linear_recurrence_iff_lem cl convexMeasureDef_662 nm zmodDef_48 hk hg').2 hn, hsep⟩
  · exact ((hμ (-e)).continuousAt (hO.mem_nhds hs)).comp_of_eq continuousAt_fst rfl
  · refine (separable_abs_not_lem cl pf zmodDef_48 hk hg' hd (fun l => (core_arithmetic_eq_lem_15176 s hs l).2) (start s hs _ h₀).2).subset ?_
    exact fun l hl h => hl ⟨hnorm l, (sc k d _ _ (hκ s hs) hk).1.2 h⟩
  · rw [LinearRecurrenceNs156.convex_measure_mem_lem_14 cl pf zmodDef_48 hk hg' hd h₁ (mvpoly_poly_ideal_exists_lem_42 s hs.1)]

end Arithmetic2.MilnorWood.LinearRecurrenceNs130
