import Proofs.CoreArithmetic.LinearRecurrenceNs140CoreArithmeticEqPart7
import Proofs.CoreArithmetic.CoreArithmeticNs2734CoreArithmeticEq
import Proofs.CombinatoricsGraph.CombinatoricsGraphNs376CombinatoricsGraphEq
import Proofs.LinearRecurrence.LinearRecurrenceNs136ContExistsSeparable
import Proofs.LinearRecurrence.LinearRecurrenceNs114LinearRecurrenceEq

noncomputable section

open Set Filter Topology Metric Polynomial Equiv

namespace Arithmetic2.MilnorWood.LinearRecurrenceNs140
open _root_.Arithmetic2.MilnorWood.Order CoreArithmeticNs52 Complex

theorem linear_recurrence_lt_lem_28 : IsCoreArithmeticEqPred2338 := by
  intro core_arithmetic_eq_lem_6780 val_fld_896 val_fld_6602 val_fld_4648 val_fld_4318 val_fld_50 mvpolyPolyDef_616 k d Q u L a β t b hu h_eq_hyp_4572 ht
    hframe h_frequently_hyp
  have hk : 0 < k := Q.pos
  have h_mem_hyp_4086 : (β t).re ∈ Ioo (a t) (a (t + 1)) := h_eq_hyp_4572.2.1 t ht
  have h_step_hyp_32562 : ∀ T : ℂ, T.re ∈ Icc (a t) (a (t + 1)) → T ≠ β t →
      ((u 0).F T).Separable ∧ (coeff_le_lem_2 (u 0).2).eval T ≠ 0 := by
    intro T hT h_step_hyp_44922
    by_contra h_step_hyp_23802
    have matrix_eq_of_mvpoly_poly_lem_14 : ¬((u 0).F T).Separable ∨ (coeff_le_lem_2 (u 0).2).IsRoot T := by
      by_cases hs : ((u 0).F T).Separable
      · exact Or.inr (by simpa [IsRoot] using fun h => h_step_hyp_23802 ⟨hs, h⟩)
      · exact Or.inl hs
    obtain ⟨t', ht', rfl⟩ := h_eq_hyp_4572.2.2 T matrix_eq_of_mvpoly_poly_lem_14
    have h1 := h_eq_hyp_4572.2.1 t' ht'
    rcases lt_trichotomy t' t with hlt | heq | hgt
    · have : a (t' + 1) ≤ a t := h_eq_hyp_4572.1.monotone (by omega)
      linarith [h1.2, hT.1]
    · exact h_step_hyp_44922 (heq ▸ rfl)
    · have : a (t + 1) ≤ a t' := h_eq_hyp_4572.1.monotone (by omega)
      linarith [h1.1, hT.2]
  set ρ₀ := min ((β t).re - a t) (a (t + 1) - (β t).re) with h_step_hyp_24812
  have h_le_hyp_2296 : 0 < ρ₀ := lt_min (by linarith [h_mem_hyp_4086.1]) (by linarith [h_mem_hyp_4086.2])
  have hiso : ∀ T ∈ closedBall (β t) ρ₀, T ≠ β t → ((u 0).F T).Separable ∧ (coeff_le_lem_2 (u 0).2).eval T ≠ 0 := by
    intro T hT h_step_hyp_44922
    refine h_step_hyp_32562 T ?_ h_step_hyp_44922
    have core_arithmetic_eq_of_has_deriv_lem_2 : |T.re - (β t).re| ≤ ρ₀ := by
      have := Complex.abs_re_le_norm (T - β t)
      rw [mem_closedBall, dist_eq_norm] at hT
      simpa using this.trans hT
    rw [abs_le] at core_arithmetic_eq_of_has_deriv_lem_2
    constructor <;> linarith [min_le_left ((β t).re - a t) (a (t + 1) - (β t).re),
      min_le_right ((β t).re - a t) (a (t + 1) - (β t).re)]
  set O : Set ℂ := {T | T.re ∈ Ioo (a t) (a (t + 1))} with h_step_hyp_53412
  have hO : IsOpen O := isOpen_Ioo.preimage Complex.continuous_re
  obtain ⟨ρ, hρ, C, hC, -, hbound⟩ :=
    LinearRecurrenceNs114.linear_recurrence_mem_of_cont_separable_lem val_fld_6602 mvpolyPolyDef_616 u (β t) b hk hu hframe ρ₀ h_le_hyp_2296 hiso O hO h_mem_hyp_4086
  set h' : ℝ := (β t).im + 1 with h_step_hyp_24626
  have hh' : (β t).im < h' := by linarith
  have hroots := CombinatoricsGraphNs376.abs_eventually_of_cont_lem_4 val_fld_896 Q u L a β t hu h_eq_hyp_4572 h' hh'
  have hA : a t ≤ a (t + 1) := h_eq_hyp_4572.1.monotone (Nat.le_succ t)
  have hadm : ConvexMeasureNs1540 (u 0) (a t) (a (t + 1)) h' := by
    refine ⟨hA, fun y => ⟨(h_step_hyp_32562 _ ⟨le_rfl, hA⟩ ?_).1, (h_step_hyp_32562 _ ⟨hA, le_rfl⟩ ?_).1⟩, fun x hx =>
      (h_step_hyp_32562 _ hx ?_).1⟩
    · intro h; have := congrArg Complex.re h; simp at this; linarith [h_mem_hyp_4086.1]
    · intro h; have := congrArg Complex.re h; simp at this; linarith [h_mem_hyp_4086.2]
    · intro h; have := congrArg Complex.im h; simp at this; linarith
  have h_step_hyp_10702 := hu.eventually (val_fld_4648 k (d + 2) Q.S (u 0) (a t) (a (t + 1)) h' hk hadm).2.2
  obtain ⟨χ, -, -, hfr⟩ := hframe
  have h_eq_hyp_5362 := hfr.self_of_nhds
  have hb₀ : ∀ z ∈ (u 0).polynomial_rings_mem_of_has_deriv_deriv_lem univ, ContinuousAt (fun z => b (0, z)) z := fun z hz =>
    (h_eq_hyp_5362.1 z hz).continuousAt.comp (continuousAt_const.prodMk continuousAt_id)
  refine ⟨1 / C, by positivity, ?_⟩
  refine LinearRecurrenceNs136.linear_recurrence_prop_of_cont_separable_lem val_fld_6602 val_fld_4318 Q.S (u 0) (a t) (a (t + 1)) (β t) (fun z => b (0, z)) hk
    h_mem_hyp_4086 (fun T hT h_step_hyp_44922 => (h_step_hyp_32562 T hT h_step_hyp_44922).1) hb₀ h' hh' (1 / C) ρ hρ ?_
  intro x y hx hxB hxy j j' hnot
  have h_step_hyp_52226 : ∀ y', MatrixLinearNs2330 (u 0) x y' := fun y' => (h_step_hyp_32562 ⟨x, y'⟩ (Ioo_subset_Icc_self hx)
    (fun h => hxB (by rw [← h]))).1
  obtain ⟨-, hcont, h_step_hyp_47996⟩ := Q.S.line (u 0) x y h_step_hyp_52226
  have h_mem_hyp_3012 : Tendsto (fun s => (u s, x)) (𝓝 0) (𝓝 (u 0, x)) := hu.prodMk_nhds tendsto_const_nhds
  have h_eq_hyp_4742 : ∀ᶠ s in 𝓝 (0 : ℂ), ∀ y', MatrixLinearNs2330 (u s) x y' := h_mem_hyp_3012.eventually h_step_hyp_47996
  have hY : ∀ i, Tendsto (fun s => Q.S.Y i (u s, x, y)) (𝓝 0) (𝓝 (Q.S.Y i (u 0, x, y))) := fun i =>
    (hcont i).tendsto.comp (hu.prodMk_nhds tendsto_const_nhds)
  have h_step_hyp_31200 : ∀ i, ((⟨x, y⟩ : ℂ), Q.S.Y i (u 0, x, y)) ∈ (u 0).polynomial_rings_mem_of_has_deriv_deriv_lem univ := by
    intro i
    have hi := (Q.S.line (u 0) x y h_step_hyp_52226).1.mapsTo (mem_univ i)
    rw [mem_rootSet] at hi
    exact ⟨mem_univ _, h_step_hyp_52226 y, by simpa [IsRoot, aeval_def] using hi.2⟩
  have hlim : Tendsto (fun s => C * ‖b (s, (⟨x, y⟩, Q.S.Y j' (u s, x, y))) - b (s, (⟨x, y⟩, Q.S.Y j (u s, x, y)))‖)
      (𝓝 0) (𝓝 (C * ‖b (0, (⟨x, y⟩, Q.S.Y j' (u 0, x, y))) - b (0, (⟨x, y⟩, Q.S.Y j (u 0, x, y)))‖)) := by
    have hb : ∀ i, Tendsto (fun s => b (s, (⟨x, y⟩, Q.S.Y i (u s, x, y)))) (𝓝 0)
        (𝓝 (b (0, (⟨x, y⟩, Q.S.Y i (u 0, x, y))))) := fun i =>
      (h_eq_hyp_5362.1 _ (h_step_hyp_31200 i)).continuousAt.tendsto.comp
        (tendsto_id.prodMk_nhds (tendsto_const_nhds.prodMk_nhds (hY i)))
    exact ((hb j').sub (hb j)).norm.const_mul C
  have h_frequently_hyp_2 : ∃ᶠ s in 𝓝 (0 : ℂ), C * ‖b (s, (⟨x, y⟩, Q.S.Y j' (u s, x, y))) -
      b (s, (⟨x, y⟩, Q.S.Y j (u s, x, y)))‖ ∈ Ici 1 := by
    refine (h_frequently_hyp.and_eventually (hbound.and (hroots.and (h_step_hyp_10702.and h_eq_hyp_4742)))).mono ?_
    rintro s ⟨⟨w, col, hw, hcol, h_step_hyp_10712⟩, supp_coeff_le_of_mvpoly_poly_lem_80, hat, ⟨h_step_hyp_32942, hM⟩, hreg⟩
    rw [← hw] at supp_coeff_le_of_mvpoly_poly_lem_80 h_step_hyp_32942 hM hreg ⊢
    obtain ⟨e, he₁, he₂⟩ := CoreArithmeticNs2734.core_arithmetic_prop_of_abs_lem_14 core_arithmetic_eq_lem_6780 val_fld_50 Q w L a col t h' h_eq_hyp_4572.1 hcol h_step_hyp_10712
      (hat w col hw hcol) h_step_hyp_32942 j
    have hmem : ∀ i, ((⟨x, y⟩ : ℂ), Q.S.Y i (w.1, x, y)) ∈ w.1.polynomial_rings_mem_of_has_deriv_deriv_lem (ball (β t) ρ) := by
      intro i
      have hi := (Q.S.line w.1 x y hreg).1.mapsTo (mem_univ i)
      rw [mem_rootSet] at hi
      exact ⟨hxy, hreg y, by simpa [IsRoot, aeval_def] using hi.2⟩
    have h_step_hyp_62094 := he₂ x hx hreg y j
    have h_eq_hyp_2296 := he₂ x hx hreg y j'
    rw [hM] at h_step_hyp_62094 h_eq_hyp_2296
    simp only [Equiv.Perm.SameCycle.refl, ite_true] at h_step_hyp_62094
    simp only [hnot, ite_false] at h_eq_hyp_2296
    have := supp_coeff_le_of_mvpoly_poly_lem_80 e w.2 he₁ _ (hmem j) _ (hmem j') rfl
    rw [h_step_hyp_62094, h_eq_hyp_2296] at this
    simpa using this
  have h1 := isClosed_Ici.mem_of_frequently_of_tendsto h_frequently_hyp_2 hlim
  rw [mem_Ici] at h1
  rw [div_le_iff₀ hC]
  linarith [h1]

end Arithmetic2.MilnorWood.LinearRecurrenceNs140
