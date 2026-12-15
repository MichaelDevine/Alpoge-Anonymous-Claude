import Proofs.PolynomialRings.PolynomialRingsNs84MvpolyPolyAbs

noncomputable section

open MeasureTheory Metric Set Filter Topology
open scoped ENNReal NNReal

namespace Arithmetic2.MilnorWood.MatrixLinearNs116.PolynomialRingsNs84
open Hyperbolic (Space2 matrixNormSumDef)

variable {X ι : Type} [TopologicalSpace X] {C : MatrixLinearNs626 X 1} {β : ι → Option ℂ} {e : ι → ℕ} {σ : ι → ℂ → X}
  {r ρ : ℝ}

def IsMvpolyPolyNormExistsPred8 (Δ : MvPolynomial (Fin 1) ℂ) (ρ : ℝ) : Set ℂ :=
  {z | ρ⁻¹ < ‖z‖ ∨ ∃ b, MvPolynomial.eval (fun _ => b) Δ = 0 ∧ ‖z - b‖ < ρ}

theorem mvpoly_poly_norm_eq_zero_lem (Δ : MvPolynomial (Fin 1) ℂ) (ρ : ℝ) : IsOpen (IsMvpolyPolyNormExistsPred8 Δ ρ) := by
  have h : IsMvpolyPolyNormExistsPred8 Δ ρ = {z | ρ⁻¹ < ‖z‖} ∪ ⋃ b ∈ {b : ℂ | MvPolynomial.eval (fun _ => b) Δ = 0}, ball b ρ := by
    ext z
    simp [IsMvpolyPolyNormExistsPred8, dist_eq_norm]
  rw [h]
  exact (isOpen_lt continuous_const continuous_norm).union (isOpen_biUnion fun _ _ => isOpen_ball)

theorem mvpoly_poly_compact_ne_zero_lem (Δ : MvPolynomial (Fin 1) ℂ) (ρ : ℝ) : IsCompact (IsMvpolyPolyNormExistsPred8 Δ ρ)ᶜ :=
  (isCompact_closedBall (0 : ℂ) ρ⁻¹).of_isClosed_subset (mvpoly_poly_norm_eq_zero_lem Δ ρ).isClosed_compl fun _ hz =>
    mem_closedBall_zero_iff.2 (not_lt.1 fun h => hz (Or.inl h))

theorem mvpoly_poly_ne_zero_lem_204 {Δ : MvPolynomial (Fin 1) ℂ} (hρ : 0 < ρ) {z : ℂ}
    (hz : z ∉ IsMvpolyPolyNormExistsPred8 Δ ρ) : MvPolynomial.eval (fun _ => z) Δ ≠ 0 := fun h =>
  hz (Or.inr ⟨z, h, by simpa using hρ⟩)

theorem convex_measure_eq_lem_422 (h : C.IsConvexMeasurePropPred2 β e σ r) (i : ι) {s : ℂ} (hs : s ∈ IsNormAbsNeZeroPred2 (e i) r) :
    C.p (σ i s) = fun _ => convexMeasureDef_864 (β i) (e i) s := by
  rw [← mvpoly_poly_abs_ne_zero_lem_20 (C.p (σ i s)), ((h.2.2.1 i).2.2.2 s hs).2]

theorem convex_measure_iff_lem_292 (h : C.IsConvexMeasurePropPred2 β e σ r) (hρ : 0 < ρ) (hρr : ρ ≤ r) (i : ι) {s : ℂ}
    (hs : s ∈ IsNormAbsNeZeroPred2 (e i) r) : convexMeasureDef_864 (β i) (e i) s ∈ IsMvpolyPolyNormExistsPred8 C.Δ ρ ↔ s ∈ IsNormAbsNeZeroPred2 (e i) ρ := by
  have ha : 0 < ‖s‖ ^ e i := pow_pos (norm_pos_iff.2 hs.1) _
  have hr : ‖s‖ ^ e i < r := hs.2
  rcases hβ : β i with _ | b
  · have hz : ‖convexMeasureDef_864 none (e i) s‖ = (‖s‖ ^ e i)⁻¹ := by simp [convexMeasureDef_864]
    refine ⟨fun hn => ⟨hs.1, ?_⟩, fun hn => Or.inl ?_⟩
    · rcases hn with hn | ⟨b, hb, hn⟩
      · rwa [hz, inv_lt_inv₀ hρ ha] at hn
      · have h1 := (h.2.1 b hb).1
        have h2 := norm_sub_norm_le (convexMeasureDef_864 none (e i) s) b
        have h3 := (inv_lt_inv₀ h.1 ha).2 hr
        linarith
    · rw [hz, inv_lt_inv₀ hρ ha]
      exact hn.2
  · have hb := (h.2.2.1 i).2.1 b hβ
    have hz : ‖convexMeasureDef_864 (some b) (e i) s - b‖ = ‖s‖ ^ e i := by simp [convexMeasureDef_864]
    refine ⟨fun hn => ⟨hs.1, ?_⟩, fun hn => Or.inr ⟨b, hb, hz ▸ hn.2⟩⟩
    rcases hn with hn | ⟨b', hb', hn⟩
    · have h1 := (h.2.1 b hb).1
      have h2 := norm_sub_norm_le (convexMeasureDef_864 (some b) (e i) s) b
      have h3 := inv_anti₀ hρ hρr
      linarith
    · by_cases h_ne_zero_hyp_1932 : b' = b
      · rwa [h_ne_zero_hyp_1932, hz] at hn
      · have h1 := (h.2.1 b hb).2 b' hb' h_ne_zero_hyp_1932
        have h2 := norm_sub_le_norm_sub_add_norm_sub b' (convexMeasureDef_864 (some b) (e i) s) b
        rw [norm_sub_rev] at hn
        linarith

theorem abs_mem_lem_170 (h : C.IsConvexMeasurePropPred2 β e σ r) (hρ : 0 < ρ) (hρr : ρ ≤ r) {z : ℂ} (hz : z ∈ IsMvpolyPolyNormExistsPred8 C.Δ ρ) :
    BijOn (fun w : ι × ℂ => σ w.1 w.2) {w | w.2 ∈ IsNormAbsNeZeroPred2 (e w.1) ρ ∧ convexMeasureDef_864 (β w.1) (e w.1) w.2 = z}
      (C.abs_le_lem_6 fun _ => z) := by
  have hu : ∀ x ∈ C.abs_le_lem_6 fun _ => z, ∃! w : ι × ℂ, w.2 ∈ IsNormAbsNeZeroPred2 (e w.1) r ∧ σ w.1 w.2 = x := fun x hx => by
    refine h.2.2.2 x hx.1 ?_
    rw [show C.p x = fun _ => z from hx.2]
    exact hz.imp (inv_anti₀ hρ hρr).trans_lt fun ⟨b, hb, hn⟩ => ⟨b, hb, hn.trans_le hρr⟩
  have hm : MapsTo (fun w : ι × ℂ => σ w.1 w.2) {w | w.2 ∈ IsNormAbsNeZeroPred2 (e w.1) ρ ∧ convexMeasureDef_864 (β w.1) (e w.1) w.2 = z}
      (C.abs_le_lem_6 fun _ => z) := fun w hw =>
    ⟨((h.2.2.1 w.1).2.2.2 _ (diff_ne_zero_lem_2 _ hρr hw.1)).1, by
      rw [mem_preimage, convex_measure_eq_lem_422 h _ (diff_ne_zero_lem_2 _ hρr hw.1), hw.2, mem_singleton_iff]⟩
  refine ⟨hm, fun w hw w' hw' he => ?_, fun x hx => ?_⟩
  · exact (hu _ (hm hw')).unique ⟨diff_ne_zero_lem_2 _ hρr hw.1, he⟩ ⟨diff_ne_zero_lem_2 _ hρr hw'.1, rfl⟩
  · obtain ⟨w, hw, rfl⟩ := (hu x hx).exists
    have he : convexMeasureDef_864 (β w.1) (e w.1) w.2 = z := congrFun ((convex_measure_eq_lem_422 h _ hw).symm.trans hx.2) 0
    exact ⟨w, ⟨(convex_measure_iff_lem_292 h hρ hρr _ hw).1 (he ▸ hz), he⟩, rfl⟩

end Arithmetic2.MilnorWood.MatrixLinearNs116.PolynomialRingsNs84
