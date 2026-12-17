import Proofs.Measure.MeasureMvpolyPolyEq4

noncomputable section

open MeasureTheory Metric Set Filter Topology
open scoped ENNReal NNReal

namespace aux_sym_5167.aux_sym_7962.AuxNs362.AuxNs329
open AuxNs5459 (AuxStruct22 aux_sym_1914)

variable {X ι : Type} [TopologicalSpace X] {C : aux_sym_2191 X 1} {β : ι → Option ℂ} {e : ι → ℕ} {σ : ι → ℂ → X}
  {r ρ : ℝ}

def mvpolyComplexNormDef_12 (Δ : MvPolynomial (Fin 1) ℂ) (ρ : ℝ) : Set ℂ :=
  {z | ρ⁻¹ < ‖z‖ ∨ ∃ b, MvPolynomial.eval (fun _ => b) Δ = 0 ∧ ‖z - b‖ < ρ}

theorem of_mvpoly_complex_lem_9 (Δ : MvPolynomial (Fin 1) ℂ) (ρ : ℝ) : IsOpen (mvpolyComplexNormDef_12 Δ ρ) := by
  have h : mvpolyComplexNormDef_12 Δ ρ = {z | ρ⁻¹ < ‖z‖} ∪ ⋃ b ∈ {b : ℂ | MvPolynomial.eval (fun _ => b) Δ = 0}, ball b ρ := by
    ext z
    simp [mvpolyComplexNormDef_12, dist_eq_norm]
  rw [h]
  exact (isOpen_lt continuous_const continuous_norm).union (isOpen_biUnion fun _ _ => isOpen_ball)

theorem compact_of_mvpoly_complex_lem (Δ : MvPolynomial (Fin 1) ℂ) (ρ : ℝ) : IsCompact (mvpolyComplexNormDef_12 Δ ρ)ᶜ :=
  (isCompact_closedBall (0 : ℂ) ρ⁻¹).of_isClosed_subset (of_mvpoly_complex_lem_9 Δ ρ).isClosed_compl fun _ hz =>
    mem_closedBall_zero_iff.2 (not_lt.1 fun h => hz (Or.inl h))

theorem mvpoly_eval_ne_zero_of_complex_lem_10 {Δ : MvPolynomial (Fin 1) ℂ} (hρ : 0 < ρ) {z : ℂ}
    (hz : z ∉ mvpolyComplexNormDef_12 Δ ρ) : MvPolynomial.eval (fun _ => z) Δ ≠ 0 := fun h =>
  hz (Or.inr ⟨z, h, by simpa using hρ⟩)

theorem eq_of_complex_lem_60 (h : C.mvpolyComplexContinuousDef β e σ r) (i : ι) {s : ℂ} (hs : s ∈ complexNormDef_42 (e i) r) :
    C.p (σ i s) = fun _ => complexOptionDef_17 (β i) (e i) s := by
  rw [← aux_eq_lem_10858 (C.p (σ i s)), ((h.2.2.1 i).2.2.2 s hs).2]

theorem iff_of_complex_lem_101 (h : C.mvpolyComplexContinuousDef β e σ r) (hρ : 0 < ρ) (hρr : ρ ≤ r) (i : ι) {s : ℂ}
    (hs : s ∈ complexNormDef_42 (e i) r) : complexOptionDef_17 (β i) (e i) s ∈ mvpolyComplexNormDef_12 C.Δ ρ ↔ s ∈ complexNormDef_42 (e i) ρ := by
  have ha : 0 < ‖s‖ ^ e i := pow_pos (norm_pos_iff.2 hs.1) _
  have hr : ‖s‖ ^ e i < r := hs.2
  rcases hβ : β i with _ | b
  · have hz : ‖complexOptionDef_17 none (e i) s‖ = (‖s‖ ^ e i)⁻¹ := by simp [complexOptionDef_17]
    refine ⟨fun hn => ⟨hs.1, ?_⟩, fun hn => Or.inl ?_⟩
    · rcases hn with hn | ⟨b, hb, hn⟩
      · rwa [hz, inv_lt_inv₀ hρ ha] at hn
      · have h1 := (h.2.1 b hb).1
        have h2 := norm_sub_norm_le (complexOptionDef_17 none (e i) s) b
        have h3 := (inv_lt_inv₀ h.1 ha).2 hr
        linarith
    · rw [hz, inv_lt_inv₀ hρ ha]
      exact hn.2
  · have hb := (h.2.2.1 i).2.1 b hβ
    have hz : ‖complexOptionDef_17 (some b) (e i) s - b‖ = ‖s‖ ^ e i := by simp [complexOptionDef_17]
    refine ⟨fun hn => ⟨hs.1, ?_⟩, fun hn => Or.inr ⟨b, hb, hz ▸ hn.2⟩⟩
    rcases hn with hn | ⟨b', hb', hn⟩
    · have h1 := (h.2.1 b hb).1
      have h2 := norm_sub_norm_le (complexOptionDef_17 (some b) (e i) s) b
      have h3 := inv_anti₀ hρ hρr
      linarith
    · by_cases h_step_51704 : b' = b
      · rwa [h_step_51704, hz] at hn
      · have h1 := (h.2.1 b hb).2 b' hb' h_step_51704
        have h2 := norm_sub_le_norm_sub_add_norm_sub b' (complexOptionDef_17 (some b) (e i) s) b
        rw [norm_sub_rev] at hn
        linarith

theorem complex_eq_lem_305 (h : C.mvpolyComplexContinuousDef β e σ r) (hρ : 0 < ρ) (hρr : ρ ≤ r) {z : ℂ} (hz : z ∈ mvpolyComplexNormDef_12 C.Δ ρ) :
    BijOn (fun w : ι × ℂ => σ w.1 w.2) {w | w.2 ∈ complexNormDef_42 (e w.1) ρ ∧ complexOptionDef_17 (β w.1) (e w.1) w.2 = z}
      (C.aux_sym_124 fun _ => z) := by
  have hu : ∀ x ∈ C.aux_sym_124 fun _ => z, ∃! w : ι × ℂ, w.2 ∈ complexNormDef_42 (e w.1) r ∧ σ w.1 w.2 = x := fun x hx => by
    refine h.2.2.2 x hx.1 ?_
    rw [show C.p x = fun _ => z from hx.2]
    exact hz.imp (inv_anti₀ hρ hρr).trans_lt fun ⟨b, hb, hn⟩ => ⟨b, hb, hn.trans_le hρr⟩
  have hm : MapsTo (fun w : ι × ℂ => σ w.1 w.2) {w | w.2 ∈ complexNormDef_42 (e w.1) ρ ∧ complexOptionDef_17 (β w.1) (e w.1) w.2 = z}
      (C.aux_sym_124 fun _ => z) := fun w hw =>
    ⟨((h.2.2.1 w.1).2.2.2 _ (aux_subset_lem_27 _ hρr hw.1)).1, by
      rw [mem_preimage, eq_of_complex_lem_60 h _ (aux_subset_lem_27 _ hρr hw.1), hw.2, mem_singleton_iff]⟩
  refine ⟨hm, fun w hw w' hw' he => ?_, fun x hx => ?_⟩
  · exact (hu _ (hm hw')).unique ⟨aux_subset_lem_27 _ hρr hw.1, he⟩ ⟨aux_subset_lem_27 _ hρr hw'.1, rfl⟩
  · obtain ⟨w, hw, rfl⟩ := (hu x hx).exists
    have he : complexOptionDef_17 (β w.1) (e w.1) w.2 = z := congrFun ((eq_of_complex_lem_60 h _ hw).symm.trans hx.2) 0
    exact ⟨w, ⟨(iff_of_complex_lem_101 h hρ hρr _ hw).1 (he ▸ hz), he⟩, rfl⟩

end aux_sym_5167.aux_sym_7962.AuxNs362.AuxNs329
