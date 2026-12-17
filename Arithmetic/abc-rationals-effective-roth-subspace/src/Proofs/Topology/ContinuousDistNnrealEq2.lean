import Proofs.Metric.ZmodDistSqrt2
import Proofs.Measure.MeasureFilterContinuousEq
import Proofs.Measure.MeasureIntegralTendstoEq3
import Proofs.Measure.MeasureIntegrableIntegralLe22
import Proofs.Measure.MeasureMatrixEventuallyMem
import Proofs.Measure.MeasureMatrixFilterDefs3
import Proofs.General.Nnreal25

open scoped NNReal BigOperators
noncomputable section
namespace aux_sym_4781.AuxNs114
open aux_sym_4249 aux_sym_4249.AuxNs1028 aux_sym_10020

private theorem eq_of_continuous_lem_5 {L L' : Type*} [aux_sym_7861 L] [aux_sym_7861 L'] (f : L →o L') (aux_sym_6589) (ht : f ⊤ = ⊤)
    {φ : ℝ → ℝ} (h : aux_sym_6440.AuxNs1460 φ) (hc : Continuous φ) (x : aux_sym_6440 L) :
    aux_sym_6440.aux_decl_211 f aux_sym_6589 ht (aux_sym_6440.comp φ h x) = aux_sym_6440.comp φ h (aux_sym_6440.aux_decl_211 f aux_sym_6589 ht x) := by
  ext a
  rw [aux_sym_6440.aux_sym_824]
  by_cases h1 : ∀ b, a ≤ φ b
  · rw [aux_sym_6440.AuxNs6457.aux_eq_lem_6517 h _ h1, aux_sym_6440.AuxNs6457.aux_eq_lem_6517 h _ h1, ht]
  by_cases h2 : ∀ b, φ b < a
  · rw [aux_sym_6440.AuxNs6457.aux_eq_lem_3108 h _ h2,
      aux_sym_6440.AuxNs6457.aux_eq_lem_3108 h _ h2, aux_sym_6440.aux_eq_lem_5399 f aux_sym_6589]
  push Not at h1 h2
  obtain ⟨b₀, hb₀⟩ := h1
  have hbdd : BddBelow {b | a ≤ φ b} := ⟨b₀, fun b hb =>
    le_of_not_gt fun hlt => (hb.trans (h.mono hlt.le)).not_gt hb₀⟩
  have hmem : a ≤ φ (sInf {b | a ≤ φ b}) :=
    (isClosed_le continuous_const hc).csInf_mem h2 hbdd
  have hiff : ∀ b, a ≤ φ b ↔ sInf {b | a ≤ φ b} ≤ b := fun b =>
    ⟨fun hb => csInf_le hbdd hb, fun hb => hmem.trans (h.mono hb)⟩
  rw [aux_sym_6440.AuxNs6457.aux_eq_lem_2375 h _ hiff, aux_sym_6440.AuxNs6457.aux_eq_lem_2375 h _ hiff]
  rfl

theorem aux_lem_33173 (hV : auxDef_14097) : zmodDef_220 := by
  intro A d n S σ _ _ τ _ _ F Z w y e p m m' Φ hT hw hM
  obtain ⟨-, -, -, -, -, -, -, -, -, -, -, -, -, -, -, -, -, -, -, hH, -⟩ := hV
  obtain ⟨B, hB, hT⟩ := hT
  obtain ⟨B', hB', hM⟩ := hM
  refine ⟨B ∪ B', ?_, fun P hP h_step_55255 E hE => ?_⟩
  · calc ((B ∪ B').card : ℝ) ≤ B.card + B'.card := by exact_mod_cast Finset.card_union_le _ _
      _ ≤ m + m' := add_le_add hB hB'
  rw [Finset.mem_union, not_or] at h_step_55255
  obtain ⟨hs, hc⟩ := hM P hP h_step_55255.2
  have h_step_42058 := hH _ F E p Z (Φ P) hE hs hc
  refine ⟨w P fun β ω => Φ P (fun α => E α ω) β, fun g hg => ?_, hT P hP h_step_55255.1 _ h_step_42058⟩
  rw [hw P hP _ g h_step_42058.1]
  congr 1
  funext β ω
  exact congrArg (fun v => Φ P v β) (funext fun α => congrFun (hg α) ω)

theorem aux_lem_6483 (hR : AuxNs6801.auxDef_5394) : auxDef_8458 := by
  intro A d n S σ _ _ F y y' e e' p m m' h h' hy hy'
  obtain ⟨-, -, -, hT, -⟩ := hR
  obtain ⟨B, hB, hw⟩ := h
  obtain ⟨B', hB', hw'⟩ := h'
  obtain ⟨C, hC, hc⟩ := hT S y y' hy hy'
  refine ⟨B ∪ B' ∪ C, ?_, fun P hP h_step_55255 E hE => ?_⟩
  · calc ((B ∪ B' ∪ C).card : ℝ) ≤ B.card + B'.card + C.card := by
          exact_mod_cast (Finset.card_union_le _ _).trans
            (Nat.add_le_add_right (Finset.card_union_le _ _) _)
      _ ≤ m + m' + S.auxDef_1307 := by gcongr
  simp only [Finset.mem_union, not_or] at h_step_55255
  obtain ⟨⟨hP₁, hP₂⟩, hP₃⟩ := h_step_55255
  obtain ⟨u, hu, d₁⟩ := hw P hP hP₁ E hE
  obtain ⟨u', hu', d₂⟩ := hw' P hP hP₂ E hE
  refine ⟨u ⊞₂ u', fun g hg => ?_, ?_⟩
  · change (A.res P).aux_sym_192 g (u ⊞₂ u') = u ⊞₂ u'
    rw [AuxStruct53.aux_eq_lem_10995]
    exact congrArg₂ (· ⊞₂ ·) (hu g hg) (hu' g hg)
  · have t := (hc P hP hP₃).2.1
    have aux_sym_3409 := aux_sym_4249.aux_sym_10020.dist_lem_19 (A.auxDef_6224 P y) (A.auxDef_6224 P y') u u'
    have aux_sym_9805 := dist_triangle (A.auxDef_6224 P (y ⊞₂ y')) (A.auxDef_6224 P y ⊞₂ A.auxDef_6224 P y') (u ⊞₂ u')
    linarith

theorem aux_lem_16212 : nnrealDef_98 := by
  intro A d n S σ _ _ F y e p m ξ ⟨B, hB, hw⟩
  refine ⟨B, hB, fun P hP h_step_55255 E hE => ?_⟩
  obtain ⟨u, hu, hd⟩ := hw P hP h_step_55255 E hE
  refine ⟨ξ • u, fun g hg => ?_, ?_⟩
  · change (A.res P).aux_sym_192 g (ξ • u) = ξ • u
    rw [AuxStruct53.eq_of_nnreal_lem_290]
    exact congrArg (ξ • ·) (hu g hg)
  · rw [aux_sym_279.eq_of_nnreal_lem_449, aux_sym_4249.aux_sym_10020.dist_eq_of_nnreal_lem]
    exact mul_le_mul_of_nonneg_left hd ξ.coe_nonneg

theorem aux_lem_31076 : distDef_6 := by
  intro A d n S σ _ _ F y y' e e' p m ⟨B, hB, hw⟩ hd
  refine ⟨B, hB, fun P hP h_step_55255 E hE => ?_⟩
  obtain ⟨u, hu, hu'⟩ := hw P hP h_step_55255 E hE
  refine ⟨u, hu, ?_⟩
  have aux_sym_10973 : dist (A.auxDef_6224 P y') (A.auxDef_6224 P y) ≤ dist y' y := by
    simpa using (aux_sym_4249.aux_sym_279.aux_lem_20003 (A := A) P).dist_le_mul y' y
  linarith [dist_triangle (A.auxDef_6224 P y') (A.auxDef_6224 P y) u]

theorem aux_lem_18210 : auxDef_3893 := by
  intro A d n S σ _ _ F y e p m φ hφ hL ⟨B, hB, hw⟩
  refine ⟨B, hB, fun P hP h_step_55255 E hE => ?_⟩
  obtain ⟨u, hu, hd⟩ := hw P hP h_step_55255 E hE
  refine ⟨aux_sym_6440.comp φ hφ u, fun g hg => ?_, ?_⟩
  · exact (eq_of_continuous_lem_5 ⟨((A.res P).act.hom g).app Unit, OrderHomClass.mono _⟩
      ((A.res P).fld_1840 g Unit) (((A.res P).act.hom g).app Unit).map_top' hφ hL.continuous
      u).trans (congrArg (aux_sym_6440.comp φ hφ) (hu g hg))
  · have h_step_23599 : A.auxDef_6224 P (aux_sym_6440.comp φ hφ y) = aux_sym_6440.comp φ hφ (A.auxDef_6224 P y) :=
      eq_of_continuous_lem_5 (A.red P (ι := Unit)) (A.aux_sym_9838 P) (A.aux_eq_lem_1295 P) hφ hL.continuous y
    rw [h_step_23599]
    simpa using ((aux_sym_6440.of_nnreal_lem_489 hφ hL).dist_le_mul _ _).trans (by simpa using hd)

end aux_sym_4781.AuxNs114
