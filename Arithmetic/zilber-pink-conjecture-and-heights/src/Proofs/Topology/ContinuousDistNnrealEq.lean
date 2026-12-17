import Proofs.General.AuxLemmas429
import Proofs.Measure.MeasureFilterContinuousEq3
import Proofs.Measure.MeasurableMeasureIntegrableEq50
import Proofs.Measure.MeasurableMeasureIntegrableLe63
import Proofs.Measure.MeasureMatrixEventuallyMem2
import Proofs.Measure.MeasureMatrixFilterDefs8

open scoped NNReal BigOperators
noncomputable section
namespace aux_sym_5167.E.AuxNs96.aux_sym_8188.AuxNs3684
open aux_sym_4249 aux_sym_4249.AuxNs1028 aux_sym_10020 aux_sym_5167.E aux_sym_5167.E.aux_sym_96 aux_sym_5167.E.AuxNs96

theorem eq_of_continuous_lem_5 {L L' : Type*} [aux_sym_7861 L] [aux_sym_7861 L'] (f : L →o L') (aux_sym_6589) (ht : f ⊤ = ⊤)
    {φ : ℝ → ℝ} (h : aux_sym_6440.AuxNs1460 φ) (hc : Continuous φ) (x : aux_sym_6440 L) :
    aux_sym_6440.aux_decl_211 f aux_sym_6589 ht (aux_sym_6440.comp φ h x) = aux_sym_6440.comp φ h (aux_sym_6440.aux_decl_211 f aux_sym_6589 ht x) := by
  ext a
  rw [aux_sym_6440.aux_sym_824]
  by_cases h1 : ∀ b, a ≤ φ b
  · rw [aux_sym_6440.AuxNs6457.aux_eq_lem_6517 h _ h1, aux_sym_6440.AuxNs6457.aux_eq_lem_6517 h _ h1, ht]
  by_cases h2 : ∀ b, φ b < a
  · rw [aux_sym_6440.AuxNs6457.aux_eq_lem_3108 h _ h2, aux_sym_6440.AuxNs6457.aux_eq_lem_3108 h _ h2,
      aux_sym_6440.aux_eq_lem_5399 f aux_sym_6589]
  push_neg at h1 h2
  obtain ⟨aux_sym_3389, aux_sym_989⟩ := h1
  obtain ⟨aux_sym_8407, hb1⟩ := h2
  have hbdd : BddBelow {b | a ≤ φ b} := ⟨aux_sym_3389, fun b hb => by
    by_contra hlt
    push_neg at hlt
    exact absurd ((show a ≤ φ b from hb).trans (h.mono hlt.le)) (not_le.2 aux_sym_989)⟩
  have aux_sym_8036 : ({b | a ≤ φ b} : Set ℝ).Nonempty := ⟨aux_sym_8407, hb1⟩
  have aux_sym_446 : IsClosed {b | a ≤ φ b} := isClosed_le continuous_const hc
  have hmem : a ≤ φ (sInf {b | a ≤ φ b}) := aux_sym_446.csInf_mem aux_sym_8036 hbdd
  have hiff : ∀ b, a ≤ φ b ↔ sInf {b | a ≤ φ b} ≤ b := fun b =>
    ⟨fun hb => csInf_le hbdd hb, fun hb => hmem.trans (h.mono hb)⟩
  rw [aux_sym_6440.AuxNs6457.aux_eq_lem_2375 h _ hiff, aux_sym_6440.AuxNs6457.aux_eq_lem_2375 h _ hiff]
  all_goals exact rfl

theorem aux_lem_28922 : auxDef_5584 := by
  intro hV _ _ A d n S σ _ _ τ _ _ F Z w y e p m m' Φ hT hw hM
  obtain ⟨-, -, -, -, -, -, -, -, -, -, -, -, -, -, -, -, -, -, -, hH, -⟩ := hV
  obtain ⟨B, hB, hT⟩ := hT
  obtain ⟨B', hB', hM⟩ := hM
  refine ⟨B ∪ B', ?_, fun P hP h_step_55255 E hE => ?_⟩
  · calc ((B ∪ B').card : ℝ) ≤ (B.card : ℝ) + B'.card := by exact_mod_cast Finset.card_union_le _ _
      _ ≤ m + m' := add_le_add hB hB'
  · rw [Finset.mem_union, not_or] at h_step_55255
    obtain ⟨hs, hc⟩ := hM P hP h_step_55255.2
    have h_step_42058 := hH _ F E p Z (Φ P) hE hs hc
    refine ⟨w P fun β ω => Φ P (fun α => E α ω) β, fun g hg => ?_, hT P hP h_step_55255.1 _ h_step_42058⟩
    rw [hw P hP _ g h_step_42058.1]
    congr 1
    funext β ω
    show Φ P (fun α => E α (g.1.symm ω)) β = Φ P (fun α => E α ω) β
    exact congrArg (fun v => Φ P v β) (funext fun α => congrFun (hg α) ω)

theorem aux_lem_31778 : auxDef_7473 := by
  intro _ _ hR A d n S σ _ _ F y y' e e' p m m' h h' hy hy'
  obtain ⟨-, -, -, hT, -⟩ := hR
  obtain ⟨B, hB, hw⟩ := h
  obtain ⟨B', hB', hw'⟩ := h'
  obtain ⟨C, hC, hc⟩ := hT S y y' hy hy'
  refine ⟨B ∪ B' ∪ C, ?_, fun P hP h_step_55255 E hE => ?_⟩
  · have h1 := Finset.card_union_le (B ∪ B') C
    have h2 := Finset.card_union_le B B'
    have h3 : ((B ∪ B' ∪ C).card : ℝ) ≤ (B.card : ℝ) + B'.card + C.card := by
      exact_mod_cast (h1.trans (by omega))
    linarith
  · simp only [Finset.mem_union, not_or] at h_step_55255
    obtain ⟨⟨hP1, hP2⟩, h_step_9506⟩ := h_step_55255
    obtain ⟨u, hu, d1⟩ := hw P hP hP1 E hE
    obtain ⟨u', hu', d2⟩ := hw' P hP hP2 E hE
    refine ⟨u ⊞₂ u', fun g hg => ?_, ?_⟩
    · show (A.res P).aux_sym_192 g (u ⊞₂ u') = u ⊞₂ u'
      rw [AuxStruct53.aux_eq_lem_10995]
      exact congrArg₂ (· ⊞₂ ·) (hu g hg) (hu' g hg)
    · have t := (hc P hP h_step_9506).2.1
      have aux_sym_3409 := aux_sym_4249.aux_sym_10020.dist_lem_19 (A.auxDef_6224 P y) (A.auxDef_6224 P y') u u'
      have aux_sym_9805 := dist_triangle (A.auxDef_6224 P (y ⊞₂ y')) (A.auxDef_6224 P y ⊞₂ A.auxDef_6224 P y') (u ⊞₂ u')
      linarith

theorem aux_lem_17510 : auxDef_10683 := by
  intro _ _ A d n S σ _ _ F y e p m ξ h
  obtain ⟨B, hB, hw⟩ := h
  refine ⟨B, hB, fun P hP h_step_55255 E hE => ?_⟩
  obtain ⟨u, hu, d1⟩ := hw P hP h_step_55255 E hE
  refine ⟨ξ • u, fun g hg => ?_, ?_⟩
  · show (A.res P).aux_sym_192 g (ξ • u) = ξ • u
    rw [AuxStruct53.eq_of_nnreal_lem_290]
    exact congrArg (ξ • ·) (hu g hg)
  · rw [aux_sym_279.eq_of_nnreal_lem_449, aux_sym_4249.aux_sym_10020.dist_eq_of_nnreal_lem]
    exact mul_le_mul_of_nonneg_left d1 ξ.coe_nonneg

theorem aux_lem_7019 : auxDef_11042 := by
  intro _ _ A d n S σ _ _ F y y' e e' p m h hd
  obtain ⟨B, hB, hw⟩ := h
  refine ⟨B, hB, fun P hP h_step_55255 E hE => ?_⟩
  obtain ⟨u, hu, d1⟩ := hw P hP h_step_55255 E hE
  refine ⟨u, hu, ?_⟩
  have aux_sym_10973 : dist (A.auxDef_6224 P y') (A.auxDef_6224 P y) ≤ dist y' y := by
    simpa using (aux_sym_4249.aux_sym_279.aux_lem_20003 (A := A) P).dist_le_mul y' y
  have aux_sym_9805 := dist_triangle (A.auxDef_6224 P y') (A.auxDef_6224 P y) u
  linarith

theorem aux_lem_32631 : auxDef_5792 := by
  intro _ _ A d n S σ _ _ F y e p m φ hφ hL h
  obtain ⟨B, hB, hw⟩ := h
  refine ⟨B, hB, fun P hP h_step_55255 E hE => ?_⟩
  obtain ⟨u, hu, d1⟩ := hw P hP h_step_55255 E hE
  refine ⟨aux_sym_6440.comp φ hφ u, fun g hg => ?_, ?_⟩
  · have e0 := eq_of_continuous_lem_5 (⟨((A.res P).act.hom g).app Unit, OrderHomClass.mono _⟩ :
        (A.res P).M.Sub Unit →o (A.res P).M.Sub Unit) ((A.res P).fld_1840 g Unit)
        (((A.res P).act.hom g).app Unit).map_top' hφ hL.continuous u
    exact e0.trans (congrArg (aux_sym_6440.comp φ hφ) (hu g hg))
  · have e1 : A.auxDef_6224 P (aux_sym_6440.comp φ hφ y) = aux_sym_6440.comp φ hφ (A.auxDef_6224 P y) :=
      eq_of_continuous_lem_5 (A.red P (ι := Unit)) (A.aux_sym_9838 P) (A.aux_eq_lem_1295 P) hφ hL.continuous y
    rw [e1]
    refine ((aux_sym_6440.of_nnreal_lem_489 hφ hL).dist_le_mul _ _).trans ?_
    rw [NNReal.coe_one, one_mul]
    exact d1

end aux_sym_5167.E.AuxNs96.aux_sym_8188.AuxNs3684
