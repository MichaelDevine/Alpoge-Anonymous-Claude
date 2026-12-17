import Proofs.General.AuxDefs27

noncomputable section

namespace aux_sym_5167.aux_sym_7962.AuxNs289

open AuxNs5459 (matrixComplexAnalyticDef_2 AuxNs2591 integralComplexNormDef measureIntegralComplexDef_2)

namespace AuxNs4865

open MeasureTheory Set Filter Topology
open scoped ENNReal NNReal
open AuxNs5459 (AuxStruct22 aux_sym_1914)

theorem continuous_lem_26 {m : ℕ} : Continuous fun z : AuxStruct22 m => aux_sym_1914 z := by
  unfold aux_sym_1914
  exact continuous_finsetSum _ fun i _ => ((continuous_apply i).norm).pow 2

theorem continuous_of_measurable_lem {Y : Type} [MeasurableSpace Y] [TopologicalSpace Y] {m : ℕ}
    (C : AuxNs2555 Y m) (hp : Continuous C.p) : Continuous C.α := by
  show Continuous fun x => Real.log (1 + aux_sym_1914 (C.p x))
  refine Continuous.log (continuous_const.add (continuous_lem_26.comp hp)) fun x => ?_
  have : 0 ≤ aux_sym_1914 (C.p x) := Finset.sum_nonneg fun i _ => by positivity
  linarith

theorem aux_lem_8918 {m : ℕ} (a : AuxStruct22 (m + 1)) (B N Ω : Set (AuxStruct22 (m + 1)))
    (hK : IsCompact (closure B)) (h_step_49677 : closure B ⊆ Ω) (hN : IsOpen N)
    (aux_sym_6647 : ∀ z ∈ Ω, aux_sym_3447 a z = 0 → z ∈ N) (hcont : Continuous (aux_sym_3447 a)) :
    ∃ ε : ℝ, 0 < ε ∧ ε ≤ 1 ∧ B ∩ {z | ‖aux_sym_3447 a z‖ < ε} ⊆ N := by
  have hK' : IsCompact (closure B \ N) := hK.diff hN
  rcases (closure B \ N).eq_empty_or_nonempty with h | h
  · refine ⟨1, one_pos, le_rfl, fun z hz => ?_⟩
    by_contra h_step_46842
    have hz' : z ∈ closure B \ N := ⟨subset_closure hz.1, h_step_46842⟩
    rw [h] at hz'
    exact hz'
  · obtain ⟨z0, h_step_18726, aux_sym_2099⟩ := hK'.exists_isMinOn h hcont.norm.continuousOn
    have hpos : 0 < ‖aux_sym_3447 a z0‖ := by
      rw [norm_pos_iff]
      intro h0
      exact h_step_18726.2 (aux_sym_6647 z0 (h_step_49677 h_step_18726.1) h0)
    refine ⟨min ‖aux_sym_3447 a z0‖ 1, lt_min hpos one_pos, min_le_right _ _, fun z hz => ?_⟩
    by_contra h_step_46842
    have hm : ‖aux_sym_3447 a z0‖ ≤ ‖aux_sym_3447 a z‖ :=
      isMinOn_iff.mp aux_sym_2099 z ⟨subset_closure hz.1, h_step_46842⟩
    have hlt : ‖aux_sym_3447 a z‖ < ‖aux_sym_3447 a z0‖ := lt_of_lt_of_le hz.2 (min_le_left _ _)
    exact absurd hm (not_le.mpr hlt)

theorem ennreal_le_lem_24 (ε : ℝ) :
    ENNReal.ofReal (Real.pi * ε ^ 2) * 3 ≤ ENNReal.ofReal (ε ^ 2) * 10 := by
  have h1 : ENNReal.ofReal (Real.pi * ε ^ 2 * 3) = ENNReal.ofReal (Real.pi * ε ^ 2) * 3 := by
    rw [ENNReal.ofReal_mul (p := Real.pi * ε ^ 2) (q := 3) (by positivity), ENNReal.ofReal_ofNat]
  have h2 : ENNReal.ofReal (ε ^ 2 * 10) = ENNReal.ofReal (ε ^ 2) * 10 := by
    rw [ENNReal.ofReal_mul (p := ε ^ 2) (q := 10) (by positivity), ENNReal.ofReal_ofNat]
  rw [← h1, ← h2]
  apply ENNReal.ofReal_le_ofReal
  have hπ : Real.pi < 10 / 3 := by
    have := Real.pi_lt_d2
    norm_num at this ⊢
    linarith
  nlinarith [hπ, sq_nonneg ε]

theorem aux_decl_21 : auxDef_13408 := by
  intro aux_sym_6199 aux_sym_8456 _ aux_sym_456 h_step_14002
  obtain ⟨c, hc⟩ := h_step_14002
  refine ⟨10 * c, ?_⟩
  intro n Y _ _ C a B φ f M hC hB hBc h_step_49677 hφ hf hM
  have aux_sym_7778 : C.aux_decl_610 := aux_sym_6199.germ (n + 1) Y C hC
  have h_step_30557 : B ⊆ C.base := subset_closure.trans h_step_49677
  have hφc : ContinuousOn φ C.aux_sym_94 := (aux_sym_7778.smooth ℝ φ hφ.1).1
  have h_step_20513 : ContinuousOn (φ + C.α) C.aux_sym_94 :=
    hφc.add (continuous_of_measurable_lem C hC.cont).continuousOn
  obtain ⟨N, g, h_step_10895, h_step_44754, h_step_22489, hg, hgf, h_step_51058⟩ := aux_sym_456 n Y C a (φ + C.α) f hC h_step_20513 hf
  have hell : Continuous (aux_sym_3447 a) :=
    continuous_iff_continuousAt.2 fun z => ((aux_sym_8456 n a).1 z).1.continuousAt
  obtain ⟨ε, hε, aux_sym_3785, h_step_34918⟩ := aux_lem_8918 a B N C.base hBc h_step_49677 h_step_10895 h_step_22489 hell
  set S := B ∩ {z | ‖aux_sym_3447 a z‖ < ε} with hS
  have hSo : IsOpen S := hB.1.inter (isOpen_lt hell.norm continuous_const)
  have h_step_17338 : S ⊆ C.base := h_step_34918.trans h_step_44754
  have hCB : (C.aux_decl_105 B).aux_sym_8606 := aux_sym_7778.restrict B hB.1 h_step_30557
  have hCS : (C.aux_decl_105 S).aux_sym_8606 := aux_sym_7778.restrict S hSo h_step_17338
  have h_step_12645 : (C.aux_decl_105 N).aux_sym_8606 := aux_sym_7778.restrict N h_step_10895 h_step_44754
  have h_step_9712 : (C.aux_decl_105 N).aux_decl_610 := aux_sym_6199.germ (n + 1) Y (C.aux_decl_105 N) h_step_12645
  have h_step_5055 : (C.aux_decl_105 S).MeasurableMeasureIntegralStruct := aux_sym_6199.mass (n + 1) Y (C.aux_decl_105 S) hCS
  have aux_sym_8786 : ContinuousOn g (C.aux_decl_105 N).aux_sym_94 :=
    (h_step_9712.smooth ℂ g (h_step_9712.aux_sym_5811 g hg).1).1
  have hwc : ContinuousOn (wt g (φ + C.α)) (C.aux_decl_105 S).aux_sym_94 := by
    have hsub : (C.aux_decl_105 S).aux_sym_94 ⊆ (C.aux_decl_105 N).aux_sym_94 := fun x hx => h_step_34918 hx
    have h_step_6494 : (C.aux_decl_105 S).aux_sym_94 ⊆ C.aux_sym_94 := fun x hx => h_step_17338 hx
    unfold wt
    exact ENNReal.continuous_ofReal.comp_continuousOn
      (((aux_sym_8786.mono hsub).norm.pow 2).mul (h_step_20513.mono h_step_6494).neg.rexp)
  have h_step_42243 : ∫⁻ x in (C.aux_decl_105 B).p ⁻¹' ((C.aux_decl_105 B).base ∩ {z | ‖aux_sym_3447 a z‖ < ε}),
      wt g (φ + (C.aux_decl_105 B).α) x ∂(C.aux_decl_105 B).μ ≤
        ENNReal.ofReal (ε ^ 2) * ((10 * M : ℝ≥0) : ℝ≥0∞) := by
    have := hC.borel
    have h_step_50624 : MeasurableSet (C.p ⁻¹' S) := (hSo.preimage hC.cont).measurableSet
    have hμ : ((C.aux_decl_105 B).μ).restrict
        ((C.aux_decl_105 B).p ⁻¹' ((C.aux_decl_105 B).base ∩ {z | ‖aux_sym_3447 a z‖ < ε})) =
          (C.aux_decl_105 S).μ := by
      show (C.μ.restrict (C.p ⁻¹' B)).restrict (C.p ⁻¹' S) = C.μ.restrict (C.p ⁻¹' S)
      rw [Measure.restrict_restrict h_step_50624, inter_eq_left.2 (preimage_mono inter_subset_left)]
    rw [hμ]
    refine (h_step_5055.fibre _ hwc).trans_le ?_
    calc ∫⁻ ξ in (C.aux_decl_105 S).base, ∑' x : (C.aux_decl_105 S).p ⁻¹' {ξ}, wt g (φ + C.α) x
        ≤ ∫⁻ ξ in S, 3 * ∑' x : C.p ⁻¹' {aux_sym_240 a (Fin.tail ξ)}, wt f (φ + C.α) x :=
          setLIntegral_mono' hSo.measurableSet fun ξ hξ => h_step_51058 ξ (h_step_34918 hξ)
      _ ≤ ∫⁻ ξ in {z | ‖aux_sym_3447 a z‖ < ε},
            3 * ∑' x : C.p ⁻¹' {aux_sym_240 a (Fin.tail ξ)}, wt f (φ + C.α) x :=
          lintegral_mono_set inter_subset_right
      _ ≤ ENNReal.ofReal (Real.pi * ε ^ 2) *
            ∫⁻ η, 3 * ∑' x : C.p ⁻¹' {aux_sym_240 a η}, wt f (φ + C.α) x :=
          (aux_sym_8456 n a).2.2 (fun η => 3 * ∑' x : C.p ⁻¹' {aux_sym_240 a η}, wt f (φ + C.α) x) ε
      _ = ENNReal.ofReal (Real.pi * ε ^ 2) * (3 * C.aux_sym_7183 a (wt f (φ + C.α))) :=
          congrArg (fun t => ENNReal.ofReal (Real.pi * ε ^ 2) * t)
            (lintegral_const_mul' 3 _ (by norm_num))
      _ ≤ ENNReal.ofReal (Real.pi * ε ^ 2) * (3 * M) := by gcongr
      _ = ENNReal.ofReal (Real.pi * ε ^ 2) * 3 * M := by ring
      _ ≤ ENNReal.ofReal (ε ^ 2) * 10 * M := mul_le_mul_of_nonneg_right (ennreal_le_lem_24 ε) zero_le
      _ = ENNReal.ofReal (ε ^ 2) * ((10 * M : ℝ≥0) : ℝ≥0∞) := by push_cast; ring
  have h_step_30491 : (C.aux_decl_105 B).aux_decl_1008 φ :=
    ⟨fun x hx => hφ.1 x (h_step_30557 hx), fun x hx v => hφ.2 x (h_step_30557 hx) v⟩
  have h_step_2469 : ((C.aux_decl_105 B).aux_decl_105 ((C.aux_decl_105 B).base ∩ {z | ‖aux_sym_3447 a z‖ < ε})).aux_sym_8435 g :=
    fun x hx => hg x (h_step_34918 hx)
  obtain ⟨F, hF, hFg, h_step_20635⟩ :=
    hc n Y (C.aux_decl_105 B) a φ g ε (10 * M) hCB hB h_step_30491 hε aux_sym_3785 h_step_2469 h_step_42243
  refine ⟨F, hF, fun x hxB hx0 => (hFg x hxB hx0).trans (hgf x (h_step_30557 hxB) hx0), ?_⟩
  calc ∫⁻ x in C.p ⁻¹' B, wt F (φ + 2 • C.α) x ∂C.μ
      = ∫⁻ x, wt F (φ + 2 • (C.aux_decl_105 B).α) x ∂(C.aux_decl_105 B).μ := rfl
    _ ≤ c * ENNReal.ofReal (1 + aux_sym_1914 a) * ((10 * M : ℝ≥0) : ℝ≥0∞) := h_step_20635
    _ = ((10 * c : ℝ≥0) : ℝ≥0∞) * ENNReal.ofReal (1 + aux_sym_1914 a) * M := by push_cast; ring

end AuxNs4865

theorem AuxNs4865 : auxDef_13408 := by
  exact _root_.aux_sym_5167.aux_sym_7962.AuxNs289.AuxNs4865.aux_decl_21

end aux_sym_5167.aux_sym_7962.AuxNs289
