import Proofs.General.AuxDefs27

noncomputable section

namespace aux_sym_5167.aux_sym_7962.AuxNs289

open AuxNs5459 (matrixComplexAnalyticDef_2 AuxNs2591 integralComplexNormDef measureIntegralComplexDef_2)

namespace AuxNs5540

open MeasureTheory Set Filter Topology
open AuxNs5459 (AuxStruct22 aux_sym_1914 aux_sym_3547 aux_sym_310)

theorem aux_le_lem_4 {P M D : ℝ} (hP : 0 ≤ P) (hM : 0 ≤ M) (hD : 0 ≤ D)
    (h : ∀ t : ℝ, 0 < t → 2 * P ≤ t * M + t⁻¹ * D) : P ^ 2 ≤ M * D := by
  rcases hP.eq_or_lt with rfl | hP
  · simp only [ne_eq, OfNat.ofNat_ne_zero, not_false_eq_true, zero_pow]
    positivity
  rcases hM.eq_or_lt with rfl | hM
  · exfalso
    have h1 := h ((D + 1) / P) (by positivity)
    rw [mul_zero, zero_add, inv_div] at h1
    have h2 : P / (D + 1) * D < P := by
      rw [div_mul_eq_mul_div, div_lt_iff₀ (by positivity)]
      nlinarith
    linarith
  · have h1 := h (P / M) (by positivity)
    rw [inv_div, div_mul_cancel₀ _ hM.ne'] at h1
    have h2 : P ≤ M / P * D := by linarith
    rw [div_mul_eq_mul_div, le_div_iff₀ hP] at h2
    nlinarith

theorem aux_le_lem_3656 {X R c : ℝ} (h : ∀ ε : ℝ, 0 < ε → ε ≤ 1 → X ≤ R + ε * c) : X ≤ R := by
  by_contra hlt
  replace hlt := not_le.mp hlt
  have hc' : 0 < max c 1 := lt_of_lt_of_le one_pos (le_max_right _ _)
  have hq : 0 < (X - R) / (2 * max c 1) := div_pos (by linarith) (by positivity)
  have hε : 0 < min 1 ((X - R) / (2 * max c 1)) := lt_min one_pos hq
  have h1 := h _ hε (min_le_left _ _)
  have h2 : min 1 ((X - R) / (2 * max c 1)) * c ≤ min 1 ((X - R) / (2 * max c 1)) * max c 1 :=
    mul_le_mul_of_nonneg_left (le_max_left _ _) hε.le
  have h3 : min 1 ((X - R) / (2 * max c 1)) * max c 1 ≤ (X - R) / 2 := by
    calc min 1 ((X - R) / (2 * max c 1)) * max c 1
        ≤ (X - R) / (2 * max c 1) * max c 1 := mul_le_mul_of_nonneg_right (min_le_right _ _) hc'.le
      _ = (X - R) / 2 := by field_simp
  linarith

theorem eq_of_nhds_lem_8 {n : ℕ} {f g : AuxStruct22 n → ℝ} {y : AuxStruct22 n} (h : f =ᶠ[𝓝 y] g) (v : AuxStruct22 n) :
    complexDef_197 f y v = complexDef_197 g y v := by
  have h' : (fun z => (f z : ℂ)) =ᶠ[𝓝 y] fun z => (g z : ℂ) := h.mono fun z hz => by simp [hz]
  simp only [complexDef_197, AuxNs5459.aux_sym_310, h'.fderiv_eq]

theorem continuous_lem_26 {n : ℕ} : Continuous (fun v : AuxStruct22 n => aux_sym_1914 v) :=
  continuous_finsetSum _ fun i _ => (continuous_apply i).norm.pow 2

theorem aux_sym_6697 {n : ℕ} (v : AuxStruct22 n) : 0 ≤ aux_sym_1914 v :=
  Finset.sum_nonneg fun i _ => by positivity

theorem aux_eq_zero_lem_864 {n : ℕ} : aux_sym_1914 (0 : AuxStruct22 n) = 0 := by
  simp [AuxNs5459.aux_sym_1914]

section
variable {Y : Type} [MeasurableSpace Y] [TopologicalSpace Y] {n : ℕ} (C : AuxNs2555 Y n)
  {W : Set (AuxStruct22 n)}

theorem aux_lem_14476 (hW : W ⊆ C.base) {O : Set (AuxStruct22 n)} {σ : AuxStruct22 n → Y}
    (h : (C.aux_decl_105 W).auxDef_2664 O σ) : C.auxDef_2664 O σ :=
  ⟨h.1, h.2.1.trans hW, h.2.2.1, h.2.2.2⟩

theorem aux_lem_31560 (hW : W ⊆ C.base) {v : Y → AuxStruct22 n} (h : C.aux_sym_223 v) :
    (C.aux_decl_105 W).aux_sym_223 v :=
  fun O σ hs => h O σ (aux_lem_14476 C hW hs)

theorem of_complex_lem_58 (hW : W ⊆ C.base) {a : Y → AuxStruct22 n} {b : Y → ℂ} (h : C.complexDef_408 a b) :
    (C.aux_decl_105 W).complexDef_408 a b :=
  fun O σ hs => h O σ (aux_lem_14476 C hW hs)

omit [TopologicalSpace Y] in
theorem of_norm_lem_41 (hW : W ⊆ C.base) {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {f : Y → E} (h : C.auxDef_101 f) : (C.aux_decl_105 W).auxDef_101 f :=
  fun x hx => h x (hW hx)

end

theorem aux_decl_21 : auxDef_12554 := by
  intro aux_sym_6199 h_step_5210 h_step_35789 h_step_33833 h_step_55255 n Y _ _ C φ F τ A v hC hB hφ hτ hA h_step_18860 aux_sym_6589 hFi hH a K ha hK
  have aux_sym_1905 := aux_sym_6199.germ n Y C hC
  have aux_sym_7035 := aux_sym_6199.mass n Y C hC
  have AuxStruct153 := aux_sym_6199.form n Y C hC
  have h_step_28290 := aux_sym_6199.second
  obtain ⟨hKc, h_step_41356, ha0⟩ := hK
  obtain ⟨aux_sym_4881, W, τ', h_step_2180, h_step_51250, hKG, h_step_18235, h_step_16388, h_step_9734, h_step_37583, h_step_41316, hκ⟩ :=
    h_step_5210 n C.base K τ hB hKc h_step_41356 hτ (fun y hy => (h_step_18860 y hy).1)
  have hW : W ⊆ C.base := subset_closure.trans h_step_9734
  have hC' : (C.aux_decl_105 W).aux_sym_8606 := aux_sym_1905.restrict W h_step_51250 hW
  have h_step_14983 := aux_sym_6199.mass n Y (C.aux_decl_105 W) hC'
  have hμ' : (C.aux_decl_105 W).μ = C.μ.restrict (C.p ⁻¹' W) := rfl
  have hL : ∀ (E : Type) [NormedAddCommGroup E] (g : Y → E), ContinuousOn g C.aux_sym_94 →
      ∀ q, MemLp g q (C.aux_decl_105 W).μ :=
    fun E _ g hg => ((aux_sym_7035.cont E g hg).2.2 W h_step_51250 h_step_16388 h_step_9734).2
  have h_step_22458 : C.auxDef_101 φ := hφ.1
  have hφc : ContinuousOn φ C.aux_sym_94 := (aux_sym_1905.smooth ℝ φ h_step_22458).1
  have hvs : C.auxDef_101 v := (AuxStruct153.exact v aux_sym_6589).1
  have h_step_22665 : C.aux_sym_223 v := (AuxStruct153.exact v aux_sym_6589).2
  have hvc : ContinuousOn v C.aux_sym_94 := (aux_sym_1905.smooth (AuxStruct22 n) v hvs).1
  have hac : ContinuousOn a C.aux_sym_94 := (aux_sym_1905.smooth (AuxStruct22 n) a ha).1
  obtain ⟨hbs, aux_sym_7917, h_step_44602⟩ := AuxStruct153.aux_sym_3308 a ha
  have aux_sym_989 : ∀ x ∈ C.aux_sym_94, C.p x ∉ K → C.aux_sym_3308 a x = 0 := (h_step_44602 K ⟨hKc, h_step_41356, ha0⟩).2.2
  have hbc : ContinuousOn (C.aux_sym_3308 a) C.aux_sym_94 := (aux_sym_1905.smooth ℂ (C.aux_sym_3308 a) hbs).1
  have hpc : ∀ (g : AuxStruct22 n → ℝ), ContinuousOn g C.base → ContinuousOn (fun x => g (C.p x)) C.aux_sym_94 :=
    fun g hg => hg.comp hC.cont.continuousOn (fun x hx => hx)
  have h_step_13612 := hpc τ hτ.continuousOn
  have h_step_30459 := hpc A hA
  set P := ‖∫ x, aux_sym_352 (v x) (a x) ∂C.μ‖ with hP
  set M := ∫ x, F x * Real.exp (-φ x) ∂C.μ with hM
  set aux_sym_1531 := ∫ x, ‖C.aux_sym_3308 a x‖ ^ 2 * ((τ (C.p x) + A (C.p x)) * Real.exp (φ x)) ∂C.μ with hD0
  set aux_sym_1861 := ∫ x, aux_sym_1914 (a x) * Real.exp (φ x) ∂(C.aux_decl_105 W).μ with h_step_29088
  set V := ∫ x, aux_sym_1914 (v x) * Real.exp (-φ x) ∂(C.aux_decl_105 W).μ with hV
  have aux_sym_7333 : 0 ≤ M := integral_nonneg_of_ae <| aux_sym_7035.fld_2129.mono fun x hx =>
    mul_nonneg (hH x hx).1 (Real.exp_pos _).le
  have h_step_22084 : 0 ≤ aux_sym_1531 := integral_nonneg_of_ae <| aux_sym_7035.fld_2129.mono fun x hx => by
    have := h_step_18860 (C.p x) hx
    dsimp only [Pi.zero_apply]
    have : 0 < τ (C.p x) + A (C.p x) := by linarith
    positivity
  have h_step_42658 : ∫ x, aux_sym_352 (v x) (a x) ∂C.μ = ∫ x, aux_sym_352 (v x) (a x) ∂(C.aux_decl_105 W).μ := by
    rw [hμ', setIntegral_eq_integral_of_ae_compl_eq_zero]
    filter_upwards [aux_sym_7035.fld_2129] with x hx hxW
    have : a x = 0 := ha0 x hx fun hxK => hxW (h_step_18235 (hKG hxK))
    simp [this, aux_sym_352]
  have h_step_2475 : aux_sym_1531 = ∫ x, ‖C.aux_sym_3308 a x‖ ^ 2 * ((τ (C.p x) + A (C.p x)) * Real.exp (φ x))
      ∂(C.aux_decl_105 W).μ := by
    rw [hD0, hμ', setIntegral_eq_integral_of_ae_compl_eq_zero]
    filter_upwards [aux_sym_7035.fld_2129] with x hx hxW
    have : C.aux_sym_3308 a x = 0 := aux_sym_989 x hx fun hxK => hxW (h_step_18235 (hKG hxK))
    simp [this]
  have h_step_12658 : ∫ x, F x * Real.exp (-φ x) ∂(C.aux_decl_105 W).μ ≤ M := by
    rw [hμ']
    exact setIntegral_le_integral hFi (aux_sym_7035.fld_2129.mono fun x hx =>
      mul_nonneg (hH x hx).1 (Real.exp_pos _).le)
  have h_step_1174 : Integrable (fun x => aux_sym_1914 (v x) * Real.exp (-φ x)) (C.aux_decl_105 W).μ :=
    memLp_one_iff_integrable.mp (hL ℝ _ ((continuous_lem_26.comp_continuousOn hvc).mul
      (Real.continuous_exp.comp_continuousOn hφc.neg)) 1)
  have h_step_22350 : Integrable (fun x => ‖C.aux_sym_3308 a x‖ ^ 2 * ((τ (C.p x) + A (C.p x)) * Real.exp (φ x)))
      (C.aux_decl_105 W).μ :=
    memLp_one_iff_integrable.mp (hL ℝ _ ((hbc.norm.pow 2).mul ((h_step_13612.add h_step_30459).mul
      (Real.continuous_exp.comp_continuousOn hφc))) 1)
  have h_step_5656 : Integrable (fun x => F x * Real.exp (-φ x)) (C.aux_decl_105 W).μ := by
    rw [hμ']; exact hFi.restrict
  have key : ∀ t : ℝ, 0 < t → ∀ ε : ℝ, 0 < ε → ε ≤ 1 →
      2 * P ≤ t * M + t⁻¹ * aux_sym_1531 + ε * ((t⁻¹ + 1) * aux_sym_1861 + V) := by
    intro t ht ε hε aux_sym_3785
    obtain ⟨κ, hκs, h_step_24181, h_step_24110, h_step_20351⟩ := hκ (ε ^ 2) (by positivity)
    obtain ⟨ψ, hψ⟩ : ∃ ψ : Y → ℝ, ψ = fun x => φ x + κ (C.p x) := ⟨_, rfl⟩
    have h_step_40989 : ∀ x, ψ x = φ x + κ (C.p x) := fun x => by rw [hψ]
    obtain ⟨hψs, h_step_13518⟩ := AuxStruct153.aux_sym_5807 φ κ h_step_22458 hκs
    rw [← hψ] at hψs h_step_13518
    have h_step_20513 : ContinuousOn ψ C.aux_sym_94 := (aux_sym_1905.smooth ℝ ψ hψs).1
    obtain ⟨c, hc⟩ := ((aux_sym_7035.cont ℝ ψ h_step_20513).2.2 W h_step_51250 h_step_16388 h_step_9734).1
    have h_step_38366 : AEStronglyMeasurable ψ (C.aux_decl_105 W).μ := by
      rw [hμ']; exact (aux_sym_7035.cont ℝ ψ h_step_20513).1.restrict
    have h_step_22824 : ∀ x ∈ C.aux_sym_94, C.p x ∈ K → ψ x = φ x := fun x _ hxK => by
      rw [h_step_40989, h_step_24181 _ hxK, add_zero]
    obtain ⟨α, h_step_8430, h_step_28933, h_step_30090, h_step_26521, h_step_3941⟩ := h_step_35789 n Y (C.aux_decl_105 W) ψ c a v (C.aux_sym_3308 a) hC'
      (h_step_20513.mono fun x hx => hW hx) (fun x hx => by simpa [Real.norm_eq_abs] using hc x hx)
      (hL _ a hac 2) (of_complex_lem_58 C hW aux_sym_7917) (hL _ v hvc 2) (aux_lem_31560 C hW h_step_22665)
    obtain ⟨h_step_44711, h_step_19628⟩ := h_step_33833 n Y (C.aux_decl_105 W) ψ τ' α (C.aux_sym_3308 a) hC' (of_norm_lem_41 C hW hψs)
      h_step_37583 h_step_8430 (hL _ _ hbc 2) h_step_28933 h_step_30090
    have h_step_27603 : Integrable (fun x => aux_sym_3781 τ' (ψ ∘ C.sec x) (C.p x) (α x) (C.aux_sym_3308 a x))
        (C.aux_decl_105 W).μ := h_step_44711
    have h_step_51859 : ∫ x, aux_sym_3781 τ' (ψ ∘ C.sec x) (C.p x) (α x) (C.aux_sym_3308 a x) ∂(C.aux_decl_105 W).μ ≤ 0 :=
      h_step_19628
    have h_step_12877 : Integrable (fun x => aux_sym_1914 (α x) * Real.exp (-ψ x)) (C.aux_decl_105 W).μ := by
      have h1 : Integrable (fun x => aux_sym_1914 (α x)) (C.aux_decl_105 W).μ := by
        have h_step_38509 := h_step_8430.aestronglyMeasurable
        refine Integrable.mono' (((memLp_two_iff_integrable_sq_norm h_step_38509).mp h_step_8430).const_mul n)
          (continuous_lem_26.comp_aestronglyMeasurable h_step_38509) (Eventually.of_forall fun x => ?_)
        rw [Real.norm_of_nonneg (aux_sym_6697 _)]
        exact (aux_sym_6199.first.bound n (fun _ => 0) 0 (α x) 0).2.2.2
      refine h1.mul_bdd (c := Real.exp c)
        (Real.continuous_exp.comp_aestronglyMeasurable h_step_38366.neg) ?_
      filter_upwards [h_step_14983.fld_2129] with x hx
      rw [Real.norm_of_nonneg (Real.exp_pos _).le, Real.exp_le_exp]
      have := hc x hx
      rw [Real.norm_eq_abs] at this
      linarith [neg_le_abs (ψ x)]
    have h_step_38293 : 0 ≤ ∫ x, aux_sym_1914 (α x) * Real.exp (-ψ x) ∂(C.aux_decl_105 W).μ :=
      integral_nonneg fun x => mul_nonneg (aux_sym_6697 _) (Real.exp_pos _).le
    have h_step_55045 : ∫ x, aux_sym_1914 (a x) * Real.exp (ψ x) ∂(C.aux_decl_105 W).μ = aux_sym_1861 := by
      rw [h_step_29088]
      refine integral_congr_ae ?_
      filter_upwards [h_step_14983.fld_2129] with x hx
      by_cases hxK : C.p x ∈ K
      · rw [h_step_22824 x (hW hx) hxK]
      · simp [ha0 x (hW hx) hxK, aux_eq_zero_lem_864]
    have aux_sym_2202 : ∀ x ∈ (C.aux_decl_105 W).aux_sym_94, 2 * ‖aux_sym_352 (v x) (Real.exp (-ψ x) • α x)‖ ≤
        t * (F x * Real.exp (-φ x)) + t⁻¹ * (aux_sym_3781 τ' (ψ ∘ C.sec x) (C.p x) (α x) (C.aux_sym_3308 a x) +
          ‖C.aux_sym_3308 a x‖ ^ 2 * ((τ (C.p x) + A (C.p x)) * Real.exp (φ x))) +
        (t⁻¹ * ε ^ 2 + ε) * (aux_sym_1914 (α x) * Real.exp (-ψ x)) + ε * (aux_sym_1914 (v x) * Real.exp (-φ x)) := by
      intro x hxW
      have hx : x ∈ C.aux_sym_94 := hW hxW
      have hy : (ψ ∘ C.sec x) (C.p x) = ψ x := by rw [Function.comp_apply, aux_sym_1905.fld_2276 x hx]
      obtain ⟨hF0, hQ⟩ := hH x hx
      have h_step_42496 : 0 ≤ τ' (C.p x) := h_step_37583.2.2.2 _
      have h_step_28789 : C.aux_sym_5807 ψ x (α x) = C.aux_sym_5807 φ x (α x) + aux_sym_3547 κ (C.p x) (α x) := h_step_13518 x hx (α x)
      obtain ⟨h_step_18868, h_step_3707⟩ := h_step_24110 (C.p x) hx
      have aux_sym_4735 : 0 ≤ (t⁻¹ * ε ^ 2 + ε) * (aux_sym_1914 (α x) * Real.exp (-ψ x)) := by
        have := aux_sym_6697 (α x); positivity
      have aux_sym_2947 : 0 ≤ ε * (aux_sym_1914 (v x) * Real.exp (-φ x)) := by
        have := aux_sym_6697 (v x); positivity
      have aux_sym_3652 : 0 ≤ t * (F x * Real.exp (-φ x)) := by positivity
      by_cases h_step_50430 : C.p x ∈ aux_sym_4881
      · have aux_sym_398 : τ' =ᶠ[𝓝 (C.p x)] τ := eventuallyEq_of_mem (h_step_2180.mem_nhds h_step_50430) h_step_41316
        have h_step_41015 : τ' (C.p x) = τ (C.p x) := h_step_41316 h_step_50430
        have hlv : aux_sym_3547 τ' (C.p x) (α x) = aux_sym_3547 τ (C.p x) (α x) :=
          (h_step_28290.fld_149 n τ' τ (C.p x) (α x)).2 aux_sym_398
        have hrd : complexDef_197 τ' (C.p x) (α x) = complexDef_197 τ (C.p x) (α x) := eq_of_nhds_lem_8 aux_sym_398 _
        have h1 := (h_step_55255 n τ' (ψ ∘ C.sec x) (C.p x) (v x) (α x) (C.aux_sym_3308 a x) (F x) (A (C.p x))
          (C.aux_sym_5807 φ x (α x)) (φ x) t ε ht hε hF0 h_step_42496
          (show C.aux_sym_5807 φ x (α x) ≤ C.aux_sym_5807 ψ x (α x) by rw [h_step_28789]; linarith [h_step_3707 (α x)])
          (by rw [hy, h_step_40989]; linarith)).1 (h_step_18860 _ hx).2
          (by rw [h_step_41015, hlv, hrd]; exact (hQ (α x)).1) (by rw [h_step_41015, hlv, hrd]; exact (hQ (α x)).2)
        rw [hy, h_step_41015] at h1
        have hbe : ‖C.aux_sym_3308 a x‖ ^ 2 * ((τ (C.p x) + A (C.p x)) * Real.exp (ψ x)) =
            ‖C.aux_sym_3308 a x‖ ^ 2 * ((τ (C.p x) + A (C.p x)) * Real.exp (φ x)) := by
          by_cases hxK : C.p x ∈ K
          · rw [h_step_22824 x hx hxK]
          · simp [aux_sym_989 x hx hxK]
        rw [hbe] at h1
        linarith
      · have h_step_22374 : C.p x ∈ W \ aux_sym_4881 := ⟨hxW, h_step_50430⟩
        have hbx : C.aux_sym_3308 a x = 0 := aux_sym_989 x hx fun hxK => h_step_50430 (hKG hxK)
        obtain ⟨h_step_19575, h_step_12013⟩ := h_step_20351 _ h_step_22374
        have h2 := (h_step_55255 n τ' (ψ ∘ C.sec x) (C.p x) (v x) (α x) (C.aux_sym_3308 a x) (F x) (A (C.p x))
          (aux_sym_3547 κ (C.p x) (α x)) (φ x) t ε ht hε hF0 h_step_42496
          (show aux_sym_3547 κ (C.p x) (α x) ≤ C.aux_sym_5807 ψ x (α x) by
            rw [h_step_28789]; linarith [hφ.2 x hx (α x)])
          (by rw [hy, h_step_40989]; linarith)).2 (h_step_12013 (α x)) (by
            rw [hy, h_step_40989, neg_add, Real.exp_add]
            have := mul_le_mul_of_nonneg_left h_step_19575 (Real.exp_pos (-φ x)).le
            linarith)
        rw [hy] at h2
        rw [hbx]
        simp only [norm_zero, ne_eq, OfNat.ofNat_ne_zero, not_false_eq_true, zero_pow, zero_mul,
          add_zero]
        linarith
    have hmi : Integrable (fun x => t * (F x * Real.exp (-φ x)) + t⁻¹ *
        (aux_sym_3781 τ' (ψ ∘ C.sec x) (C.p x) (α x) (C.aux_sym_3308 a x) +
          ‖C.aux_sym_3308 a x‖ ^ 2 * ((τ (C.p x) + A (C.p x)) * Real.exp (φ x))) +
        (t⁻¹ * ε ^ 2 + ε) * (aux_sym_1914 (α x) * Real.exp (-ψ x)) + ε * (aux_sym_1914 (v x) * Real.exp (-φ x)))
        (C.aux_decl_105 W).μ :=
      (((h_step_5656.const_mul t).add ((h_step_27603.add h_step_22350).const_mul t⁻¹)).add (h_step_12877.const_mul _)).add
        (h_step_1174.const_mul ε)
    have hmono : 2 * P ≤ ∫ x, (t * (F x * Real.exp (-φ x)) + t⁻¹ *
        (aux_sym_3781 τ' (ψ ∘ C.sec x) (C.p x) (α x) (C.aux_sym_3308 a x) +
          ‖C.aux_sym_3308 a x‖ ^ 2 * ((τ (C.p x) + A (C.p x)) * Real.exp (φ x))) +
        (t⁻¹ * ε ^ 2 + ε) * (aux_sym_1914 (α x) * Real.exp (-ψ x)) + ε * (aux_sym_1914 (v x) * Real.exp (-φ x)))
        ∂(C.aux_decl_105 W).μ := by
      rw [hP, h_step_42658, h_step_3941]
      calc 2 * ‖∫ x, aux_sym_352 (v x) (Real.exp (-ψ x) • α x) ∂(C.aux_decl_105 W).μ‖
          ≤ 2 * ∫ x, ‖aux_sym_352 (v x) (Real.exp (-ψ x) • α x)‖ ∂(C.aux_decl_105 W).μ :=
            mul_le_mul_of_nonneg_left (norm_integral_le_integral_norm _) (by norm_num)
        _ = ∫ x, 2 * ‖aux_sym_352 (v x) (Real.exp (-ψ x) • α x)‖ ∂(C.aux_decl_105 W).μ :=
            (integral_const_mul _ _).symm
        _ ≤ _ := integral_mono_of_nonneg (Eventually.of_forall fun x => by positivity) hmi
            (h_step_14983.fld_2129.mono aux_sym_2202)
    rw [integral_add, integral_add, integral_add, integral_const_mul, integral_const_mul,
      integral_const_mul, integral_const_mul, integral_add h_step_27603 h_step_22350, ← h_step_2475] at hmono
    any_goals first
      | exact ((h_step_5656.const_mul t).add ((h_step_27603.add h_step_22350).const_mul t⁻¹)).add (h_step_12877.const_mul _)
      | exact h_step_1174.const_mul ε
      | exact (h_step_5656.const_mul t).add ((h_step_27603.add h_step_22350).const_mul t⁻¹)
      | exact h_step_12877.const_mul _
      | exact h_step_5656.const_mul t
      | exact (h_step_27603.add h_step_22350).const_mul t⁻¹
    have s1 := mul_le_mul_of_nonneg_left h_step_12658 ht.le
    have s2 := mul_le_mul_of_nonneg_left h_step_51859 (inv_nonneg.2 ht.le)
    have hk : t⁻¹ * ε ^ 2 + ε ≤ ε * (t⁻¹ + 1) := by
      have : ε ^ 2 ≤ ε := by nlinarith
      nlinarith [inv_nonneg.2 ht.le]
    have aux_sym_7098 := mul_le_mul hk (h_step_26521.trans h_step_55045.le) h_step_38293 (by positivity)
    nlinarith
  have aux_sym_4295 : ∀ t : ℝ, 0 < t → 2 * P ≤ t * M + t⁻¹ * aux_sym_1531 := fun t ht =>
    aux_le_lem_3656 (key t ht)
  exact aux_le_lem_4 (norm_nonneg _) aux_sym_7333 h_step_22084 aux_sym_4295

end AuxNs5540

theorem AuxNs5540 : auxDef_12554 := by
  exact AuxNs5540.aux_decl_21

end aux_sym_5167.aux_sym_7962.AuxNs289
