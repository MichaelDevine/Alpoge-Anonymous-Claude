import Proofs.General.AuxLemmas812

open Set Filter Topology Metric Complex

namespace aux_sym_5167.aux_sym_7962.AuxNs896

theorem aux_lem_27882 : complexContinuousDistDef_3 := by
  intro X Z G _ _ _ _ p σ r hP hσ hC
  choose pre hpre using fun x : X => hP.surj x (mem_univ x)
  rcases le_or_gt r 0 with hr | hr
  · refine ⟨fun s => pre (σ s), ?_, fun s => hpre _⟩
    rw [ball_eq_empty.mpr hr, empty_sdiff]
    exact continuousOn_empty _
  set H : Set ℂ := {w | w.re < Real.log r} with hH
  have h_step_38896 : IsOpen H := isOpen_lt continuous_re continuous_const
  have aux_sym_4200 : ∀ w ∈ H, exp w ∈ ball (0 : ℂ) r \ {0} := by
    intro w hw
    refine ⟨?_, exp_ne_zero w⟩
    rw [mem_ball_zero_iff, norm_exp]
    calc Real.exp w.re < Real.exp (Real.log r) := Real.exp_lt_exp.mpr hw
      _ = r := Real.exp_log hr
  have aux_sym_8036 : ∀ s ∈ ball (0 : ℂ) r \ {0}, s ≠ 0 := fun s hs => by simpa using hs.2
  have aux_sym_5417 : ∀ s ∈ ball (0 : ℂ) r \ {0}, log s ∈ H := by
    intro s hs
    have h := hs.1
    rw [mem_ball_zero_iff] at h
    show (log s).re < Real.log r
    rw [log_re]
    exact Real.log_lt_log (norm_pos_iff.mpr (aux_sym_8036 s hs)) h
  have hmem : ((Real.log r - 1 : ℝ) : ℂ) ∈ H := by simp [hH]
  have : ContractibleSpace H := (convex_halfSpace_re_lt (Real.log r)).contractibleSpace ⟨_, hmem⟩
  have : LocallyPathConnectedSpace H := h_step_38896.locallyPathConnectedSpace
  have aux_sym_5928 : IsCoveringMap p := isCoveringMap_iff_isCoveringMapOn_univ.mpr hP.covering
  let f : C(H, X) := ⟨fun w => σ (exp w),
    hσ.comp_continuous (continuous_exp.comp continuous_subtype_val) fun w => aux_sym_4200 w w.2⟩
  obtain ⟨F, ⟨-, hF⟩, -⟩ := aux_sym_5928.existsUnique_continuousMap_lifts f ⟨_, hmem⟩ (pre _) (hpre _)
  have h_step_9403 : ∀ w : H, p (F w) = σ (exp w) := fun w => congr_fun hF w
  have hT : ∀ w ∈ H, w + 2 * Real.pi * I ∈ H := fun w hw => by simpa [hH] using hw
  let T : H → H := fun w => ⟨w + 2 * Real.pi * I, hT w w.2⟩
  have h_step_13241 : Continuous T := (continuous_subtype_val.add continuous_const).subtype_mk _
  have h_step_18917 : ∀ w : H, p (F (T w)) = p (F w) := fun w => by
    rw [h_step_9403, h_step_9403]
    exact congrArg σ (exp_periodic w.1)
  obtain ⟨g, hg, -⟩ := hP.trans (F ⟨_, hmem⟩) (F (T ⟨_, hmem⟩)) (mem_univ _) (h_step_18917 _)
  have hshift : ∀ w, F (T w) = g • F w := by
    have := aux_sym_5928.eq_of_comp_eq (F.continuous.comp h_step_13241) ((hP.cont g).comp F.continuous)
      (funext fun w => by simp only [Function.comp_apply, hP.inv, h_step_18917]) ⟨_, hmem⟩ hg.symm
    exact fun w => congr_fun this w
  obtain ⟨ρ, h_step_11552, h_step_22640, hρr⟩ := (hC.and (Ioo_mem_nhdsGT hr)).exists
  have h_step_25939 : ∀ θ : ℝ, (Real.log ρ : ℂ) + θ * I ∈ H := fun θ => by
    simpa [hH] using Real.log_lt_log h_step_22640 hρr
  let γ : ℝ → Z := fun θ => F ⟨_, h_step_25939 θ⟩
  have h_step_3152 : Continuous γ :=
    F.continuous.comp ((continuous_const.add (continuous_ofReal.mul continuous_const)).subtype_mk _)
  have hg1 : g = 1 := by
    refine h_step_11552 γ h_step_3152.continuousOn (fun θ _ => ?_) g ?_
    · show p (F _) = _
      rw [h_step_9403]
      congr 1
      rw [circleMap, exp_add, ← ofReal_exp, Real.exp_log h_step_22640, zero_add]
    · have : (⟨_, h_step_25939 (2 * Real.pi)⟩ : H) = T ⟨_, h_step_25939 0⟩ := Subtype.ext (by
        simp only [T]
        push_cast
        ring)
      show F _ = g • F _
      rw [this, hshift]
  classical
  let h_step_11980 : ℂ → Z := fun w => if h : w ∈ H then F ⟨w, h⟩ else pre (σ 0)
  have h_step_37017 : ∀ w (h : w ∈ H), h_step_11980 w = F ⟨w, h⟩ := fun w h => dite_eq_left h
  have h_step_46593 : Function.Periodic h_step_11980 (2 * Real.pi * I) := by
    intro w
    by_cases h : w ∈ H
    · rw [h_step_37017 w h, h_step_37017 _ (hT w h)]
      have := hshift ⟨w, h⟩
      rwa [hg1, one_smul] at this
    · have h' : w + 2 * Real.pi * I ∉ H := by simpa [hH] using h
      simp only [h_step_11980, dite_eq_right h, dite_eq_right h']
  have h_step_30408 : ContinuousOn h_step_11980 H := by
    rw [continuousOn_iff_continuous_domRestrict]
    convert F.continuous using 1
    funext w
    exact h_step_37017 w w.2
  let τ : ℂ → Z := fun s => if s ∈ ball (0 : ℂ) r \ {0} then h_step_11980 (log s) else pre (σ s)
  have hτ : ∀ s ∈ ball (0 : ℂ) r \ {0}, τ s = h_step_11980 (log s) := fun s hs => ite_eq_left hs
  have h_step_25503 : ∀ w ∈ H, τ (exp w) = h_step_11980 w := by
    intro w hw
    rw [hτ _ (aux_sym_4200 w hw)]
    obtain ⟨n, hn⟩ := exp_eq_exp_iff_exists_int.mp (exp_log (exp_ne_zero w))
    rw [hn, h_step_46593.int_mul n w]
  refine ⟨τ, ?_, fun s => ?_⟩
  · have hD : IsOpen (ball (0 : ℂ) r \ {0}) := isOpen_ball.sdiff isClosed_singleton
    rw [continuousOn_open_iff hD]
    intro t ht
    have : ball (0 : ℂ) r \ {0} ∩ τ ⁻¹' t = exp '' (H ∩ h_step_11980 ⁻¹' t) := by
      ext s
      constructor
      · rintro ⟨hs, hst⟩
        refine ⟨log s, ⟨aux_sym_5417 s hs, ?_⟩, exp_log (aux_sym_8036 s hs)⟩
        show h_step_11980 (log s) ∈ t
        rw [← hτ s hs]
        exact hst
      · rintro ⟨w, ⟨hw, hwt⟩, rfl⟩
        refine ⟨aux_sym_4200 w hw, ?_⟩
        show τ (exp w) ∈ t
        rw [h_step_25503 w hw]
        exact hwt
    rw [this]
    exact isOpenMap_exp _ ((continuousOn_open_iff h_step_38896).mp h_step_30408 t ht)
  · by_cases hs : s ∈ ball (0 : ℂ) r \ {0}
    · rw [hτ s hs, h_step_37017 _ (aux_sym_5417 s hs), h_step_9403]
      exact congrArg σ (exp_log (aux_sym_8036 s hs))
    · simp only [τ, ite_eq_right hs, hpre]

end aux_sym_5167.aux_sym_7962.AuxNs896
