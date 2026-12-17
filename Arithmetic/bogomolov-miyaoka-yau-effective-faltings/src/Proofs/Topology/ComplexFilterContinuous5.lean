import Proofs.General.AuxLemmas957

noncomputable section

open Set Filter Topology Complex

namespace aux_sym_5167.aux_sym_7962.AuxNs5779

theorem aux_lem_27426 : auxDef_5973 := by
  intro h_step_3483 h_step_50921 h_step_18817 h_step_32179 h_step_28899 h_step_49269 h_step_28854 h_step_5373 k d Q A Ω v hR u₀ h_step_22970
  obtain ⟨η, L, a, β, h_step_26491⟩ := h_step_49269 k (d + 2) u₀ Q.pos
  obtain ⟨-, O', h_step_27837, hcols⟩ := h_step_28854 k d Q _ L a β h_step_26491
  have aux_sym_9897 : Continuous fun w : ℂ × AuxNs1909 k (d + 2) => AuxNs1909.aux_sym_226 w.1 w.2 :=
    continuous_iff_continuousAt.2 fun w => ((h_step_18817 k (d + 2)).1 w (mem_univ _)).continuousAt
  have h_step_18868 : exp (η * I) ≠ 0 := exp_ne_zero _
  have hnorm : (AuxNs1909.aux_sym_226 (exp (η * I)) u₀).AuxNs285 :=
    (((h_step_18817 k (d + 2)).2 u₀ _).2.2.2.1 h_step_18868).2.1.2 h_step_22970
  refine ⟨(fun u => AuxNs1909.aux_sym_226 (exp (η * I)) u) ⁻¹' O', ?_, ?_⟩
  · exact ((aux_sym_9897.comp (Continuous.prodMk continuous_const continuous_id)).continuousAt).preimage_mem_nhds h_step_27837
  intro x g hx0 h_step_30374 h_step_7790
  obtain ⟨γ, hγ, hπ, h_step_49831⟩ := h_step_7790
  have h_step_38609 : Continuous A.π :=
    continuous_iff_continuousAt.2 fun z => A.principal.covering.continuousAt (mem_univ _)
  have hxc : Continuous x := by
    have : x = A.π ∘ γ := funext fun θ => (hπ θ).symm
    rw [this]; exact h_step_38609.comp hγ
  have hx2 : x (2 * Real.pi) = x 0 := by rw [← hπ, ← hπ, h_step_49831, A.principal.inv]
  let H : ℝ × ℝ → aux_sym_8606 k (d + 2) := fun p =>
    ⟨AuxNs1909.aux_sym_226 (exp (η * p.2 * I)) (x p.1).1,
      (((h_step_18817 k (d + 2)).2 (x p.1).1 _).2.2.2.1 (exp_ne_zero _)).2.2.2 (x p.1).2⟩
  have h_step_3871 : Continuous H := by
    refine Continuous.subtype_mk (aux_sym_9897.comp (Continuous.prodMk ?_ ?_)) _
    · exact Complex.continuous_exp.comp (((continuous_const.mul
        (Complex.continuous_ofReal.comp continuous_snd))).mul continuous_const)
    · exact continuous_subtype_val.comp (hxc.comp continuous_fst)
  have h_step_8519 : (fun θ => H (θ, 0)) = x := by
    funext θ
    apply Subtype.ext
    simp only [H, Complex.ofReal_zero, mul_zero, zero_mul, Complex.exp_zero]
    exact ((h_step_18817 k (d + 2)).2 (x θ).1 1).1
  have h_step_2734 : ∀ t, H (2 * Real.pi, t) = H (0, t) := by
    intro t; simp only [H, hx2]
  let x' : ℝ → aux_sym_8606 k (d + 2) := fun θ => H (θ, 1)
  have h_step_26958 : Continuous x' := h_step_3871.comp (Continuous.prodMk continuous_id continuous_const)
  have h_step_43394 : ∀ θ, (x' θ).1 = AuxNs1909.aux_sym_226 (exp (η * I)) (x θ).1 := by
    intro θ; simp only [x', H, Complex.ofReal_one, mul_one]
  have h_step_40276 : continuousDef A x' g :=
    (h_step_32179 (aux_sym_8606 k (d + 2)) A g).2 H h_step_3871 h_step_2734 (h_step_8519 ▸ ⟨γ, hγ, hπ, h_step_49831⟩)
  have h_step_13186 : x' 0 ∈ Ω := by
    have hc : Continuous fun t : ℝ => H (0, t) := h_step_3871.comp (Continuous.prodMk continuous_const continuous_id)
    rcases isClopen_iff.1 (hR.1.preimage hc) with h | h
    · have : (0 : ℝ) ∈ (fun t : ℝ => H (0, t)) ⁻¹' Ω := by
        show H (0, 0) ∈ Ω
        rw [show H (0, 0) = x 0 from congrFun h_step_8519 0]; exact hx0
      rw [h] at this; exact this.elim
    · show H (0, 1) ∈ Ω
      have : (1 : ℝ) ∈ (fun t : ℝ => H (0, t)) ⁻¹' Ω := by rw [h]; exact mem_univ _
      exact this
  have hmem : ∀ θ, (x' θ).1 ∈ O' := fun θ => by rw [h_step_43394]; exact h_step_30374 θ
  have h_step_55321 : Continuous fun θ => (x' θ).aux_decl_326 :=
    Continuous.subtype_mk (continuous_snd.comp (continuous_subtype_val.comp h_step_26958)) _
  obtain ⟨φ, hφ⟩ := ((h_step_50921 _ _ Q.R.K Q.R.cocycle).1 _ h_step_55321).1.exists
  rw [(hR.2 x' φ g h_step_26958 h_step_13186 hφ h_step_40276).1]
  obtain ⟨col, h_step_548, h_step_12352⟩ := hcols (x' 0) (hmem 0)
  have hfix := h_step_5373 k (d + 2) Q.R x' L a col φ h_step_26491.1 h_step_26958
    (fun θ => ⟨_, ((hcols (x' θ) (hmem θ)).choose_spec).1⟩) h_step_548 hφ
  have h_step_49203 : AuxNs102.aux_sym_9908 φ (Q.ε (x' 0)) (Q.ε (x' 0)) := by
    have h := (h_step_28899 k d Q).2 x' φ h_step_26958 hφ
    have h2 : x' (2 * Real.pi) = x' 0 := h_step_2734 1
    rwa [h2] at h
  refine h_step_3483.flat d (Fin k) (Q.ε (x' 0)) φ col h_step_49203 fun i => ⟨(hfix (col i)).2, ?_⟩
  exact (h_step_12352 (col i) ((h_step_548.2 i).1)).2.2.1 (hnorm (β (col i)))

end aux_sym_5167.aux_sym_7962.AuxNs5779
