import Proofs.General.AuxDefs29

noncomputable section

open Set Filter Topology Complex

namespace aux_sym_5167.aux_sym_7962.AuxNs3697.aux_sym_6449
open AuxNs102 AuxNs5779

theorem aux_lem_17563 : auxDef_4376 := by
  intro aux_sym_3265 h_step_18817 h_step_49827 h_step_23589 h_step_49269 h_step_3204 h_step_55853 h_step_23609 k d n Q A Ω v hR u₀ h_step_22970
  obtain ⟨η, L, a, β, h_step_26491⟩ := h_step_49269 k (d + 2) n u₀ Q.pos
  obtain ⟨O₁, h_step_26234, hcols⟩ := h_step_55853 k d n Q _ L a β h_step_26491
  obtain ⟨O₂, h_step_28282, hclosed⟩ := h_step_23609 k d n Q _ L a β h_step_26491
  have aux_sym_9897 : Continuous fun w : ℂ × AuxNs3673 k (d + 2) n => w.2.aux_sym_226 w.1 :=
    continuousOn_univ.1 (h_step_18817 k (d + 2) n).1.continuousOn
  have h_step_18868 : exp (η * I) ≠ 0 := exp_ne_zero _
  have hnorm : (u₀.aux_sym_226 (exp (η * I))).AuxNs285 :=
    (((h_step_18817 k (d + 2) n).2 u₀ _).2.2.1 h_step_18868).1.2 h_step_22970
  refine ⟨(fun u : AuxNs3673 k (d + 2) n => u.aux_sym_226 (exp (η * I))) ⁻¹' (O₁ ∩ O₂), ?_, ?_⟩
  · exact ((aux_sym_9897.comp (Continuous.prodMk continuous_const continuous_id)).continuousAt).preimage_mem_nhds
      (inter_mem h_step_26234 h_step_28282)
  intro x g hx0 h_step_30374 h_step_7790
  obtain ⟨γ, hγ, hπ, h_step_49831⟩ := h_step_7790
  have h_step_38609 : Continuous A.π :=
    continuous_iff_continuousAt.2 fun z => A.principal.covering.continuousAt (mem_univ _)
  have hxc : Continuous x := by
    have : x = A.π ∘ γ := funext fun θ => (hπ θ).symm
    rw [this]; exact h_step_38609.comp hγ
  have hx2 : x (2 * Real.pi) = x 0 := by rw [← hπ, ← hπ, h_step_49831, A.principal.inv]
  let H : ℝ × ℝ → AuxNs3805 k (d + 2) n := fun p =>
    ⟨(x p.1).1.aux_sym_226 (exp (η * p.2 * I)),
      (((h_step_18817 k (d + 2) n).2 (x p.1).1 _).2.2.1 (exp_ne_zero _)).2.1.2 (x p.1).2⟩
  have h_step_3871 : Continuous H := by
    refine Continuous.subtype_mk (aux_sym_9897.comp (Continuous.prodMk ?_ ?_)) _
    · exact Complex.continuous_exp.comp (((continuous_const.mul
        (Complex.continuous_ofReal.comp continuous_snd))).mul continuous_const)
    · exact continuous_subtype_val.comp (hxc.comp continuous_fst)
  have h_step_8519 : (fun θ => H (θ, 0)) = x := by
    funext θ
    apply Subtype.ext
    simp only [H, Complex.ofReal_zero, mul_zero, zero_mul, Complex.exp_zero]
    exact ((h_step_18817 k (d + 2) n).2 (x θ).1 1).1
  have h_step_2734 : ∀ t, H (2 * Real.pi, t) = H (0, t) := by
    intro t; simp only [H, hx2]
  let x' : ℝ → AuxNs3805 k (d + 2) n := fun θ => H (θ, 1)
  have h_step_26958 : Continuous x' := h_step_3871.comp (Continuous.prodMk continuous_id continuous_const)
  have h_step_43394 : ∀ θ, (x' θ).1 = (x θ).1.aux_sym_226 (exp (η * I)) := by
    intro θ; simp only [x', H, Complex.ofReal_one, mul_one]
  have h_step_40276 : continuousDef A x' g :=
    (aux_sym_3265.aux_sym_1261 (AuxNs3805 k (d + 2) n) A g).2 H h_step_3871 h_step_2734 (h_step_8519 ▸ ⟨γ, hγ, hπ, h_step_49831⟩)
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
  have hmem : ∀ θ, (x' θ).1 ∈ O₁ ∩ O₂ := fun θ => by rw [h_step_43394]; exact h_step_30374 θ
  have h_step_50988 : Continuous (Q.all ∘ x') := (h_step_49827 k d n Q).1.comp h_step_26958
  obtain ⟨φ, hφ⟩ := ((aux_sym_3265.aux_sym_6177 _ _ Q.R'.K Q.R'.cocycle).1 _ h_step_50988).1.exists
  rw [(hR.2 x' φ g h_step_26958 h_step_13186 hφ h_step_40276).1]
  obtain ⟨col, h_step_548⟩ := (hcols (x' 0) (hmem 0).1).1
  have hfix := h_step_3204 _ Q.R' (Q.all ∘ x') L a col φ h_step_26491.1.1 h_step_50988
    (fun θ => (hcols (x' θ) (hmem θ).1).1) h_step_548 hφ
  have h_step_49203 : aux_sym_9908 φ (Q.ε' (x' 0)) (Q.ε' (x' 0)) := by
    have h := (h_step_23589 k d n Q).2 x' φ h_step_26958 hφ
    have h2 : x' (2 * Real.pi) = x' 0 := h_step_2734 1
    rwa [h2] at h
  exact aux_sym_3265.aux_sym_3050.flat (d + n) (Fin k) (Q.ε' (x' 0)) φ col h_step_49203 fun i =>
    ⟨(hfix (col i)).2, fun w => (hclosed (x' 0) (hmem 0).2 col h_step_548).1 hnorm i w⟩

end aux_sym_5167.aux_sym_7962.AuxNs3697.aux_sym_6449
