import Proofs.General.AuxLemmas649
import Proofs.Measure.MeasureMvpolyMatrixEq13

noncomputable section

open MeasureTheory Metric Set Filter Topology Complex
open aux_sym_5167.AuxNs5459.AuxNs3344.AuxNs3546

namespace aux_sym_5167.AuxNs5459.AuxNs376.AuxNs3344.AuxNs3546.MeasureMvpolyNs4

variable {N n : ℕ}

private theorem norm_le_lem_264 {m : ℕ} (u v : Fin m → ℂ) : ‖u ⬝ᵥ v‖ ≤ m * (‖u‖ * ‖v‖) := by
  unfold dotProduct
  calc ‖∑ i, u i * v i‖ ≤ ∑ i, ‖u i * v i‖ := norm_sum_le _ _
    _ ≤ ∑ _i : Fin m, ‖u‖ * ‖v‖ := Finset.sum_le_sum fun i _ => by
        rw [norm_mul]
        exact mul_le_mul (norm_le_pi_norm u i) (norm_le_pi_norm v i) (norm_nonneg _) (norm_nonneg _)
    _ = m * (‖u‖ * ‖v‖) := by simp

theorem complex_dist_le_lem_5 (C : Pair N n) (T : ℝ) :
    ∃ r₀ > 0, ∀ (X : ℂ → AuxStruct22 N) c L, C.complexDistDef_11 T X c L → ∀ z ∈ closedBall (0 : ℂ) 1, r₀ ≤ ‖X z‖ := by
  set T₁ : ℝ := max T 1 with hT₁
  have h_step_42665 : 0 < T₁ := lt_of_lt_of_le one_pos (le_max_right _ _)
  set e : AuxStruct22 N → AuxStruct22 C.P := fun y a => MvPolynomial.eval y (C.euler a) with he
  have aux_sym_7728 : Continuous e := continuous_pi fun a => MvPolynomial.continuous_eval _
  have he0 : e 0 = 0 := by
    funext a
    show MvPolynomial.eval 0 (C.euler a) = 0
    rw [MvPolynomial.eval_zero, MvPolynomial.constantCoeff_eq]
    exact (C.degrees.2.2 a).coeff_eq_zero (by simp)
  set A : ℝ := (C.P : ℝ) * T₁ + 1 with hA
  have h_step_37854 : 0 < A := by positivity
  obtain ⟨r₀, hr₀, hr⟩ := Metric.continuousAt_iff.1 (aux_sym_7728.continuousAt (x := 0)) (1 / A) (by positivity)
  refine ⟨r₀, hr₀, fun X c L hX z hz => ?_⟩
  by_contra hlt
  push Not at hlt
  have h_step_7548 : ‖e (X z)‖ < 1 / A := by
    have := hr (x := X z) (by rw [dist_zero_right]; exact hlt)
    rwa [he0, dist_zero_right] at this
  have h1 := (hX.1 z hz).2 0 0
  simp only [ite_true] at h1
  have aux_sym_6589 : C.aux_sym_77 (X z) (c z) 0 = e (X z) := by simp [Pair.aux_sym_77, he]
  rw [aux_sym_6589] at h1
  have hL : ‖L z 0‖ ≤ T₁ := ((norm_le_pi_norm (L z) 0).trans (hX.2.2.2.2.1 z hz)).trans (le_max_left _ _)
  have h2 := norm_le_lem_264 (L z 0) (e (X z))
  rw [h1, norm_one] at h2
  have h3 : (C.P : ℝ) * (‖L z 0‖ * ‖e (X z)‖) ≤ C.P * (T₁ * (1 / A)) := by
    gcongr
  have h4 : (C.P : ℝ) * (T₁ * (1 / A)) < 1 := by
    have : (C.P : ℝ) * (T₁ * (1 / A)) = (C.P * T₁) / A := by ring
    rw [this, div_lt_one h_step_37854, hA]; linarith
  linarith

theorem continuous_of_complex_lem_27 (h_step_52494 : sum_aux_7) (C : Pair N n) (δ : ℝ) (φ : AuxStruct22 N → ℝ)
    (hφ : auxDef_262 φ) (S : Set (ℂ × ℂ)) (Y : ℂ → ℂ → AuxStruct22 N) (c : ℂ → Fin n → AuxStruct22 C.R)
    (hY : ContinuousOn (fun p : ℂ × ℂ => Y p.1 p.2) S) (hc : ContinuousOn (fun p : ℂ × ℂ => c p.2) S)
    (hb : ∀ p ∈ S, C.AuxNs146 (Y p.1 p.2) (c p.2)) :
    ContinuousOn (fun p : ℂ × ℂ => C.aux_sym_1459 δ φ (Y p.1 p.2) (c p.2)) S := by
  have aux_sym_1515 : Continuous (fun q : AuxStruct22 N × (Fin n → AuxStruct22 C.R) => C.aux_sym_77 q.1 q.2) := by
    refine continuous_pi fun b => ?_
    refine Fin.cases ?_ (fun j => ?_) b
    · simp only [Pair.aux_sym_77, Fin.cons_zero]
      exact continuous_pi fun a => (MvPolynomial.continuous_eval _).comp continuous_fst
    · show Continuous fun q : AuxStruct22 N × (Fin n → AuxStruct22 C.R) => aux_decl_119 C.value q.1 (q.2 j)
      unfold aux_decl_119
      refine continuous_pi fun l => continuous_finsetSum _ fun i _ => ?_
      have h := MvPolynomial.continuous_eval (C.value i l)
      fun_prop
  intro p hp
  obtain ⟨hy, hli⟩ := hb p hp
  have hy0 : Y p.1 p.2 ≠ 0 := hy.1
  have hg : aux_decl_156 (C.aux_sym_77 (Y p.1 p.2) (c p.2)) ≠ 0 := ((((h_step_52494 C.P (n + 1)).1 _).2.1).2 hli).ne'
  have hn : aux_sym_1914 (Y p.1 p.2) ≠ 0 := by
    intro h0
    apply hy0
    funext i
    have := (Finset.sum_eq_zero_iff_of_nonneg (fun j _ => by positivity)).1 h0 i (Finset.mem_univ i)
    simpa using this
  have hφc : ContinuousAt φ (Y p.1 p.2) :=
    (hφ.1.continuousOn).continuousAt (isOpen_compl_singleton.mem_nhds hy0)
  unfold Pair.aux_sym_1459
  have h_step_28643 : ContinuousOn (fun q : ℂ × ℂ => C.aux_sym_77 (Y q.1 q.2) (c q.2)) S :=
    aux_sym_1515.comp_continuousOn (f := fun q : ℂ × ℂ => (Y q.1 q.2, c q.2)) (hY.prodMk hc)
  have h1 : ContinuousWithinAt (fun q : ℂ × ℂ => aux_decl_156 (C.aux_sym_77 (Y q.1 q.2) (c q.2))) S p :=
    ((MeasureMvpolyNs.continuous_lem_36 (N := C.P) (k := n + 1)).comp_continuousOn h_step_28643) p hp
  have h2 : ContinuousWithinAt (fun q : ℂ × ℂ => aux_sym_1914 (Y q.1 q.2)) S p :=
    MeasureMvpolyNs.continuous_lem_26.continuousAt.comp_continuousWithinAt (hY p hp)
  have h3 : ContinuousWithinAt (fun q : ℂ × ℂ => φ (Y q.1 q.2)) S p :=
    ContinuousAt.comp_continuousWithinAt (g := φ) (f := fun q : ℂ × ℂ => Y q.1 q.2) hφc (hY p hp)
  exact (((h1.log hg).const_mul _).sub ((h2.log hn).const_mul _)).add h3

theorem continuous_of_complex_lem_36 (aux_sym_2575 : aux_decl_748) (C : aux_sym_1527 N n) (δ : ℝ) (φ : AuxStruct22 N → ℝ) (T : ℝ)
    (hφ : auxDef_262 φ) (X : ℂ → AuxStruct22 N) c L (V : ℂ → AuxStruct22 N) (hX : C.complexDistDef_11 T X c L) (hV : integralComplexDerivDef_12 T V) :
    ContinuousOn (fun z => C.aux_sym_198 δ φ (X z) (V z)) (sphere 0 1) := by
  obtain ⟨⟨H, h_step_3871, hH⟩, -⟩ := aux_sym_2575 N n C δ φ hφ
  have h_step_31441 : ∀ z ∈ sphere (0 : ℂ) 1, X z ∈ C.aux_sym_8060 := fun z hz => (hX.1 z (sphere_subset_closedBall hz)).1
  have h_step_18364 : ContinuousOn X (sphere 0 1) := hX.2.1.1.continuousOn.mono sphere_subset_closedBall
  have hVc : ContinuousOn V (sphere 0 1) := hV.1.continuousOn.mono sphere_subset_closedBall
  have h_step_37984 : ContinuousOn (fun z => H (X z)) (sphere 0 1) := h_step_3871.comp h_step_18364 h_step_31441
  have hq : ContinuousOn (fun z => aux_sym_1413 (Matrix.of (H (X z))) (V z)) (sphere 0 1) :=
    MeasureMvpolyNs.matrix_complex_lem_21.comp_continuousOn (f := fun z => (H (X z), V z)) (h_step_37984.prodMk hVc)
  refine hq.congr fun z hz => ?_
  exact (hH (X z) (h_step_31441 z hz)).2 (V z)

theorem complex_deriv_le_lem_9 (aux_sym_2575 : aux_decl_748) (C : aux_sym_1527 N n) (δ : ℝ) (φ : AuxStruct22 N → ℝ) (ρ T : ℝ)
    (hφ : auxDef_262 φ) (hρ : 0 < ρ) (η : ℝ) (hη : 0 < η) :
    ∃ s₀ > 0, ∀ (X : ℂ → AuxStruct22 N) c L (V : ℂ → AuxStruct22 N) Y, C.complexDistDef_11 T X c L → integralComplexDerivDef_12 T V →
      C.aux_decl_738 ρ T X V Y → ∀ t ∈ ball (0 : ℂ) s₀, ∀ z ∈ sphere (0 : ℂ) 1,
        C.aux_sym_198 δ φ (Y t z) (deriv (fun t' => Y t' z) t) ≤ C.aux_sym_198 δ φ (X z) (V z) + η := by
  obtain ⟨⟨H, h_step_3871, hH⟩, -⟩ := aux_sym_2575 N n C δ φ hφ
  set T₁ : ℝ := max T 1 with hT₁
  have h_step_19271 : 1 ≤ T₁ := le_max_right _ _
  have h_step_42665 : 0 < T₁ := by linarith
  have h_step_13033 : T ≤ T₁ := le_max_left _ _
  obtain ⟨r₀, h_step_52784, hr₀⟩ := complex_dist_le_lem_5 C.toPair T
  set c₀ : ℝ := min (r₀ / 2) T₁ with hc₀
  have h_step_38897 : 0 < c₀ := lt_min (by positivity) h_step_42665
  have h_step_31822 : c₀ ≤ T₁ := min_le_right _ _
  set K : Set (AuxStruct22 N) := {y | (∀ j, MvPolynomial.eval y (C.eqn j) = 0) ∧ c₀ ≤ ‖y‖ ∧ ‖y‖ ≤ 2 * T₁} with hK
  have h_step_28159 : K ⊆ C.aux_sym_8060 := fun y hy => ⟨fun h0 => by
      have := hy.2.1; rw [h0, norm_zero] at this; linarith, hy.1⟩
  have hKc : IsCompact K := by
    apply Metric.isCompact_of_isClosed_isBounded
    · have h_step_26 : K = (⋂ j, {y : AuxStruct22 N | MvPolynomial.eval y (C.eqn j) = 0}) ∩
          ({y | c₀ ≤ ‖y‖} ∩ {y | ‖y‖ ≤ 2 * T₁}) := by
        ext y; simp [hK]
      rw [h_step_26]
      exact (isClosed_iInter fun j => isClosed_eq (MvPolynomial.continuous_eval _) continuous_const).inter
        ((isClosed_le continuous_const continuous_norm).inter (isClosed_le continuous_norm continuous_const))
    · exact (Metric.isBounded_closedBall (x := (0 : AuxStruct22 N)) (r := 2 * T₁)).subset fun y hy => by
        simpa using hy.2.2
  set S := K ×ˢ closedBall (0 : AuxStruct22 N) (T₁ + 1) with hS
  have hSc : IsCompact S := hKc.prod (isCompact_closedBall _ _)
  have h_step_32086 : ContinuousOn (fun p : AuxStruct22 N × AuxStruct22 N => aux_sym_1413 (Matrix.of (H p.1)) p.2) S :=
    MeasureMvpolyNs.matrix_complex_lem_21.comp_continuousOn (f := fun p : AuxStruct22 N × AuxStruct22 N => (H p.1, p.2))
      (((h_step_3871.mono h_step_28159).comp continuousOn_fst fun p hp => hp.1).prodMk continuousOn_snd)
  obtain ⟨δ₀, hδ₀, hU⟩ :=
    Metric.uniformContinuousOn_iff.1 (hSc.uniformContinuousOn_of_continuous h_step_32086) η hη
  set K1 : ℝ := T₁ * (1 + ρ + ρ ^ 2) with h_step_36021
  set K0 : ℝ := T₁ * (1 + ρ) with h_step_27708
  have hK1 : 0 < K1 := by positivity
  have hK0 : 0 < K0 := by positivity
  set m : ℝ := min δ₀ (min c₀ 1) with h_step_23904
  have hm : 0 < m := lt_min hδ₀ (lt_min h_step_38897 one_pos)
  have h_step_39971 : m ≤ δ₀ := min_le_left _ _
  have aux_sym_2239 : m ≤ c₀ := (min_le_right _ _).trans (min_le_left _ _)
  have hm1 : m ≤ 1 := (min_le_right _ _).trans (min_le_right _ _)
  refine ⟨min (ρ / 2) (m / (2 * (K1 + 4 * K0))), lt_min (by positivity) (by positivity), ?_⟩
  intro X c L V Y hX hV hY t ht z hz
  set s₀ := min (ρ / 2) (m / (2 * (K1 + 4 * K0))) with hs₀
  have h_step_54053 : s₀ ≤ ρ / 2 := min_le_left _ _
  have h_step_4903 : s₀ * (2 * (K1 + 4 * K0)) ≤ m := by
    have := min_le_right (ρ / 2) (m / (2 * (K1 + 4 * K0)))
    rwa [le_div_iff₀ (by positivity)] at this
  have h_step_37036 : 0 < s₀ := lt_min (by positivity) (by positivity)
  have ht' : ‖t‖ < s₀ := by simpa using ht
  have h_step_30321 : t ∈ ball (0 : ℂ) ρ := by rw [mem_ball_zero_iff]; linarith
  have aux_sym_10234 : z ∈ closedBall (0 : ℂ) 1 := sphere_subset_closedBall hz
  obtain ⟨h_step_11579, W, R, hW, hR⟩ := hY
  have h_step_48588 : ‖X z‖ ≤ T := hX.2.1.2.1 z aux_sym_10234
  have h_step_2787 : ‖V z‖ ≤ T := hV.2.1 z aux_sym_10234
  have h_step_52757 : ‖W z‖ ≤ T := hW.2.1 z aux_sym_10234
  have h_step_2370 : X z ∈ C.aux_sym_8060 := (hX.1 z aux_sym_10234).1
  have h_step_48024 : Y t z ∈ C.aux_sym_8060 := (h_step_11579 t h_step_30321 z aux_sym_10234).2
  have h_step_25073 : 2 * c₀ ≤ ‖X z‖ := by
    have := hr₀ X c L hX z aux_sym_10234
    have : 2 * c₀ ≤ r₀ := by rw [hc₀]; linarith [min_le_left (r₀ / 2) T₁]
    linarith
  have h_step_41195 : ∀ w ∈ ball (0 : ℂ) ρ, ‖Y w z - X z - w • V z‖ ≤ ‖w‖ ^ 2 * K0 := by
    intro w hw
    obtain ⟨h_step_38055, h_step_35996, -⟩ := hR w hw
    have h_step_10338 : ‖R w z‖ ≤ T := h_step_38055.2.1 z aux_sym_10234
    have h_step_23058 : ‖w‖ < ρ := by simpa using hw
    rw [h_step_35996 z aux_sym_10234]
    have heq : X z + w • V z + w ^ 2 • W z + w ^ 3 • R w z - X z - w • V z = w ^ 2 • W z + w ^ 3 • R w z := by
      abel
    rw [heq]
    calc ‖w ^ 2 • W z + w ^ 3 • R w z‖ ≤ ‖w‖ ^ 2 * T + ‖w‖ ^ 3 * T := by
          refine (norm_add_le _ _).trans (add_le_add ?_ ?_)
          · rw [norm_smul, norm_pow]; exact mul_le_mul_of_nonneg_left h_step_52757 (by positivity)
          · rw [norm_smul, norm_pow]; exact mul_le_mul_of_nonneg_left h_step_10338 (by positivity)
      _ ≤ ‖w‖ ^ 2 * K0 := by
          rw [h_step_27708]
          have h0 : 0 ≤ ‖w‖ := norm_nonneg _
          have h3 : ‖w‖ ^ 3 * T ≤ ‖w‖ ^ 3 * T₁ := mul_le_mul_of_nonneg_left h_step_13033 (by positivity)
          have h4 : ‖w‖ ^ 3 * T₁ ≤ ‖w‖ ^ 2 * (ρ * T₁) := by
            calc ‖w‖ ^ 3 * T₁ = ‖w‖ ^ 2 * (‖w‖ * T₁) := by ring
              _ ≤ ‖w‖ ^ 2 * (ρ * T₁) :=
                mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_right h_step_23058.le h_step_42665.le) (by positivity)
          have h5 : ‖w‖ ^ 2 * T ≤ ‖w‖ ^ 2 * T₁ := mul_le_mul_of_nonneg_left h_step_13033 (by positivity)
          nlinarith [pow_nonneg h0 2]
  have aux_sym_1538 : ‖Y t z - X z‖ ≤ ‖t‖ * K1 := by
    have h1 := h_step_41195 t h_step_30321
    have h2 : ‖t • V z‖ ≤ ‖t‖ * T₁ := by
      rw [norm_smul]; exact mul_le_mul_of_nonneg_left (h_step_2787.trans h_step_13033) (norm_nonneg _)
    have h3 : ‖Y t z - X z‖ ≤ ‖t‖ * T₁ + ‖t‖ ^ 2 * K0 := by
      have : Y t z - X z = (Y t z - X z - t • V z) + t • V z := by abel
      rw [this]; exact (norm_add_le _ _).trans (by linarith)
    have h_step_35496 : ‖t‖ ≤ ρ := by linarith
    refine h3.trans ?_
    rw [h_step_36021, h_step_27708]
    have h0 : 0 ≤ ‖t‖ := norm_nonneg _
    nlinarith [mul_le_mul_of_nonneg_left h_step_35496 (by positivity : (0 : ℝ) ≤ ‖t‖ * T₁ * (1 + ρ))]
  have h_step_53363 : ∀ w ∈ ball (0 : ℂ) ρ, DifferentiableAt ℂ (fun w => Y w z) w := fun w hw =>
    ((h_step_11579 w hw z aux_sym_10234).1.comp (f := fun w : ℂ => (w, z)) (analyticAt_id.prod analyticAt_const)).differentiableAt
  have hderiv : deriv (fun w => Y w z - X z - w • V z) t = deriv (fun w => Y w z) t - V z := by
    have := (((h_step_53363 t h_step_30321).hasDerivAt.sub_const (X z)).sub ((hasDerivAt_id t).smul_const (V z)))
    rw [one_smul] at this
    exact this.deriv
  have aux_sym_5488 : ‖deriv (fun w => Y w z) t - V z‖ ≤ s₀ * (4 * K0) := by
    rw [← hderiv]
    have hdiff : DifferentiableOn ℂ (fun w => Y w z - X z - w • V z) (ball 0 ρ) := fun w hw =>
      (((h_step_53363 w hw).sub_const (X z)).sub (differentiableAt_id.smul_const (V z))).differentiableWithinAt
    have hsub : closedBall t s₀ ⊆ ball (0 : ℂ) ρ := by
      intro w hw
      rw [mem_closedBall, dist_eq_norm] at hw
      rw [mem_ball_zero_iff]
      have := norm_le_insert' w t
      linarith [norm_sub_norm_le w t]
    have hc := Complex.norm_deriv_le_of_forall_mem_sphere_norm_le h_step_37036 (hdiff.diffContOnCl_ball hsub)
      (C := (2 * s₀) ^ 2 * K0) (fun w hw => by
        have hwb := hsub (sphere_subset_closedBall hw)
        refine (h_step_41195 w hwb).trans (mul_le_mul_of_nonneg_right ?_ hK0.le)
        rw [mem_sphere, dist_eq_norm] at hw
        have : ‖w‖ ≤ 2 * s₀ := by linarith [norm_le_insert' w t, norm_sub_norm_le w t]
        exact pow_le_pow_left₀ (norm_nonneg _) this 2)
    refine hc.trans (le_of_eq ?_)
    field_simp
    ring
  have h_step_18593 : s₀ * K1 ≤ m / 2 := by nlinarith
  have h_step_54877 : s₀ * (4 * K0) ≤ m / 2 := by nlinarith
  have h_step_23219 : ‖t‖ * K1 ≤ m / 2 := (mul_le_mul_of_nonneg_right ht'.le hK1.le).trans h_step_18593
  have h_step_35617 : (Y t z, deriv (fun w => Y w z) t) ∈ S := by
    refine ⟨⟨h_step_48024.2, ?_, ?_⟩, ?_⟩
    · have := norm_sub_norm_le (X z) (Y t z)
      rw [norm_sub_rev] at this
      linarith
    · have := norm_le_insert' (Y t z) (X z)
      linarith
    · rw [mem_closedBall, dist_zero_right]
      have := norm_le_insert' (deriv (fun w => Y w z) t) (V z)
      linarith
  have h_step_8116 : (X z, V z) ∈ S := by
    refine ⟨⟨h_step_2370.2, ?_, ?_⟩, ?_⟩
    · linarith
    · linarith
    · rw [mem_closedBall, dist_zero_right]; linarith
  have hdist : dist (Y t z, deriv (fun w => Y w z) t) (X z, V z) < δ₀ := by
    rw [Prod.dist_eq, dist_eq_norm, dist_eq_norm]
    exact max_lt (by linarith) (by linarith)
  have hlt := hU _ h_step_35617 _ h_step_8116 hdist
  rw [Real.dist_eq] at hlt
  rw [(hH (Y t z) h_step_48024).2, (hH (X z) h_step_2370).2]
  linarith [le_abs_self (aux_sym_1413 (Matrix.of (H (Y t z))) (deriv (fun w => Y w z) t) - aux_sym_1413 (Matrix.of (H (X z))) (V z))]


end aux_sym_5167.AuxNs5459.AuxNs376.AuxNs3344.AuxNs3546.MeasureMvpolyNs4
