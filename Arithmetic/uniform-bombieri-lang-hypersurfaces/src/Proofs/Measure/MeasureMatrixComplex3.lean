import Proofs.General.AuxLemmas407

noncomputable section

open MeasureTheory Metric Set Filter Topology Complex
open scoped ContDiff

namespace aux_sym_5167.AuxNs5459.MeasureMatrixNs16
open aux_sym_5167.AuxNs5459
variable {n : ℕ}

private def aux_sym_8047 : AuxStruct22 (n + 1) →L[ℂ] AuxStruct22 n := ContinuousLinearMap.pi fun i => ContinuousLinearMap.proj i.succ

private lemma complex_eq_lem_431 : ⇑(aux_sym_8047 : AuxStruct22 (n + 1) →L[ℂ] AuxStruct22 n) = Fin.tail := rfl

private lemma complex_eq_lem_334 :
    ⇑((aux_sym_8047 : AuxStruct22 (n + 1) →L[ℂ] AuxStruct22 n).restrictScalars ℝ) = Fin.tail := rfl

private lemma aux_lem_2878 {m : ℕ} {k : WithTop ℕ∞} : ContDiff ℝ k (aux_sym_1914 : AuxStruct22 m → ℝ) := by
  unfold aux_sym_1914
  exact ContDiff.sum fun i _ => (contDiff_norm_sq ℝ).comp (contDiff_apply ℝ ℂ i)

private lemma eq_of_complex_lem_858 {E : Type} [NormedAddCommGroup E] [NormedSpace ℂ E] (g : E → ℂ) (y v w : E) :
    aux_sym_1609 g y (v + w) = aux_sym_1609 g y v + aux_sym_1609 g y w := by
  simp only [aux_sym_1609, smul_add, map_add]; ring

private lemma eq_of_complex_lem_1007 {E : Type} [NormedAddCommGroup E] [NormedSpace ℂ E] (g : E → ℂ) (y v : E) (c : ℂ) :
    aux_sym_1609 g y (c • v) = (starRingEnd ℂ) c * aux_sym_1609 g y v := by
  have h1 : c • v = c.re • v + c.im • (I • v) := by
    conv_lhs => rw [← Complex.re_add_im c]
    rw [add_smul, mul_smul, Complex.coe_smul, Complex.coe_smul]
  have h2 : I • c • v = (-c.im) • v + c.re • (I • v) := by
    rw [← mul_smul]
    conv_lhs => rw [← Complex.re_add_im c]
    have : I * (↑c.re + ↑c.im * I) = ((-c.im : ℝ) : ℂ) + (c.re : ℂ) * I := by
      push_cast; ring_nf; rw [Complex.I_sq]; ring
    rw [this, add_smul, mul_smul, Complex.coe_smul, Complex.coe_smul]
  have hc : (starRingEnd ℂ) c = (c.re : ℂ) - (c.im : ℂ) * I := by
    apply Complex.ext <;> simp
  set D := fderiv ℝ g y
  have e1 : D (c • v) = c.re • D v + c.im • D (I • v) := by
    rw [h1, D.map_add, D.map_smul, D.map_smul]
  have e2 : D (I • c • v) = (-c.im) • D v + c.re • D (I • v) := by
    rw [h2, D.map_add, D.map_smul, D.map_smul]
  simp only [aux_sym_1609]
  rw [e1, e2, hc]
  simp only [Complex.real_smul]
  push_cast
  linear_combination (↑c.im * D (I • v) / 2) * Complex.I_sq

private lemma eq_zero_of_complex_lem_93 {E : Type} [NormedAddCommGroup E] [NormedSpace ℂ E] (g : E → ℂ) (y : E) :
    aux_sym_1609 g y 0 = 0 := by
  simp [aux_sym_1609]

private lemma sum_eq_of_complex_lem_60 {m : ℕ} (g : AuxStruct22 m → ℂ) (y v : AuxStruct22 m) :
    aux_sym_1609 g y v = ∑ j, (starRingEnd ℂ) (v j) * aux_sym_1609 g y (aux_decl_1015 j) := by
  have aux_sym_6589 : v = ∑ j, v j • aux_decl_1015 j := by
    ext i; simp [aux_decl_1015, Finset.sum_apply, Pi.single_apply]
  conv_lhs => rw [aux_sym_6589]
  induction (Finset.univ : Finset (Fin m)) using Finset.induction_on with
  | empty => simp [eq_zero_of_complex_lem_93]
  | insert a s ha ih => rw [Finset.sum_insert ha, Finset.sum_insert ha, eq_of_complex_lem_858, eq_of_complex_lem_1007, ih]

private lemma norm_sum_le_lem_9 {m : ℕ} (a b : Fin m → ℂ) :
    ‖∑ j, a j * b j‖ ^ 2 ≤ (∑ j, ‖a j‖ ^ 2) * ∑ j, ‖b j‖ ^ 2 := by
  calc ‖∑ j, a j * b j‖ ^ 2 ≤ (∑ j, ‖a j‖ * ‖b j‖) ^ 2 := by
        gcongr
        exact (norm_sum_le _ _).trans (le_of_eq (by simp))
    _ ≤ _ := Finset.sum_mul_sq_le_sq_mul_sq _ _ _

private lemma norm_le_of_complex_lem_58 {m : ℕ} (g : AuxStruct22 m → ℂ) (y v : AuxStruct22 m) :
    ‖aux_sym_1609 g y v‖ ^ 2 ≤ (aux_sym_1914 fun j => aux_sym_1609 g y (aux_decl_1015 j)) * aux_sym_1914 v := by
  rw [sum_eq_of_complex_lem_60]
  refine (norm_sum_le_lem_9 _ _).trans (le_of_eq ?_)
  simp only [aux_sym_1914, Complex.norm_conj]; ring


private lemma deriv_log_lem_2 (l : ℝ) {x : ℝ} (hx : 0 < 1 + x) :
    HasDerivAt (fun y => l * Real.log (1 + y)) (l * (1 / (1 + x))) x :=
  (((hasDerivAt_id' x).const_add 1).log hx.ne').const_mul l

private lemma deriv_log_eq_lem_3 (l : ℝ) {x : ℝ} (hx : 0 ≤ x) :
    deriv (fun y => l * Real.log (1 + y)) x = l * (1 / (1 + x)) ∧
      deriv (deriv fun y => l * Real.log (1 + y)) x = l * (-1 / (1 + x) ^ 2) := by
  refine ⟨(deriv_log_lem_2 l (by linarith)).deriv, ?_⟩
  have he : (deriv fun y => l * Real.log (1 + y)) =ᶠ[𝓝 x] fun y => l * (1 + y)⁻¹ := by
    filter_upwards [Ioi_mem_nhds (show (-1 : ℝ) < x by linarith)] with y hy
    rw [(deriv_log_lem_2 l (by linarith [mem_Ioi.mp hy])).deriv, one_div]
  rw [he.deriv_eq]
  have h := (((hasDerivAt_id' x).const_add 1).inv (by linarith : (1 : ℝ) + x ≠ 0)).const_mul l
  exact h.deriv

private lemma log_le_lem_362 (hL : matrixComplexAnalyticDef_2) {l : ℝ} (hl : 0 < l) (q v : AuxStruct22 (n + 1)) :
    l * aux_sym_1914 (Fin.tail v) / (1 + aux_sym_1914 (Fin.tail q)) ^ 2 ≤
      aux_sym_3547 (fun q => l * Real.log (1 + aux_sym_1914 (Fin.tail q))) q v := by
  obtain ⟨-, h2, h3, h4⟩ := hL
  have hN : 0 ≤ aux_sym_1914 (Fin.tail q) := Finset.sum_nonneg fun _ _ => by positivity
  have hV : 0 ≤ aux_sym_1914 (Fin.tail v) := Finset.sum_nonneg fun _ _ => by positivity
  have h_step_23340 : ContDiff ℝ 2 (fun q : AuxStruct22 (n + 1) => aux_sym_1914 (Fin.tail q)) :=
    aux_lem_2878.comp (aux_sym_8047.restrictScalars ℝ).contDiff
  have h_step_2902 : aux_sym_3547 (fun q : AuxStruct22 (n + 1) => aux_sym_1914 (Fin.tail q)) q v = aux_sym_1914 (Fin.tail v) := by
    have han : AnalyticAt ℂ (Fin.tail : AuxStruct22 (n + 1) → AuxStruct22 n) q := by
      rw [← complex_eq_lem_431]; exact aux_sym_8047.analyticAt q
    have := h2 (AuxStruct22 (n + 1)) (AuxStruct22 n) aux_sym_1914 Fin.tail q v aux_lem_2878.contDiffAt han
    rw [show (fun q : AuxStruct22 (n + 1) => aux_sym_1914 (Fin.tail q)) = aux_sym_1914 ∘ Fin.tail from rfl, this]
    rw [show fderiv ℂ (Fin.tail : AuxStruct22 (n + 1) → AuxStruct22 n) q = aux_sym_8047 by
      rw [← complex_eq_lem_431]; exact aux_sym_8047.fderiv]
    exact (h4 n _ _).1
  have h_step_25383 : aux_sym_310 (fun z : AuxStruct22 (n + 1) => ((aux_sym_1914 (Fin.tail z) : ℝ) : ℂ)) q v = star (Fin.tail q) ⬝ᵥ Fin.tail v := by
    have hG : DifferentiableAt ℝ (fun z : AuxStruct22 n => (aux_sym_1914 z : ℂ)) (Fin.tail q) :=
      Complex.ofRealCLM.differentiableAt.comp _ (aux_lem_2878 (k := 1)).differentiable_one.differentiableAt
    have hfd := fderiv_comp q hG ((aux_sym_8047.restrictScalars ℝ).differentiableAt)
    rw [show fderiv ℝ (Fin.tail : AuxStruct22 (n + 1) → AuxStruct22 n) q = aux_sym_8047.restrictScalars ℝ by
      rw [← complex_eq_lem_334]; exact (aux_sym_8047.restrictScalars ℝ).fderiv] at hfd
    have := (h4 n (Fin.tail q) (Fin.tail v)).2
    simp only [aux_sym_310] at this ⊢
    erw [hfd]
    exact this
  have h_step_46616 : ContDiffAt ℝ 2 (fun x => l * Real.log (1 + x)) (aux_sym_1914 (Fin.tail q)) :=
    contDiffAt_const.mul ((contDiffAt_const.add contDiffAt_id).log (by positivity))
  have hχ := h3 (AuxStruct22 (n + 1)) (fun x => l * Real.log (1 + x)) (fun q => aux_sym_1914 (Fin.tail q)) q v
    h_step_23340.contDiffAt h_step_46616
  obtain ⟨aux_sym_1538, aux_sym_5488⟩ := deriv_log_eq_lem_3 l hN
  rw [show (fun q : AuxStruct22 (n + 1) => l * Real.log (1 + aux_sym_1914 (Fin.tail q))) =
    (fun x => l * Real.log (1 + x)) ∘ (fun q => aux_sym_1914 (Fin.tail q)) from rfl, hχ, h_step_2902, h_step_25383, aux_sym_1538, aux_sym_5488]
  have hP : ‖star (Fin.tail q) ⬝ᵥ Fin.tail v‖ ^ 2 ≤ aux_sym_1914 (Fin.tail q) * aux_sym_1914 (Fin.tail v) := by
    have := norm_sum_le_lem_9 (fun i => star (Fin.tail q i)) (Fin.tail v)
    simpa [dotProduct, aux_sym_1914, norm_star] using this
  set N := aux_sym_1914 (Fin.tail q)
  set V := aux_sym_1914 (Fin.tail v)
  set P := ‖star (Fin.tail q) ⬝ᵥ Fin.tail v‖ ^ 2
  have key : l * (1 / (1 + N)) * V + l * (-1 / (1 + N) ^ 2) * P - l * V / (1 + N) ^ 2 =
      l * (N * V - P) / (1 + N) ^ 2 := by
    field_simp; ring
  have : 0 ≤ l * (N * V - P) / (1 + N) ^ 2 :=
    div_nonneg (mul_nonneg hl.le (sub_nonneg.2 hP)) (by positivity)
  linarith

private lemma continuous_lem_144 : Continuous (Fin.tail : AuxStruct22 (n + 1) → AuxStruct22 n) := by
  rw [← complex_eq_lem_431]; exact aux_sym_8047.continuous

private lemma eq_of_complex_deriv_lem_9 {g : AuxStruct22 n → ℂ} {q : AuxStruct22 (n + 1)} (hg : DifferentiableAt ℝ g (Fin.tail q))
    (v : AuxStruct22 (n + 1)) : aux_sym_1609 (fun q => g (Fin.tail q)) q v = aux_sym_1609 g (Fin.tail q) (Fin.tail v) := by
  have hfd := fderiv_comp q hg ((aux_sym_8047.restrictScalars ℝ).differentiableAt)
  rw [show fderiv ℝ (Fin.tail : AuxStruct22 (n + 1) → AuxStruct22 n) q = aux_sym_8047.restrictScalars ℝ by
    rw [← complex_eq_lem_334]; exact (aux_sym_8047.restrictScalars ℝ).fderiv] at hfd
  simp only [aux_sym_1609]
  erw [hfd]
  rfl

theorem log_indicator_eq_of_complex_lem (hL : matrixComplexAnalyticDef_2) {Ω : Set (AuxStruct22 (n + 1))} (h_step_54887 : IsOpen Ω) {root : AuxStruct22 (n + 1) → ℂ}
    (aux_sym_5102 : ContinuousOn root Ω) {U : Set (AuxStruct22 n)} (hUo : IsOpen U) {t : AuxStruct22 n → ℂ} (ht : ContinuousOn t U)
    (heq : ∀ q ∈ Ω, Fin.tail q ∈ U → root q = t (Fin.tail q) → ∀ᶠ q' in 𝓝 q, root q' = t (Fin.tail q'))
    {y₀ : AuxStruct22 n} {r : ℝ} (hU : closedBall y₀ r ⊆ U) {g : AuxStruct22 n → ℂ} (hg : auxDef_8083 (ball y₀ r) g) {l : ℝ}
    (hl : 0 < l) :
    AuxNs4074 Ω ({q : AuxStruct22 (n + 1) | Fin.tail q ∈ U ∧ root q = t (Fin.tail q)}.indicator fun q => g (Fin.tail q))
      ({q : AuxStruct22 (n + 1) | Fin.tail q ∈ U ∧ root q = t (Fin.tail q)}.indicator fun q =>
        (1 + aux_sym_1914 (Fin.tail q)) ^ 2 / l * aux_sym_1914 fun j => aux_sym_1609 g (Fin.tail q) (aux_decl_1015 j))
      fun q => l * Real.log (1 + aux_sym_1914 (Fin.tail q)) := by
  have aux_sym_8786 : ContDiff ℝ ∞ g := hg.1
  have aux_sym_1270 : tsupport g ⊆ closedBall y₀ r := hg.2.2.trans ball_subset_closedBall
  have hg0 : ∀ ξ, ξ ∉ closedBall y₀ r → g ξ = 0 := fun ξ hξ =>
    image_eq_zero_of_notMem_tsupport fun h => hξ (aux_sym_1270 h)
  have h_step_21474 : ∀ ξ, ξ ∉ closedBall y₀ r → ∀ v, aux_sym_1609 g ξ v = 0 := by
    intro ξ hξ v
    have : fderiv ℝ g ξ = 0 := by
      by_contra h
      exact hξ (aux_sym_1270 (support_fderiv_subset ℝ h))
    simp [aux_sym_1609, this]
  set S : Set (AuxStruct22 (n + 1)) := {q | Fin.tail q ∈ U ∧ root q = t (Fin.tail q)} with h_step_38171
  set k : AuxStruct22 n → ℝ := fun ξ => (1 + aux_sym_1914 ξ) ^ 2 / l * aux_sym_1914 fun j => aux_sym_1609 g ξ (aux_decl_1015 j) with hk
  have aux_sym_6142 : ∀ ξ, ξ ∉ closedBall y₀ r → k ξ = 0 := by
    intro ξ hξ; simp [hk, h_step_21474 ξ hξ, aux_sym_1914]
  have h_step_1989 : ∀ m : ℕ, Continuous (aux_sym_1914 : AuxStruct22 m → ℝ) := fun m => (aux_lem_2878 (k := 0)).continuous
  have h_step_48542 : Continuous k := by
    have hD : ∀ j, Continuous fun ξ => aux_sym_1609 g ξ (aux_decl_1015 j) := by
      intro j
      have hfc := aux_sym_8786.continuous_fderiv (by simp)
      simp only [aux_sym_1609]
      fun_prop
    have hN : Continuous fun ξ => aux_sym_1914 fun j => aux_sym_1609 g ξ (aux_decl_1015 j) := by
      simp only [aux_sym_1914]; fun_prop
    simp only [hk]
    exact (((continuous_const.add (h_step_1989 n)).pow 2).div_const l).mul hN
  have hloc : ∀ q ∈ Ω,
      ((S.indicator fun q => g (Fin.tail q)) =ᶠ[𝓝 q] (fun q => g (Fin.tail q)) ∧
        (S.indicator fun q => k (Fin.tail q)) =ᶠ[𝓝 q] (fun q => k (Fin.tail q))) ∨
      ((S.indicator fun q => g (Fin.tail q)) =ᶠ[𝓝 q] 0 ∧ (S.indicator fun q => k (Fin.tail q)) =ᶠ[𝓝 q] 0) := by
    intro q hq
    by_cases h_step_32101 : q ∈ S
    · left
      have aux_sym_398 : ∀ᶠ q' in 𝓝 q, q' ∈ S := by
        filter_upwards [heq q hq h_step_32101.1 h_step_32101.2,
          continuous_lem_144.continuousAt.preimage_mem_nhds (hUo.mem_nhds h_step_32101.1)] with q' h1 h2
        exact ⟨h2, h1⟩
      constructor <;> filter_upwards [aux_sym_398] with q' hq' <;> simp [Set.indicator_of_mem hq']
    · right
      by_cases h_step_51167 : Fin.tail q ∈ U
      · have aux_sym_8036 : root q ≠ t (Fin.tail q) := fun h => h_step_32101 ⟨h_step_51167, h⟩
        have hc : ContinuousAt (fun q' => root q' - t (Fin.tail q')) q :=
          (aux_sym_5102.continuousAt (h_step_54887.mem_nhds hq)).sub
            ((ht.continuousAt (hUo.mem_nhds h_step_51167)).comp continuous_lem_144.continuousAt)
        have aux_sym_398 : ∀ᶠ q' in 𝓝 q, q' ∉ S := by
          filter_upwards [hc.eventually_ne (sub_ne_zero.2 aux_sym_8036)] with q' h hS'
          exact h (sub_eq_zero.2 hS'.2)
        constructor <;> filter_upwards [aux_sym_398] with q' hq' <;> simp [Set.indicator_of_notMem hq']
      · have h_step_40234 : Fin.tail q ∉ closedBall y₀ r := fun h => h_step_51167 (hU h)
        have aux_sym_398 : ∀ᶠ q' in 𝓝 q, (Fin.tail q' : AuxStruct22 n) ∉ closedBall y₀ r :=
          continuous_lem_144.continuousAt.preimage_mem_nhds (isClosed_closedBall.isOpen_compl.mem_nhds h_step_40234)
        constructor <;> filter_upwards [aux_sym_398] with q' hq' <;>
          by_cases h : q' ∈ S <;> simp [Set.indicator_of_mem, Set.indicator_of_notMem, h, hg0 _ hq', aux_sym_6142 _ hq']
  have hgt : ContDiff ℝ ∞ fun q : AuxStruct22 (n + 1) => g (Fin.tail q) :=
    aux_sym_8786.comp (aux_sym_8047.restrictScalars ℝ).contDiff
  refine ⟨?_, ?_, ?_, ?_⟩
  · intro q hq
    rcases hloc q hq with ⟨h1, -⟩ | ⟨h1, -⟩
    · exact (hgt.contDiffAt.congr_of_eventuallyEq h1).contDiffWithinAt
    · exact (contDiff_const.contDiffAt.congr_of_eventuallyEq h1).contDiffWithinAt
  · refine ContDiff.contDiffOn ?_
    refine contDiff_const.mul (ContDiff.log (contDiff_const.add
      (aux_lem_2878.comp (aux_sym_8047.restrictScalars ℝ).contDiff)) fun q => ?_)
    have : 0 ≤ aux_sym_1914 (Fin.tail q) := Finset.sum_nonneg fun _ _ => by positivity
    change 1 + aux_sym_1914 (Fin.tail q) ≠ 0
    positivity
  · intro q hq
    rcases hloc q hq with ⟨-, h2⟩ | ⟨-, h2⟩
    · exact ((h_step_48542.comp continuous_lem_144).continuousAt.congr_of_eventuallyEq h2).continuousWithinAt
    · exact (continuous_const.continuousAt.congr_of_eventuallyEq h2).continuousWithinAt
  · intro q hq
    have hN : 0 ≤ aux_sym_1914 (Fin.tail q) := Finset.sum_nonneg fun _ _ => by positivity
    have h_step_36560 : 0 ≤ k (Fin.tail q) := by
      simp only [hk]
      exact mul_nonneg (div_nonneg (by positivity) hl.le) (Finset.sum_nonneg fun _ _ => by positivity)
    refine ⟨Set.indicator_nonneg (fun q' _ => ?_) q, fun v => ⟨?_, ?_⟩⟩
    · have : 0 ≤ aux_sym_1914 (Fin.tail q') := Finset.sum_nonneg fun _ _ => by positivity
      exact mul_nonneg (div_nonneg (by positivity) hl.le) (Finset.sum_nonneg fun _ _ => by positivity)
    · have hV : 0 ≤ aux_sym_1914 (Fin.tail v) := Finset.sum_nonneg fun _ _ => by positivity
      exact le_trans (by positivity) (log_le_lem_362 hL hl q v)
    · rcases hloc q hq with ⟨h1, h2⟩ | ⟨h1, h2⟩
      · have hd : aux_sym_1609 (S.indicator fun q => g (Fin.tail q)) q v = aux_sym_1609 g (Fin.tail q) (Fin.tail v) := by
          rw [← eq_of_complex_deriv_lem_9 (aux_sym_8786.differentiable (by simp)).differentiableAt v]
          simp only [aux_sym_1609, h1.fderiv_eq]
        rw [hd, h2.eq_of_nhds]
        refine (norm_le_of_complex_lem_58 g (Fin.tail q) (Fin.tail v)).trans ?_
        refine le_trans (le_of_eq ?_) (mul_le_mul_of_nonneg_left (log_le_lem_362 hL hl q v) h_step_36560)
        simp only [hk]
        field_simp
      · have hd : aux_sym_1609 (S.indicator fun q => g (Fin.tail q)) q v = 0 := by
          simp only [aux_sym_1609, h1.fderiv_eq]; simp
        rw [hd, h2.eq_of_nhds]
        simp

end aux_sym_5167.AuxNs5459.MeasureMatrixNs16
