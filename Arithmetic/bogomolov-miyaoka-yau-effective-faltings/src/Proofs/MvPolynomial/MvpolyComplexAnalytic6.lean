import Proofs.General.AuxDefs27

noncomputable section

namespace aux_sym_5167.aux_sym_7962.AuxNs289

open AuxNs5459 (matrixComplexAnalyticDef_2 AuxNs2591 integralComplexNormDef measureIntegralComplexDef_2)

namespace AuxNs4782

open AuxNs5459 (AuxStruct22 aux_sym_1914 aux_sym_3547 aux_sym_310 compactDef_5)
open Filter Topology Metric
open scoped ContDiff

theorem aux_lem_2878 {ι : Type} [Fintype ι] {r : ℕ∞ω} : ContDiff ℝ r (aux_sym_1914 : (ι → ℂ) → ℝ) := by
  show ContDiff ℝ r (fun v : ι → ℂ => ∑ i, ‖v i‖ ^ 2)
  exact ContDiff.sum fun i _ => (contDiff_norm_sq ℂ).comp (contDiff_apply ℝ ℂ i)

theorem aux_sym_6697 {ι : Type} [Fintype ι] (v : ι → ℂ) : 0 ≤ aux_sym_1914 v :=
  Finset.sum_nonneg fun _ _ => sq_nonneg _

theorem aux_eq_lem_15540 {E : Type} [NormedAddCommGroup E] [NormedSpace ℂ E] {f g : E → ℝ} {y : E}
    (hf : ContDiffAt ℝ 2 f y) (hg : ContDiffAt ℝ 2 g y) (v : E) :
    aux_sym_3547 (f + g) y v = aux_sym_3547 f y v + aux_sym_3547 g y v := by
  have hf1 : DifferentiableAt ℝ (fderiv ℝ f) y :=
    (hf.fderiv_right (m := 1) (by norm_num)).differentiableAt (by norm_num)
  have hg1 : DifferentiableAt ℝ (fderiv ℝ g) y :=
    (hg.fderiv_right (m := 1) (by norm_num)).differentiableAt (by norm_num)
  have aux_sym_398 : fderiv ℝ (f + g) =ᶠ[𝓝 y] fderiv ℝ f + fderiv ℝ g := by
    filter_upwards [hf.eventually (by simp), hg.eventually (by simp)] with z aux_sym_10234 hz2
    exact fderiv_add (aux_sym_10234.differentiableAt (by norm_num)) (hz2.differentiableAt (by norm_num))
  have h2 : fderiv ℝ (fderiv ℝ (f + g)) y = fderiv ℝ (fderiv ℝ f) y + fderiv ℝ (fderiv ℝ g) y := by
    rw [aux_sym_398.fderiv_eq]; exact fderiv_add hf1 hg1
  unfold aux_sym_3547
  rw [h2]
  simp only [FunLike.coe_add, Pi.add_apply]
  ring

theorem deriv_eq_of_complex_analytic_lem_6 (hL : matrixComplexAnalyticDef_2) {m j : ℕ} {H : AuxStruct22 m → AuxStruct22 j} {q : AuxStruct22 m}
    (hH : AnalyticAt ℂ H q)
    (v : AuxStruct22 m) : aux_sym_3547 (aux_sym_1914 ∘ H) q v = aux_sym_1914 (fderiv ℂ H q v) := by
  rw [hL.2.1 (AuxStruct22 m) (AuxStruct22 j) aux_sym_1914 H q v aux_lem_2878.contDiffAt hH]
  exact (hL.2.2.2 j (H q) (fderiv ℂ H q v)).1

theorem deriv_eq_lem_9 {y : ℝ} (hy : y < 1) :
    deriv (fun x : ℝ => (1 - x)⁻¹) y = ((1 - y) ^ 2)⁻¹ := by
  have aux_sym_8036 : (1 : ℝ) - y ≠ 0 := by linarith
  have h := ((hasDerivAt_id y).const_sub 1).inv aux_sym_8036
  rw [show (fun x : ℝ => (1 - x)⁻¹) = (fun x => 1 - id x)⁻¹ from rfl, h.deriv]
  simp

theorem deriv_le_lem_7 {y : ℝ} (hy : y < 1) :
    0 ≤ deriv (deriv fun x : ℝ => (1 - x)⁻¹) y := by
  have aux_sym_398 : deriv (fun x : ℝ => (1 - x)⁻¹) =ᶠ[𝓝 y] fun x => ((1 - x) ^ 2)⁻¹ := by
    filter_upwards [Iio_mem_nhds hy] with x hx using deriv_eq_lem_9 hx
  have aux_sym_8036 : ((1 : ℝ) - y) ^ 2 ≠ 0 := pow_ne_zero _ (by linarith)
  have h := (((hasDerivAt_id y).const_sub 1).pow 2).inv aux_sym_8036
  rw [aux_sym_398.deriv_eq, show (fun x : ℝ => ((1 - x) ^ 2)⁻¹) = ((fun x => 1 - id x) ^ 2)⁻¹ from rfl,
    h.deriv]
  have hpos : 0 < 1 - y := by linarith
  simp only [id]
  apply div_nonneg _ (by positivity)
  norm_num
  nlinarith [hpos]

theorem ne_zero_of_complex_analytic_lem_2 (hL : matrixComplexAnalyticDef_2) {m k : ℕ} {g : AuxStruct22 m → ℂ}
    {F : AuxStruct22 m → AuxStruct22 k}
    (hg : Continuous g) (hgA : ∀ q, g q ≠ 0 → AnalyticAt ℂ g q)
    (h_step_44322 : ∀ q, g q ≠ 0 → AnalyticAt ℂ F q) :
    compactDef_5 {q | g q ≠ 0 ∧ aux_sym_1914 (F q) < 1} := by
  set Ω := {q | g q ≠ 0 ∧ aux_sym_1914 (F q) < 1} with h_step_54887
  set G : AuxStruct22 m → AuxStruct22 (m + 1) := fun q => Fin.cons (g q)⁻¹ q with hG
  set χ : ℝ → ℝ := fun x => (1 - x)⁻¹ with hχ
  have h_step_5078 : ∀ q, g q ≠ 0 → AnalyticAt ℂ G q := by
    intro q hq
    refine analyticAt_pi_iff.mpr fun i => ?_
    refine Fin.cases ?_ (fun i => ?_) i
    · simp only [Fin.cons_zero]
      exact (hgA q hq).inv hq
    · simp only [Fin.cons_succ]
      exact (ContinuousLinearMap.proj (R := ℂ) (φ := fun _ : Fin m => ℂ) i).analyticAt q
  have h_step_16723 : ∀ x : ℝ, x < 1 → ContDiffAt ℝ ∞ χ x := fun x hx =>
    (contDiffAt_const.sub contDiffAt_id).inv (by simp only [id]; linarith)
  have h_step_22317 : ∀ q, g q ≠ 0 → ContDiffAt ℝ ∞ (aux_sym_1914 ∘ G) q := fun q hq =>
    aux_lem_2878.contDiffAt.comp q (((h_step_5078 q hq).contDiffAt).restrict_scalars ℝ)
  have h_step_27243 : ∀ q, g q ≠ 0 → ContDiffAt ℝ ∞ (aux_sym_1914 ∘ F) q := fun q hq =>
    aux_lem_2878.contDiffAt.comp q (((h_step_44322 q hq).contDiffAt).restrict_scalars ℝ)
  have hρ : ∀ q ∈ Ω, ContDiffAt ℝ ∞ (aux_sym_1914 ∘ G + χ ∘ (aux_sym_1914 ∘ F)) q := fun q hq =>
    (h_step_22317 q hq.1).add ((h_step_16723 _ hq.2).comp q (h_step_27243 q hq.1))
  have h_step_28414 : ∀ x : ℝ, x < 1 → 0 < χ x := fun x hx => inv_pos.mpr (by linarith)
  have h_step_44325 : ∀ q, aux_sym_1914 (G q) = ‖(g q)⁻¹‖ ^ 2 + aux_sym_1914 q := fun q => by
    simp only [hG, aux_sym_1914, Fin.sum_univ_succ, Fin.cons_zero, Fin.cons_succ]
  have hFc : ∀ q, g q ≠ 0 → ContinuousAt (fun z => aux_sym_1914 (F z)) q := fun q hq =>
    (aux_lem_2878 (r := 0)).continuous.continuousAt.comp (h_step_44322 q hq).continuousAt
  have hopen : IsOpen Ω := by
    refine isOpen_iff_mem_nhds.mpr fun q hq => ?_
    have h1 : ∀ᶠ z in 𝓝 q, g z ≠ 0 := hg.continuousAt.eventually_ne hq.1
    have h2 : ∀ᶠ z in 𝓝 q, aux_sym_1914 (F z) < 1 := (hFc q hq.1).eventually_lt continuousAt_const hq.2
    filter_upwards [h1, h2] with z aux_sym_10234 hz2
    exact ⟨aux_sym_10234, hz2⟩
  refine ⟨hopen, aux_sym_1914 ∘ G + χ ∘ (aux_sym_1914 ∘ F), fun q hq => (hρ q hq).contDiffWithinAt, ?_, ?_⟩
  · intro q hq v
    have h_step_762 : (2 : ℕ∞ω) ≤ ∞ := by
      simp
    have aux_sym_514 : ContDiffAt ℝ 2 (χ ∘ (aux_sym_1914 ∘ F)) q :=
      ((h_step_16723 _ hq.2).comp q (h_step_27243 q hq.1)).of_le h_step_762
    rw [aux_eq_lem_15540 ((h_step_22317 q hq.1).of_le h_step_762) aux_sym_514,
      deriv_eq_of_complex_analytic_lem_6 hL (h_step_5078 q hq.1),
      hL.2.2.1 (AuxStruct22 m) χ (aux_sym_1914 ∘ F) q v ((h_step_27243 q hq.1).of_le h_step_762)
        ((h_step_16723 _ hq.2).of_le h_step_762),
      deriv_eq_of_complex_analytic_lem_6 hL (h_step_44322 q hq.1)]
    have aux_sym_1538 : 0 ≤ deriv χ ((aux_sym_1914 ∘ F) q) := by
      rw [Function.comp_apply, hχ, deriv_eq_lem_9 hq.2]; positivity
    have aux_sym_5488 := deriv_le_lem_7 hq.2
    have := aux_sym_6697 (fderiv ℂ G q v)
    have := aux_sym_6697 (fderiv ℂ F q v)
    have : 0 ≤ deriv χ ((aux_sym_1914 ∘ F) q) * aux_sym_1914 (fderiv ℂ F q v) := mul_nonneg aux_sym_1538 (aux_sym_6697 _)
    have h_step_54728 : 0 ≤ deriv (deriv χ) ((aux_sym_1914 ∘ F) q) := by
      rw [Function.comp_apply, hχ]; exact aux_sym_5488
    exact add_nonneg (aux_sym_6697 _)
      (add_nonneg (mul_nonneg aux_sym_1538 (aux_sym_6697 _)) (mul_nonneg h_step_54728 (sq_nonneg _)))
  · intro c
    have h_step_34892 : ∀ y ∈ Ω, (aux_sym_1914 ∘ G + χ ∘ (aux_sym_1914 ∘ F)) y ≤ c →
        aux_sym_1914 y ≤ c ∧ 1 ≤ c * ‖g y‖ ^ 2 ∧ c * aux_sym_1914 (F y) ≤ c - 1 := by
      intro y hy h_step_2562
      simp only [Pi.add_apply, Function.comp_apply, h_step_44325] at h_step_2562
      have hx0 := aux_sym_6697 (F y)
      have h1x : 0 < 1 - aux_sym_1914 (F y) := by linarith [hy.2]
      have h_step_12398 : χ (aux_sym_1914 (F y)) * (1 - aux_sym_1914 (F y)) = 1 := by
        simp only [hχ]; exact inv_mul_cancel₀ h1x.ne'
      have h_step_30991 := h_step_28414 _ hy.2
      have h_step_25605 : 0 < ‖g y‖ ^ 2 := by have := norm_pos_iff.mpr hy.1; positivity
      have h_step_30961 : ‖(g y)⁻¹‖ ^ 2 * ‖g y‖ ^ 2 = 1 := by
        rw [norm_inv, inv_pow]; exact inv_mul_cancel₀ h_step_25605.ne'
      have h_step_52608 : 0 ≤ ‖(g y)⁻¹‖ ^ 2 := by positivity
      have hy0 := aux_sym_6697 y
      refine ⟨by linarith, ?_, ?_⟩
      · nlinarith
      · nlinarith
    by_cases hc : c < 1
    · convert isCompact_empty
      ext y
      simp only [Set.mem_ofPred_eq, Set.mem_empty_iff_false, iff_false, not_and, not_le]
      intro hy
      by_contra hle
      push Not at hle
      obtain ⟨h1, h2, h3⟩ := h_step_34892 y hy hle
      nlinarith [aux_sym_6697 (F y), aux_sym_6697 y, sq_nonneg ‖g y‖]
    push Not at hc
    set K0 := {q : AuxStruct22 m | aux_sym_1914 q ≤ c ∧ 1 ≤ c * ‖g q‖ ^ 2} with h_step_53510
    have hK0 : IsClosed K0 :=
      (isClosed_le (aux_lem_2878 (r := 0)).continuous continuous_const).inter
        (isClosed_le continuous_const (continuous_const.mul (hg.norm.pow 2)))
    have h_step_14717 : ∀ q ∈ K0, g q ≠ 0 := fun q hq h => by
      have := hq.2
      rw [h, norm_zero] at this
      norm_num at this
    set K := K0 ∩ (fun z => aux_sym_1914 (F z)) ⁻¹' {x | c * x ≤ c - 1} with h_step_23840
    have hK : IsClosed K := ContinuousOn.preimage_isClosed_of_isClosed
      (fun q hq => (hFc q (h_step_14717 q hq)).continuousWithinAt) hK0
      (isClosed_le (continuous_const.mul continuous_id) continuous_const)
    have h_step_5514 : K ⊆ Ω := fun q hq => ⟨h_step_14717 q hq.1, by
      have h := hq.2
      simp only [Set.mem_preimage, Set.mem_ofPred_eq] at h
      nlinarith⟩
    have hS : {y ∈ Ω | (aux_sym_1914 ∘ G + χ ∘ (aux_sym_1914 ∘ F)) y ≤ c} =
        K ∩ (aux_sym_1914 ∘ G + χ ∘ (aux_sym_1914 ∘ F)) ⁻¹' Set.Iic c := by
      ext y
      constructor
      · rintro ⟨hy, h_step_2562⟩
        obtain ⟨h1, h2, h3⟩ := h_step_34892 y hy h_step_2562
        exact ⟨⟨⟨h1, h2⟩, h3⟩, h_step_2562⟩
      · rintro ⟨hy, h_step_2562⟩
        exact ⟨h_step_5514 hy, h_step_2562⟩
    rw [hS]
    have aux_sym_446 : IsClosed (K ∩ (aux_sym_1914 ∘ G + χ ∘ (aux_sym_1914 ∘ F)) ⁻¹' Set.Iic c) :=
      ContinuousOn.preimage_isClosed_of_isClosed
        (fun q hq => (hρ q (h_step_5514 hq)).continuousAt.continuousWithinAt) hK isClosed_Iic
    refine (isCompact_closedBall (0 : AuxStruct22 m) (c + 1)).of_isClosed_subset aux_sym_446 fun y hy => ?_
    rw [mem_closedBall_zero_iff]
    refine (pi_norm_le_iff_of_nonneg (by linarith)).mpr fun i => ?_
    have hyc := hy.1.1.1
    have hi : ‖y i‖ ^ 2 ≤ aux_sym_1914 y :=
      Finset.single_le_sum (f := fun j => ‖y j‖ ^ 2) (fun j _ => sq_nonneg ‖y j‖)
        (Finset.mem_univ i)
    nlinarith [sq_nonneg (‖y i‖ - 1), norm_nonneg (y i)]


theorem aux_eq_lem_2454 {ι : Type} [Fintype ι] (c : ℂ) (v : ι → ℂ) : aux_sym_1914 (c • v) = ‖c‖ ^ 2 * aux_sym_1914 v := by
  simp only [aux_sym_1914, Pi.smul_apply, smul_eq_mul, norm_mul, mul_pow, Finset.mul_sum]

theorem norm_eq_of_complex_lem_30 {m : ℕ} (a : ℂ) (q : AuxStruct22 m) :
    aux_sym_1914 (Fin.cons a q : AuxStruct22 (m + 1)) = ‖a‖ ^ 2 + aux_sym_1914 q := by
  simp only [aux_sym_1914, Fin.sum_univ_succ, Fin.cons_zero, Fin.cons_succ]

def B {m : ℕ} (g : AuxStruct22 m → ℂ) (k : ℕ) : Set (AuxStruct22 m) :=
  {q | g q ≠ 0 ∧ aux_sym_1914 q + ‖(g q)⁻¹‖ ^ 2 < k + 1}

theorem of_complex_analytic_lem_12 (hL : AuxNs5459.matrixComplexAnalyticDef_2) {m : ℕ} {g : AuxStruct22 m → ℂ} (hg : Continuous g)
    (hgA : ∀ q, g q ≠ 0 → AnalyticAt ℂ g q) (k : ℕ) : compactDef_5 (B g k) := by
  set c : ℂ := Complex.ofReal (Real.sqrt ((k : ℝ) + 1))⁻¹ with hc
  set F : AuxStruct22 m → AuxStruct22 (m + 1) := fun q => c • (Fin.cons (g q)⁻¹ q : AuxStruct22 (m + 1)) with hF
  have h_step_44322 : ∀ q, g q ≠ 0 → AnalyticAt ℂ F q := by
    intro q hq
    have hG : AnalyticAt ℂ (fun q => (Fin.cons (g q)⁻¹ q : AuxStruct22 (m + 1))) q := by
      refine analyticAt_pi_iff.mpr fun i => ?_
      refine Fin.cases ?_ (fun i => ?_) i
      · simp only [Fin.cons_zero]
        exact (hgA q hq).inv hq
      · simp only [Fin.cons_succ]
        exact (ContinuousLinearMap.proj (R := ℂ) (φ := fun _ : Fin m => ℂ) i).analyticAt q
    exact hG.const_smul (c := c)
  have hk : (0 : ℝ) < (k : ℝ) + 1 := by positivity
  have aux_sym_514 : ‖c‖ ^ 2 = ((k : ℝ) + 1)⁻¹ := by
    rw [hc, Complex.norm_real, Real.norm_eq_abs, sq_abs, inv_pow, Real.sq_sqrt hk.le]
  have h_step_10179 : B g k = {q | g q ≠ 0 ∧ aux_sym_1914 (F q) < 1} := by
    ext q
    simp only [B, Set.mem_ofPred_eq, hF, aux_eq_lem_2454, norm_eq_of_complex_lem_30, aux_sym_514]
    refine and_congr_right fun _ => ?_
    rw [inv_mul_lt_iff₀ hk, mul_one, add_comm (aux_sym_1914 q)]
  rw [h_step_10179]
  exact ne_zero_of_complex_analytic_lem_2 hL hg hgA h_step_44322

theorem compact_ne_zero_of_complex_continuous_lem {m : ℕ} {g : AuxStruct22 m → ℂ} (hg : Continuous g) (k : ℕ) :
    IsCompact (closure (B g k)) ∧ closure (B g k) ⊆ {q | g q ≠ 0} := by
  set c : ℝ := (k : ℝ) + 1 with hc
  have hk : (0 : ℝ) < c := by positivity
  set K := {q : AuxStruct22 m | aux_sym_1914 q ≤ c ∧ 1 ≤ c * ‖g q‖ ^ 2} with h_step_23840
  have hK : IsClosed K :=
    (isClosed_le (aux_lem_2878 (r := 0)).continuous continuous_const).inter
      (isClosed_le continuous_const (continuous_const.mul (hg.norm.pow 2)))
  have hBK : B g k ⊆ K := by
    intro q hq
    obtain ⟨h1, h2⟩ := hq
    have h_step_25605 : 0 < ‖g q‖ ^ 2 := by have := norm_pos_iff.mpr h1; positivity
    have h_step_30961 : ‖(g q)⁻¹‖ ^ 2 * ‖g q‖ ^ 2 = 1 := by
      rw [norm_inv, inv_pow]; exact inv_mul_cancel₀ h_step_25605.ne'
    have h_step_52608 : 0 ≤ ‖(g q)⁻¹‖ ^ 2 := by positivity
    have aux_sym_2439 := aux_sym_6697 q
    refine ⟨by linarith, ?_⟩
    nlinarith
  have aux_sym_446 : closure (B g k) ⊆ K := closure_minimal hBK hK
  refine ⟨(isCompact_closedBall (0 : AuxStruct22 m) (c + 1)).of_isClosed_subset isClosed_closure
    (aux_sym_446.trans fun y hy => ?_), aux_sym_446.trans fun q hq h => ?_⟩
  · rw [mem_closedBall_zero_iff]
    refine (pi_norm_le_iff_of_nonneg (by linarith)).mpr fun i => ?_
    have hyc := hy.1
    have hi : ‖y i‖ ^ 2 ≤ aux_sym_1914 y :=
      Finset.single_le_sum (f := fun j => ‖y j‖ ^ 2) (fun j _ => sq_nonneg ‖y j‖)
        (Finset.mem_univ i)
    nlinarith [sq_nonneg (‖y i‖ - 1), norm_nonneg (y i)]
  · have := hq.2
    rw [h, norm_zero] at this
    norm_num at this

end AuxNs4782

theorem AuxNs4782 : auxDef_13719 := by
  intro aux_sym_6199 n Δ
  have hg : Continuous fun ξ : AuxNs5459.AuxStruct22 n => MvPolynomial.eval ξ Δ :=
    MvPolynomial.continuous_eval Δ
  have hgA : ∀ q : AuxNs5459.AuxStruct22 n, MvPolynomial.eval q Δ ≠ 0 →
      AnalyticAt ℂ (fun ξ : AuxNs5459.AuxStruct22 n => MvPolynomial.eval ξ Δ) q :=
    fun q _ => AnalyticOnNhd.eval_mvPolynomial Δ q (Set.mem_univ q)
  refine ⟨AuxNs4782.B (fun ξ => MvPolynomial.eval ξ Δ), ?_, ?_, fun k =>
    ⟨AuxNs4782.of_complex_analytic_lem_12 aux_sym_6199.aux_sym_3547 hg hgA k, AuxNs4782.compact_ne_zero_of_complex_continuous_lem hg k⟩⟩
  · intro a b hab q hq
    refine ⟨hq.1, lt_of_lt_of_le hq.2 ?_⟩
    have : (a : ℝ) ≤ b := by exact_mod_cast hab
    linarith
  · ext ξ
    simp only [Set.mem_iUnion, Set.mem_ofPred_eq]
    constructor
    · rintro ⟨k, hk⟩
      exact hk.1
    · intro h
      obtain ⟨k, hk⟩ := exists_nat_gt (AuxNs5459.aux_sym_1914 ξ + ‖(MvPolynomial.eval ξ Δ)⁻¹‖ ^ 2)
      exact ⟨k, h, by linarith [AuxNs4782.aux_sym_6697 ξ]⟩

end aux_sym_5167.aux_sym_7962.AuxNs289
