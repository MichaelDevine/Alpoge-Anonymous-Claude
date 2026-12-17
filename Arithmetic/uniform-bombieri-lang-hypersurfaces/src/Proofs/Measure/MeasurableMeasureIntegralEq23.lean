import Proofs.General.AuxDefs27

noncomputable section

namespace aux_sym_5167.aux_sym_7962.AuxNs289

open AuxNs5459 (matrixComplexAnalyticDef_2 AuxNs2591 integralComplexNormDef measureIntegralComplexDef_2)

namespace AuxNs5153

open AuxNs5459 (AuxStruct22 aux_sym_1914)
open MeasureTheory Metric Set
open scoped ENNReal ComplexConjugate

theorem norm_eq_lem_124 {n : ℕ} (z : AuxStruct22 (n + 1)) :
    aux_sym_1914 z = ‖z 0‖ ^ 2 + aux_sym_1914 (Fin.tail z : AuxStruct22 n) := by
  simp [aux_sym_1914, Fin.sum_univ_succ, Fin.tail]

theorem continuous_lem_17 {n : ℕ} (a : AuxStruct22 (n + 1)) : Continuous (aux_sym_3447 a) := by
  unfold aux_sym_3447; fun_prop

theorem complex_analytic_lem_21 {n : ℕ} (a z : AuxStruct22 (n + 1)) : AnalyticAt ℂ (aux_sym_3447 a) z := by
  have hp : ∀ i : Fin (n + 1), AnalyticAt ℂ (fun w : AuxStruct22 (n + 1) => w i) z := fun i =>
    (ContinuousLinearMap.proj (R := ℂ) (φ := fun _ : Fin (n + 1) => ℂ) i).analyticAt z
  have hs : AnalyticAt ℂ (fun w : AuxStruct22 (n + 1) => ∑ i : Fin n, a i.succ * w i.succ) z := by
    have := Finset.analyticAt_sum (𝕜 := ℂ) (c := z) (Finset.univ : Finset (Fin n))
      (f := fun i (w : AuxStruct22 (n + 1)) => a i.succ * w i.succ)
      (fun i _ => analyticAt_const.mul (hp i.succ))
    convert this using 1
    ext w; simp
  exact (hp 0).sub (analyticAt_const.add hs)

theorem norm_le_lem_245 {n : ℕ} (a z : AuxStruct22 (n + 1)) :
    ‖aux_sym_3447 a z‖ ^ 2 ≤ (1 + aux_sym_1914 a) * (1 + aux_sym_1914 z) := by
  rw [norm_eq_lem_124 a, norm_eq_lem_124 z]
  set p := ‖a 0‖
  set q := ‖z 0‖
  set S := ∑ i : Fin n, ‖a i.succ‖ * ‖z i.succ‖
  set A := aux_sym_1914 (Fin.tail a : AuxStruct22 n)
  set Z := aux_sym_1914 (Fin.tail z : AuxStruct22 n)
  have hA : A = ∑ i : Fin n, ‖a i.succ‖ ^ 2 := rfl
  have aux_sym_5944 : Z = ∑ i : Fin n, ‖z i.succ‖ ^ 2 := rfl
  have hT : ‖aux_sym_3447 a z‖ ≤ q + p + S := by
    unfold aux_sym_3447
    calc ‖z 0 - (a 0 + ∑ i : Fin n, a i.succ * z i.succ)‖
        ≤ ‖z 0‖ + ‖a 0 + ∑ i : Fin n, a i.succ * z i.succ‖ := norm_sub_le _ _
      _ ≤ ‖z 0‖ + (‖a 0‖ + ‖∑ i : Fin n, a i.succ * z i.succ‖) := by
          gcongr; exact norm_add_le _ _
      _ ≤ ‖z 0‖ + (‖a 0‖ + ∑ i : Fin n, ‖a i.succ * z i.succ‖) := by
          gcongr; exact norm_sum_le _ _
      _ = q + p + S := by simp [S]; ring
  have hCS : S ^ 2 ≤ A * Z := by
    rw [hA, aux_sym_5944]; exact Finset.sum_mul_sq_le_sq_mul_sq _ _ _
  have h_step_37854 : 0 ≤ A := by rw [hA]; positivity
  have h_step_1054 : 0 ≤ Z := by rw [aux_sym_5944]; positivity
  have hS0 : 0 ≤ S := by positivity
  have hp0 : 0 ≤ p := norm_nonneg _
  have aux_sym_2439 : 0 ≤ q := norm_nonneg _
  set aux_sym_10768 := Real.sqrt A
  set sZ := Real.sqrt Z
  have hsA : aux_sym_10768 ^ 2 = A := Real.sq_sqrt h_step_37854
  have h_step_48637 : sZ ^ 2 = Z := Real.sq_sqrt h_step_1054
  have h_step_6677 : 0 ≤ aux_sym_10768 := Real.sqrt_nonneg _
  have h_step_31411 : 0 ≤ sZ := Real.sqrt_nonneg _
  have hS : S ≤ aux_sym_10768 * sZ := by
    apply abs_le_of_sq_le_sq' _ (by positivity) |>.2
    rw [mul_pow, hsA, h_step_48637]; exact hCS
  have h1 : ‖aux_sym_3447 a z‖ ^ 2 ≤ (q + p + aux_sym_10768 * sZ) ^ 2 := by
    have := norm_nonneg (aux_sym_3447 a z)
    gcongr
    linarith
  rw [← hsA, ← h_step_48637]
  nlinarith [sq_nonneg (1 - p * q), sq_nonneg (sZ - aux_sym_10768 * q), sq_nonneg (p * sZ - aux_sym_10768)]

theorem aux_lem_31931 {n : ℕ} (a z : AuxStruct22 (n + 1)) : aux_sym_3447 a z = 0 ↔ aux_sym_240 a (Fin.tail z) = z := by
  unfold aux_sym_3447 aux_sym_240
  constructor
  · intro h
    rw [sub_eq_zero] at h
    funext i
    refine Fin.cases ?_ (fun j => ?_) i
    · simp [h, Fin.tail]
    · simp [Fin.tail]
  · intro h
    have h0 := congrFun h 0
    simp only [Fin.cons_zero] at h0
    rw [← h0]
    simp [Fin.tail]

theorem complex_deriv_lem_40 {n : ℕ} (a : AuxStruct22 (n + 1)) : Differentiable ℂ (aux_sym_240 a) := by
  rw [differentiable_pi]
  intro i
  refine Fin.cases ?_ (fun j => ?_) i
  · simp only [aux_sym_240, Fin.cons_zero]; fun_prop
  · simp only [aux_sym_240, Fin.cons_succ]; fun_prop

theorem measure_dist_le_of_complex_lem (c : ℂ) (ε : ℝ) :
    volume (ball c ε) ≤ ENNReal.ofReal (Real.pi * ε ^ 2) := by
  rcases le_or_gt ε 0 with h | h
  · rw [ball_eq_empty.2 h, measure_empty]; exact zero_le
  · apply le_of_eq
    rw [Complex.volume_ball, ENNReal.ofReal_mul Real.pi_pos.le, ENNReal.ofReal_pow h.le,
      mul_comm, ← NNReal.coe_real_pi, ENNReal.ofReal_coe_nnreal]

theorem integral_le_lem_10 {n : ℕ} (a : AuxStruct22 (n + 1)) (G : AuxStruct22 n → ℝ≥0∞) (ε : ℝ) :
    ∫⁻ z in {z | ‖aux_sym_3447 a z‖ < ε}, G (Fin.tail z) ≤
      ENNReal.ofReal (Real.pi * ε ^ 2) * ∫⁻ η, G η := by
  set c : AuxStruct22 n → ℂ := fun η => a 0 + ∑ i : Fin n, a i.succ * η i with hc
  have hmeas : MeasurableSet {z : AuxStruct22 (n + 1) | ‖aux_sym_3447 a z‖ < ε} :=
    (isOpen_lt (continuous_lem_17 a).norm continuous_const).measurableSet
  rw [← lintegral_indicator hmeas]
  let e := MeasurableEquiv.piFinSuccAbove (fun _ : Fin (n + 1) => ℂ) 0
  have hmp : MeasurePreserving e volume (volume.prod volume) :=
    measurePreserving_piFinSuccAbove (fun _ : Fin (n + 1) => (volume : Measure ℂ)) 0
  let f : ℂ × AuxStruct22 n → ℝ≥0∞ := fun p => (ball (c p.2) ε).indicator (fun _ => G p.2) p.1
  have hf : (fun z => {z | ‖aux_sym_3447 a z‖ < ε}.indicator (fun z => G (Fin.tail z)) z) =
      fun z => f (e z) := by
    funext z
    have he : e z = (z 0, Fin.tail z) := by
      simp [e, MeasurableEquiv.piFinSuccAbove]
    rw [he]
    simp only [f, Set.indicator, Set.mem_ofPred_eq, mem_ball, dist_eq_norm, aux_sym_3447, hc, Fin.tail]
    split_ifs <;> rfl
  rw [hf, hmp.lintegral_comp_emb e.measurableEmbedding f, ← lintegral_prod_swap]
  refine (lintegral_prod_le _).trans ?_
  have aux_sym_7472 : ∀ η : AuxStruct22 n,
      ∫⁻ w : ℂ, f (η, w).swap ≤ G η * ENNReal.ofReal (Real.pi * ε ^ 2) := by
    intro η
    simp only [f, Prod.swap]
    rw [lintegral_indicator_const measurableSet_ball]
    gcongr
    exact measure_dist_le_of_complex_lem _ _
  refine (lintegral_mono aux_sym_7472).trans (le_of_eq ?_)
  rw [lintegral_mul_const' _ _ ENNReal.ofReal_ne_top, mul_comm]

end AuxNs5153

theorem AuxNs5153 : nnrealDef_178 := by
  intro n a
  exact ⟨fun z => ⟨AuxNs5153.complex_analytic_lem_21 a z, AuxNs5153.norm_le_lem_245 a z,
    AuxNs5153.aux_lem_31931 a z, AuxNs5153.norm_eq_lem_124 z⟩, AuxNs5153.complex_deriv_lem_40 a,
    fun G ε => AuxNs5153.integral_le_lem_10 a G ε⟩

end aux_sym_5167.aux_sym_7962.AuxNs289
