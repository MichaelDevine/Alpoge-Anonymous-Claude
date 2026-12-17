import Proofs.Measure.MeasureIntermediateFieldMvpoly8
import Proofs.Measure.MeasureComplexDerivLe9
import Proofs.Measure.MeasureFinrankSubmodule4
import Proofs.Measure.MeasureMvpolyComplex7

noncomputable section

open MeasureTheory Metric Set Filter Topology
open scoped ENNReal NNReal

namespace aux_sym_5167.aux_sym_7962.Core
open AuxNs5459 (AuxStruct22 aux_sym_1914)

variable {X : Type} [TopologicalSpace X]

private def complexNormLogDef_3 {N r : ℕ} (U : aux_sym_2191 X N) (ξ : Fin r → AuxStruct22 N) (e : Fin r → X → ℂ) (x : X) : ℝ :=
  ∑ j, (Real.log (aux_sym_1914 (U.p x - ξ j) + ‖1 - e j x‖ ^ 2) - Real.log (1 + aux_sym_1914 (U.p x) + ‖1 - e j x‖ ^ 2))

private lemma aux_sym_7220 {N : ℕ} (v : AuxStruct22 N) : 0 ≤ aux_sym_1914 v :=
  Finset.sum_nonneg fun _ _ => by positivity

private lemma aux_le_lem_1588 {N : ℕ} (v ξ : AuxStruct22 N) : aux_sym_1914 (v - ξ) ≤ 2 * aux_sym_1914 v + 2 * aux_sym_1914 ξ := by
  unfold aux_sym_1914
  rw [Finset.mul_sum, Finset.mul_sum, ← Finset.sum_add_distrib]
  refine Finset.sum_le_sum fun k _ => ?_
  have h1 := norm_sub_le (v k) (ξ k)
  have h2 := norm_nonneg (v k - ξ k)
  simp only [Pi.sub_apply]
  have h3 : ‖v k - ξ k‖ ^ 2 ≤ (‖v k‖ + ‖ξ k‖) ^ 2 := pow_le_pow_left₀ h2 h1 2
  nlinarith [sq_nonneg (‖v k‖ - ‖ξ k‖)]

private lemma aux_le_lem_6781 {N : ℕ} (v ξ : AuxStruct22 N) {t : ℝ} (ht : 0 ≤ t) :
    0 ≤ (aux_sym_1914 (v - ξ) + t) / (1 + aux_sym_1914 v + t) := by
  have := aux_sym_7220 (v - ξ); have := aux_sym_7220 v
  positivity

private lemma aux_le_lem_4653 {N : ℕ} (v ξ : AuxStruct22 N) {t : ℝ} (ht : 0 ≤ t) :
    (aux_sym_1914 (v - ξ) + t) / (1 + aux_sym_1914 v + t) ≤ aux_sym_1914 (v - ξ) + t := by
  have := aux_sym_7220 (v - ξ); have := aux_sym_7220 v
  exact div_le_self (by positivity) (by linarith)

private lemma aux_le_lem_6667 {N : ℕ} (v ξ : AuxStruct22 N) {t : ℝ} (ht : 0 ≤ t) :
    (aux_sym_1914 (v - ξ) + t) / (1 + aux_sym_1914 v + t) ≤ 2 + 2 * aux_sym_1914 ξ := by
  have h0 := aux_sym_7220 v; have h1 := aux_sym_7220 ξ; have h2 := aux_le_lem_1588 v ξ
  rw [div_le_iff₀ (by positivity)]
  nlinarith [mul_nonneg h1 h0, mul_nonneg h1 ht]

omit [TopologicalSpace X] in
private lemma norm_exp_of_complex_lem {N r : ℕ} (U : aux_sym_2191 X N) (ξ : Fin r → AuxStruct22 N) (e : Fin r → X → ℂ)
    (μ : ℕ) {w : X} (hpos : ∀ j, 0 < aux_sym_1914 (U.p w - ξ j) + ‖1 - e j w‖ ^ 2) :
    Real.exp (μ * complexNormLogDef_3 U ξ e w) =
      ∏ j, ((aux_sym_1914 (U.p w - ξ j) + ‖1 - e j w‖ ^ 2) / (1 + aux_sym_1914 (U.p w) + ‖1 - e j w‖ ^ 2)) ^ μ := by
  unfold complexNormLogDef_3
  rw [Finset.mul_sum, Real.exp_sum]
  refine Finset.prod_congr rfl fun j _ => ?_
  have ha := hpos j
  have hb : 0 < 1 + aux_sym_1914 (U.p w) + ‖1 - e j w‖ ^ 2 := by have := aux_sym_7220 (U.p w); positivity
  rw [← Real.log_div ha.ne' hb.ne', Real.exp_nat_mul, Real.exp_log (div_pos ha hb)]

private lemma aux_lem_31664 (hl : AuxNs263) (hc : AuxNs4497) {N : ℕ} {U : aux_sym_2191 X N} (hU : U.mvpolyEvalDef_9) {x₀ : X}
    (hx : x₀ ∈ U.Ω) : ∃ e : X → ℂ, U.AuxNs3221 e ∧ e x₀ = 1 ∧ ∀ x ∈ U.aux_sym_124 (U.p x₀), x ≠ x₀ → e x = 0 := by
  obtain ⟨c, hc'⟩ := hc.separation N X U hU
  obtain ⟨f, hf, hf1, aux_sym_706⟩ := hc' x₀ hx
  obtain ⟨-, -, -, -, -, -, hα, -, -⟩ := hl.aux_sym_11016 N X U hU
  have h_step_6903 : U.AuxNs627 ((c : ℝ) • U.α) := Submodule.smul_mem _ _ (Submodule.subset_span hα)
  obtain ⟨-, -, aux_sym_3024, -⟩ := (hl.fld_1041 N X U hU).2 _ h_step_6903
  exact ⟨f, aux_sym_3024 f (Or.inr hf), hf1, aux_sym_706⟩

private lemma of_complex_lem_349 (hl : AuxNs263) {N : ℕ} {U : aux_sym_2191 X N} (hU : U.mvpolyEvalDef_9) {f : X → ℂ}
    (hf : U.AuxNs3221 f) : U.AuxNs3221 fun x => 1 - f x := by
  obtain ⟨aux_sym_8159, h_step_35653, -⟩ := hl.aux_sym_11016 N X U hU
  have h := (h_step_35653 _ _ (aux_sym_8159 (MvPolynomial.C 1)) ((h_step_35653 _ _ (aux_sym_8159 (MvPolynomial.C (-1))) hf).2)).1
  convert h using 1
  funext x
  simp; ring

private lemma of_complex_lem_566 (hl : AuxNs263) {N : ℕ} {U : aux_sym_2191 X N} (hU : U.mvpolyEvalDef_9) (k : Fin N) (c : ℂ) :
    U.AuxNs3221 fun x => U.p x k - c := by
  obtain ⟨aux_sym_8159, -⟩ := hl.aux_sym_11016 N X U hU
  convert aux_sym_8159 (MvPolynomial.X k - MvPolynomial.C c) using 1
  funext x; simp

private lemma complex_lem_172 (hl : AuxNs263) {N : ℕ} {U : aux_sym_2191 X N} (hU : U.mvpolyEvalDef_9) :
    U.AuxNs3221 fun _ => (1 : ℂ) := by
  obtain ⟨aux_sym_8159, -⟩ := hl.aux_sym_11016 N X U hU
  simpa using aux_sym_8159 (MvPolynomial.C 1)

omit [TopologicalSpace X] in
private lemma complex_norm_lem_2 {N : ℕ} (U : aux_sym_2191 X N) (ξ : AuxStruct22 N) (e : X → ℂ) (x : X) :
    aux_sym_273 (Fin.cons (fun x => 1 - e x) (fun k x => U.p x k - ξ k) : Fin (N + 1) → X → ℂ) x =
      aux_sym_1914 (U.p x - ξ) + ‖1 - e x‖ ^ 2 := by
  unfold aux_sym_273 aux_sym_1914
  rw [Fin.sum_univ_succ]
  simp [add_comm]

omit [TopologicalSpace X] in
private lemma complex_norm_lem {N : ℕ} (U : aux_sym_2191 X N) (e : X → ℂ) (x : X) :
    aux_sym_273 (Fin.cons (fun _ => 1) (Fin.cons (fun x => 1 - e x) (fun k x => U.p x k)) : Fin (N + 2) → X → ℂ) x =
      1 + aux_sym_1914 (U.p x) + ‖1 - e x‖ ^ 2 := by
  unfold aux_sym_273 aux_sym_1914
  rw [Fin.sum_univ_succ, Fin.sum_univ_succ]
  simp; ring

private lemma of_complex_norm_lem_40 (hl : AuxNs263) {N r : ℕ} {U V : aux_sym_2191 X N} {J : X → ℂ} (hU : U.auxDef_10289)
    (hUV : U.auxDef_8378 V J) (ξ : Fin r → AuxStruct22 N) (e : Fin r → X → ℂ) (he : ∀ j, U.AuxNs3221 (e j))
    (hpos : ∀ j, ∀ x ∈ V.Ω, 0 < aux_sym_1914 (U.p x - ξ j) + ‖1 - e j x‖ ^ 2) : V.AuxNs179 (complexNormLogDef_3 U ξ e) := by
  have hV : V.mvpolyEvalDef_9 := hUV.1
  have aux_sym_3024 : ∀ f, U.AuxNs3221 f → V.AuxNs3221 f := hUV.2.2.2.1
  obtain ⟨-, -, -, -, -, h0, -, aux_sym_1264, -⟩ := hl.aux_sym_11016 N X V hV
  have hsum : ∀ B : Fin r → X → ℝ, (∀ j, V.AuxNs670 (B j)) → V.AuxNs670 fun x => ∑ j, B j x := by
    intro B hB
    have : (fun x => ∑ j, B j x) = ∑ j, B j := by funext x; simp [Finset.sum_apply]
    rw [this]
    exact Finset.sum_induction _ V.AuxNs670 (fun a b ha hb => aux_sym_1264 a b ha hb) h0 fun j _ => hB j
  refine ⟨fun x => ∑ j, Real.log (aux_sym_1914 (U.p x - ξ j) + ‖1 - e j x‖ ^ 2),
    fun x => ∑ j, Real.log (1 + aux_sym_1914 (U.p x) + ‖1 - e j x‖ ^ 2), hsum _ fun j => ?_, hsum _ fun j => ?_, ?_⟩
  · refine ⟨N + 1, Fin.cons (fun x => 1 - e j x) (fun k x => U.p x k - ξ j k), fun i => ?_, fun x hx => ?_⟩
    · refine Fin.cases ?_ (fun k => ?_) i
      · simpa using aux_sym_3024 _ (of_complex_lem_349 hl hU.1 (he j))
      · simpa using aux_sym_3024 _ (of_complex_lem_566 hl hU.1 k (ξ j k))
    · rw [complex_norm_lem_2]; exact ⟨hpos j x hx, rfl⟩
  · refine ⟨N + 2, Fin.cons (fun _ => 1) (Fin.cons (fun x => 1 - e j x) (fun k x => U.p x k)),
      fun i => ?_, fun x hx => ?_⟩
    · refine Fin.cases ?_ (fun i => Fin.cases ?_ (fun k => ?_) i) i
      · simpa using aux_sym_3024 _ (complex_lem_172 hl hU.1)
      · simpa using aux_sym_3024 _ (of_complex_lem_349 hl hU.1 (he j))
      · simpa using aux_sym_3024 _ (of_complex_lem_566 hl hU.1 k 0)
    · rw [complex_norm_lem]; exact ⟨by have := aux_sym_7220 (U.p x); positivity, rfl⟩
  · funext x
    simp [complexNormLogDef_3, Finset.sum_sub_distrib]

private lemma mvpoly_ne_zero_lem_2 {n : ℕ} (k : Fin n) (c : ℂ) : (MvPolynomial.X k - MvPolynomial.C c : MvPolynomial (Fin n) ℂ) ≠ 0 := by
  intro h
  have := congrArg (MvPolynomial.eval fun _ => c + 1) h
  simp at this

private lemma aux_lem_1217 (hl : AuxNs263) {n r : ℕ} {U : aux_sym_2191 X (n + 1)} (hU : U.auxDef_10289) (x : Fin r → X) :
    ∃ V : aux_sym_2191 X (n + 1), U.auxDef_8378 V 1 ∧ V.p = U.p ∧ ∀ i, x i ∉ V.Ω := by
  set P : MvPolynomial (Fin (n + 1)) ℂ := ∏ i, (MvPolynomial.X 0 - MvPolynomial.C (U.p (x i) 0)) with hP
  obtain ⟨aux_sym_8159, -⟩ := hl.aux_sym_11016 (n + 1) X U hU.1
  have h_step_22978 : P ≠ 0 := Finset.prod_ne_zero_iff.mpr fun i _ => mvpoly_ne_zero_lem_2 0 _
  have h_step_51001 : U.Δ * P ≠ 0 := mul_ne_zero hU.1.1 h_step_22978
  obtain ⟨ξ, hξ⟩ : ∃ ξ, MvPolynomial.eval ξ (U.Δ * P) ≠ 0 := by
    by_contra h
    push Not at h
    exact h_step_51001 (MvPolynomial.funext fun ξ => by simpa using h ξ)
  rw [MvPolynomial.eval_mul, mul_ne_zero_iff] at hξ
  have hS := hl.aux_sym_8886 (n + 1) X U hU.1
  obtain ⟨x₀, hx₀⟩ := hU.2.nonempty
  have aux_sym_8921 : 0 < U.aux_sym_377 := by
    rw [← hS.2.1 _ (hU.1.2.1 x₀ hx₀)]
    exact Set.ncard_pos (hU.1.2.2.2 _) |>.mpr ⟨x₀, hx₀, rfl⟩
  obtain ⟨w, hw⟩ : (U.aux_sym_124 ξ).Nonempty := by
    apply Set.nonempty_of_ncard_ne_zero
    rw [hS.2.1 ξ hξ.1]; omega
  have hg : U.AuxNs3221 fun y => MvPolynomial.eval (U.p y) P := aux_sym_8159 P
  obtain ⟨⟨V, hUV, hp, hV⟩, -⟩ := hl.fld_1417 (n + 1) X U _ hU hg ⟨w, hw.1, by rw [hw.2]; exact hξ.2⟩
  refine ⟨V, hUV, hp, fun i hi => hV _ hi ?_⟩
  rw [hP, MvPolynomial.eval_prod]
  exact Finset.prod_eq_zero (Finset.mem_univ i) (by simp)


private lemma aux_lem_19057 {m : ℕ} (U : aux_sym_2191 X m) : U.AuxNs151 id 1 := by
  refine ⟨fun x _ => ?_, fun x _ => by simp⟩
  have h : IsEvenlyCovered (id : X → X) x Unit :=
    ⟨inferInstance, univ, mem_univ x, isOpen_univ, isOpen_univ,
      ((Homeomorph.Set.univ X).trans (Homeomorph.prodUnique X Unit).symm).trans
        ((Homeomorph.Set.univ X).symm.prodCongr (Homeomorph.refl Unit)), fun y => rfl⟩
  exact h.to_isEvenlyCovered_preimage

theorem aux_lem_8977 : auxDef_4062 := by
  intro hl hc hT n r X _ U x hU hx hxU
  choose e he using fun i => aux_lem_31664 hl hc hU.1 (hxU i)
  obtain ⟨V, hUV, hp, hxV⟩ := aux_lem_1217 hl hU x
  set ξ : Fin r → AuxStruct22 (n + 1) := fun i => U.p (x i) with hξ
  have hVU : V.Ω ⊆ U.Ω := by
    obtain ⟨_, _, ⟨h, _, h_step_54887, _⟩, _⟩ := hUV
    rw [h_step_54887]; exact fun w hw => hw.1
  have hpos : ∀ j, ∀ w ∈ V.Ω, 0 < aux_sym_1914 (U.p w - ξ j) + ‖1 - e j w‖ ^ 2 := by
    intro j w hw
    by_contra hle
    push Not at hle
    have h0 := aux_sym_7220 (U.p w - ξ j)
    have h_step_51736 := sq_nonneg ‖1 - e j w‖
    have h1 : aux_sym_1914 (U.p w - ξ j) = 0 := by linarith
    have h2 : ‖1 - e j w‖ ^ 2 = 0 := by linarith
    have h_step_38512 : U.p w = ξ j := by
      have h3 := (Finset.sum_eq_zero_iff_of_nonneg (fun i _ => sq_nonneg ‖(U.p w - ξ j) i‖)).1 h1
      funext i
      have h4 := h3 i (Finset.mem_univ i)
      rwa [sq_eq_zero_iff, norm_eq_zero, Pi.sub_apply, sub_eq_zero] at h4
    have h_step_54970 : e j w = 1 := by
      rw [sq_eq_zero_iff, norm_eq_zero, sub_eq_zero] at h2
      exact h2.symm
    by_cases hwx : w = x j
    · exact hxV j (hwx ▸ hw)
    · have h5 := (he j).2.2 w ⟨hVU hw, h_step_38512⟩ hwx
      rw [h_step_54970] at h5
      exact one_ne_zero h5
  have hML := (hl.aux_sym_11016 _ _ U hU.1).2.2.2.2.2.2.2.2
  have h_step_24630 := hl.change _ _ U V 1 hU hUV
  have hint := of_complex_norm_lem_40 hl hU hUV ξ e (fun j => (he j).1) hpos
  refine ⟨V, complexNormLogDef_3 U ξ e, hUV, hp, hint, ?_, ?_⟩
  · intro Λ μ hΛ f hf
    obtain ⟨hfhol, hfz, C, hC⟩ := hf
    have h_step_36391 : ContinuousOn Λ U.Ω := (hML Λ hΛ).1
    have hq : ∀ w ∈ V.Ω, ‖f w‖ ^ 2 ≤ max C 0 * (Real.exp (Λ w) * ∏ j, ((aux_sym_1914 (U.p w - ξ j) + ‖1 - e j w‖ ^ 2) /
        (1 + aux_sym_1914 (U.p w) + ‖1 - e j w‖ ^ 2)) ^ μ) := by
      intro w hw
      have h1 := hC w hw
      rw [Pi.add_apply, Pi.smul_apply, smul_eq_mul, Real.exp_add,
        norm_exp_of_complex_lem U ξ e μ (fun j => hpos j w hw)] at h1
      refine h1.trans (mul_le_mul_of_nonneg_right (le_max_left _ _) ?_)
      exact mul_nonneg (Real.exp_pos _).le (Finset.prod_nonneg fun j _ =>
        pow_nonneg (aux_le_lem_6781 _ _ (sq_nonneg _)) _)
    have hK : ∀ w, ∏ j, ((aux_sym_1914 (U.p w - ξ j) + ‖1 - e j w‖ ^ 2) / (1 + aux_sym_1914 (U.p w) + ‖1 - e j w‖ ^ 2)) ^ μ ≤
        ∏ j, (2 + 2 * aux_sym_1914 (ξ j)) ^ μ := fun w =>
      Finset.prod_le_prod₀ (fun j _ => pow_nonneg (aux_le_lem_6781 _ _ (sq_nonneg _)) _)
        (fun j _ => pow_le_pow_left₀ (aux_le_lem_6781 _ _ (sq_nonneg _)) (aux_le_lem_6667 _ _ (sq_nonneg _)) _)
    have h_step_6581 : f ∈ (V.pull id).aux_decl_379 (Λ ∘ id) := by
      refine ⟨hfhol, hfz, max C 0 * ∏ j, (2 + 2 * aux_sym_1914 (ξ j)) ^ μ, fun w hw => (hq w hw).trans ?_⟩
      rw [mul_comm (Real.exp _), ← mul_assoc]
      exact mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left (hK w) (le_max_right _ _)) (Real.exp_pos _).le
    obtain ⟨-, -, -, -, hcont⟩ := h_step_24630.2.2.2 X id 1 (aux_lem_19057 U)
    obtain ⟨-, aux_sym_9549, -, -⟩ := hcont (Λ ∘ id) h_step_36391
    obtain ⟨g, hg, hgf⟩ := aux_sym_9549 f h_step_6581
    refine ⟨g, hg, hgf, fun i => ?_⟩
    obtain ⟨-, h_step_30291, ⟨h, hh, h_step_54887, -⟩, -⟩ := hUV
    have hD : U.Ω ⊆ closure V.Ω := by
      have hS := hl.aux_sym_8886 _ _ U hU.1
      obtain ⟨w, hw⟩ := h_step_30291
      have hw' := hw
      rw [h_step_54887] at hw'
      rw [h_step_54887]
      exact (hS.2.2.2.2.2.2.1 hU.2.isPreconnected h hh.1 ⟨w, hw'.1, hw'.2⟩).1
    set K : ℝ := ∏ j ∈ Finset.univ.erase i, (2 + 2 * aux_sym_1914 (ξ j)) ^ μ
    refine MeasureComplexNs3.of_complex_continuous_lem_8 hl.aux_sym_8886 hU.1 hD hVU (hxU i) hg.1 (he i).1.1 (he i).2.1 h_step_36391
      (C := max C 0 * K) μ fun w hw => ?_
    rw [hgf hw]
    refine (hq w hw).trans ?_
    rw [← Finset.mul_prod_erase _ _ (Finset.mem_univ i)]
    have hnn : ∀ j, 0 ≤ ((aux_sym_1914 (U.p w - ξ j) + ‖1 - e j w‖ ^ 2) / (1 + aux_sym_1914 (U.p w) + ‖1 - e j w‖ ^ 2)) ^ μ :=
      fun j => pow_nonneg (aux_le_lem_6781 _ _ (sq_nonneg _)) _
    have h1 : ((aux_sym_1914 (U.p w - ξ i) + ‖1 - e i w‖ ^ 2) / (1 + aux_sym_1914 (U.p w) + ‖1 - e i w‖ ^ 2)) ^ μ ≤
        (aux_sym_1914 (U.p w - U.p (x i)) + ‖1 - e i w‖ ^ 2) ^ μ :=
      pow_le_pow_left₀ (aux_le_lem_6781 _ _ (sq_nonneg _)) (aux_le_lem_4653 _ _ (sq_nonneg _)) _
    have h2 : ∏ j ∈ Finset.univ.erase i, ((aux_sym_1914 (U.p w - ξ j) + ‖1 - e j w‖ ^ 2) /
        (1 + aux_sym_1914 (U.p w) + ‖1 - e j w‖ ^ 2)) ^ μ ≤ K :=
      Finset.prod_le_prod₀ (fun j _ => hnn j)
        (fun j _ => pow_le_pow_left₀ (aux_le_lem_6781 _ _ (sq_nonneg _)) (aux_le_lem_6667 _ _ (sq_nonneg _)) _)
    have hK0 : 0 ≤ K := Finset.prod_nonneg fun j _ => pow_nonneg (by linarith [aux_sym_7220 (ξ j)]) _
    calc max C 0 * (Real.exp (Λ w) * (((aux_sym_1914 (U.p w - ξ i) + ‖1 - e i w‖ ^ 2) /
          (1 + aux_sym_1914 (U.p w) + ‖1 - e i w‖ ^ 2)) ^ μ * ∏ j ∈ Finset.univ.erase i,
          ((aux_sym_1914 (U.p w - ξ j) + ‖1 - e j w‖ ^ 2) / (1 + aux_sym_1914 (U.p w) + ‖1 - e j w‖ ^ 2)) ^ μ))
        ≤ max C 0 * (Real.exp (Λ w) * ((aux_sym_1914 (U.p w - U.p (x i)) + ‖1 - e i w‖ ^ 2) ^ μ * K)) := by
          refine mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left (mul_le_mul h1 h2
            (Finset.prod_nonneg fun j _ => hnn j) (pow_nonneg ?_ _)) (Real.exp_pos _).le) (le_max_right _ _)
          exact add_nonneg (aux_sym_7220 _) (sq_nonneg _)
      _ = max C 0 * K * Real.exp (Λ w) * (aux_sym_1914 (U.p w - U.p (x i)) + ‖1 - e i w‖ ^ 2) ^ μ := by ring
  · intro X' _ π d μ L hπ hL
    have h_step_11055 : V.mvpolyEvalDef_9 := hUV.1
    have h_step_35884 : V.AuxNs151 π d := (h_step_24630.2.2.2 X' π d hπ).1
    have h_step_9551 := hl.cover _ _ _ V π d h_step_11055 h_step_35884
    have h_step_50695 := hl.cover _ _ _ U π d hU.1 hπ
    have h_step_6903 : V.AuxNs627 (L + (μ : ℝ) • complexNormLogDef_3 U ξ e) := by
      refine Submodule.add_mem _ (h_step_24630.2.2.1 L hL) (Submodule.smul_mem _ _ ?_)
      obtain ⟨B, B', hB, hB', h_step_45557⟩ := hint
      rw [h_step_45557]
      exact Submodule.sub_mem _ (Submodule.subset_span hB) (Submodule.subset_span hB')
    refine MeasureFinrankNs.le_of_complex_norm_lem_14 hl hT hU hUV x hxU π d μ hπ hL (h_step_9551.2.2.2.2.2.1 _ h_step_6903) ?_
    intro f hf h_step_17180
    obtain ⟨-, -, C₀, hC₀⟩ := hf
    have h_step_8930 := (hl.aux_sym_11016 _ _ (U.pull π) h_step_50695.1).2.2.2.2.2.2.2.2
    have hsep : ∀ j w, π w ∈ U.aux_sym_124 (ξ j) → e j (π w) = 1 → π w = x j := by
      intro j w hw h1
      by_contra aux_sym_8036
      rw [(he j).2.2 (π w) hw aux_sym_8036] at h1
      exact zero_ne_one h1
    obtain ⟨C, h_step_8670⟩ := MeasureMvpolyNs16.norm_exp_le_of_mvpoly_lem_2 hl.aux_sym_8886 h_step_50695.1 ξ (fun j => e j ∘ π)
      (fun j => hU.1.2.1 _ (hxU j)) (fun j => h_step_50695.2.2.1 _ (he j).1.1)
      (fun j w hw => by
        by_cases h : π w = x j
        · right; simp only [Function.comp_apply, h]; exact (he j).2.1
        · left; exact (he j).2.2 (π w) ⟨hw.1, hw.2⟩ h)
      (fun j k w h_step_10780 hj hwk hk => hx ((hsep j w ⟨h_step_10780.1, h_step_10780.2⟩ hj).symm.trans (hsep k w ⟨hwk.1, hwk.2⟩ hk)))
      (h_step_8930 _ (h_step_50695.2.2.2.2.2.1 L hL)).1 hC₀ μ
      (fun j w hw h1 => h_step_17180 j w (hsep j w ⟨hw.1, hw.2⟩ h1))
    refine ⟨C, fun w hw => (h_step_8670 w (hVU hw)).trans_eq ?_⟩
    simp only [Function.comp_apply, Pi.add_apply, Pi.smul_apply, smul_eq_mul, Real.exp_add]
    rw [norm_exp_of_complex_lem U ξ e μ (fun j => hpos j (π w) hw)]
    rfl

end aux_sym_5167.aux_sym_7962.Core
