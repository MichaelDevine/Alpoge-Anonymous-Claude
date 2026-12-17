import Proofs.General.AuxLemmas812
import Proofs.MvPolynomial.MvpolyComplexDerivLe

noncomputable section

open Set Filter Topology

namespace aux_sym_5167.aux_sym_7962.AuxNs896
open AuxNs5459 (AuxStruct22 aux_sym_1914)

private def AuxNs6164 (h : ℂ → ℝ) : Prop :=
  ∃ (N : ℕ) (C : ℝ), 0 ≤ C ∧ ∀ᶠ s in 𝓝[≠] (0 : ℂ), ‖s‖ ^ N * h s ≤ C

private lemma complex_eventually_le_lem_2 : ∀ᶠ s in 𝓝[≠] (0 : ℂ), ‖s‖ ≤ 1 := by
  refine nhdsWithin_le_nhds ?_
  filter_upwards [Metric.closedBall_mem_nhds (0 : ℂ) zero_lt_one] with s hs
  simpa using hs

private lemma AuxNs6164.mono {h h' : ℂ → ℝ} (hb : AuxNs6164 h) (hle : ∀ᶠ s in 𝓝[≠] (0 : ℂ), h' s ≤ h s) :
    AuxNs6164 h' := by
  obtain ⟨N, C, hC, hb⟩ := hb
  refine ⟨N, C, hC, ?_⟩
  filter_upwards [hb, hle] with s hs hs'
  exact (mul_le_mul_of_nonneg_left hs' (pow_nonneg (norm_nonneg s) N)).trans hs

private lemma AuxNs6164.const {c : ℝ} (hc : 0 ≤ c) : AuxNs6164 fun _ => c :=
  ⟨0, c, hc, Eventually.of_forall fun s => by simp⟩

private lemma AuxNs6164.aux_lem_194 {h : ℂ → ℝ} (hb : AuxNs6164 h) :
    ∃ N : ℕ, ∃ C : ℝ, 0 ≤ C ∧ ∀ M, N ≤ M → ∀ᶠ s in 𝓝[≠] (0 : ℂ), ‖s‖ ^ M * h s ≤ C := by
  obtain ⟨N, C, hC, hb⟩ := hb
  refine ⟨N, C, hC, fun M hM => ?_⟩
  filter_upwards [hb, complex_eventually_le_lem_2] with s hs h1
  have aux_sym_9449 : 0 ≤ ‖s‖ ^ (M - N) := pow_nonneg (norm_nonneg s) _
  have aux_sym_799 : ‖s‖ ^ (M - N) ≤ 1 := pow_le_one₀ (norm_nonneg s) h1
  have he : ‖s‖ ^ M * h s = ‖s‖ ^ (M - N) * (‖s‖ ^ N * h s) := by
    rw [← mul_assoc, ← pow_add, Nat.sub_add_cancel hM]
  rw [he]
  nlinarith [mul_nonneg aux_sym_9449 (sub_nonneg.2 hs), mul_nonneg (sub_nonneg.2 aux_sym_799) hC]

private lemma AuxNs6164.add {h h' : ℂ → ℝ} (hb : AuxNs6164 h) (hb' : AuxNs6164 h') :
    AuxNs6164 (h + h') := by
  obtain ⟨N, C, hC, hN⟩ := hb.aux_lem_194
  obtain ⟨N', C', hC', hN'⟩ := hb'.aux_lem_194
  refine ⟨N + N', C + C', add_nonneg hC hC', ?_⟩
  filter_upwards [hN _ (Nat.le_add_right N N'), hN' _ (Nat.le_add_left N' N)] with s hs hs'
  simp only [Pi.add_apply, mul_add]
  linarith

private lemma AuxNs6164.aux_sym_39 {ι : Type} (t : Finset ι) (h : ι → ℂ → ℝ) (hb : ∀ i ∈ t, AuxNs6164 (h i)) :
    AuxNs6164 fun s => ∑ i ∈ t, h i s := by
  classical
  induction t using Finset.induction_on with
  | empty => exact AuxNs6164.mono (AuxNs6164.const le_rfl) (Eventually.of_forall fun s => by simp)
  | insert i t hi ih =>
    refine AuxNs6164.mono ((hb i (Finset.mem_insert_self i t)).add
      (ih fun j hj => hb j (Finset.mem_insert_of_mem hj))) (Eventually.of_forall fun s => le_of_eq ?_)
    rw [Finset.sum_insert hi]
    rfl

private lemma AuxNs6164.mul {h h' : ℂ → ℝ} (hb : AuxNs6164 h) (hb' : AuxNs6164 h') (h0 : ∀ s, 0 ≤ h' s) :
    AuxNs6164 (h * h') := by
  obtain ⟨N, C, hC, hN⟩ := hb
  obtain ⟨N', C', hC', hN'⟩ := hb'
  refine ⟨N + N', C * C', mul_nonneg hC hC', ?_⟩
  filter_upwards [hN, hN'] with s hs hs'
  have he : ‖s‖ ^ (N + N') * (h * h') s = (‖s‖ ^ N * h s) * (‖s‖ ^ N' * h' s) := by
    simp only [Pi.mul_apply, pow_add]
    ring
  rw [he]
  exact mul_le_mul hs hs' (mul_nonneg (pow_nonneg (norm_nonneg s) _) (h0 s)) hC

private lemma AuxNs6164.pow {h : ℂ → ℝ} (hb : AuxNs6164 h) (h0 : ∀ s, 0 ≤ h s) (k : ℕ) :
    AuxNs6164 fun s => h s ^ k := by
  induction k with
  | zero => exact AuxNs6164.mono (AuxNs6164.const zero_le_one) (Eventually.of_forall fun s => by simp)
  | succ k ih =>
    exact AuxNs6164.mono (ih.mul hb h0) (Eventually.of_forall fun s => le_of_eq (pow_succ _ _))

private lemma AuxNs6164.norm_of_complex_lem_13 {g : ℂ → ℂ} (hg : MeromorphicAt g 0) : AuxNs6164 fun s => ‖g s‖ := by
  obtain ⟨N, hN⟩ := hg
  refine ⟨N, ‖(0 - 0 : ℂ) ^ N • g 0‖ + 1, by positivity, nhdsWithin_le_nhds ?_⟩
  filter_upwards [hN.continuousAt.norm.eventually (gt_mem_nhds (lt_add_one _))] with s hs
  simpa [norm_smul, norm_pow] using hs.le

private lemma of_complex_deriv_lem_10 {h : ℂ → ℂ} (hd : ∀ᶠ s in 𝓝[≠] (0 : ℂ), DifferentiableAt ℂ h s)
    (hb : AuxNs6164 fun s => ‖h s‖) : MeromorphicAt h 0 := by
  obtain ⟨N, C, hC, hb⟩ := hb
  refine ⟨N + 1, ?_⟩
  set S : Set ℂ := {z | z ∈ ({0}ᶜ : Set ℂ) → DifferentiableAt ℂ h z}
  have hS : S ∈ 𝓝 (0 : ℂ) := eventually_nhdsWithin_iff.1 hd
  have hdiff : DifferentiableOn ℂ (fun z => (z - 0) ^ (N + 1) • h z) (S \ {0}) := fun z hz =>
    (((differentiableAt_id.sub_const 0).pow _).smul (hz.1 hz.2)).differentiableWithinAt
  have hcont : ContinuousAt (fun z : ℂ => (z - 0) ^ (N + 1) • h z) 0 := by
    refine continuousWithinAt_compl_self.1 ?_
    show Tendsto _ _ _
    have h0 : (fun z : ℂ => (z - 0) ^ (N + 1) • h z) 0 = 0 := by simp
    rw [h0]
    refine squeeze_zero_norm' ?_ (?_ : Tendsto (fun z : ℂ => ‖z‖ * C) (𝓝[≠] 0) (𝓝 0))
    · filter_upwards [hb] with z hz
      rw [sub_zero, norm_smul, norm_pow, pow_succ, mul_comm (‖z‖ ^ N) ‖z‖, mul_assoc]
      exact mul_le_mul_of_nonneg_left hz (norm_nonneg z)
    · have : Tendsto (fun z : ℂ => ‖z‖ * C) (𝓝 0) (𝓝 (‖(0 : ℂ)‖ * C)) :=
        (continuous_norm.tendsto 0).mul_const C
      simpa using this.mono_left nhdsWithin_le_nhds
  exact ((Complex.differentiableOn_compl_singleton_and_continuousAt_iff hS).1 ⟨hdiff, hcont⟩).analyticAt hS

variable {X : Type} [TopologicalSpace X] {n : ℕ}

private lemma complex_eventually_ne_lem_3 {U : aux_sym_2191 X n} {σ : ℂ → X} (hσ : U.auxDef_9398 σ) :
    ∀ᶠ s in 𝓝[≠] (0 : ℂ), ContinuousAt σ s ∧ σ s ∈ U.Ω ∧ ∀ᶠ t in 𝓝 s, σ t ∈ U.Ω := by
  have h2 := eventually_eventually_nhdsWithin.2 hσ.1
  filter_upwards [hσ.1, h2, self_mem_nhdsWithin] with s hs hs' hs0
  refine ⟨hs.1, hs.2, ?_⟩
  rw [nhdsWithin_eq_nhds.2 (isOpen_compl_singleton.mem_nhds hs0)] at hs'
  exact hs'.mono fun t ht => ht.2

private lemma mvpoly_eval_of_complex_lem_3 {U : aux_sym_2191 X n} {σ : ℂ → X} (hσ : U.auxDef_9398 σ) (Q : MvPolynomial (Fin n) ℂ) :
    MeromorphicAt (fun s => MvPolynomial.eval (U.p (σ s)) Q) 0 := by
  induction Q using MvPolynomial.induction_on with
  | C c =>
    have e : (fun s => MvPolynomial.eval (U.p (σ s)) (MvPolynomial.C c)) = fun _ => c := by
      funext s
      simp
    rw [e]
    exact MeromorphicAt.const c 0
  | add p q hp hq =>
    have e : (fun s => MvPolynomial.eval (U.p (σ s)) (p + q)) =
        (fun s => MvPolynomial.eval (U.p (σ s)) p) + fun s => MvPolynomial.eval (U.p (σ s)) q := by
      funext s
      simp
    rw [e]
    exact hp.add hq
  | mul_X p i hp =>
    have e : (fun s => MvPolynomial.eval (U.p (σ s)) (p * MvPolynomial.X i)) =
        (fun s => MvPolynomial.eval (U.p (σ s)) p) * fun s => U.p (σ s) i := by
      funext s
      simp
    rw [e]
    exact hp.mul (hσ.2 i)

private lemma complex_deriv_of_eventually_lem_10 {U : aux_sym_2191 X n} (hS : mvpolyComplexDerivDef_4) (hU : U.mvpolyEvalDef_9) {f : X → ℂ}
    (hf : U.aux_sym_8435 f) {σ : ℂ → X} {s : ℂ} (hc : ContinuousAt σ s) (hx : σ s ∈ U.Ω) (aux_sym_398 : ∀ᶠ t in 𝓝 s, σ t ∈ U.Ω)
    (hp : DifferentiableAt ℂ (fun t => U.p (σ t)) s) : DifferentiableAt ℂ (f ∘ σ) s := by
  have SL := hS n X U hU
  obtain ⟨O, τ, hτ, h_step_9840, h_step_2274, hd⟩ := (SL.2.2.2.2.1 f).1 hf (σ s) hx
  have hloc := SL.2.2.2.1 O τ hτ (U.p (σ s)) h_step_9840
  rw [h_step_2274] at hloc
  have htend : Tendsto σ (𝓝 s) (𝓝[U.Ω] (σ s)) := tendsto_nhdsWithin_iff.2 ⟨hc, aux_sym_398⟩
  have hcomp : DifferentiableAt ℂ ((f ∘ τ) ∘ fun t => U.p (σ t)) s :=
    (hd.differentiableAt (hτ.1.mem_nhds h_step_9840)).comp s hp
  refine hcomp.congr_of_eventuallyEq ?_
  filter_upwards [htend.eventually hloc] with t ht
  simp only [Function.comp_apply, ht]

private lemma of_complex_lem_928 (aux_sym_8186 : AuxNs263) {U : aux_sym_2191 X n} (hU : U.mvpolyEvalDef_9) {σ : ℂ → X}
    (hσ : U.auxDef_9398 σ) {f : X → ℂ} (hf : U.AuxNs3221 f) : MeromorphicAt (f ∘ σ) 0 := by
  have h_step_54887 := complex_eventually_ne_lem_3 hσ
  have han : ∀ᶠ s in 𝓝[≠] (0 : ℂ), ∀ i, AnalyticAt ℂ (fun s => U.p (σ s) i) s :=
    Filter.eventually_all.2 fun i => (hσ.2 i).eventually_analyticAt
  refine of_complex_deriv_lem_10 ?_ ?_
  · filter_upwards [h_step_54887, han] with s hs ha
    exact complex_deriv_of_eventually_lem_10 aux_sym_8186.aux_sym_8886 hU hf.1 hs.1 hs.2.1 hs.2.2
      (differentiableAt_pi.2 fun i => (ha i).differentiableAt)
  · obtain ⟨a, C, hC⟩ := hf.2
    set M := a * (U.Δ.totalDegree + 1)
    have hinv : AuxNs6164 fun s => ‖(MvPolynomial.eval (U.p (σ s)) U.Δ)⁻¹‖ ^ a :=
      (AuxNs6164.norm_of_complex_lem_13 (mvpoly_eval_of_complex_lem_3 hσ U.Δ).inv).pow (fun s => norm_nonneg _) a
    have h_step_36865 : AuxNs6164 fun s => aux_sym_1914 (U.p (σ s)) :=
      AuxNs6164.aux_sym_39 Finset.univ (fun i s => ‖U.p (σ s) i‖ ^ 2) fun i _ =>
        (AuxNs6164.norm_of_complex_lem_13 (hσ.2 i)).pow (fun s => norm_nonneg _) 2
    have h_step_47766 : AuxNs6164 fun s => max C 0 * (1 + aux_sym_1914 (U.p (σ s))) ^ M := by
      refine AuxNs6164.mono ((AuxNs6164.const (le_max_right C 0)).mul
        (((AuxNs6164.const zero_le_one).add h_step_36865).pow (fun s => ?_) M) (fun s => ?_))
        (Eventually.of_forall fun s => le_rfl)
      · exact add_nonneg zero_le_one (Finset.sum_nonneg fun _ _ => by positivity)
      · exact pow_nonneg (add_nonneg zero_le_one (Finset.sum_nonneg fun _ _ => by positivity)) _
    refine AuxNs6164.mono (hinv.mul h_step_47766 fun s => mul_nonneg (le_max_right C 0)
      (pow_nonneg (add_nonneg zero_le_one (Finset.sum_nonneg fun _ _ => by positivity)) _)) ?_
    filter_upwards [h_step_54887] with s hs
    have hx := hs.2.1
    have hΔ : ‖MvPolynomial.eval (U.p (σ s)) U.Δ‖ ≠ 0 := norm_ne_zero_iff.2 (hU.2.1 _ hx)
    have hsq : 0 ≤ 1 + aux_sym_1914 (U.p (σ s)) := add_nonneg zero_le_one (Finset.sum_nonneg fun _ _ => by positivity)
    have e : ‖(f ∘ σ) s‖ = ‖(MvPolynomial.eval (U.p (σ s)) U.Δ)⁻¹‖ ^ a *
        (‖MvPolynomial.eval (U.p (σ s)) U.Δ‖ ^ a * ‖f (σ s)‖) := by
      rw [norm_inv, inv_pow, ← mul_assoc, inv_mul_cancel₀ (pow_ne_zero _ hΔ), one_mul]
      rfl
    rw [e]
    exact mul_le_mul_of_nonneg_left ((hC _ hx).trans
      (mul_le_mul_of_nonneg_right (le_max_left _ _) (pow_nonneg hsq _))) (by positivity)

private lemma complex_tendsto_ne_zero_of_frequently_lem {r : ℕ} {w : ℂ → AuxStruct22 r}
    (h_step_52181 : ∀ i, MeromorphicAt (fun s => w s i) 0) (aux_sym_8036 : ∃ᶠ s in 𝓝[≠] (0 : ℂ), w s ≠ 0) :
    ∃ (m : ℤ) (V : ℂ → AuxStruct22 r) (v : AuxStruct22 r), (∀ s ≠ 0, ∀ i, w s i = s ^ m * V s i) ∧
      Tendsto V (𝓝[≠] 0) (𝓝 v) ∧ v ≠ 0 := by
  classical
  set S := Finset.univ.filter fun i => meromorphicOrderAt (fun s => w s i) 0 ≠ ⊤ with hS
  have h_step_50788 : S.Nonempty := by
    by_contra hS0
    rw [Finset.not_nonempty_iff_eq_empty] at hS0
    have htop : ∀ i, ∀ᶠ s in 𝓝[≠] (0 : ℂ), w s i = 0 := by
      intro i
      have hi : i ∉ S := by simp [hS0]
      simp only [hS, Finset.mem_filter, Finset.mem_univ, true_and, not_not] at hi
      exact meromorphicOrderAt_eq_top_iff.mp hi
    obtain ⟨s, hs, hs0⟩ := (aux_sym_8036.and_eventually (Filter.eventually_all.mpr htop)).exists
    exact hs (funext hs0)
  have hex : ∀ i, ∃ k : ℤ, i ∈ S → meromorphicOrderAt (fun s => w s i) 0 = k := by
    intro i
    by_cases hi : i ∈ S
    · have hi' : meromorphicOrderAt (fun s => w s i) 0 ≠ ⊤ := (Finset.mem_filter.mp hi).2
      obtain ⟨k, hk⟩ := WithTop.ne_top_iff_exists.mp hi'
      exact ⟨k, fun _ => hk.symm⟩
    · exact ⟨0, fun h => (hi h).elim⟩
  choose ord h_step_26621 using hex
  obtain ⟨j₀, aux_sym_1391, h_step_11912⟩ := Finset.exists_mem_eq_inf' h_step_50788 ord
  have aux_sym_2099 : ∀ i ∈ S, ord j₀ ≤ ord i := fun i hi => h_step_11912 ▸ Finset.inf'_le _ hi
  have hlim : ∀ i, ∃ aux_sym_6371 : ℂ, Tendsto (fun s => s ^ (-ord j₀) * w s i) (𝓝[≠] 0) (𝓝 aux_sym_6371) ∧ (i = j₀ → aux_sym_6371 ≠ 0) := by
    intro i
    by_cases hi : i ∈ S
    · obtain ⟨g, hg, hg0, h_step_31969⟩ := (meromorphicOrderAt_eq_int_iff (h_step_52181 i)).mp (h_step_26621 i hi)
      have hk : 0 ≤ ord i - ord j₀ := sub_nonneg.mpr (aux_sym_2099 i hi)
      refine ⟨(0 : ℂ) ^ (ord i - ord j₀).toNat * g 0, ?_, fun h => ?_⟩
      · have hcont : ContinuousAt (fun s : ℂ => s ^ (ord i - ord j₀).toNat * g s) 0 :=
          (continuousAt_id.pow _).mul hg.continuousAt
        refine (hcont.tendsto.mono_left nhdsWithin_le_nhds).congr' ?_
        filter_upwards [h_step_31969, self_mem_nhdsWithin] with s hs hs0
        have h_step_52723 : s ≠ 0 := by simpa using hs0
        rw [hs, sub_zero, smul_eq_mul, ← mul_assoc, ← zpow_add₀ h_step_52723, ← zpow_natCast,
          Int.toNat_of_nonneg hk, show -ord j₀ + ord i = ord i - ord j₀ by ring]
      · subst h
        simp [hg0]
    · refine ⟨0, ?_, fun h => (hi (h ▸ aux_sym_1391)).elim⟩
      have hi' : meromorphicOrderAt (fun s => w s i) 0 = ⊤ := by
        simpa [hS] using hi
      apply tendsto_const_nhds.congr'
      filter_upwards [meromorphicOrderAt_eq_top_iff.mp hi'] with s hs
      simp [hs]
  choose v aux_sym_6589 using hlim
  refine ⟨ord j₀, fun s i => s ^ (-ord j₀) * w s i, v, fun s hs i => ?_,
    tendsto_pi_nhds.mpr fun i => (aux_sym_6589 i).1, fun h => (aux_sym_6589 j₀).2 rfl (congrFun h j₀)⟩
  show w s i = s ^ ord j₀ * (s ^ (-ord j₀) * w s i)
  rw [← mul_assoc, ← zpow_add₀ hs, add_neg_cancel, zpow_zero, one_mul]

private lemma log_of_complex_tendsto_lem {r : ℕ} {w V : ℂ → AuxStruct22 r} {v : AuxStruct22 r} {m : ℤ}
    (hwV : ∀ s ≠ 0, ∀ i, w s i = s ^ m * V s i) (hV : Tendsto V (𝓝[≠] 0) (𝓝 v)) (aux_sym_6589 : v ≠ 0) :
    complexEventuallyNhdsDef_13 w (fun y => Real.log (aux_sym_1914 y)) m := by
  have hcont : Continuous (fun y : AuxStruct22 r => aux_sym_1914 y) := by
    unfold aux_sym_1914
    fun_prop
  have hpos : 0 < aux_sym_1914 v := by
    obtain ⟨i, hi⟩ := Function.ne_iff.mp aux_sym_6589
    have hi' : v i ≠ 0 := hi
    unfold aux_sym_1914
    exact Finset.sum_pos' (fun j _ => by positivity) ⟨i, Finset.mem_univ _, by positivity⟩
  have hN : Tendsto (fun s => aux_sym_1914 (V s)) (𝓝[≠] 0) (𝓝 (aux_sym_1914 v)) := (hcont.tendsto v).comp hV
  have aux_sym_5417 : Tendsto (fun s => Real.log (aux_sym_1914 (V s))) (𝓝[≠] 0) (𝓝 (Real.log (aux_sym_1914 v))) :=
    (Real.continuousAt_log hpos.ne').tendsto.comp hN
  refine ⟨|Real.log (aux_sym_1914 v)| + 1, ?_⟩
  filter_upwards [hN.eventually (lt_mem_nhds hpos), aux_sym_5417.eventually (Metric.closedBall_mem_nhds _ one_pos),
    self_mem_nhdsWithin] with s hVs hs hs0
  have h_step_52723 : s ≠ 0 := hs0
  have hs' : 0 < ‖s‖ := norm_pos_iff.mpr h_step_52723
  have h_step_36865 : aux_sym_1914 (w s) = (‖s‖ ^ m) ^ 2 * aux_sym_1914 (V s) := by
    unfold aux_sym_1914
    rw [Finset.mul_sum]
    refine Finset.sum_congr rfl fun i _ => ?_
    rw [hwV s h_step_52723 i, norm_mul, norm_zpow, mul_pow]
  have aux_sym_8526 : Real.log (aux_sym_1914 (w s)) - (m : ℝ) * Real.log (‖s‖ ^ 2) = Real.log (aux_sym_1914 (V s)) := by
    rw [h_step_36865, Real.log_mul (by positivity) hVs.ne']
    simp only [Real.log_pow, Real.log_zpow]
    push_cast
    ring
  rw [aux_sym_8526]
  rw [Real.dist_eq] at hs
  linarith [abs_sub_abs_le_abs_sub (Real.log (aux_sym_1914 (V s))) (Real.log (aux_sym_1914 v))]

private lemma exists_of_complex_lem_10 (aux_sym_8186 : AuxNs263) {U : aux_sym_2191 X n} (hU : U.mvpolyEvalDef_9) {σ : ℂ → X}
    (hσ : U.auxDef_9398 σ) {B : X → ℝ} (hB : U.AuxNs670 B) : ∃ a : ℤ, complexEventuallyNhdsDef_13 σ B a := by
  obtain ⟨r, W, hW, h_step_9734⟩ := hB
  set w : ℂ → AuxStruct22 r := fun s i => W i (σ s) with hw
  have h_step_52181 : ∀ i, MeromorphicAt (fun s => w s i) 0 := fun i =>
    of_complex_lem_928 aux_sym_8186 hU hσ (hW i)
  have aux_sym_398 : ∀ᶠ s in 𝓝[≠] (0 : ℂ), σ s ∈ U.Ω := hσ.1.mono fun s hs => hs.2
  have aux_sym_8036 : ∃ᶠ s in 𝓝[≠] (0 : ℂ), w s ≠ 0 := by
    refine (aux_sym_398.mono fun s hs => ?_).frequently
    intro h0
    have h1 := (h_step_9734 (σ s) hs).1
    have h2 : aux_sym_273 W (σ s) = aux_sym_1914 (w s) := rfl
    rw [h2, h0] at h1
    simp [aux_sym_1914] at h1
  obtain ⟨m, V, v, hwV, hV, aux_sym_6589⟩ := complex_tendsto_ne_zero_of_frequently_lem h_step_52181 aux_sym_8036
  obtain ⟨c, hc⟩ := log_of_complex_tendsto_lem hwV hV aux_sym_6589
  refine ⟨m, c, ?_⟩
  filter_upwards [hc, aux_sym_398] with s hs h_step_44050
  rw [(h_step_9734 (σ s) h_step_44050).2]
  exact hs

omit [TopologicalSpace X] in
private lemma of_complex_lem_963 (σ : ℂ → X) : complexEventuallyNhdsDef_13 σ 0 0 :=
  ⟨0, Eventually.of_forall fun s => by simp⟩

omit [TopologicalSpace X] in
private lemma aux_lem_26980 {σ : ℂ → X} {φ ψ : X → ℝ} {a b : ℝ} (hφ : complexEventuallyNhdsDef_13 σ φ a) (hψ : complexEventuallyNhdsDef_13 σ ψ b) :
    complexEventuallyNhdsDef_13 σ (φ + ψ) (a + b) := by
  obtain ⟨c, hc⟩ := hφ
  obtain ⟨c', hc'⟩ := hψ
  refine ⟨c + c', (hc.and hc').mono fun s hs => ?_⟩
  have h := abs_add_le (φ (σ s) - a * Real.log (‖s‖ ^ 2)) (ψ (σ s) - b * Real.log (‖s‖ ^ 2))
  simp only [Pi.add_apply]
  rw [show φ (σ s) + ψ (σ s) - (a + b) * Real.log (‖s‖ ^ 2) =
    (φ (σ s) - a * Real.log (‖s‖ ^ 2)) + (ψ (σ s) - b * Real.log (‖s‖ ^ 2)) by ring]
  exact h.trans (add_le_add hs.1 hs.2)

omit [TopologicalSpace X] in
private lemma aux_lem_20623 {σ : ℂ → X} {φ : X → ℝ} {a : ℝ} (hφ : complexEventuallyNhdsDef_13 σ φ a) (t : ℝ) :
    complexEventuallyNhdsDef_13 σ (t • φ) (t * a) := by
  obtain ⟨c, hc⟩ := hφ
  refine ⟨|t| * c, hc.mono fun s hs => ?_⟩
  simp only [Pi.smul_apply, smul_eq_mul]
  rw [show t * φ (σ s) - t * a * Real.log (‖s‖ ^ 2) = t * (φ (σ s) - a * Real.log (‖s‖ ^ 2)) by ring, abs_mul]
  exact mul_le_mul_of_nonneg_left hs (abs_nonneg t)

theorem aux_lem_4342 : auxDef_4217 := by
  intro aux_sym_8186 n X _ U hU
  refine ⟨fun σ hσ => ⟨fun f hf => of_complex_lem_928 aux_sym_8186 hU hσ hf, ?_, ?_⟩,
    fun k Y _ V ι hV hι hmaps h_step_40667 => ⟨?_, fun f hf => MvpolyComplexNs12.of_complex_continuous_lem_2 aux_sym_8186 hU hV hι hmaps h_step_40667 hf, ?_, ?_⟩⟩
  · rintro φ ⟨B, B', hB, hB', rfl⟩
    obtain ⟨a, ha⟩ := exists_of_complex_lem_10 aux_sym_8186 hU hσ hB
    obtain ⟨b, hb⟩ := exists_of_complex_lem_10 aux_sym_8186 hU hσ hB'
    refine ⟨a - b, ?_⟩
    have h := aux_lem_26980 ha (aux_lem_20623 hb (-1))
    rw [neg_one_smul, ← sub_eq_add_neg] at h
    push_cast
    convert h using 1
    ring
  · intro φ hφ
    induction hφ using Submodule.span_induction with
    | mem B hB =>
      obtain ⟨a, ha⟩ := exists_of_complex_lem_10 aux_sym_8186 hU hσ hB
      exact ⟨a, ha⟩
    | zero => exact ⟨0, of_complex_lem_963 σ⟩
    | add φ ψ _ _ hφ hψ =>
      obtain ⟨a, ha⟩ := hφ
      obtain ⟨b, hb⟩ := hψ
      exact ⟨a + b, aux_lem_26980 ha hb⟩
    | smul t φ _ hφ =>
      obtain ⟨a, ha⟩ := hφ
      exact ⟨t * a, aux_lem_20623 ha t⟩
  · intro σ hσ
    refine ⟨?_, fun i => of_complex_lem_928 aux_sym_8186 hV hσ (h_step_40667 i)⟩
    filter_upwards [eventually_eventually_nhdsWithin.2 hσ.1, self_mem_nhdsWithin] with s hs hs0
    rw [nhdsWithin_eq_nhds.2 (isOpen_compl_singleton.mem_nhds hs0)] at hs
    obtain ⟨hc, hm⟩ := hs.self_of_nhds
    exact ⟨(hι _ hm).tendsto.comp (tendsto_nhdsWithin_iff.2 ⟨hc, hs.mono fun t ht => ht.2⟩), hmaps hm⟩
  · rintro B ⟨r, W, hW, h_step_9734⟩
    exact ⟨r, fun i => W i ∘ ι, fun i => MvpolyComplexNs12.of_complex_continuous_lem_2 aux_sym_8186 hU hV hι hmaps h_step_40667 (hW i),
      fun y hy => h_step_9734 (ι y) (hmaps hy)⟩
  · intro φ hφ
    have h_step_31574 : ∀ B, U.AuxNs670 B → V.AuxNs670 (B ∘ ι) := fun B ⟨r, W, hW, h_step_9734⟩ =>
      ⟨r, fun i => W i ∘ ι, fun i => MvpolyComplexNs12.of_complex_continuous_lem_2 aux_sym_8186 hU hV hι hmaps h_step_40667 (hW i),
        fun y hy => h_step_9734 (ι y) (hmaps hy)⟩
    induction hφ using Submodule.span_induction with
    | mem B hB => exact Submodule.subset_span (h_step_31574 B hB)
    | zero => exact Submodule.zero_mem _
    | add φ ψ _ _ hφ hψ => exact Submodule.add_mem _ hφ hψ
    | smul t φ _ hφ => exact Submodule.smul_mem _ t hφ

end aux_sym_5167.aux_sym_7962.AuxNs896
