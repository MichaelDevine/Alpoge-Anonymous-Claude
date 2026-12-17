import Proofs.Measure.MeasureMvpolyLinIndep

noncomputable section

open Set Filter Topology

namespace aux_sym_5167.aux_sym_7962.aux_sym_116
open AuxNs5459 (AuxStruct22 aux_sym_1914)

variable {X : Type} {n : ℕ}

private lemma aux_le_lem_1620 (v : AuxStruct22 n) : 1 ≤ 1 + aux_sym_1914 v :=
  le_add_of_nonneg_right (Finset.sum_nonneg fun _ _ => by positivity)

private lemma norm_le_lem_10 (v : AuxStruct22 n) (i : Fin n) : ‖v i‖ ≤ 1 + aux_sym_1914 v := by
  have h : ‖v i‖ ^ 2 ≤ aux_sym_1914 v :=
    Finset.single_le_sum (f := fun j => ‖v j‖ ^ 2) (fun _ _ => by positivity) (Finset.mem_univ i)
  nlinarith [sq_nonneg (‖v i‖ - 1), norm_nonneg (v i)]

private lemma norm_eval_le_lem (Q : MvPolynomial (Fin n) ℂ) :
    ∃ K : ℝ, 0 ≤ K ∧ ∀ ξ : AuxStruct22 n, ‖MvPolynomial.eval ξ Q‖ ≤ K * (1 + aux_sym_1914 ξ) ^ Q.totalDegree := by
  refine ⟨∑ m ∈ Q.support, ‖Q.coeff m‖, Finset.sum_nonneg fun _ _ => norm_nonneg _, fun ξ => ?_⟩
  rw [MvPolynomial.eval_eq', Finset.sum_mul]
  refine (norm_sum_le _ _).trans (Finset.sum_le_sum fun m hm => ?_)
  rw [norm_mul, norm_prod]
  refine mul_le_mul_of_nonneg_left ?_ (norm_nonneg _)
  calc ∏ i, ‖ξ i ^ m i‖ ≤ ∏ i, (1 + aux_sym_1914 ξ) ^ m i := by
        gcongr with i
        rw [norm_pow]
        exact pow_le_pow_left₀ (norm_nonneg _) (norm_le_lem_10 ξ i) _
    _ = (1 + aux_sym_1914 ξ) ^ ∑ i, m i := Finset.prod_pow_eq_pow_sum _ _ _
    _ ≤ (1 + aux_sym_1914 ξ) ^ Q.totalDegree := by
        refine pow_le_pow_right₀ (aux_le_lem_1620 ξ) ?_
        have h := MvPolynomial.le_totalDegree hm
        rwa [Finsupp.sum_fintype _ _ fun _ => rfl] at h

private def AuxNs3725 (W : aux_sym_2191 X n) (φ : X → ℝ) : Prop :=
  ∃ (a b : ℕ) (C : ℝ), 0 ≤ C ∧ ∀ x ∈ W.Ω,
    ‖MvPolynomial.eval (W.p x) W.Δ‖ ^ a * φ x ≤ C * (1 + aux_sym_1914 (W.p x)) ^ b

private lemma AuxNs3725.mono {W : aux_sym_2191 X n} {φ ψ : X → ℝ} (hφ : AuxNs3725 W φ)
    (h : ∀ x ∈ W.Ω, ψ x ≤ φ x) : AuxNs3725 W ψ := by
  obtain ⟨a, b, C, aux_sym_9176, hC⟩ := hφ
  exact ⟨a, b, C, aux_sym_9176, fun x hx =>
    (mul_le_mul_of_nonneg_left (h x hx) (pow_nonneg (norm_nonneg _) _)).trans (hC x hx)⟩

private lemma AuxNs3725.const (W : aux_sym_2191 X n) {c : ℝ} (hc : 0 ≤ c) :
    AuxNs3725 W fun _ => c :=
  ⟨0, 0, c, hc, fun x _ => by simp⟩

private lemma AuxNs3725.mul {W : aux_sym_2191 X n} {φ ψ : X → ℝ} (hφ : AuxNs3725 W φ)
    (hψ : AuxNs3725 W ψ) (h_step_43690 : ∀ x ∈ W.Ω, 0 ≤ ψ x) : AuxNs3725 W fun x => φ x * ψ x := by
  obtain ⟨a, b, C, aux_sym_9176, hC⟩ := hφ
  obtain ⟨a', b', C', h_step_35525, hC'⟩ := hψ
  refine ⟨a + a', b + b', C * C', mul_nonneg aux_sym_9176 h_step_35525, fun x hx => ?_⟩
  have hs := zero_le_one.trans (aux_le_lem_1620 (W.p x))
  calc ‖MvPolynomial.eval (W.p x) W.Δ‖ ^ (a + a') * (φ x * ψ x)
        = (‖MvPolynomial.eval (W.p x) W.Δ‖ ^ a * φ x) * (‖MvPolynomial.eval (W.p x) W.Δ‖ ^ a' * ψ x) := by
          ring
    _ ≤ (C * (1 + aux_sym_1914 (W.p x)) ^ b) * (C' * (1 + aux_sym_1914 (W.p x)) ^ b') :=
        mul_le_mul (hC x hx) (hC' x hx) (mul_nonneg (pow_nonneg (norm_nonneg _) _) (h_step_43690 x hx))
          (mul_nonneg aux_sym_9176 (pow_nonneg hs _))
    _ = C * C' * (1 + aux_sym_1914 (W.p x)) ^ (b + b') := by ring

private lemma AuxNs3725.pow {W : aux_sym_2191 X n} {φ : X → ℝ} (hφ : AuxNs3725 W φ)
    (h_step_1004 : ∀ x ∈ W.Ω, 0 ≤ φ x) (k : ℕ) : AuxNs3725 W fun x => φ x ^ k := by
  induction k with
  | zero => exact AuxNs3725.mono (AuxNs3725.const W zero_le_one) fun x _ => by simp
  | succ k ih =>
    exact AuxNs3725.mono (AuxNs3725.mul ih hφ h_step_1004) fun x _ => le_of_eq (pow_succ _ _)

private lemma AuxNs3725.add {W : aux_sym_2191 X n} {φ ψ : X → ℝ} (hφ : AuxNs3725 W φ)
    (hψ : AuxNs3725 W ψ) : AuxNs3725 W fun x => φ x + ψ x := by
  obtain ⟨K, hK0, hK⟩ := norm_eval_le_lem W.Δ
  obtain ⟨a, b, C, aux_sym_9176, hC⟩ := hφ
  obtain ⟨a', b', C', h_step_35525, hC'⟩ := hψ
  refine ⟨a + a', W.Δ.totalDegree * (a + a') + b + b', K ^ a' * C + K ^ a * C', by positivity,
    fun x hx => ?_⟩
  have hs := aux_le_lem_1620 (W.p x)
  have hs0 : 0 ≤ 1 + aux_sym_1914 (W.p x) := zero_le_one.trans hs
  have hD := hK (W.p x)
  have hD0 := norm_nonneg (MvPolynomial.eval (W.p x) W.Δ)
  set D := ‖MvPolynomial.eval (W.p x) W.Δ‖
  set s := 1 + aux_sym_1914 (W.p x)
  set d := W.Δ.totalDegree
  have e1 : D ^ a' * (D ^ a * φ x) ≤ K ^ a' * C * s ^ (d * (a + a') + b + b') :=
    calc D ^ a' * (D ^ a * φ x) ≤ D ^ a' * (C * s ^ b) :=
          mul_le_mul_of_nonneg_left (hC x hx) (pow_nonneg hD0 _)
      _ ≤ (K * s ^ d) ^ a' * (C * s ^ b) :=
          mul_le_mul_of_nonneg_right (pow_le_pow_left₀ hD0 hD _) (mul_nonneg aux_sym_9176 (pow_nonneg hs0 _))
      _ = K ^ a' * C * s ^ (d * a' + b) := by ring
      _ ≤ K ^ a' * C * s ^ (d * (a + a') + b + b') :=
          mul_le_mul_of_nonneg_left (pow_le_pow_right₀ hs (by nlinarith))
            (mul_nonneg (pow_nonneg hK0 _) aux_sym_9176)
  have e2 : D ^ a * (D ^ a' * ψ x) ≤ K ^ a * C' * s ^ (d * (a + a') + b + b') :=
    calc D ^ a * (D ^ a' * ψ x) ≤ D ^ a * (C' * s ^ b') :=
          mul_le_mul_of_nonneg_left (hC' x hx) (pow_nonneg hD0 _)
      _ ≤ (K * s ^ d) ^ a * (C' * s ^ b') :=
          mul_le_mul_of_nonneg_right (pow_le_pow_left₀ hD0 hD _) (mul_nonneg h_step_35525 (pow_nonneg hs0 _))
      _ = K ^ a * C' * s ^ (d * a + b') := by ring
      _ ≤ K ^ a * C' * s ^ (d * (a + a') + b + b') :=
          mul_le_mul_of_nonneg_left (pow_le_pow_right₀ hs (by nlinarith))
            (mul_nonneg (pow_nonneg hK0 _) h_step_35525)
  calc D ^ (a + a') * (φ x + ψ x) = D ^ a' * (D ^ a * φ x) + D ^ a * (D ^ a' * ψ x) := by ring
    _ ≤ _ := by linarith

private lemma AuxNs3725.aux_sym_39 {W : aux_sym_2191 X n} {ι : Type} (s : Finset ι) (φ : ι → X → ℝ)
    (h : ∀ i ∈ s, AuxNs3725 W (φ i)) : AuxNs3725 W fun x => ∑ i ∈ s, φ i x := by
  classical
  induction s using Finset.induction_on with
  | empty => exact AuxNs3725.mono (AuxNs3725.const W le_rfl) fun x _ => by simp
  | insert i s hi ih =>
    refine AuxNs3725.mono (AuxNs3725.add (h i (Finset.mem_insert_self i s))
      (ih fun j hj => h j (Finset.mem_insert_of_mem hj))) fun x _ => le_of_eq ?_
    rw [Finset.sum_insert hi]

variable [TopologicalSpace X]

private lemma AuxNs3725.aux_lem_13715 {W : aux_sym_2191 X n} {g : X → ℂ} (hg : W.AuxNs3221 g) :
    AuxNs3725 W fun x => ‖g x‖ := by
  obtain ⟨a, C, hC⟩ := hg.2
  refine ⟨a, a * (W.Δ.totalDegree + 1), max C 0, le_max_right _ _, fun x hx => (hC x hx).trans ?_⟩
  exact mul_le_mul_of_nonneg_right (le_max_left _ _)
    (pow_nonneg (zero_le_one.trans (aux_le_lem_1620 _)) _)

private lemma AuxNs3725.aux_sym_11016 {W : aux_sym_2191 X n} {f : X → ℂ} (hf : W.aux_sym_8435 f)
    (hb : AuxNs3725 W fun x => ‖f x‖) : W.AuxNs3221 f := by
  obtain ⟨K, hK0, hK⟩ := norm_eval_le_lem W.Δ
  obtain ⟨a, b, C, aux_sym_9176, hC⟩ := hb
  refine ⟨hf, a + b, K ^ b * C, fun x hx => ?_⟩
  have hs := aux_le_lem_1620 (W.p x)
  have hs0 : 0 ≤ 1 + aux_sym_1914 (W.p x) := zero_le_one.trans hs
  have hD := hK (W.p x)
  have hD0 := norm_nonneg (MvPolynomial.eval (W.p x) W.Δ)
  set D := ‖MvPolynomial.eval (W.p x) W.Δ‖
  set s := 1 + aux_sym_1914 (W.p x)
  set d := W.Δ.totalDegree
  calc D ^ (a + b) * ‖f x‖ = D ^ b * (D ^ a * ‖f x‖) := by ring
    _ ≤ D ^ b * (C * s ^ b) := mul_le_mul_of_nonneg_left (hC x hx) (pow_nonneg hD0 _)
    _ ≤ (K * s ^ d) ^ b * (C * s ^ b) :=
        mul_le_mul_of_nonneg_right (pow_le_pow_left₀ hD0 hD _) (mul_nonneg aux_sym_9176 (pow_nonneg hs0 _))
    _ = K ^ b * C * s ^ (b * (d + 1)) := by ring
    _ ≤ K ^ b * C * s ^ ((a + b) * (d + 1)) :=
        mul_le_mul_of_nonneg_left (pow_le_pow_right₀ hs (by nlinarith))
          (mul_nonneg (pow_nonneg hK0 _) aux_sym_9176)

private lemma mvpoly_eval_of_complex_lem_5 (aux_sym_8186 : AuxNs263) {W : aux_sym_2191 X n} (hW : W.mvpolyEvalDef_9) {m : ℕ}
    (t : Fin m → X → ℂ) (ht : ∀ i, W.AuxNs3221 (t i)) (Q : MvPolynomial (Fin m) ℂ) :
    W.AuxNs3221 fun x => MvPolynomial.eval (fun i => t i x) Q := by
  have L := aux_sym_8186.aux_sym_11016 n X W hW
  induction Q using MvPolynomial.induction_on with
  | C c => exact L.2.2.1 _ _ (L.1 (MvPolynomial.C c)) fun x _ => by simp
  | add p q hp hq => exact L.2.2.1 _ _ (L.2.1 _ _ hp hq).1 fun x _ => by simp
  | mul_X p i hp => exact L.2.2.1 _ _ (L.2.1 _ _ hp (ht i)).2 fun x _ => by simp

private lemma of_complex_lem_738 (aux_sym_8186 : AuxNs263) {U V T : aux_sym_2191 X n} {J : X → ℂ}
    (hU : U.mvpolyEvalDef_9) (hV : U.auxDef_8378 V J) (hT : U.auxDef_8378 T 1) (h_step_18917 : T.p = U.p)
    (h_step_24441 : T.Ω ⊆ V.Ω) : V.auxDef_8378 T fun x => (J x)⁻¹ := by
  have hVs : V.mvpolyEvalDef_9 := hV.1
  have hTs : T.mvpolyEvalDef_9 := hT.1
  obtain ⟨h, hh, h_step_38991, h_step_40667⟩ := hV.2.2.1
  have hUV : ∀ f, U.AuxNs3221 f → V.AuxNs3221 f := hV.2.2.2.1
  have h_step_35628 : ∀ x ∈ V.Ω, J x ≠ 0 := hV.2.2.2.2.2.1
  have h_step_42791 := hV.2.2.2.2.2.2
  obtain ⟨g, hg, h_step_38237, -⟩ := hT.2.2.1
  have hUT : ∀ f, U.AuxNs3221 f → T.AuxNs3221 f := hT.2.2.2.1
  have h_step_23220 : ∀ x ∈ V.Ω, x ∈ U.Ω ∧ h x ≠ 0 := fun x hx => by rw [h_step_38991] at hx; exact hx
  have hTU : ∀ x ∈ T.Ω, x ∈ U.Ω := fun x hx => (h_step_23220 x (h_step_24441 hx)).1
  have LU := aux_sym_8186.aux_sym_11016 n X U hU
  have LT := aux_sym_8186.aux_sym_11016 n X T hTs
  have aux_sym_10523 := aux_sym_8186.aux_sym_8886 n X U hU
  have aux_sym_8216 := aux_sym_8186.aux_sym_8886 n X V hVs
  have hpU : ∀ i, U.AuxNs3221 fun x => U.p x i := fun i =>
    LU.2.2.1 _ _ (LU.1 (MvPolynomial.X i)) fun x _ => by simp
  have h_step_30129 : ∀ (O : Set (AuxStruct22 n)) (ρ : AuxStruct22 n → X), U.auxDef_2664 O ρ → ∀ η ∈ O, ρ η ∈ V.Ω →
      DifferentiableAt ℂ (V.p ∘ ρ) η := by
    intro O ρ hρ η hη h_step_16262
    have h_step_9121 : O ∈ 𝓝 η := hρ.1.mem_nhds hη
    have h_step_3438 : DifferentiableAt ℂ (h ∘ ρ) η := (hh.1 O ρ hρ).differentiableAt h_step_9121
    have aux_sym_8036 : ∀ᶠ ζ in 𝓝 η, ρ ζ ∈ V.Ω := by
      filter_upwards [h_step_9121, h_step_3438.continuousAt.eventually_ne (h_step_23220 _ h_step_16262).2] with ζ hζ hζ'
      rw [h_step_38991]
      exact ⟨(hρ.2.2 ζ hζ).1, hζ'⟩
    refine differentiableAt_pi.2 fun i => ?_
    obtain ⟨aux_sym_4494, hfi, h_step_6054⟩ := h_step_40667 i
    have h_step_8985 : DifferentiableAt ℂ (aux_sym_4494 ∘ ρ) η := (hfi.1 O ρ hρ).differentiableAt h_step_9121
    refine (h_step_8985.mul (h_step_3438.inv (h_step_23220 _ h_step_16262).2)).congr_of_eventuallyEq ?_
    filter_upwards [aux_sym_8036] with ζ hζ
    show _ = aux_sym_4494 (ρ ζ) * (h (ρ ζ))⁻¹
    rw [← div_eq_mul_inv]
    exact eq_div_of_mul_eq (h_step_23220 _ hζ).2 (h_step_6054 _ hζ)
  have hpT : ∀ i, T.AuxNs3221 fun x => V.p x i := by
    intro i
    obtain ⟨aux_sym_4494, hfi, h_step_6054⟩ := h_step_40667 i
    have hinv : T.AuxNs3221 h⁻¹ := LT.2.2.2.2.1 h (hUT h hh) fun x hx => (h_step_23220 x (h_step_24441 hx)).2
    refine LT.2.2.1 _ _ (LT.2.1 _ _ (hUT aux_sym_4494 hfi) hinv).2 fun x hx => ?_
    simp only [Pi.mul_apply, Pi.inv_apply]
    rw [← h_step_6054 x (h_step_24441 hx), mul_inv_cancel_right₀ (h_step_23220 x (h_step_24441 hx)).2]
  have h_step_43910 : ∀ f, V.AuxNs3221 f → T.AuxNs3221 f := by
    intro f hf
    have h_step_52819 : T.aux_sym_8435 f := by
      intro O σ hσ ξ hξ
      have h_step_21001 : U.auxDef_2664 O σ := ⟨hσ.1, hσ.2.1, fun ζ hζ =>
        ⟨hTU _ (hσ.2.2 ζ hζ).1, by rw [← h_step_18917]; exact (hσ.2.2 ζ hζ).2⟩⟩
      have hx₀ : σ ξ ∈ V.Ω := h_step_24441 (hσ.2.2 ξ hξ).1
      obtain ⟨O', τ, hτ, h_step_54869, h_step_2274, hfτ⟩ := (aux_sym_8216.2.2.2.2.1 f).1 hf.1 (σ ξ) hx₀
      have h_step_44830 : Tendsto σ (𝓝 ξ) (𝓝[V.Ω] (σ ξ)) :=
        tendsto_nhdsWithin_iff.2 ⟨hσ.2.1.continuousAt (hσ.1.mem_nhds hξ),
          eventually_of_mem (hσ.1.mem_nhds hξ) fun ζ hζ => h_step_24441 (hσ.2.2 ζ hζ).1⟩
      have aux_sym_398 : ∀ᶠ ζ in 𝓝 ξ, τ (V.p (σ ζ)) = σ ζ := by
        have hl := aux_sym_8216.2.2.2.1 O' τ hτ (V.p (σ ξ)) h_step_54869
        rw [h_step_2274] at hl
        exact h_step_44830.eventually hl
      have hd : DifferentiableAt ℂ ((f ∘ τ) ∘ (V.p ∘ σ)) ξ :=
        (hfτ.differentiableAt (hτ.1.mem_nhds h_step_54869)).comp ξ (h_step_30129 O σ h_step_21001 ξ hξ hx₀)
      refine (hd.congr_of_eventuallyEq ?_).differentiableWithinAt
      filter_upwards [aux_sym_398] with ζ hζ
      simp only [Function.comp_apply, hζ]
    refine AuxNs3725.aux_sym_11016 h_step_52819 ?_
    obtain ⟨a, C, hC⟩ := hf.2
    have h_step_36501 : ∀ x ∈ T.Ω, MvPolynomial.eval (V.p x) V.Δ ≠ 0 := fun x hx => hVs.2.1 x (h_step_24441 hx)
    have hΔ : T.AuxNs3221 (fun x => MvPolynomial.eval (V.p x) V.Δ)⁻¹ :=
      LT.2.2.2.2.1 _ (mvpoly_eval_of_complex_lem_5 aux_sym_8186 hTs (fun i x => V.p x i) hpT V.Δ) h_step_36501
    have hs : AuxNs3725 T fun x => 1 + aux_sym_1914 (V.p x) :=
      AuxNs3725.add (AuxNs3725.const T zero_le_one)
        (AuxNs3725.aux_sym_39 Finset.univ (fun i x => ‖V.p x i‖ ^ 2) fun i _ =>
          AuxNs3725.pow (AuxNs3725.aux_lem_13715 (hpT i)) (fun _ _ => norm_nonneg _) 2)
    have hb := AuxNs3725.mul
      (AuxNs3725.pow (AuxNs3725.aux_lem_13715 hΔ) (fun _ _ => norm_nonneg _) a)
      (AuxNs3725.mul (AuxNs3725.const T (abs_nonneg C))
        (AuxNs3725.pow hs (fun x _ => zero_le_one.trans (aux_le_lem_1620 _))
          (a * (V.Δ.totalDegree + 1)))
        fun x _ => pow_nonneg (zero_le_one.trans (aux_le_lem_1620 _)) _)
      fun x _ => mul_nonneg (abs_nonneg C) (pow_nonneg (zero_le_one.trans (aux_le_lem_1620 _)) _)
    refine AuxNs3725.mono hb fun x hx => ?_
    have hD := h_step_36501 x hx
    have hx' := hC x (h_step_24441 hx)
    set D := MvPolynomial.eval (V.p x) V.Δ
    simp only [Pi.inv_apply]
    calc ‖f x‖ = ‖D⁻¹‖ ^ a * (‖D‖ ^ a * ‖f x‖) := by
          rw [← mul_assoc, ← mul_pow, ← norm_mul, inv_mul_cancel₀ hD, norm_one, one_pow, one_mul]
      _ ≤ ‖D⁻¹‖ ^ a * (|C| * (1 + aux_sym_1914 (V.p x)) ^ (a * (V.Δ.totalDegree + 1))) :=
          mul_le_mul_of_nonneg_left (hx'.trans (mul_le_mul_of_nonneg_right (le_abs_self C)
            (pow_nonneg (zero_le_one.trans (aux_le_lem_1620 _)) _))) (pow_nonneg (norm_nonneg _) _)
  refine ⟨hTs, hT.2.1, ⟨g, hUV g hg, ?_, fun i => ⟨fun x => U.p x i * g x,
    hUV _ (LU.2.1 _ _ (hpU i) hg).2, fun x _ => by rw [h_step_18917]⟩⟩, h_step_43910,
    LT.2.2.2.2.1 J (h_step_43910 J hV.2.2.2.2.1) (fun x hx => h_step_35628 x (h_step_24441 hx)),
    fun x hx => inv_ne_zero (h_step_35628 x (h_step_24441 hx)), ?_⟩
  · ext x
    refine ⟨fun hx => ⟨h_step_24441 hx, ?_⟩, fun hx => ?_⟩
    · rw [h_step_38237] at hx
      exact hx.2
    · rw [h_step_38237]
      exact ⟨(h_step_23220 x hx.1).1, hx.2⟩
  · intro O σ hσ ξ hξ h_step_52940
    have hxV : σ ξ ∈ V.Ω := h_step_24441 h_step_52940
    obtain ⟨O', ρ, hρ, h_step_54869, h_step_55826, -⟩ :=
      (aux_sym_10523.2.2.2.2.1 0).1 (fun _ _ _ => differentiableOn_const 0) (σ ξ) (h_step_23220 _ hxV).1
    have h_step_49780 : ρ (U.p (σ ξ)) ∈ V.Ω := by rw [h_step_55826]; exact hxV
    have h_step_55963 : DifferentiableAt ℂ (V.p ∘ ρ) (U.p (σ ξ)) := h_step_30129 O' ρ hρ _ h_step_54869 h_step_49780
    have aux_sym_6395 : (fderiv ℂ (V.p ∘ ρ) (U.p (σ ξ))).det = J (σ ξ) := by
      have hj := h_step_42791 O' ρ hρ _ h_step_54869 h_step_49780
      rwa [h_step_55826] at hj
    have h_step_43943 : DifferentiableAt ℂ (U.p ∘ σ) ξ := differentiableAt_pi.2 fun i =>
      ((hUV _ (hpU i)).1 O σ hσ).differentiableAt (hσ.1.mem_nhds hξ)
    have h_step_44830 : Tendsto σ (𝓝 ξ) (𝓝[U.Ω] (σ ξ)) :=
      tendsto_nhdsWithin_iff.2 ⟨hσ.2.1.continuousAt (hσ.1.mem_nhds hξ),
        eventually_of_mem (hσ.1.mem_nhds hξ) fun ζ hζ => (h_step_23220 _ (hσ.2.2 ζ hζ).1).1⟩
    have aux_sym_398 : (V.p ∘ ρ) ∘ (U.p ∘ σ) =ᶠ[𝓝 ξ] id := by
      have hl := aux_sym_10523.2.2.2.1 O' ρ hρ (U.p (σ ξ)) h_step_54869
      rw [h_step_55826] at hl
      filter_upwards [h_step_44830.eventually hl, hσ.1.mem_nhds hξ] with ζ hζ h_step_46549
      simp only [Function.comp_apply, hζ, id_eq]
      exact (hσ.2.2 ζ h_step_46549).2
    have aux_sym_8526 := ((h_step_55963.hasFDerivAt.comp ξ h_step_43943.hasFDerivAt).congr_of_eventuallyEq aux_sym_398.symm).unique
      (hasFDerivAt_id ξ)
    have h1 : (fderiv ℂ (V.p ∘ ρ) (U.p (σ ξ))).det * (fderiv ℂ (U.p ∘ σ) ξ).det = 1 := by
      rw [ContinuousLinearMap.det, ContinuousLinearMap.det, ← LinearMap.det_comp,
        ← ContinuousLinearMap.toLinearMap_comp, aux_sym_8526, ContinuousLinearMap.coe_id, LinearMap.det_id]
    rw [h_step_18917]
    show _ = (J (σ ξ))⁻¹
    rw [← aux_sym_6395]
    exact eq_inv_of_mul_eq_one_right h1

theorem aux_lem_2052 : auxDef_12577 := by
  intro aux_sym_8186 n X _ U V V' J J' hU hV hV'
  obtain ⟨h, hh, h_step_38991, -⟩ := hV.2.2.1
  obtain ⟨h', hh', h_step_39622, -⟩ := hV'.2.2.1
  have LU := aux_sym_8186.aux_sym_11016 n X U hU.1
  have aux_sym_10523 := aux_sym_8186.aux_sym_8886 n X U hU.1
  have aux_sym_8036 : ∃ x ∈ U.Ω, (h * h') x ≠ 0 := by
    obtain ⟨x₀, hx₀⟩ := hV.2.1
    obtain ⟨x', hx'⟩ := hV'.2.1
    rw [h_step_38991] at hx₀
    rw [h_step_39622] at hx'
    have h_step_39047 := (aux_sym_10523.2.2.2.2.2.2.1 hU.2.isPreconnected h hh.1 ⟨x₀, hx₀.1, hx₀.2⟩).1
    have hnb := mem_closure_iff_nhdsWithin_neBot.1 (h_step_39047 hx'.1)
    have h1 : ∀ᶠ y in 𝓝[U.Ω] x', h' y ≠ 0 :=
      (aux_sym_10523.2.2.2.2.2.1 h' hh'.1 x' hx'.1).eventually_ne hx'.2
    have h2 := nhdsWithin_mono x' (fun y (hy : y ∈ {x ∈ U.Ω | h x ≠ 0}) => hy.1) h1
    have h3 : ∀ᶠ y in 𝓝[{x ∈ U.Ω | h x ≠ 0}] x', y ∈ {x ∈ U.Ω | h x ≠ 0} := self_mem_nhdsWithin
    obtain ⟨y, hy1, hy2⟩ := (h3.and h2).exists
    exact ⟨y, hy1.1, mul_ne_zero hy1.2 hy2⟩
  obtain ⟨⟨T, hT, h_step_18917, h_step_7668⟩, -⟩ := aux_sym_8186.fld_1417 n X U (h * h') hU (LU.2.1 h h' hh hh').2 aux_sym_8036
  obtain ⟨g, -, h_step_38237, -⟩ := hT.2.2.1
  have hTU : ∀ x ∈ T.Ω, x ∈ U.Ω := fun x hx => by rw [h_step_38237] at hx; exact hx.1
  refine ⟨T, fun x => (J x)⁻¹, fun x => (J' x)⁻¹, h_step_18917,
    of_complex_lem_738 aux_sym_8186 hU.1 hV hT h_step_18917 fun x hx => ?_,
    of_complex_lem_738 aux_sym_8186 hU.1 hV' hT h_step_18917 fun x hx => ?_⟩
  · rw [h_step_38991]; exact ⟨hTU x hx, left_ne_zero_of_mul (h_step_7668 x hx)⟩
  · rw [h_step_39622]; exact ⟨hTU x hx, right_ne_zero_of_mul (h_step_7668 x hx)⟩

end aux_sym_5167.aux_sym_7962.aux_sym_116
