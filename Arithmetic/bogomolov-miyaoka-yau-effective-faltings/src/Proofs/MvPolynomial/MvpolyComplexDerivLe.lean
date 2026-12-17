import Proofs.General.AuxLemmas812

noncomputable section

open Set Filter Topology

namespace aux_sym_5167.aux_sym_7962.AuxNs896.MvpolyComplexNs12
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

theorem of_complex_continuous_lem_2 (aux_sym_8186 : AuxNs263) {Y : Type} [TopologicalSpace Y] {k : ℕ} {U : aux_sym_2191 X n}
    {V : aux_sym_2191 Y k} {ι : Y → X} (hU : U.mvpolyEvalDef_9) (hV : V.mvpolyEvalDef_9) (hι : ContinuousOn ι V.Ω)
    (hmaps : MapsTo ι V.Ω U.Ω) (h_step_40667 : ∀ i, V.AuxNs3221 fun y => U.p (ι y) i) {f : X → ℂ}
    (hf : U.AuxNs3221 f) : V.AuxNs3221 (f ∘ ι) := by
  have aux_sym_10523 := aux_sym_8186.aux_sym_8886 n X U hU
  have aux_sym_3085 := aux_sym_8186.aux_sym_11016 k Y V hV
  have h_step_52819 : V.aux_sym_8435 (f ∘ ι) := by
    intro O τ hτ ξ hξ
    have h_step_10061 : O ∈ 𝓝 ξ := hτ.1.mem_nhds hξ
    have hx : ι (τ ξ) ∈ U.Ω := hmaps (hτ.2.2 ξ hξ).1
    obtain ⟨O', ρ, hρ, h_step_39211, h_step_55826, h_step_26771⟩ := (aux_sym_10523.2.2.2.2.1 f).1 hf.1 _ hx
    have hloc := aux_sym_10523.2.2.2.1 O' ρ hρ _ h_step_39211
    rw [h_step_55826] at hloc
    have hcont : ContinuousAt (ι ∘ τ) ξ :=
      (hι.comp hτ.2.1 fun η hη => (hτ.2.2 η hη).1).continuousAt h_step_10061
    have htend : Tendsto (ι ∘ τ) (𝓝 ξ) (𝓝[U.Ω] (ι (τ ξ))) := by
      refine tendsto_nhdsWithin_iff.2 ⟨hcont, ?_⟩
      filter_upwards [h_step_10061] with η hη using hmaps (hτ.2.2 η hη).1
    have heq : ∀ᶠ η in 𝓝 ξ, ρ (U.p (ι (τ η))) = ι (τ η) := htend.eventually hloc
    have hpd : DifferentiableAt ℂ (fun η => U.p (ι (τ η))) ξ :=
      differentiableAt_pi.2 fun i => ((h_step_40667 i).1 O τ hτ).differentiableAt h_step_10061
    have hfd : DifferentiableAt ℂ (f ∘ ρ) (U.p (ι (τ ξ))) := h_step_26771.differentiableAt (hρ.1.mem_nhds h_step_39211)
    refine ((hfd.comp ξ hpd).congr_of_eventuallyEq ?_).differentiableWithinAt
    filter_upwards [heq] with η hη
    simp only [Function.comp_apply, hη]
  have hD : V.AuxNs3221 fun y => MvPolynomial.eval (U.p (ι y)) U.Δ :=
    mvpoly_eval_of_complex_lem_5 aux_sym_8186 hV (fun i y => U.p (ι y) i) h_step_40667 U.Δ
  have h_step_12262 : V.AuxNs3221 (fun y => MvPolynomial.eval (U.p (ι y)) U.Δ)⁻¹ :=
    aux_sym_3085.2.2.2.2.1 _ hD fun y hy => hU.2.1 _ (hmaps hy)
  obtain ⟨b, C, hC⟩ := hf.2
  have h_step_36865 : AuxNs3725 V fun y => 1 + aux_sym_1914 (U.p (ι y)) :=
    (AuxNs3725.const V zero_le_one).add (AuxNs3725.aux_sym_39 Finset.univ _ fun i _ =>
      (AuxNs3725.aux_lem_13715 (h_step_40667 i)).pow (fun _ _ => norm_nonneg _) 2)
  have hB : AuxNs3725 V fun y => ‖(fun y => MvPolynomial.eval (U.p (ι y)) U.Δ)⁻¹ y‖ ^ b *
      (max C 0 * (1 + aux_sym_1914 (U.p (ι y))) ^ (b * (U.Δ.totalDegree + 1))) :=
    ((AuxNs3725.aux_lem_13715 h_step_12262).pow (fun _ _ => norm_nonneg _) b).mul
      ((AuxNs3725.const V (le_max_right C 0)).mul
        (h_step_36865.pow (fun y _ => zero_le_one.trans (aux_le_lem_1620 _)) _)
        fun y _ => pow_nonneg (zero_le_one.trans (aux_le_lem_1620 _)) _)
      fun y _ => mul_nonneg (le_max_right C 0) (pow_nonneg (zero_le_one.trans (aux_le_lem_1620 _)) _)
  refine AuxNs3725.aux_sym_11016 h_step_52819 (hB.mono fun y hy => ?_)
  have hΔ : MvPolynomial.eval (U.p (ι y)) U.Δ ≠ 0 := hU.2.1 _ (hmaps hy)
  have h := hC (ι y) (hmaps hy)
  have hs0 : 0 ≤ (1 + aux_sym_1914 (U.p (ι y))) ^ (b * (U.Δ.totalDegree + 1)) :=
    pow_nonneg (zero_le_one.trans (aux_le_lem_1620 _)) _
  have hD0 : 0 < ‖MvPolynomial.eval (U.p (ι y)) U.Δ‖ := norm_pos_iff.2 hΔ
  simp only [Pi.inv_apply, norm_inv, Function.comp_apply]
  calc ‖f (ι y)‖ = (‖MvPolynomial.eval (U.p (ι y)) U.Δ‖⁻¹) ^ b *
        (‖MvPolynomial.eval (U.p (ι y)) U.Δ‖ ^ b * ‖f (ι y)‖) := by
          rw [← mul_assoc, ← mul_pow, inv_mul_cancel₀ hD0.ne', one_pow, one_mul]
    _ ≤ _ := mul_le_mul_of_nonneg_left (h.trans (mul_le_mul_of_nonneg_right (le_max_left _ _) hs0))
          (pow_nonneg (inv_nonneg.2 (norm_nonneg _)) _)

end aux_sym_5167.aux_sym_7962.AuxNs896.MvpolyComplexNs12
