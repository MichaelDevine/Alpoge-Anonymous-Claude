import Proofs.CoreArithmetic.WittSubspaceNs138CoreArithmeticEqPart2

noncomputable section

open Set Filter Topology

namespace Arithmetic2.MilnorWood.WittSubspaceNs138.PolynomialRingsNs1322
open Hyperbolic (Space2 matrixNormSumDef)

variable {X : Type} {n : ℕ}

private lemma norm_le_lem_202 (v : Space2 n) : 1 ≤ 1 + matrixNormSumDef v :=
  le_add_of_nonneg_right (Finset.sum_nonneg fun _ _ => by positivity)

private lemma norm_le_lem_32 (v : Space2 n) (i : Fin n) : ‖v i‖ ≤ 1 + matrixNormSumDef v := by
  have h : ‖v i‖ ^ 2 ≤ matrixNormSumDef v :=
    Finset.single_le_sum (f := fun j => ‖v j‖ ^ 2) (fun _ _ => by positivity) (Finset.mem_univ i)
  nlinarith [sq_nonneg (‖v i‖ - 1), norm_nonneg (v i)]

private lemma mvpoly_poly_tot_deg_le_lem_186 (Q : MvPolynomial (Fin n) ℂ) :
    ∃ K : ℝ, 0 ≤ K ∧ ∀ ξ : Space2 n, ‖MvPolynomial.eval ξ Q‖ ≤ K * (1 + matrixNormSumDef ξ) ^ Q.totalDegree := by
  refine ⟨∑ m ∈ Q.support, ‖Q.coeff m‖, Finset.sum_nonneg fun _ _ => norm_nonneg _, fun ξ => ?_⟩
  rw [MvPolynomial.eval_eq', Finset.sum_mul]
  refine (norm_sum_le _ _).trans (Finset.sum_le_sum fun m hm => ?_)
  rw [norm_mul, norm_prod]
  refine mul_le_mul_of_nonneg_left ?_ (norm_nonneg _)
  calc ∏ i, ‖ξ i ^ m i‖ ≤ ∏ i, (1 + matrixNormSumDef ξ) ^ m i := by
        gcongr with i
        rw [norm_pow]
        exact pow_le_pow_left₀ (norm_nonneg _) (norm_le_lem_32 ξ i) _
    _ = (1 + matrixNormSumDef ξ) ^ ∑ i, m i := Finset.prod_pow_eq_pow_sum _ _ _
    _ ≤ (1 + matrixNormSumDef ξ) ^ Q.totalDegree := by
        refine pow_le_pow_right₀ (norm_le_lem_202 ξ) ?_
        have h := MvPolynomial.le_totalDegree hm
        rwa [Finsupp.sum_fintype _ _ fun _ => rfl] at h

private def MatrixLinearNs1500 (W : MatrixLinearNs626 X n) (φ : X → ℝ) : Prop :=
  ∃ (a b : ℕ) (C : ℝ), 0 ≤ C ∧ ∀ x ∈ W.Ω,
    ‖MvPolynomial.eval (W.p x) W.Δ‖ ^ a * φ x ≤ C * (1 + matrixNormSumDef (W.p x)) ^ b

private lemma MatrixLinearNs1500.mono {W : MatrixLinearNs626 X n} {φ ψ : X → ℝ} (hφ : MatrixLinearNs1500 W φ)
    (h : ∀ x ∈ W.Ω, ψ x ≤ φ x) : MatrixLinearNs1500 W ψ := by
  obtain ⟨a, b, C, val_fld_5594, hC⟩ := hφ
  exact ⟨a, b, C, val_fld_5594, fun x hx =>
    (mul_le_mul_of_nonneg_left (h x hx) (pow_nonneg (norm_nonneg _) _)).trans (hC x hx)⟩

private lemma MatrixLinearNs1500.const (W : MatrixLinearNs626 X n) {c : ℝ} (hc : 0 ≤ c) :
    MatrixLinearNs1500 W fun _ => c :=
  ⟨0, 0, c, hc, fun x _ => by simp⟩

private lemma MatrixLinearNs1500.mul {W : MatrixLinearNs626 X n} {φ ψ : X → ℝ} (hφ : MatrixLinearNs1500 W φ)
    (hψ : MatrixLinearNs1500 W ψ) (h_ne_zero_hyp_1598 : ∀ x ∈ W.Ω, 0 ≤ ψ x) : MatrixLinearNs1500 W fun x => φ x * ψ x := by
  obtain ⟨a, b, C, val_fld_5594, hC⟩ := hφ
  obtain ⟨a', b', C', h_step_hyp_40238, hC'⟩ := hψ
  refine ⟨a + a', b + b', C * C', mul_nonneg val_fld_5594 h_step_hyp_40238, fun x hx => ?_⟩
  have hs := zero_le_one.trans (norm_le_lem_202 (W.p x))
  calc ‖MvPolynomial.eval (W.p x) W.Δ‖ ^ (a + a') * (φ x * ψ x)
        = (‖MvPolynomial.eval (W.p x) W.Δ‖ ^ a * φ x) * (‖MvPolynomial.eval (W.p x) W.Δ‖ ^ a' * ψ x) := by
          ring
    _ ≤ (C * (1 + matrixNormSumDef (W.p x)) ^ b) * (C' * (1 + matrixNormSumDef (W.p x)) ^ b') :=
        mul_le_mul (hC x hx) (hC' x hx) (mul_nonneg (pow_nonneg (norm_nonneg _) _) (h_ne_zero_hyp_1598 x hx))
          (mul_nonneg val_fld_5594 (pow_nonneg hs _))
    _ = C * C' * (1 + matrixNormSumDef (W.p x)) ^ (b + b') := by ring

private lemma MatrixLinearNs1500.pow {W : MatrixLinearNs626 X n} {φ : X → ℝ} (hφ : MatrixLinearNs1500 W φ)
    (h_ne_zero_hyp_34 : ∀ x ∈ W.Ω, 0 ≤ φ x) (k : ℕ) : MatrixLinearNs1500 W fun x => φ x ^ k := by
  induction k with
  | zero => exact MatrixLinearNs1500.mono (MatrixLinearNs1500.const W zero_le_one) fun x _ => by simp
  | succ k ih =>
    exact MatrixLinearNs1500.mono (MatrixLinearNs1500.mul ih hφ h_ne_zero_hyp_34) fun x _ => le_of_eq (pow_succ _ _)

private lemma MatrixLinearNs1500.add {W : MatrixLinearNs626 X n} {φ ψ : X → ℝ} (hφ : MatrixLinearNs1500 W φ)
    (hψ : MatrixLinearNs1500 W ψ) : MatrixLinearNs1500 W fun x => φ x + ψ x := by
  obtain ⟨K, hK0, hK⟩ := mvpoly_poly_tot_deg_le_lem_186 W.Δ
  obtain ⟨a, b, C, val_fld_5594, hC⟩ := hφ
  obtain ⟨a', b', C', h_step_hyp_40238, hC'⟩ := hψ
  refine ⟨a + a', W.Δ.totalDegree * (a + a') + b + b', K ^ a' * C + K ^ a * C', by positivity,
    fun x hx => ?_⟩
  have hs := norm_le_lem_202 (W.p x)
  have hs0 : 0 ≤ 1 + matrixNormSumDef (W.p x) := zero_le_one.trans hs
  have hD := hK (W.p x)
  have hD0 := norm_nonneg (MvPolynomial.eval (W.p x) W.Δ)
  set D := ‖MvPolynomial.eval (W.p x) W.Δ‖
  set s := 1 + matrixNormSumDef (W.p x)
  set d := W.Δ.totalDegree
  have e1 : D ^ a' * (D ^ a * φ x) ≤ K ^ a' * C * s ^ (d * (a + a') + b + b') :=
    calc D ^ a' * (D ^ a * φ x) ≤ D ^ a' * (C * s ^ b) :=
          mul_le_mul_of_nonneg_left (hC x hx) (pow_nonneg hD0 _)
      _ ≤ (K * s ^ d) ^ a' * (C * s ^ b) :=
          mul_le_mul_of_nonneg_right (pow_le_pow_left₀ hD0 hD _) (mul_nonneg val_fld_5594 (pow_nonneg hs0 _))
      _ = K ^ a' * C * s ^ (d * a' + b) := by ring
      _ ≤ K ^ a' * C * s ^ (d * (a + a') + b + b') :=
          mul_le_mul_of_nonneg_left (pow_le_pow_right₀ hs (by nlinarith))
            (mul_nonneg (pow_nonneg hK0 _) val_fld_5594)
  have e2 : D ^ a * (D ^ a' * ψ x) ≤ K ^ a * C' * s ^ (d * (a + a') + b + b') :=
    calc D ^ a * (D ^ a' * ψ x) ≤ D ^ a * (C' * s ^ b') :=
          mul_le_mul_of_nonneg_left (hC' x hx) (pow_nonneg hD0 _)
      _ ≤ (K * s ^ d) ^ a * (C' * s ^ b') :=
          mul_le_mul_of_nonneg_right (pow_le_pow_left₀ hD0 hD _) (mul_nonneg h_step_hyp_40238 (pow_nonneg hs0 _))
      _ = K ^ a * C' * s ^ (d * a + b') := by ring
      _ ≤ K ^ a * C' * s ^ (d * (a + a') + b + b') :=
          mul_le_mul_of_nonneg_left (pow_le_pow_right₀ hs (by nlinarith))
            (mul_nonneg (pow_nonneg hK0 _) h_step_hyp_40238)
  calc D ^ (a + a') * (φ x + ψ x) = D ^ a' * (D ^ a * φ x) + D ^ a * (D ^ a' * ψ x) := by ring
    _ ≤ _ := by linarith

private lemma MatrixLinearNs1500.core_arithmetic_prop_lem_8 {W : MatrixLinearNs626 X n} {ι : Type} (s : Finset ι) (φ : ι → X → ℝ)
    (h : ∀ i ∈ s, MatrixLinearNs1500 W (φ i)) : MatrixLinearNs1500 W fun x => ∑ i ∈ s, φ i x := by
  classical
  induction s using Finset.induction_on with
  | empty => exact MatrixLinearNs1500.mono (MatrixLinearNs1500.const W le_rfl) fun x _ => by simp
  | insert i s hi ih =>
    refine MatrixLinearNs1500.mono (MatrixLinearNs1500.add (h i (Finset.mem_insert_self i s))
      (ih fun j hj => h j (Finset.mem_insert_of_mem hj))) fun x _ => le_of_eq ?_
    rw [Finset.sum_insert hi]

variable [TopologicalSpace X]

private lemma MatrixLinearNs1500.norm_eq_lem_180 {W : MatrixLinearNs626 X n} {g : X → ℂ} (hg : W.MatrixLinearNs1264 g) :
    MatrixLinearNs1500 W fun x => ‖g x‖ := by
  obtain ⟨a, C, hC⟩ := hg.2
  refine ⟨a, a * (W.Δ.totalDegree + 1), max C 0, le_max_right _ _, fun x hx => (hC x hx).trans ?_⟩
  exact mul_le_mul_of_nonneg_right (le_max_left _ _)
    (pow_nonneg (zero_le_one.trans (norm_le_lem_202 _)) _)

private lemma MatrixLinearNs1500.matrix_linear_prop_of_norm_lem_16 {W : MatrixLinearNs626 X n} {f : X → ℂ} (hf : W.ComplexAnalyticNs154 f)
    (hb : MatrixLinearNs1500 W fun x => ‖f x‖) : W.MatrixLinearNs1264 f := by
  obtain ⟨K, hK0, hK⟩ := mvpoly_poly_tot_deg_le_lem_186 W.Δ
  obtain ⟨a, b, C, val_fld_5594, hC⟩ := hb
  refine ⟨hf, a + b, K ^ b * C, fun x hx => ?_⟩
  have hs := norm_le_lem_202 (W.p x)
  have hs0 : 0 ≤ 1 + matrixNormSumDef (W.p x) := zero_le_one.trans hs
  have hD := hK (W.p x)
  have hD0 := norm_nonneg (MvPolynomial.eval (W.p x) W.Δ)
  set D := ‖MvPolynomial.eval (W.p x) W.Δ‖
  set s := 1 + matrixNormSumDef (W.p x)
  set d := W.Δ.totalDegree
  calc D ^ (a + b) * ‖f x‖ = D ^ b * (D ^ a * ‖f x‖) := by ring
    _ ≤ D ^ b * (C * s ^ b) := mul_le_mul_of_nonneg_left (hC x hx) (pow_nonneg hD0 _)
    _ ≤ (K * s ^ d) ^ b * (C * s ^ b) :=
        mul_le_mul_of_nonneg_right (pow_le_pow_left₀ hD0 hD _) (mul_nonneg val_fld_5594 (pow_nonneg hs0 _))
    _ = K ^ b * C * s ^ (b * (d + 1)) := by ring
    _ ≤ K ^ b * C * s ^ ((a + b) * (d + 1)) :=
        mul_le_mul_of_nonneg_left (pow_le_pow_right₀ hs (by nlinarith))
          (mul_nonneg (pow_nonneg hK0 _) val_fld_5594)

private lemma mvpoly_poly_eq_lem_316 (witt_subspace_eq_of_mvpoly_poly_lem_350 : CoreArithmeticNs134) {W : MatrixLinearNs626 X n} (hW : W.IsMvpolyPolyAbsNeZeroPred2) {m : ℕ}
    (t : Fin m → X → ℂ) (ht : ∀ i, W.MatrixLinearNs1264 (t i)) (Q : MvPolynomial (Fin m) ℂ) :
    W.MatrixLinearNs1264 fun x => MvPolynomial.eval (fun i => t i x) Q := by
  have L := witt_subspace_eq_of_mvpoly_poly_lem_350.matrix_linear_prop_of_norm_lem_16 n X W hW
  induction Q using MvPolynomial.induction_on with
  | C c => exact L.2.2.1 _ _ (L.1 (MvPolynomial.C c)) fun x _ => by simp
  | add p q hp hq => exact L.2.2.1 _ _ (L.2.1 _ _ hp hq).1 fun x _ => by simp
  | mul_X p i hp => exact L.2.2.1 _ _ (L.2.1 _ _ hp (ht i)).2 fun x _ => by simp

theorem polynomial_rings_prop_of_cont_lem (witt_subspace_eq_of_mvpoly_poly_lem_350 : CoreArithmeticNs134) {Y : Type} [TopologicalSpace Y] {k : ℕ} {U : MatrixLinearNs626 X n}
    {V : MatrixLinearNs626 Y k} {ι : Y → X} (hU : U.IsMvpolyPolyAbsNeZeroPred2) (hV : V.IsMvpolyPolyAbsNeZeroPred2) (hι : ContinuousOn ι V.Ω)
    (hmaps : MapsTo ι V.Ω U.Ω) (h_step_hyp_46074 : ∀ i, V.MatrixLinearNs1264 fun y => U.p (ι y) i) {f : X → ℂ}
    (hf : U.MatrixLinearNs1264 f) : V.MatrixLinearNs1264 (f ∘ ι) := by
  have IsArtinGaloisExistsPred562 := witt_subspace_eq_of_mvpoly_poly_lem_350.deriv_sum_eq_of_analytic_lem n X U hU
  have CanonicalHeights := witt_subspace_eq_of_mvpoly_poly_lem_350.matrix_linear_prop_of_norm_lem_16 k Y V hV
  have h_step_hyp_59684 : V.ComplexAnalyticNs154 (f ∘ ι) := by
    intro O τ hτ ξ hξ
    have h_mem_hyp_818 : O ∈ 𝓝 ξ := hτ.1.mem_nhds hξ
    have hx : ι (τ ξ) ∈ U.Ω := hmaps (hτ.2.2 ξ hξ).1
    obtain ⟨O', ρ, hρ, h_step_hyp_44386, h_step_hyp_63056, h_step_hyp_30334⟩ := (IsArtinGaloisExistsPred562.2.2.2.2.1 f).1 hf.1 _ hx
    have hloc := IsArtinGaloisExistsPred562.2.2.2.1 O' ρ hρ _ h_step_hyp_44386
    rw [h_step_hyp_63056] at hloc
    have hcont : ContinuousAt (ι ∘ τ) ξ :=
      (hι.comp hτ.2.1 fun η hη => (hτ.2.2 η hη).1).continuousAt h_mem_hyp_818
    have htend : Tendsto (ι ∘ τ) (𝓝 ξ) (𝓝[U.Ω] (ι (τ ξ))) := by
      refine tendsto_nhdsWithin_iff.2 ⟨hcont, ?_⟩
      filter_upwards [h_mem_hyp_818] with η hη using hmaps (hτ.2.2 η hη).1
    have heq : ∀ᶠ η in 𝓝 ξ, ρ (U.p (ι (τ η))) = ι (τ η) := htend.eventually hloc
    have hpd : DifferentiableAt ℂ (fun η => U.p (ι (τ η))) ξ :=
      differentiableAt_pi.2 fun i => ((h_step_hyp_46074 i).1 O τ hτ).differentiableAt h_mem_hyp_818
    have hfd : DifferentiableAt ℂ (f ∘ ρ) (U.p (ι (τ ξ))) := h_step_hyp_30334.differentiableAt (hρ.1.mem_nhds h_step_hyp_44386)
    refine ((hfd.comp ξ hpd).congr_of_eventuallyEq ?_).differentiableWithinAt
    filter_upwards [heq] with η hη
    simp only [Function.comp_apply, hη]
  have hD : V.MatrixLinearNs1264 fun y => MvPolynomial.eval (U.p (ι y)) U.Δ :=
    mvpoly_poly_eq_lem_316 witt_subspace_eq_of_mvpoly_poly_lem_350 hV (fun i y => U.p (ι y) i) h_step_hyp_46074 U.Δ
  have h_mem_hyp_990 : V.MatrixLinearNs1264 (fun y => MvPolynomial.eval (U.p (ι y)) U.Δ)⁻¹ :=
    CanonicalHeights.2.2.2.2.1 _ hD fun y hy => hU.2.1 _ (hmaps hy)
  obtain ⟨b, C, hC⟩ := hf.2
  have h_step_hyp_41780 : MatrixLinearNs1500 V fun y => 1 + matrixNormSumDef (U.p (ι y)) :=
    (MatrixLinearNs1500.const V zero_le_one).add (MatrixLinearNs1500.core_arithmetic_prop_lem_8 Finset.univ _ fun i _ =>
      (MatrixLinearNs1500.norm_eq_lem_180 (h_step_hyp_46074 i)).pow (fun _ _ => norm_nonneg _) 2)
  have hB : MatrixLinearNs1500 V fun y => ‖(fun y => MvPolynomial.eval (U.p (ι y)) U.Δ)⁻¹ y‖ ^ b *
      (max C 0 * (1 + matrixNormSumDef (U.p (ι y))) ^ (b * (U.Δ.totalDegree + 1))) :=
    ((MatrixLinearNs1500.norm_eq_lem_180 h_mem_hyp_990).pow (fun _ _ => norm_nonneg _) b).mul
      ((MatrixLinearNs1500.const V (le_max_right C 0)).mul
        (h_step_hyp_41780.pow (fun y _ => zero_le_one.trans (norm_le_lem_202 _)) _)
        fun y _ => pow_nonneg (zero_le_one.trans (norm_le_lem_202 _)) _)
      fun y _ => mul_nonneg (le_max_right C 0) (pow_nonneg (zero_le_one.trans (norm_le_lem_202 _)) _)
  refine MatrixLinearNs1500.matrix_linear_prop_of_norm_lem_16 h_step_hyp_59684 (hB.mono fun y hy => ?_)
  have hΔ : MvPolynomial.eval (U.p (ι y)) U.Δ ≠ 0 := hU.2.1 _ (hmaps hy)
  have h := hC (ι y) (hmaps hy)
  have hs0 : 0 ≤ (1 + matrixNormSumDef (U.p (ι y))) ^ (b * (U.Δ.totalDegree + 1)) :=
    pow_nonneg (zero_le_one.trans (norm_le_lem_202 _)) _
  have hD0 : 0 < ‖MvPolynomial.eval (U.p (ι y)) U.Δ‖ := norm_pos_iff.2 hΔ
  simp only [Pi.inv_apply, norm_inv, Function.comp_apply]
  calc ‖f (ι y)‖ = (‖MvPolynomial.eval (U.p (ι y)) U.Δ‖⁻¹) ^ b *
        (‖MvPolynomial.eval (U.p (ι y)) U.Δ‖ ^ b * ‖f (ι y)‖) := by
          rw [← mul_assoc, ← mul_pow, inv_mul_cancel₀ hD0.ne', one_pow, one_mul]
    _ ≤ _ := mul_le_mul_of_nonneg_left (h.trans (mul_le_mul_of_nonneg_right (le_max_left _ _) hs0))
          (pow_nonneg (inv_nonneg.2 (norm_nonneg _)) _)

end Arithmetic2.MilnorWood.WittSubspaceNs138.PolynomialRingsNs1322
