import Proofs.MatrixLinear.MilnorWoodAbsEventuallyPred14

noncomputable section

open Set Filter Topology

namespace Arithmetic2.MilnorWood.CoreArithmeticNs56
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

private lemma matrix_linear_eq_lem_11120 (witt_subspace_eq_of_mvpoly_poly_lem_350 : CoreArithmeticNs134) {U V T : MatrixLinearNs626 X n} {J : X → ℂ}
    (hU : U.IsMvpolyPolyAbsNeZeroPred2) (hV : U.IsCoeffEqZeroPred6 V J) (hT : U.IsCoeffEqZeroPred6 T 1) (h_prime_mem_hyp_6 : T.p = U.p)
    (h_step_hyp_27640 : T.Ω ⊆ V.Ω) : V.IsCoeffEqZeroPred6 T fun x => (J x)⁻¹ := by
  have hVs : V.IsMvpolyPolyAbsNeZeroPred2 := hV.1
  have hTs : T.IsMvpolyPolyAbsNeZeroPred2 := hT.1
  obtain ⟨h, hh, h_subset_hyp_188, h_step_hyp_46074⟩ := hV.2.2.1
  have hUV : ∀ f, U.MatrixLinearNs1264 f → V.MatrixLinearNs1264 f := hV.2.2.2.1
  have h_lt_hyp_1466 : ∀ x ∈ V.Ω, J x ≠ 0 := hV.2.2.2.2.2.1
  have h_exists_hyp_344 := hV.2.2.2.2.2.2
  obtain ⟨g, hg, h_step_hyp_43302, -⟩ := hT.2.2.1
  have hUT : ∀ f, U.MatrixLinearNs1264 f → T.MatrixLinearNs1264 f := hT.2.2.2.1
  have h_ne_zero_hyp_820 : ∀ x ∈ V.Ω, x ∈ U.Ω ∧ h x ≠ 0 := fun x hx => by rw [h_subset_hyp_188] at hx; exact hx
  have hTU : ∀ x ∈ T.Ω, x ∈ U.Ω := fun x hx => (h_ne_zero_hyp_820 x (h_step_hyp_27640 hx)).1
  have LU := witt_subspace_eq_of_mvpoly_poly_lem_350.matrix_linear_prop_of_norm_lem_16 n X U hU
  have LT := witt_subspace_eq_of_mvpoly_poly_lem_350.matrix_linear_prop_of_norm_lem_16 n X T hTs
  have IsArtinGaloisExistsPred562 := witt_subspace_eq_of_mvpoly_poly_lem_350.deriv_sum_eq_of_analytic_lem n X U hU
  have IsZmodZmodEqPred14 := witt_subspace_eq_of_mvpoly_poly_lem_350.deriv_sum_eq_of_analytic_lem n X V hVs
  have hpU : ∀ i, U.MatrixLinearNs1264 fun x => U.p x i := fun i =>
    LU.2.2.1 _ _ (LU.1 (MvPolynomial.X i)) fun x _ => by simp
  have h_step_hyp_34172 : ∀ (O : Set (Space2 n)) (ρ : Space2 n → X), U.IsDiffOnDiffMemPred O ρ → ∀ η ∈ O, ρ η ∈ V.Ω →
      DifferentiableAt ℂ (V.p ∘ ρ) η := by
    intro O ρ hρ η hη h_card_abs_eq_hyp
    have h_mem_hyp_734 : O ∈ 𝓝 η := hρ.1.mem_nhds hη
    have h_nat_deg_le_hyp_12 : DifferentiableAt ℂ (h ∘ ρ) η := (hh.1 O ρ hρ).differentiableAt h_mem_hyp_734
    have coeff_ne_zero_of_val_lem : ∀ᶠ ζ in 𝓝 η, ρ ζ ∈ V.Ω := by
      filter_upwards [h_mem_hyp_734, h_nat_deg_le_hyp_12.continuousAt.eventually_ne (h_ne_zero_hyp_820 _ h_card_abs_eq_hyp).2] with ζ hζ hζ'
      rw [h_subset_hyp_188]
      exact ⟨(hρ.2.2 ζ hζ).1, hζ'⟩
    refine differentiableAt_pi.2 fun i => ?_
    obtain ⟨artin_galois_mem_lem_526, hfi, h_step_hyp_6932⟩ := h_step_hyp_46074 i
    have h_diff_hyp_22 : DifferentiableAt ℂ (artin_galois_mem_lem_526 ∘ ρ) η := (hfi.1 O ρ hρ).differentiableAt h_mem_hyp_734
    refine (h_diff_hyp_22.mul (h_nat_deg_le_hyp_12.inv (h_ne_zero_hyp_820 _ h_card_abs_eq_hyp).2)).congr_of_eventuallyEq ?_
    filter_upwards [coeff_ne_zero_of_val_lem] with ζ hζ
    show _ = artin_galois_mem_lem_526 (ρ ζ) * (h (ρ ζ))⁻¹
    rw [← div_eq_mul_inv]
    exact eq_div_of_mul_eq (h_ne_zero_hyp_820 _ hζ).2 (h_step_hyp_6932 _ hζ)
  have hpT : ∀ i, T.MatrixLinearNs1264 fun x => V.p x i := by
    intro i
    obtain ⟨artin_galois_mem_lem_526, hfi, h_step_hyp_6932⟩ := h_step_hyp_46074 i
    have hinv : T.MatrixLinearNs1264 h⁻¹ := LT.2.2.2.2.1 h (hUT h hh) fun x hx => (h_ne_zero_hyp_820 x (h_step_hyp_27640 hx)).2
    refine LT.2.2.1 _ _ (LT.2.1 _ _ (hUT artin_galois_mem_lem_526 hfi) hinv).2 fun x hx => ?_
    simp only [Pi.mul_apply, Pi.inv_apply]
    rw [← h_step_hyp_6932 x (h_step_hyp_27640 hx), mul_inv_cancel_right₀ (h_ne_zero_hyp_820 x (h_step_hyp_27640 hx)).2]
  have h_mem_hyp_3372 : ∀ f, V.MatrixLinearNs1264 f → T.MatrixLinearNs1264 f := by
    intro f hf
    have h_step_hyp_59684 : T.ComplexAnalyticNs154 f := by
      intro O σ hσ ξ hξ
      have h_step_hyp_23708 : U.IsDiffOnDiffMemPred O σ := ⟨hσ.1, hσ.2.1, fun ζ hζ =>
        ⟨hTU _ (hσ.2.2 ζ hζ).1, by rw [← h_prime_mem_hyp_6]; exact (hσ.2.2 ζ hζ).2⟩⟩
      have hx₀ : σ ξ ∈ V.Ω := h_step_hyp_27640 (hσ.2.2 ξ hξ).1
      obtain ⟨O', τ, hτ, h_step_hyp_61972, h_step_hyp_2630, hfτ⟩ := (IsZmodZmodEqPred14.2.2.2.2.1 f).1 hf.1 (σ ξ) hx₀
      have h_abs_lt_hyp_28 : Tendsto σ (𝓝 ξ) (𝓝[V.Ω] (σ ξ)) :=
        tendsto_nhdsWithin_iff.2 ⟨hσ.2.1.continuousAt (hσ.1.mem_nhds hξ),
          eventually_of_mem (hσ.1.mem_nhds hξ) fun ζ hζ => h_step_hyp_27640 (hσ.2.2 ζ hζ).1⟩
      have matrix_linear_eq_of_mvpoly_poly_lem_12 : ∀ᶠ ζ in 𝓝 ξ, τ (V.p (σ ζ)) = σ ζ := by
        have hl := IsZmodZmodEqPred14.2.2.2.1 O' τ hτ (V.p (σ ξ)) h_step_hyp_61972
        rw [h_step_hyp_2630] at hl
        exact h_abs_lt_hyp_28.eventually hl
      have hd : DifferentiableAt ℂ ((f ∘ τ) ∘ (V.p ∘ σ)) ξ :=
        (hfτ.differentiableAt (hτ.1.mem_nhds h_step_hyp_61972)).comp ξ (h_step_hyp_34172 O σ h_step_hyp_23708 ξ hξ hx₀)
      refine (hd.congr_of_eventuallyEq ?_).differentiableWithinAt
      filter_upwards [matrix_linear_eq_of_mvpoly_poly_lem_12] with ζ hζ
      simp only [Function.comp_apply, hζ]
    refine MatrixLinearNs1500.matrix_linear_prop_of_norm_lem_16 h_step_hyp_59684 ?_
    obtain ⟨a, C, hC⟩ := hf.2
    have h_le_hyp_10234 : ∀ x ∈ T.Ω, MvPolynomial.eval (V.p x) V.Δ ≠ 0 := fun x hx => hVs.2.1 x (h_step_hyp_27640 hx)
    have hΔ : T.MatrixLinearNs1264 (fun x => MvPolynomial.eval (V.p x) V.Δ)⁻¹ :=
      LT.2.2.2.2.1 _ (mvpoly_poly_eq_lem_316 witt_subspace_eq_of_mvpoly_poly_lem_350 hTs (fun i x => V.p x i) hpT V.Δ) h_le_hyp_10234
    have hs : MatrixLinearNs1500 T fun x => 1 + matrixNormSumDef (V.p x) :=
      MatrixLinearNs1500.add (MatrixLinearNs1500.const T zero_le_one)
        (MatrixLinearNs1500.core_arithmetic_prop_lem_8 Finset.univ (fun i x => ‖V.p x i‖ ^ 2) fun i _ =>
          MatrixLinearNs1500.pow (MatrixLinearNs1500.norm_eq_lem_180 (hpT i)) (fun _ _ => norm_nonneg _) 2)
    have hb := MatrixLinearNs1500.mul
      (MatrixLinearNs1500.pow (MatrixLinearNs1500.norm_eq_lem_180 hΔ) (fun _ _ => norm_nonneg _) a)
      (MatrixLinearNs1500.mul (MatrixLinearNs1500.const T (abs_nonneg C))
        (MatrixLinearNs1500.pow hs (fun x _ => zero_le_one.trans (norm_le_lem_202 _))
          (a * (V.Δ.totalDegree + 1)))
        fun x _ => pow_nonneg (zero_le_one.trans (norm_le_lem_202 _)) _)
      fun x _ => mul_nonneg (abs_nonneg C) (pow_nonneg (zero_le_one.trans (norm_le_lem_202 _)) _)
    refine MatrixLinearNs1500.mono hb fun x hx => ?_
    have hD := h_le_hyp_10234 x hx
    have hx' := hC x (h_step_hyp_27640 hx)
    set D := MvPolynomial.eval (V.p x) V.Δ
    simp only [Pi.inv_apply]
    calc ‖f x‖ = ‖D⁻¹‖ ^ a * (‖D‖ ^ a * ‖f x‖) := by
          rw [← mul_assoc, ← mul_pow, ← norm_mul, inv_mul_cancel₀ hD, norm_one, one_pow, one_mul]
      _ ≤ ‖D⁻¹‖ ^ a * (|C| * (1 + matrixNormSumDef (V.p x)) ^ (a * (V.Δ.totalDegree + 1))) :=
          mul_le_mul_of_nonneg_left (hx'.trans (mul_le_mul_of_nonneg_right (le_abs_self C)
            (pow_nonneg (zero_le_one.trans (norm_le_lem_202 _)) _))) (pow_nonneg (norm_nonneg _) _)
  refine ⟨hTs, hT.2.1, ⟨g, hUV g hg, ?_, fun i => ⟨fun x => U.p x i * g x,
    hUV _ (LU.2.1 _ _ (hpU i) hg).2, fun x _ => by rw [h_prime_mem_hyp_6]⟩⟩, h_mem_hyp_3372,
    LT.2.2.2.2.1 J (h_mem_hyp_3372 J hV.2.2.2.2.1) (fun x hx => h_lt_hyp_1466 x (h_step_hyp_27640 hx)),
    fun x hx => inv_ne_zero (h_lt_hyp_1466 x (h_step_hyp_27640 hx)), ?_⟩
  · ext x
    refine ⟨fun hx => ⟨h_step_hyp_27640 hx, ?_⟩, fun hx => ?_⟩
    · rw [h_step_hyp_43302] at hx
      exact hx.2
    · rw [h_step_hyp_43302]
      exact ⟨(h_ne_zero_hyp_820 x hx.1).1, hx.2⟩
  · intro O σ hσ ξ hξ h_step_hyp_59844
    have hxV : σ ξ ∈ V.Ω := h_step_hyp_27640 h_step_hyp_59844
    obtain ⟨O', ρ, hρ, h_step_hyp_61972, h_step_hyp_63056, -⟩ :=
      (IsArtinGaloisExistsPred562.2.2.2.2.1 0).1 (fun _ _ _ => differentiableOn_const 0) (σ ξ) (h_ne_zero_hyp_820 _ hxV).1
    have h_step_hyp_56232 : ρ (U.p (σ ξ)) ∈ V.Ω := by rw [h_step_hyp_63056]; exact hxV
    have h_diff_hyp_104 : DifferentiableAt ℂ (V.p ∘ ρ) (U.p (σ ξ)) := h_step_hyp_34172 O' ρ hρ _ h_step_hyp_61972 h_step_hyp_56232
    have diff_det_eq_of_matrix_lem_6 : (fderiv ℂ (V.p ∘ ρ) (U.p (σ ξ))).det = J (σ ξ) := by
      have hj := h_exists_hyp_344 O' ρ hρ _ h_step_hyp_61972 h_step_hyp_56232
      rwa [h_step_hyp_63056] at hj
    have h_eq_hyp_7670 : DifferentiableAt ℂ (U.p ∘ σ) ξ := differentiableAt_pi.2 fun i =>
      ((hUV _ (hpU i)).1 O σ hσ).differentiableAt (hσ.1.mem_nhds hξ)
    have h_abs_lt_hyp_28 : Tendsto σ (𝓝 ξ) (𝓝[U.Ω] (σ ξ)) :=
      tendsto_nhdsWithin_iff.2 ⟨hσ.2.1.continuousAt (hσ.1.mem_nhds hξ),
        eventually_of_mem (hσ.1.mem_nhds hξ) fun ζ hζ => (h_ne_zero_hyp_820 _ (hσ.2.2 ζ hζ).1).1⟩
    have matrix_linear_eq_of_mvpoly_poly_lem_12 : (V.p ∘ ρ) ∘ (U.p ∘ σ) =ᶠ[𝓝 ξ] id := by
      have hl := IsArtinGaloisExistsPred562.2.2.2.1 O' ρ hρ (U.p (σ ξ)) h_step_hyp_61972
      rw [h_step_hyp_63056] at hl
      filter_upwards [h_abs_lt_hyp_28.eventually hl, hσ.1.mem_nhds hξ] with ζ hζ h_mem_hyp_3624
      simp only [Function.comp_apply, hζ, id_eq]
      exact (hσ.2.2 ζ h_mem_hyp_3624).2
    have coreArithmeticDef_2274 := ((h_diff_hyp_104.hasFDerivAt.comp ξ h_eq_hyp_7670.hasFDerivAt).congr_of_eventuallyEq matrix_linear_eq_of_mvpoly_poly_lem_12.symm).unique
      (hasFDerivAt_id ξ)
    have h1 : (fderiv ℂ (V.p ∘ ρ) (U.p (σ ξ))).det * (fderiv ℂ (U.p ∘ σ) ξ).det = 1 := by
      rw [ContinuousLinearMap.det, ContinuousLinearMap.det, ← LinearMap.det_comp,
        ← ContinuousLinearMap.toLinearMap_comp, coreArithmeticDef_2274, ContinuousLinearMap.coe_id, LinearMap.det_id]
    rw [h_prime_mem_hyp_6]
    show _ = (J (σ ξ))⁻¹
    rw [← diff_det_eq_of_matrix_lem_6]
    exact eq_inv_of_mul_eq_one_right h1

theorem matrix_linear_eq_lem_842 : IsMatrixLinearEqPred1764 := by
  intro witt_subspace_eq_of_mvpoly_poly_lem_350 n X _ U V V' J J' hU hV hV'
  obtain ⟨h, hh, h_subset_hyp_188, -⟩ := hV.2.2.1
  obtain ⟨h', hh', h_step_hyp_44882, -⟩ := hV'.2.2.1
  have LU := witt_subspace_eq_of_mvpoly_poly_lem_350.matrix_linear_prop_of_norm_lem_16 n X U hU.1
  have IsArtinGaloisExistsPred562 := witt_subspace_eq_of_mvpoly_poly_lem_350.deriv_sum_eq_of_analytic_lem n X U hU.1
  have coeff_ne_zero_of_val_lem : ∃ x ∈ U.Ω, (h * h') x ≠ 0 := by
    obtain ⟨x₀, hx₀⟩ := hV.2.1
    obtain ⟨x', hx'⟩ := hV'.2.1
    rw [h_subset_hyp_188] at hx₀
    rw [h_step_hyp_44882] at hx'
    have h_cont_eq_hyp := (IsArtinGaloisExistsPred562.2.2.2.2.2.2.1 hU.2.isPreconnected h hh.1 ⟨x₀, hx₀.1, hx₀.2⟩).1
    have hnb := mem_closure_iff_nhdsWithin_neBot.1 (h_cont_eq_hyp hx'.1)
    have h1 : ∀ᶠ y in 𝓝[U.Ω] x', h' y ≠ 0 :=
      (IsArtinGaloisExistsPred562.2.2.2.2.2.1 h' hh'.1 x' hx'.1).eventually_ne hx'.2
    have h2 := nhdsWithin_mono x' (fun y (hy : y ∈ {x ∈ U.Ω | h x ≠ 0}) => hy.1) h1
    have h3 : ∀ᶠ y in 𝓝[{x ∈ U.Ω | h x ≠ 0}] x', y ∈ {x ∈ U.Ω | h x ≠ 0} := self_mem_nhdsWithin
    obtain ⟨y, hy1, hy2⟩ := (h3.and h2).exists
    exact ⟨y, hy1.1, mul_ne_zero hy1.2 hy2⟩
  obtain ⟨⟨T, hT, h_prime_mem_hyp_6, h_step_hyp_8726⟩, -⟩ := witt_subspace_eq_of_mvpoly_poly_lem_350.val_fld_3178 n X U (h * h') hU (LU.2.1 h h' hh hh').2 coeff_ne_zero_of_val_lem
  obtain ⟨g, -, h_step_hyp_43302, -⟩ := hT.2.2.1
  have hTU : ∀ x ∈ T.Ω, x ∈ U.Ω := fun x hx => by rw [h_step_hyp_43302] at hx; exact hx.1
  refine ⟨T, fun x => (J x)⁻¹, fun x => (J' x)⁻¹, h_prime_mem_hyp_6,
    matrix_linear_eq_lem_11120 witt_subspace_eq_of_mvpoly_poly_lem_350 hU.1 hV hT h_prime_mem_hyp_6 fun x hx => ?_,
    matrix_linear_eq_lem_11120 witt_subspace_eq_of_mvpoly_poly_lem_350 hU.1 hV' hT h_prime_mem_hyp_6 fun x hx => ?_⟩
  · rw [h_subset_hyp_188]; exact ⟨hTU x hx, left_ne_zero_of_mul (h_step_hyp_8726 x hx)⟩
  · rw [h_step_hyp_44882]; exact ⟨hTU x hx, right_ne_zero_of_mul (h_step_hyp_8726 x hx)⟩

end Arithmetic2.MilnorWood.CoreArithmeticNs56
