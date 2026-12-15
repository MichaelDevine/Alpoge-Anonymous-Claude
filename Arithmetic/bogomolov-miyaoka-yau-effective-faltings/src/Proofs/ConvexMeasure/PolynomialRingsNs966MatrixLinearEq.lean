import Proofs.CoreArithmetic.PolynomialRingsNs966ContExistsPred2

noncomputable section

open MeasureTheory Metric Set Filter Topology
open scoped ENNReal NNReal

namespace Arithmetic2.MilnorWood.PolynomialRingsNs966
open Hyperbolic (Space2 matrixNormSumDef)

variable {X : Type} [TopologicalSpace X] {n : ℕ}

private theorem matrix_linear_eq_lem_8074 (U : MatrixLinearNs626 X n) : U.AbelianHeightsNs8 id 1 := by
  refine ⟨fun x _ => ?_, fun x _ => by simp⟩
  have : Subsingleton ((id : X → X) ⁻¹' {x}) := ⟨fun a b => Subtype.ext (a.2.trans b.2.symm)⟩
  let H : (id : X → X) ⁻¹' univ ≃ₜ ↥(univ : Set X) × ↥((id : X → X) ⁻¹' {x}) :=
    { toFun := fun e => (⟨e.1, mem_univ _⟩, ⟨x, rfl⟩)
      invFun := fun p => ⟨p.1.1, mem_univ _⟩
      left_inv := fun _ => rfl
      right_inv := fun p => Prod.ext rfl (Subsingleton.elim _ _)
      continuous_toFun := by fun_prop
      continuous_invFun := by fun_prop }
  exact ⟨inferInstance, univ, mem_univ x, isOpen_univ, isOpen_univ, H, fun _ => rfl⟩

omit [TopologicalSpace X] in
private theorem exp_norm_le_lem_118 {V : MatrixLinearNs626 X n} {r k : ℕ} (s : Fin r → X → ℂ) (σ F : X → ℂ) (φ φ₁ ψ : X → ℝ)
    {A P : ℝ} (hk : 0 < k) (hA : 0 < A) (hP : 0 ≤ P) (hφ₁ : ∀ x, φ₁ x = φ x + (n + 1 : ℝ) * ψ x)
    (hs : ∀ x ∈ V.Ω, cont_measurable_norm_eq_lem s x ≤ A * Real.exp (k * φ x))
    (h_norm_mem_hyp_2 : ∀ x ∈ V.Ω, ‖σ x‖ ^ 2 * (1 + matrixNormSumDef (V.p x)) ≤ P * Real.exp (ψ x)) :
    V.mass_2 (fun x => ‖σ x ^ (n + 1) * F x‖ₑ ^ 2 * ENNReal.ofReal (Real.exp (-φ₁ x))) ≤
      ENNReal.ofReal (P ^ (n + 1) * A ^ (k : ℝ)⁻¹) *
        V.mass_2 (fun x => ‖F x‖ₑ ^ 2 * V.convexMeasureDef_24 s (k : ℝ)⁻¹ (n + 1) x) := by
  have hk' : (0 : ℝ) < k := Nat.cast_pos.2 hk
  have matrix_linear_exists_lem_288 : ∀ x ∈ V.Ω, ‖σ x ^ (n + 1) * F x‖ₑ ^ 2 * ENNReal.ofReal (Real.exp (-φ₁ x)) ≤
      ENNReal.ofReal (P ^ (n + 1) * A ^ (k : ℝ)⁻¹) * (‖F x‖ₑ ^ 2 * V.convexMeasureDef_24 s (k : ℝ)⁻¹ (n + 1) x) := by
    intro x hx
    have hN : 0 < 1 + matrixNormSumDef (V.p x) := by unfold matrixNormSumDef; positivity
    set S := (‖σ x‖ ^ 2) ^ (n + 1) with h_step_hyp_43226
    have hS : 0 ≤ S := by positivity
    have hL : ‖σ x ^ (n + 1) * F x‖ₑ ^ 2 * ENNReal.ofReal (Real.exp (-φ₁ x)) =
        ENNReal.ofReal (S * ‖F x‖ ^ 2 * Real.exp (-φ₁ x)) := by
      rw [← ofReal_norm, ← ENNReal.ofReal_pow (norm_nonneg _), ← ENNReal.ofReal_mul (by positivity)]
      congr 1
      rw [h_step_hyp_43226, norm_mul, norm_pow, mul_pow, ← pow_mul, ← pow_mul]
      ring_nf
    rw [hL]
    have mvpoly_poly_log_height_exists_lem_14 : S * (1 + matrixNormSumDef (V.p x)) ^ (n + 1) ≤ P ^ (n + 1) * Real.exp ((n + 1 : ℝ) * ψ x) := by
      rw [h_step_hyp_43226, ← mul_pow]
      calc _ ≤ (P * Real.exp (ψ x)) ^ (n + 1) := pow_le_pow_left₀ (by positivity) (h_norm_mem_hyp_2 x hx) _
        _ = _ := by rw [mul_pow, ← Real.exp_nat_mul]; push_cast; ring_nf
    by_cases witt_subspace_eq_zero_lem_174 : S * ‖F x‖ ^ 2 * Real.exp (-φ₁ x) = 0
    · rw [witt_subspace_eq_zero_lem_174, ENNReal.ofReal_zero]; exact zero_le
    have hP' : 0 < P := by
      rcases hP.eq_or_lt with h | h
      · exfalso; apply witt_subspace_eq_zero_lem_174
        have : S * (1 + matrixNormSumDef (V.p x)) ^ (n + 1) ≤ 0 := by
          simpa [← h, zero_pow (Nat.succ_ne_zero n)] using mvpoly_poly_log_height_exists_lem_14
        have hS0 : S = 0 := le_antisymm (nonpos_of_mul_nonpos_left this (by positivity)) hS
        rw [hS0]; ring
      · exact h
    have hK : 0 < P ^ (n + 1) * A ^ (k : ℝ)⁻¹ := by
      have := Real.rpow_pos_of_pos hA (k : ℝ)⁻¹
      positivity
    have hF : F x ≠ 0 := by
      intro h; apply witt_subspace_eq_zero_lem_174; rw [h]; simp
    unfold MatrixLinearNs626.convexMeasureDef_24
    set q := cont_measurable_norm_eq_lem s x with h_step_hyp_4582
    have polynomial_rings_eq_lem_1442 : 0 ≤ q := by simp only [q, cont_measurable_norm_eq_lem, matrixNormSumDef]; positivity
    rcases polynomial_rings_eq_lem_1442.eq_or_lt with hq | hq
    · rw [← hq, ENNReal.ofReal_zero, ENNReal.zero_rpow_of_neg (by simpa using hk'),
        ENNReal.top_mul (by simp [ENNReal.ofReal_eq_zero, not_le]; positivity),
        ENNReal.mul_top (by simpa using hF), ENNReal.mul_top (by simpa [ENNReal.ofReal_eq_zero, not_le] using hK)]
      exact le_top
    rw [ENNReal.ofReal_rpow_of_pos hq, ← ofReal_norm, ← ENNReal.ofReal_pow (norm_nonneg _),
      ← ENNReal.ofReal_mul (by positivity), ← ENNReal.ofReal_mul (by positivity),
      ← ENNReal.ofReal_mul hK.le]
    apply ENNReal.ofReal_le_ofReal
    have matrix_linear_eq_lem_5150 : Real.exp (-φ x) ≤ A ^ (k : ℝ)⁻¹ * q ^ (-(k : ℝ)⁻¹) := by
      have h1 : q ^ (k : ℝ)⁻¹ ≤ A ^ (k : ℝ)⁻¹ * Real.exp (φ x) := by
        calc q ^ (k : ℝ)⁻¹ ≤ (A * Real.exp (k * φ x)) ^ (k : ℝ)⁻¹ :=
              Real.rpow_le_rpow polynomial_rings_eq_lem_1442 (hs x hx) (by positivity)
          _ = A ^ (k : ℝ)⁻¹ * Real.exp (φ x) := by
            rw [Real.mul_rpow hA.le (Real.exp_pos _).le, ← Real.exp_mul]
            congr 2; field_simp
      have hu : 0 < q ^ (k : ℝ)⁻¹ := Real.rpow_pos_of_pos hq _
      rw [Real.rpow_neg polynomial_rings_eq_lem_1442, ← div_eq_mul_inv, le_div_iff₀ hu]
      calc Real.exp (-φ x) * q ^ (k : ℝ)⁻¹ ≤ Real.exp (-φ x) * (A ^ (k : ℝ)⁻¹ * Real.exp (φ x)) :=
            mul_le_mul_of_nonneg_left h1 (Real.exp_pos _).le
        _ = A ^ (k : ℝ)⁻¹ := by
          rw [mul_comm, mul_assoc, ← Real.exp_add]; simp
    have h_exp_hyp_148 : S * Real.exp (-((n + 1 : ℝ) * ψ x)) ≤ P ^ (n + 1) * ((1 + matrixNormSumDef (V.p x)) ^ (n + 1))⁻¹ := by
      have h_lt_hyp_628 : 0 < (1 + matrixNormSumDef (V.p x)) ^ (n + 1) := by positivity
      rw [← div_eq_mul_inv, le_div_iff₀ h_lt_hyp_628, Real.exp_neg]
      calc S * (Real.exp ((n + 1 : ℝ) * ψ x))⁻¹ * (1 + matrixNormSumDef (V.p x)) ^ (n + 1)
            = S * (1 + matrixNormSumDef (V.p x)) ^ (n + 1) * (Real.exp ((n + 1 : ℝ) * ψ x))⁻¹ := by ring
        _ ≤ P ^ (n + 1) * Real.exp ((n + 1 : ℝ) * ψ x) * (Real.exp ((n + 1 : ℝ) * ψ x))⁻¹ :=
            mul_le_mul_of_nonneg_right mvpoly_poly_log_height_exists_lem_14 (by positivity)
        _ = P ^ (n + 1) := by field_simp
    rw [hφ₁, neg_add, Real.exp_add]
    have hA' : 0 ≤ A ^ (k : ℝ)⁻¹ := by positivity
    calc S * ‖F x‖ ^ 2 * (Real.exp (-φ x) * Real.exp (-((n + 1 : ℝ) * ψ x)))
          = ‖F x‖ ^ 2 * (S * Real.exp (-((n + 1 : ℝ) * ψ x))) * Real.exp (-φ x) := by ring
      _ ≤ ‖F x‖ ^ 2 * (P ^ (n + 1) * ((1 + matrixNormSumDef (V.p x)) ^ (n + 1))⁻¹) *
            (A ^ (k : ℝ)⁻¹ * q ^ (-(k : ℝ)⁻¹)) := by
          gcongr
      _ = _ := by ring
  unfold MatrixLinearNs626.mass_2
  rw [← lintegral_const_mul' _ _ ENNReal.ofReal_ne_top]
  refine lintegral_mono fun ξ => ?_
  rw [← ENNReal.tsum_mul_left]
  exact ENNReal.tsum_le_tsum fun x => matrix_linear_exists_lem_288 x x.2.1

theorem convex_measure_eq_lem_1336 : IsCoreArithmeticEqPred636 := by
  intro witt_subspace_eq_of_mvpoly_poly_lem_350 matrix_linear_exists_lem_288 h_step_hyp_2104 n d X _ U y b Λ hU hy hind hΛ h_step_hyp_29762
  obtain ⟨k, hk, h, ⟨h_step_hyp_59684, hoff, A₀, hA₀⟩, coeff_ne_zero_of_val_lem⟩ := h_step_hyp_29762
  have hN : ∀ x, 0 < matrixNormSumDef (y x) := by
    intro x
    have h1 : ‖y x 1‖ ^ 2 ≤ matrixNormSumDef (y x) :=
      Finset.single_le_sum (f := fun i => ‖y x i‖ ^ 2) (fun i _ => by positivity) (Finset.mem_univ 1)
    rw [(hy.2.1 x).2.2, norm_one, one_pow] at h1
    linarith
  have val_fld_3716 : (fun x => y x 1) = (1 : X → ℂ) := funext fun x => (hy.2.1 x).2.2
  have h_inj_hyp_40 : U.Indep ((fun i x => y x i) ∘ b) ((fun i x => y x i) 1) := by
    show U.Indep (fun i x => y x (b i)) (fun x => y x 1)
    rw [val_fld_3716]; exact hind
  obtain ⟨V, J, σ, P₀, hch, h_step_hyp_9740, hσ⟩ := witt_subspace_eq_of_mvpoly_poly_lem_350.mvpoly_poly_exists_lem_94 n X U (Fin (d + 2)) (fun i x => y x i) 1 b hU hy.2.2 h_inj_hyp_40
  obtain ⟨hV, -, -, hcov⟩ := witt_subspace_eq_of_mvpoly_poly_lem_350.change n X U V J hU hch
  obtain ⟨-, h_step_hyp_35806, -, -, hadj⟩ := hcov X id 1 (matrix_linear_eq_lem_8074 U)
  have hVU : V.Ω ⊆ U.Ω := by
    obtain ⟨g, -, hg, -⟩ := hch.2.2.1
    intro x hx; rw [hg] at hx; exact hx.1
  have h_le_hyp_3440 : V.ComplexAnalyticNs154 h := h_step_hyp_35806 h h_step_hyp_59684
  obtain ⟨x₁, hx₁⟩ : ∃ x, h x ≠ 0 := Function.ne_iff.1 coeff_ne_zero_of_val_lem
  have h_mem_hyp_3400 : x₁ ∈ U.Ω := by
    by_contra hx; exact hx₁ (hoff x₁ hx)
  obtain ⟨x₀, h_step_hyp_48532, h_mem_hyp_1546⟩ : ∃ x₀, h x₀ ≠ 0 ∧ x₀ ∈ V.Ω := by
    have polynomial_rings_eq_lem_148 := (h_step_hyp_2104 n 1 X U (fun _ => V) (fun _ => J) hU fun _ => hch).2.2 X id 1 (matrix_linear_eq_lem_8074 U) h_mem_hyp_3400
    have hcont : ContinuousOn h U.Ω := (witt_subspace_eq_of_mvpoly_poly_lem_350.deriv_sum_eq_of_analytic_lem n X U hU.1).2.2.2.2.2.1 h h_step_hyp_59684
    set S : Set X := id ⁻¹' {x ∈ U.Ω | ∀ γ : Fin 1, x ∈ V.Ω} with hS
    have hT : {z | h z ≠ 0} ∈ 𝓝[S] x₁ :=
      nhdsWithin_mono _ (fun z hz => hz.1) ((hcont x₁ h_mem_hyp_3400).preimage_mem_nhdsWithin (isOpen_ne.mem_nhds hx₁))
    have := mem_closure_iff_nhdsWithin_neBot.1 polynomial_rings_eq_lem_148
    obtain ⟨z, hz, h_step_hyp_3496⟩ := Filter.nonempty_of_mem (Filter.inter_mem hT self_mem_nhdsWithin)
    exact ⟨z, hz, h_step_hyp_3496.2 0⟩
  obtain ⟨C₂, hC₂⟩ := matrix_linear_exists_lem_288 n
  have hsq : ∀ x, cont_measurable_norm_eq_lem (fun _ : Fin 1 => h) x = ‖h x‖ ^ 2 := by
    intro x; simp [cont_measurable_norm_eq_lem, matrixNormSumDef]
  obtain ⟨F, hF, val_fld_1424, -, -⟩ := hC₂ X V (Fin 1) (fun _ => h) (k : ℝ)⁻¹ hV.1 (fun _ => h_le_hyp_3440) (by positivity) x₀ h_mem_hyp_1546
    (by rw [hsq]; positivity)
  have h_le_hyp_2960 : V.ComplexAnalyticNs154 σ := (hch.2.2.2.1 σ h_step_hyp_9740).1
  set φ : X → ℝ := Λ + (n + 1 : ℝ) • IsSuppAbsLePred y with hφ
  have h_mem_hyp_394 : (fun x => σ x ^ (n + 1) * F x) ∈ V.matrix_linear_eventually_lem_2 φ := by
    refine ⟨fun O τ hτ => ((h_le_hyp_2960 O τ hτ).pow (n + 1)).mul (hF.1 O τ hτ), fun x hx => by simp [hF.2.1 x hx], ?_⟩
    refine lt_of_le_of_lt (exp_norm_le_lem_118 (fun _ => h) σ F Λ φ (IsSuppAbsLePred y) (A := max A₀ 1) (P := max P₀ 0) hk
      (by positivity) (le_max_right _ _) (fun x => by simp [hφ]) (fun x hx => ?_) (fun x hx => ?_))
      (ENNReal.mul_lt_top ENNReal.ofReal_lt_top hF.2.2)
    · rw [hsq]
      calc ‖h x‖ ^ 2 ≤ A₀ * Real.exp (((k : ℝ) • Λ) x) := hA₀ x (hVU hx)
        _ ≤ max A₀ 1 * Real.exp (k * Λ x) := by
          simp only [Pi.smul_apply, smul_eq_mul]
          exact mul_le_mul_of_nonneg_right (le_max_left _ _) (Real.exp_pos _).le
    · obtain ⟨-, -, h2⟩ := hσ x hx
      have h_step_hyp_25826 : cont_measurable_norm_eq_lem (fun i x => y x i) x = matrixNormSumDef (y x) := rfl
      rw [h_step_hyp_25826] at h2
      rw [IsSuppAbsLePred, Real.exp_log (hN x)]
      exact h2.trans (mul_le_mul_of_nonneg_right (le_max_left _ _) (hN x).le)
  have hφc : ContinuousOn φ (id ⁻¹' U.Ω) := by
    have h_step_hyp_3866 : Continuous (IsSuppAbsLePred y) := by
      unfold IsSuppAbsLePred matrixNormSumDef
      exact (continuous_finsetSum _ fun i _ => ((continuous_apply i).comp hy.1).norm.pow 2).log
        fun x => (hN x).ne'
    exact hΛ.add (h_step_hyp_3866.continuousOn.const_smul _)
  obtain ⟨g, hg, h_le_hyp_13138⟩ := (hadj φ hφc).1 _ h_mem_hyp_394
  refine ⟨g, hg, fun h0 => ?_⟩
  have := h_le_hyp_13138 x₀ h_mem_hyp_1546
  rw [h0] at this
  simp only [Pi.zero_apply, id, val_fld_1424, mul_one] at this
  exact mul_ne_zero (pow_ne_zero _ (hσ x₀ h_mem_hyp_1546).1) (hch.2.2.2.2.2.1 x₀ h_mem_hyp_1546) this.symm

end Arithmetic2.MilnorWood.PolynomialRingsNs966
