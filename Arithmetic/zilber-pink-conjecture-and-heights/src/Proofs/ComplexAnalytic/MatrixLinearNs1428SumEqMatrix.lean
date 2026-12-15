import Mathlib
import Proofs.MatrixLinear.MatrixLinearNs1428ConstantZero
set_option autoImplicit false
noncomputable section
open Matrix Complex Filter Topology Metric
attribute [local instance] LieRing.ofAssociativeRing LieAlgebra.ofAssociativeAlgebra

namespace MatrixLinearNs2372.MatrixLinearNs1428

section
variable {n : Type} [Fintype n] [DecidableEq n]

private lemma sum_eq_of_matrix_lem_142 (L : Matrix n n ℂ →ₗ[ℂ] Matrix n n ℂ)
    (M : Matrix n n ℂ) (p q : n) : L M p q = ∑ i, ∑ j, M i j * L (single i j 1) p q := by
  conv_lhs => rw [matrix_eq_sum_single M]
  simp only [map_sum, Matrix.sum_apply]
  refine Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j _ => ?_
  have e : single i j (M i j) = M i j • single i j (1 : ℂ) := by
    rw [smul_single, smul_eq_mul, mul_one]
  rw [e, map_smul, Matrix.smul_apply, smul_eq_mul]

private lemma complex_analytic_eq_of_matrix_lem_38 (L : Matrix n n ℂ →ₗ[ℂ] Matrix n n ℂ)
    {F : ℂ → Matrix n n ℂ} {t₀ : ℂ} (hF : ∀ i j, AnalyticAt ℂ (fun t => F t i j) t₀) (p q : n) :
    AnalyticAt ℂ (fun t => L (F t) p q) t₀ := by
  rw [show (fun t => L (F t) p q) = fun t => ∑ i, ∑ j, F t i j * L (single i j 1) p q from
    funext fun t => sum_eq_of_matrix_lem_142 L (F t) p q]
  exact Finset.analyticAt_fun_sum _ fun i _ => Finset.analyticAt_fun_sum _ fun j _ =>
    (hF i j).mul analyticAt_const

private lemma deriv_eq_of_diff_matrix_lem_6 (L : Matrix n n ℂ →ₗ[ℂ] Matrix n n ℂ) {F : ℂ → Matrix n n ℂ}
    {t : ℂ} (hF : ∀ i j, DifferentiableAt ℂ (fun s => F s i j) t) (p q : n) :
    deriv (fun s => L (F s) p q) t = L (convexMeasureDef_96 ℂ F t 1) p q := by
  rw [show (fun s => L (F s) p q) = fun s => ∑ i, ∑ j, F s i j * L (single i j 1) p q from
    funext fun s => sum_eq_of_matrix_lem_142 L (F s) p q,
    sum_eq_of_matrix_lem_142 L (convexMeasureDef_96 ℂ F t 1) p q]
  have h : HasDerivAt (fun s => ∑ i, ∑ j, F s i j * L (single i j 1) p q)
      (∑ i, ∑ j, deriv (fun s => F s i j) t * L (single i j 1) p q) t :=
    HasDerivAt.fun_sum fun i _ => HasDerivAt.fun_sum fun j _ => (hF i j).hasDerivAt.mul_const _
  rw [h.deriv]
  rfl

private lemma complex_analytic_prop_of_submodule_matrix_lem (val_fld_4958 : PolynomialRingsNs994) (polynomial_rings_le_lem_644 : PolynomialRingsNs2000) (hB0 : constantZero)
    {𝔥 V : Submodule ℂ (Matrix n n ℂ)} {b : Matrix n n ℂ}
    (hV : ∀ a ∈ 𝔥, ∀ z ∈ V, a * z - z * a ∈ V) (hb : ∀ a ∈ 𝔥, a * b - b * a ∈ V)
    {C Ω : ℂ → Matrix n n ℂ} {T : Set ℂ} (h_coeff_sum_eq_hyp : IsOpen T) (h_mem_hyp_1064 : IsPreconnected T)
    (h0 : (0 : ℂ) ∈ T) (val_fld_5594 : C 0 = 1) (hC : IsAnalyticMatrixMatrixEqPred ℂ C T) (diff_det_eq_of_matrix_lem_6 : ∀ t ∈ T, (C t).det ≠ 0)
    (h_step_hyp_61992 : ∀ t ∈ T, Ω t ∈ 𝔥) (h_step_hyp_30456 : ∀ i j, AnalyticAt ℂ (fun t => Ω t i j) 0)
    (hd : ∀ t ∈ T, convexMeasureDef_96 ℂ C t 1 = Ω t * C t) :
    ∀ t ∈ T, C t * b * (C t)⁻¹ - b ∈ V := by
  obtain ⟨W, hW⟩ := V.exists_isCompl
  obtain ⟨π, hπ⟩ : ∃ π : Matrix n n ℂ →ₗ[ℂ] Matrix n n ℂ, π = W.projection V hW.symm := ⟨_, rfl⟩
  have nat_deg_lt_fld_2 : ∀ x, π x = 0 ↔ x ∈ V := fun x => by
    rw [hπ]; exact Submodule.projection_apply_eq_zero_iff _
  have h_surj_hyp_72 : ∀ x, x - π x ∈ V := fun x => by
    rw [hπ]; exact Submodule.sub_projection_mem _ x
  have mvpoly_poly_tot_deg_le_lem_206 := (val_fld_4958 ℂ ℂ T).1
  have h_step_hyp_44032 : IsAnalyticMatrixMatrixEqPred ℂ (fun t => (C t)⁻¹) T := ((val_fld_4958 ℂ ℂ T).2.2 n C hC).2.2 diff_det_eq_of_matrix_lem_6
  have hbc : IsAnalyticMatrixMatrixEqPred ℂ (fun _ : ℂ => b) T := fun _ _ _ _ => analyticAt_const
  have h_step_hyp_9860 : IsAnalyticMatrixMatrixEqPred ℂ (fun t => C t * b) T := (mvpoly_poly_tot_deg_le_lem_206 n n n C (fun _ => b) hC hbc).1
  have hP : IsAnalyticMatrixMatrixEqPred ℂ (fun t => C t * b * (C t)⁻¹) T :=
    (mvpoly_poly_tot_deg_le_lem_206 n n n (fun t => C t * b) (fun t => (C t)⁻¹) h_step_hyp_9860 h_step_hyp_44032).1
  have hz : ∀ i j, AnalyticOnNhd ℂ (fun t => (C t * b * (C t)⁻¹ - b) i j) T :=
    fun i j => (hP i j).sub analyticOnNhd_const
  have h_norm_lt_hyp_44 : ∀ t ∈ T, convexMeasureDef_96 ℂ (fun s => C s * b * (C s)⁻¹ - b) t 1 =
      Ω t * (C t * b * (C t)⁻¹) - C t * b * (C t)⁻¹ * Ω t := by
    intro t ht
    have h_le_hyp_604 : IsAnalyticMatrixMatrixEqPred ℂ C {t} := fun i j => (hC i j).mono (Set.singleton_subset_iff.2 ht)
    have hinv := (polynomial_rings_le_lem_644 ℂ ℂ n C t 1 h_le_hyp_604 (diff_det_eq_of_matrix_lem_6 t ht)).1
    have h_step_hyp_31332 : C t * (C t)⁻¹ = 1 := Matrix.mul_nonsing_inv _ (isUnit_iff_ne_zero.2 (diff_det_eq_of_matrix_lem_6 t ht))
    have e1 : convexMeasureDef_96 ℂ (fun s => C s * b * (C s)⁻¹ - b) t 1 = convexMeasureDef_96 ℂ (fun s => C s * b * (C s)⁻¹) t 1 := by
      ext i j; simp [convexMeasureDef_96]
    have hconst : convexMeasureDef_96 ℂ (fun _ : ℂ => b) t 1 = 0 := by ext i j; simp [convexMeasureDef_96]
    rw [e1, (mvpoly_poly_tot_deg_le_lem_206 n n n _ _ h_step_hyp_9860 h_step_hyp_44032).2 t ht 1, (mvpoly_poly_tot_deg_le_lem_206 n n n C (fun _ => b) hC hbc).2 t ht 1,
      hconst, hinv, hd t ht]
    calc _ = Ω t * (C t * b * (C t)⁻¹) - C t * b * (C t)⁻¹ * Ω t * (C t * (C t)⁻¹) := by
          noncomm_ring
      _ = _ := by rw [h_step_hyp_31332, mul_one]
  have h_eventually_hyp_212 : ∀ᶠ t in 𝓝 (0 : ℂ), ∀ k : n × n,
      deriv (fun s => π (C s * b * (C s)⁻¹ - b) k.1 k.2) t =
        ∑ l : n × n, π (Ω t * single l.1 l.2 1 - single l.1 l.2 1 * Ω t) k.1 k.2 *
          π (C t * b * (C t)⁻¹ - b) l.1 l.2 := by
    filter_upwards [h_coeff_sum_eq_hyp.mem_nhds h0] with t ht k
    rw [deriv_eq_of_diff_matrix_lem_6 π (fun i j => (hz i j t ht).differentiableAt) k.1 k.2, h_norm_lt_hyp_44 t ht]
    obtain ⟨Y, hY⟩ : ∃ Y, π (C t * b * (C t)⁻¹ - b) = Y := ⟨_, rfl⟩
    rw [hY]
    have hdiff : π (Ω t * (C t * b * (C t)⁻¹) - C t * b * (C t)⁻¹ * Ω t) =
        π (Ω t * Y - Y * Ω t) := by
      rw [← sub_eq_zero, ← map_sub, nat_deg_lt_fld_2]
      have e : Ω t * (C t * b * (C t)⁻¹) - C t * b * (C t)⁻¹ * Ω t - (Ω t * Y - Y * Ω t) =
          (Ω t * b - b * Ω t) + (Ω t * (C t * b * (C t)⁻¹ - b - Y) -
            (C t * b * (C t)⁻¹ - b - Y) * Ω t) := by
        noncomm_ring
      rw [e]
      exact V.add_mem (hb _ (h_step_hyp_61992 t ht)) (hV _ (h_step_hyp_61992 t ht) _ (hY ▸ h_surj_hyp_72 _))
    rw [hdiff]
    have hL := sum_eq_of_matrix_lem_142
      (π ∘ₗ (LinearMap.mulLeft ℂ (Ω t) - LinearMap.mulRight ℂ (Ω t))) Y k.1 k.2
    simp only [LinearMap.coe_comp, Function.comp_apply, LinearMap.sub_apply,
      LinearMap.mulLeft_apply, LinearMap.mulRight_apply] at hL
    rw [hL, Fintype.sum_prod_type' (fun i j => π (Ω t * single i j 1 - single i j 1 * Ω t) k.1 k.2 * Y i j)]
    exact Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j _ => mul_comm _ _
  have h_step_hyp_14806 : ∀ k l : n × n, AnalyticAt ℂ
      (fun t => π (Ω t * single l.1 l.2 1 - single l.1 l.2 1 * Ω t) k.1 k.2) 0 := by
    intro k l
    have h := complex_analytic_eq_of_matrix_lem_38
      (π ∘ₗ (LinearMap.mulRight ℂ (single l.1 l.2 (1 : ℂ)) - LinearMap.mulLeft ℂ (single l.1 l.2 1)))
      h_step_hyp_30456 k.1 k.2
    simpa only [LinearMap.coe_comp, Function.comp_apply, LinearMap.sub_apply,
      LinearMap.mulLeft_apply, LinearMap.mulRight_apply] using h
  have h_eq_zero_hyp_48 : (fun k : n × n => π (C 0 * b * (C 0)⁻¹ - b) k.1 k.2) = 0 := by
    funext k; simp [val_fld_5594]
  have matrix_linear_eq_of_mvpoly_poly_lem_12 := hB0 (n × n) (fun t k => π (C t * b * (C t)⁻¹ - b) k.1 k.2)
    (fun t k l => π (Ω t * single l.1 l.2 1 - single l.1 l.2 1 * Ω t) k.1 k.2) 0
    (fun k => complex_analytic_eq_of_matrix_lem_38 π (fun i j => hz i j 0 h0) k.1 k.2) h_step_hyp_14806 h_eventually_hyp_212 h_eq_zero_hyp_48
  intro t ht
  rw [← nat_deg_lt_fld_2]
  ext p q
  have hk := AnalyticOnNhd.eqOn_zero_of_preconnected_of_eventuallyEq_zero
    (f := fun s => π (C s * b * (C s)⁻¹ - b) p q)
    (fun s hs => complex_analytic_eq_of_matrix_lem_38 π (fun i j => hz i j s hs) p q) h_mem_hyp_1064 h0
    (matrix_linear_eq_of_mvpoly_poly_lem_12.mono fun s hs => congrFun hs (p, q)) ht
  exact hk

end

theorem complex_analytic_eq_lem_468 : IsMatrixLinearEqPred1596 := by
  intro val_fld_4958 polynomial_rings_le_lem_644 hB0 val_fld_6692 d n _ _ _ _ c D 𝔥 h_step_hyp_48892 h_step_hyp_3686 hc diff_det_eq_of_matrix_lem_6 hom hw1 w hw
  obtain ⟨abelianHeightsDef_260, h_step_hyp_16852, hc1⟩ := hw1
  refine ⟨diff_det_eq_of_matrix_lem_6 w hw, fun V b hV hb => ?_⟩
  show c w * b * (c w)⁻¹ - b ∈ V
  obtain ⟨ℓ, hℓ⟩ : ∃ ℓ : ℂ → d → ℂ, ℓ = fun t => abelianHeightsDef_260 + t • (w - abelianHeightsDef_260) := ⟨_, rfl⟩
  have h_le_hyp_722 : ∀ t i, ℓ t i = abelianHeightsDef_260 i + t * (w i - abelianHeightsDef_260 i) := fun t i => by simp [hℓ]
  have h_step_hyp_44456 : ∀ t, AnalyticAt ℂ ℓ t := by
    intro t; rw [hℓ]; fun_prop
  have h_cont_hyp_6 : Continuous ℓ := by rw [hℓ]; fun_prop
  have h_step_hyp_7750 : ℓ 0 = abelianHeightsDef_260 := by simp [hℓ]
  have h_le_hyp_13276 : ℓ 1 = w := by simp [hℓ]
  have diff_deriv_eq_lem_12 : ∀ t i, deriv (fun s => ℓ s i) t = w i - abelianHeightsDef_260 i := by
    intro t i
    have h := ((hasDerivAt_id t).mul_const (w i - abelianHeightsDef_260 i)).const_add (abelianHeightsDef_260 i)
    simp only [id, one_mul] at h
    rw [show (fun s => ℓ s i) = fun s => abelianHeightsDef_260 i + s * (w i - abelianHeightsDef_260 i) from funext fun s => h_le_hyp_722 s i]
    exact h.deriv
  have val_fld_2864 : (0 : ℂ) ∈ ℓ ⁻¹' D := by rw [Set.mem_preimage, h_step_hyp_7750]; exact h_step_hyp_16852
  have val_fld_5822 : (1 : ℂ) ∈ ℓ ⁻¹' D := by rw [Set.mem_preimage, h_le_hyp_13276]; exact hw
  have h_mem_hyp_1064 : Convex ℝ (ℓ ⁻¹' D) := by
    intro x hx y hy a e ha he hae
    have hmem := h_step_hyp_3686 hx hy ha he hae
    have h_step_hyp_3024 : (a : ℂ) + e = 1 := by exact_mod_cast hae
    show ℓ (a • x + e • y) ∈ D
    convert hmem using 1
    funext i
    simp only [Pi.add_apply, Pi.smul_apply, h_le_hyp_722, Complex.real_smul]
    linear_combination (-(abelianHeightsDef_260 i)) * h_step_hyp_3024
  have hC : IsAnalyticMatrixMatrixEqPred ℂ (fun t => c (ℓ t)) (ℓ ⁻¹' D) := fun i j t ht => (hc i j (ℓ t) ht).comp (h_step_hyp_44456 t)
  obtain ⟨h_step_hyp_31592, -, hchain⟩ := val_fld_6692 d n c D h_step_hyp_48892 hc diff_det_eq_of_matrix_lem_6
  have h_step_hyp_61992 : ∀ t ∈ ℓ ⁻¹' D, ∑ i, (w i - abelianHeightsDef_260 i) • artinGaloisDef_26 c i (ℓ t) ∈ 𝔥 := fun t ht =>
    Submodule.sum_mem _ fun i _ => Submodule.smul_mem _ _ (hom _ ht i)
  have h_step_hyp_30456 : ∀ p q, AnalyticAt ℂ (fun t => (∑ i, (w i - abelianHeightsDef_260 i) • artinGaloisDef_26 c i (ℓ t)) p q) 0 := by
    intro p q
    rw [show (fun t => (∑ i, (w i - abelianHeightsDef_260 i) • artinGaloisDef_26 c i (ℓ t)) p q) =
        fun t => ∑ i, (w i - abelianHeightsDef_260 i) * artinGaloisDef_26 c i (ℓ t) p q from
      funext fun t => by simp [Matrix.sum_apply]]
    exact Finset.analyticAt_fun_sum _ fun i _ =>
      analyticAt_const.mul ((h_step_hyp_31592 i p q (ℓ 0) val_fld_2864).comp (h_step_hyp_44456 0))
  have hd : ∀ t ∈ ℓ ⁻¹' D, convexMeasureDef_96 ℂ (fun t => c (ℓ t)) t 1 =
      (∑ i, (w i - abelianHeightsDef_260 i) • artinGaloisDef_26 c i (ℓ t)) * c (ℓ t) := by
    intro t ht
    rw [hchain ℓ t (h_step_hyp_44456 t) ht]
    simp only [diff_deriv_eq_lem_12]
  have key := complex_analytic_prop_of_submodule_matrix_lem val_fld_4958 polynomial_rings_le_lem_644 hB0 hV hb (h_step_hyp_48892.preimage h_cont_hyp_6)
    h_mem_hyp_1064.isPreconnected val_fld_2864 (by rw [h_step_hyp_7750]; exact hc1) hC (fun t ht => diff_det_eq_of_matrix_lem_6 _ ht) h_step_hyp_61992 h_step_hyp_30456 hd 1 val_fld_5822
  rwa [h_le_hyp_13276] at key

end MatrixLinearNs2372.MatrixLinearNs1428
