import Mathlib
import Proofs.Convex.ConvexMvpolyMatrix6
set_option autoImplicit false
noncomputable section
open Matrix Complex Filter Topology Metric
attribute [local instance] LieRing.ofAssociativeRing LieAlgebra.ofAssociativeAlgebra

namespace aux_sym_9078.aux_sym_5475

section
variable {n : Type} [Fintype n] [DecidableEq n]

private lemma sum_eq_of_matrix_linear_map_lem_2 (L : Matrix n n ℂ →ₗ[ℂ] Matrix n n ℂ)
    (M : Matrix n n ℂ) (p q : n) : L M p q = ∑ i, ∑ j, M i j * L (single i j 1) p q := by
  conv_lhs => rw [matrix_eq_sum_single M]
  simp only [map_sum, Matrix.sum_apply]
  refine Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j _ => ?_
  have e : single i j (M i j) = M i j • single i j (1 : ℂ) := by
    rw [smul_single, smul_eq_mul, mul_one]
  rw [e, map_smul, Matrix.smul_apply, smul_eq_mul]

private lemma complex_analytic_of_matrix_lem_4 (L : Matrix n n ℂ →ₗ[ℂ] Matrix n n ℂ)
    {F : ℂ → Matrix n n ℂ} {t₀ : ℂ} (hF : ∀ i j, AnalyticAt ℂ (fun t => F t i j) t₀) (p q : n) :
    AnalyticAt ℂ (fun t => L (F t) p q) t₀ := by
  rw [show (fun t => L (F t) p q) = fun t => ∑ i, ∑ j, F t i j * L (single i j 1) p q from
    funext fun t => sum_eq_of_matrix_linear_map_lem_2 L (F t) p q]
  exact Finset.analyticAt_fun_sum _ fun i _ => Finset.analyticAt_fun_sum _ fun j _ =>
    (hF i j).mul analyticAt_const

private lemma complex_deriv_eq_of_matrix_lem_4 (L : Matrix n n ℂ →ₗ[ℂ] Matrix n n ℂ) {F : ℂ → Matrix n n ℂ}
    {t : ℂ} (hF : ∀ i j, DifferentiableAt ℂ (fun s => F s i j) t) (p q : n) :
    deriv (fun s => L (F s) p q) t = L (aux_sym_1133 ℂ F t 1) p q := by
  rw [show (fun s => L (F s) p q) = fun s => ∑ i, ∑ j, F s i j * L (single i j 1) p q from
    funext fun s => sum_eq_of_matrix_linear_map_lem_2 L (F s) p q,
    sum_eq_of_matrix_linear_map_lem_2 L (aux_sym_1133 ℂ F t 1) p q]
  have h : HasDerivAt (fun s => ∑ i, ∑ j, F s i j * L (single i j 1) p q)
      (∑ i, ∑ j, deriv (fun s => F s i j) t * L (single i j 1) p q) t :=
    HasDerivAt.fun_sum fun i _ => HasDerivAt.fun_sum fun j _ => (hF i j).hasDerivAt.mul_const _
  rw [h.deriv]
  rfl

private lemma mem_of_matrix_det_lem_8 (aux_sym_8118 : aux_sym_4540) (aux_sym_3777 : aux_sym_9513) (hB0 : aux_sym_9577)
    {𝔥 V : Submodule ℂ (Matrix n n ℂ)} {b : Matrix n n ℂ}
    (hV : ∀ a ∈ 𝔥, ∀ z ∈ V, a * z - z * a ∈ V) (hb : ∀ a ∈ 𝔥, a * b - b * a ∈ V)
    {C Ω : ℂ → Matrix n n ℂ} {T : Set ℂ} (h_step_7433 : IsOpen T) (h_step_13241 : IsPreconnected T)
    (h0 : (0 : ℂ) ∈ T) (aux_sym_9176 : C 0 = 1) (hC : matrixDef_329 ℂ C T) (aux_sym_6395 : ∀ t ∈ T, (C t).det ≠ 0)
    (h_step_54887 : ∀ t ∈ T, Ω t ∈ 𝔥) (h_step_26874 : ∀ i j, AnalyticAt ℂ (fun t => Ω t i j) 0)
    (hd : ∀ t ∈ T, aux_sym_1133 ℂ C t 1 = Ω t * C t) :
    ∀ t ∈ T, C t * b * (C t)⁻¹ - b ∈ V := by
  obtain ⟨W, hW⟩ := V.exists_isCompl
  obtain ⟨π, hπ⟩ : ∃ π : Matrix n n ℂ →ₗ[ℂ] Matrix n n ℂ, π = W.projection V hW.symm := ⟨_, rfl⟩
  have aux_sym_5293 : ∀ x, π x = 0 ↔ x ∈ V := fun x => by
    rw [hπ]; exact Submodule.projection_apply_eq_zero_iff _
  have h_step_52137 : ∀ x, x - π x ∈ V := fun x => by
    rw [hπ]; exact Submodule.sub_projection_mem _ x
  have aux_sym_8200 := (aux_sym_8118 ℂ ℂ T).1
  have h_step_38903 : matrixDef_329 ℂ (fun t => (C t)⁻¹) T := ((aux_sym_8118 ℂ ℂ T).2.2 n C hC).2.2 aux_sym_6395
  have hbc : matrixDef_329 ℂ (fun _ : ℂ => b) T := fun _ _ _ _ => analyticAt_const
  have h_step_8670 : matrixDef_329 ℂ (fun t => C t * b) T := (aux_sym_8200 n n n C (fun _ => b) hC hbc).1
  have hP : matrixDef_329 ℂ (fun t => C t * b * (C t)⁻¹) T :=
    (aux_sym_8200 n n n (fun t => C t * b) (fun t => (C t)⁻¹) h_step_8670 h_step_38903).1
  have hz : ∀ i j, AnalyticOnNhd ℂ (fun t => (C t * b * (C t)⁻¹ - b) i j) T :=
    fun i j => (hP i j).sub analyticOnNhd_const
  have h_step_24935 : ∀ t ∈ T, aux_sym_1133 ℂ (fun s => C s * b * (C s)⁻¹ - b) t 1 =
      Ω t * (C t * b * (C t)⁻¹) - C t * b * (C t)⁻¹ * Ω t := by
    intro t ht
    have h_step_2179 : matrixDef_329 ℂ C {t} := fun i j => (hC i j).mono (Set.singleton_subset_iff.2 ht)
    have hinv := (aux_sym_3777 ℂ ℂ n C t 1 h_step_2179 (aux_sym_6395 t ht)).1
    have h_step_27643 : C t * (C t)⁻¹ = 1 := Matrix.mul_nonsing_inv _ (isUnit_iff_ne_zero.2 (aux_sym_6395 t ht))
    have e1 : aux_sym_1133 ℂ (fun s => C s * b * (C s)⁻¹ - b) t 1 = aux_sym_1133 ℂ (fun s => C s * b * (C s)⁻¹) t 1 := by
      ext i j; simp [aux_sym_1133]
    have hconst : aux_sym_1133 ℂ (fun _ : ℂ => b) t 1 = 0 := by ext i j; simp [aux_sym_1133]
    rw [e1, (aux_sym_8200 n n n _ _ h_step_8670 h_step_38903).2 t ht 1, (aux_sym_8200 n n n C (fun _ => b) hC hbc).2 t ht 1,
      hconst, hinv, hd t ht]
    calc _ = Ω t * (C t * b * (C t)⁻¹) - C t * b * (C t)⁻¹ * Ω t * (C t * (C t)⁻¹) := by
          noncomm_ring
      _ = _ := by rw [h_step_27643, mul_one]
  have h_step_51180 : ∀ᶠ t in 𝓝 (0 : ℂ), ∀ k : n × n,
      deriv (fun s => π (C s * b * (C s)⁻¹ - b) k.1 k.2) t =
        ∑ l : n × n, π (Ω t * single l.1 l.2 1 - single l.1 l.2 1 * Ω t) k.1 k.2 *
          π (C t * b * (C t)⁻¹ - b) l.1 l.2 := by
    filter_upwards [h_step_7433.mem_nhds h0] with t ht k
    rw [complex_deriv_eq_of_matrix_lem_4 π (fun i j => (hz i j t ht).differentiableAt) k.1 k.2, h_step_24935 t ht]
    obtain ⟨Y, hY⟩ : ∃ Y, π (C t * b * (C t)⁻¹ - b) = Y := ⟨_, rfl⟩
    rw [hY]
    have hdiff : π (Ω t * (C t * b * (C t)⁻¹) - C t * b * (C t)⁻¹ * Ω t) =
        π (Ω t * Y - Y * Ω t) := by
      rw [← sub_eq_zero, ← map_sub, aux_sym_5293]
      have e : Ω t * (C t * b * (C t)⁻¹) - C t * b * (C t)⁻¹ * Ω t - (Ω t * Y - Y * Ω t) =
          (Ω t * b - b * Ω t) + (Ω t * (C t * b * (C t)⁻¹ - b - Y) -
            (C t * b * (C t)⁻¹ - b - Y) * Ω t) := by
        noncomm_ring
      rw [e]
      exact V.add_mem (hb _ (h_step_54887 t ht)) (hV _ (h_step_54887 t ht) _ (hY ▸ h_step_52137 _))
    rw [hdiff]
    have hL := sum_eq_of_matrix_linear_map_lem_2
      (π ∘ₗ (LinearMap.mulLeft ℂ (Ω t) - LinearMap.mulRight ℂ (Ω t))) Y k.1 k.2
    simp only [LinearMap.coe_comp, Function.comp_apply, LinearMap.sub_apply,
      LinearMap.mulLeft_apply, LinearMap.mulRight_apply] at hL
    rw [hL, Fintype.sum_prod_type' (fun i j => π (Ω t * single i j 1 - single i j 1 * Ω t) k.1 k.2 * Y i j)]
    exact Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j _ => mul_comm _ _
  have h_step_13050 : ∀ k l : n × n, AnalyticAt ℂ
      (fun t => π (Ω t * single l.1 l.2 1 - single l.1 l.2 1 * Ω t) k.1 k.2) 0 := by
    intro k l
    have h := complex_analytic_of_matrix_lem_4
      (π ∘ₗ (LinearMap.mulRight ℂ (single l.1 l.2 (1 : ℂ)) - LinearMap.mulLeft ℂ (single l.1 l.2 1)))
      h_step_26874 k.1 k.2
    simpa only [LinearMap.coe_comp, Function.comp_apply, LinearMap.sub_apply,
      LinearMap.mulLeft_apply, LinearMap.mulRight_apply] using h
  have h_step_18679 : (fun k : n × n => π (C 0 * b * (C 0)⁻¹ - b) k.1 k.2) = 0 := by
    funext k; simp [aux_sym_9176]
  have aux_sym_398 := hB0 (n × n) (fun t k => π (C t * b * (C t)⁻¹ - b) k.1 k.2)
    (fun t k l => π (Ω t * single l.1 l.2 1 - single l.1 l.2 1 * Ω t) k.1 k.2) 0
    (fun k => complex_analytic_of_matrix_lem_4 π (fun i j => hz i j 0 h0) k.1 k.2) h_step_13050 h_step_51180 h_step_18679
  intro t ht
  rw [← aux_sym_5293]
  ext p q
  have hk := AnalyticOnNhd.eqOn_zero_of_preconnected_of_eventuallyEq_zero
    (f := fun s => π (C s * b * (C s)⁻¹ - b) p q)
    (fun s hs => complex_analytic_of_matrix_lem_4 π (fun i j => hz i j s hs) p q) h_step_13241 h0
    (aux_sym_398.mono fun s hs => congrFun hs (p, q)) ht
  exact hk

end

theorem aux_lem_15076 : auxDef_11329 := by
  intro aux_sym_8118 aux_sym_3777 hB0 aux_sym_10908 d n _ _ _ _ c D 𝔥 h_step_43265 h_step_3241 hc aux_sym_6395 hom hw1 w hw
  obtain ⟨aux_sym_3055, h_step_14853, hc1⟩ := hw1
  refine ⟨aux_sym_6395 w hw, fun V b hV hb => ?_⟩
  show c w * b * (c w)⁻¹ - b ∈ V
  obtain ⟨ℓ, hℓ⟩ : ∃ ℓ : ℂ → d → ℂ, ℓ = fun t => aux_sym_3055 + t • (w - aux_sym_3055) := ⟨_, rfl⟩
  have h_step_2691 : ∀ t i, ℓ t i = aux_sym_3055 i + t * (w i - aux_sym_3055 i) := fun t i => by simp [hℓ]
  have h_step_39264 : ∀ t, AnalyticAt ℂ ℓ t := by
    intro t; rw [hℓ]; fun_prop
  have h_step_1867 : Continuous ℓ := by rw [hℓ]; fun_prop
  have h_step_6812 : ℓ 0 = aux_sym_3055 := by simp [hℓ]
  have h_step_47870 : ℓ 1 = w := by simp [hℓ]
  have aux_sym_2511 : ∀ t i, deriv (fun s => ℓ s i) t = w i - aux_sym_3055 i := by
    intro t i
    have h := ((hasDerivAt_id t).mul_const (w i - aux_sym_3055 i)).const_add (aux_sym_3055 i)
    simp only [id, one_mul] at h
    rw [show (fun s => ℓ s i) = fun s => aux_sym_3055 i + s * (w i - aux_sym_3055 i) from funext fun s => h_step_2691 s i]
    exact h.deriv
  have aux_sym_4786 : (0 : ℂ) ∈ ℓ ⁻¹' D := by rw [Set.mem_preimage, h_step_6812]; exact h_step_14853
  have aux_sym_9572 : (1 : ℂ) ∈ ℓ ⁻¹' D := by rw [Set.mem_preimage, h_step_47870]; exact hw
  have h_step_13241 : Convex ℝ (ℓ ⁻¹' D) := by
    intro x hx y hy a e ha he hae
    have hmem := h_step_3241 hx hy ha he hae
    have h_step_2620 : (a : ℂ) + e = 1 := by exact_mod_cast hae
    show ℓ (a • x + e • y) ∈ D
    convert hmem using 1
    funext i
    simp only [Pi.add_apply, Pi.smul_apply, h_step_2691, Complex.real_smul]
    linear_combination (-(aux_sym_3055 i)) * h_step_2620
  have hC : matrixDef_329 ℂ (fun t => c (ℓ t)) (ℓ ⁻¹' D) := fun i j t ht => (hc i j (ℓ t) ht).comp (h_step_39264 t)
  obtain ⟨h_step_27859, -, hchain⟩ := aux_sym_10908 d n c D h_step_43265 hc aux_sym_6395
  have h_step_54887 : ∀ t ∈ ℓ ⁻¹' D, ∑ i, (w i - aux_sym_3055 i) • aux_sym_165 c i (ℓ t) ∈ 𝔥 := fun t ht =>
    Submodule.sum_mem _ fun i _ => Submodule.smul_mem _ _ (hom _ ht i)
  have h_step_26874 : ∀ p q, AnalyticAt ℂ (fun t => (∑ i, (w i - aux_sym_3055 i) • aux_sym_165 c i (ℓ t)) p q) 0 := by
    intro p q
    rw [show (fun t => (∑ i, (w i - aux_sym_3055 i) • aux_sym_165 c i (ℓ t)) p q) =
        fun t => ∑ i, (w i - aux_sym_3055 i) * aux_sym_165 c i (ℓ t) p q from
      funext fun t => by simp [Matrix.sum_apply]]
    exact Finset.analyticAt_fun_sum _ fun i _ =>
      analyticAt_const.mul ((h_step_27859 i p q (ℓ 0) aux_sym_4786).comp (h_step_39264 0))
  have hd : ∀ t ∈ ℓ ⁻¹' D, aux_sym_1133 ℂ (fun t => c (ℓ t)) t 1 =
      (∑ i, (w i - aux_sym_3055 i) • aux_sym_165 c i (ℓ t)) * c (ℓ t) := by
    intro t ht
    rw [hchain ℓ t (h_step_39264 t) ht]
    simp only [aux_sym_2511]
  have key := mem_of_matrix_det_lem_8 aux_sym_8118 aux_sym_3777 hB0 hV hb (h_step_43265.preimage h_step_1867)
    h_step_13241.isPreconnected aux_sym_4786 (by rw [h_step_6812]; exact hc1) hC (fun t ht => aux_sym_6395 _ ht) h_step_54887 h_step_26874 hd 1 aux_sym_9572
  rwa [h_step_47870] at key

end aux_sym_9078.aux_sym_5475
