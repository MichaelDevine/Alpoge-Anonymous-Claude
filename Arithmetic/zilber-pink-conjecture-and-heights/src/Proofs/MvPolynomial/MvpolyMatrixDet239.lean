import Mathlib

set_option autoImplicit false
noncomputable section
open Filter Topology Metric Set

namespace aux_sym_2832.MvpolyMatrixNs43

local notation:70 A:70 " ⬝ₘ " B:71 => @HMul.hMul _ _ _ Matrix.instHMulOfFintypeOfMulOfAddCommMonoid A B

variable {G : ℕ}

def aux_sym_3447 (aux_sym_2504 : Matrix (Fin G ⊕ Fin G) (Fin G ⊕ Fin G) ℂ) (Δ : Matrix (Fin G) (Fin G) ℂ) : Matrix (Fin G) (Fin G) ℂ :=
  (aux_sym_2504⁻¹ ⬝ₘ Matrix.fromRows Δ 0).toRows₂

theorem eq_zero_of_matrix_det_lem_3 (aux_sym_2504 : Matrix (Fin G ⊕ Fin G) (Fin G ⊕ Fin G) ℂ) (h_step_34781 : aux_sym_2504.det ≠ 0) (T₀ : Matrix (Fin G) (Fin G) ℂ)
    (hcol : ∀ a j, aux_sym_2504 a (Sum.inl j) = Matrix.fromRows T₀ 1 a j) (Δ : Matrix (Fin G) (Fin G) ℂ)
    (h : aux_sym_3447 aux_sym_2504 Δ = 0) : Δ = 0 := by
  have h_step_14300 : IsUnit aux_sym_2504.det := isUnit_iff_ne_zero.2 h_step_34781
  set Y := aux_sym_2504⁻¹ ⬝ₘ Matrix.fromRows Δ 0 with hY
  have h_step_33477 : Y = Matrix.fromRows Y.toRows₁ 0 := by
    rw [← h, aux_sym_3447, ← hY, Matrix.fromRows_toRows]
  have e : Matrix.fromRows Δ 0 = aux_sym_2504 ⬝ₘ Y := by
    rw [hY, ← Matrix.mul_assoc, Matrix.mul_nonsing_inv _ h_step_14300, Matrix.one_mul]
  rw [h_step_33477] at e
  have e2 : aux_sym_2504 ⬝ₘ Matrix.fromRows Y.toRows₁ (0 : Matrix (Fin G) (Fin G) ℂ) = Matrix.fromRows T₀ 1 ⬝ₘ Y.toRows₁ := by
    ext a j
    simp only [Matrix.mul_apply, Fintype.sum_sum_type, Matrix.fromRows_apply_inl, Matrix.fromRows_apply_inr,
      Matrix.zero_apply, mul_zero, Finset.sum_const_zero, add_zero, hcol]
  rw [e2] at e
  have aux_sym_7858 := congrArg Matrix.toRows₂ e
  simp only [Matrix.toRows₂_fromRows, Matrix.fromRows_mul, Matrix.one_mul] at aux_sym_7858
  have aux_sym_755 := congrArg Matrix.toRows₁ e
  simp only [Matrix.toRows₁_fromRows, Matrix.fromRows_mul] at aux_sym_755
  rw [← aux_sym_7858, Matrix.mul_zero] at aux_sym_755
  exact aux_sym_755

def Ab (aux_sym_2504 : Matrix (Fin G ⊕ Fin G) (Fin G ⊕ Fin G) ℂ) (T : Matrix (Fin G) (Fin G) ℂ) : Matrix (Fin G) (Fin G) ℂ :=
  (aux_sym_2504⁻¹ ⬝ₘ Matrix.fromRows T 1).toRows₁
def aux_sym_9057 (aux_sym_2504 : Matrix (Fin G ⊕ Fin G) (Fin G ⊕ Fin G) ℂ) (T : Matrix (Fin G) (Fin G) ℂ) : Matrix (Fin G) (Fin G) ℂ :=
  (aux_sym_2504⁻¹ ⬝ₘ Matrix.fromRows T 1).toRows₂

theorem aux_sym_110 (aux_sym_2504 : Matrix (Fin G ⊕ Fin G) (Fin G ⊕ Fin G) ℂ) (h_step_34781 : aux_sym_2504.det ≠ 0) (A k M : Matrix (Fin G) (Fin G) ℂ)
    (e : Matrix.fromRows A 1 ⬝ₘ k = aux_sym_2504 ⬝ₘ Matrix.fromRows 1 M) : Ab aux_sym_2504 A * k = 1 ∧ aux_sym_9057 aux_sym_2504 A * k = M := by
  have h_step_14300 : IsUnit aux_sym_2504.det := isUnit_iff_ne_zero.2 h_step_34781
  have e2 : (aux_sym_2504⁻¹ ⬝ₘ Matrix.fromRows A 1) ⬝ₘ k = Matrix.fromRows 1 M := by
    rw [Matrix.mul_assoc, e, ← Matrix.mul_assoc, Matrix.nonsing_inv_mul _ h_step_14300, Matrix.one_mul]
  rw [← Matrix.fromRows_toRows (aux_sym_2504⁻¹ ⬝ₘ Matrix.fromRows A 1), Matrix.fromRows_mul] at e2
  exact ⟨by simpa [Ab] using congrArg Matrix.toRows₁ e2, by simpa [aux_sym_9057] using congrArg Matrix.toRows₂ e2⟩

theorem eq_of_matrix_complex_lem_264 (aux_sym_2504 : Matrix (Fin G ⊕ Fin G) (Fin G ⊕ Fin G) ℂ) (T Δ : Matrix (Fin G) (Fin G) ℂ) (t : ℂ) :
    aux_sym_9057 aux_sym_2504 (T + t • Δ) = aux_sym_9057 aux_sym_2504 T + t • aux_sym_3447 aux_sym_2504 Δ := by
  have e : Matrix.fromRows (T + t • Δ) (1 : Matrix (Fin G) (Fin G) ℂ) =
      Matrix.fromRows T 1 + t • Matrix.fromRows Δ 0 := by
    ext a j
    rcases a with a | a <;> simp
  simp only [aux_sym_9057, aux_sym_3447, e, Matrix.mul_add, Matrix.mul_smul]
  ext i j
  simp

theorem matrix_eq_of_complex_lem_18 (aux_sym_2504 : Matrix (Fin G ⊕ Fin G) (Fin G ⊕ Fin G) ℂ) (T Δ : Matrix (Fin G) (Fin G) ℂ) (t : ℂ) :
    Ab aux_sym_2504 (T + t • Δ) = Ab aux_sym_2504 T + t • (aux_sym_2504⁻¹ ⬝ₘ Matrix.fromRows Δ 0).toRows₁ := by
  have e : Matrix.fromRows (T + t • Δ) (1 : Matrix (Fin G) (Fin G) ℂ) =
      Matrix.fromRows T 1 + t • Matrix.fromRows Δ 0 := by
    ext a j
    rcases a with a | a <;> simp
  simp only [Ab, e, Matrix.mul_add, Matrix.mul_smul]
  ext i j
  simp

theorem deriv_of_complex_continuous_lem {h : ℂ → ℂ} (hc : ContinuousAt h 0) : HasDerivAt (fun t => t * h t) (h 0) 0 := by
  rw [hasDerivAt_iff_tendsto_slope]
  have e : ∀ t ∈ ({0}ᶜ : Set ℂ), slope (fun t => t * h t) 0 t = h t := by
    intro t ht
    rw [slope_def_field]
    simp only [zero_mul, sub_zero]
    field_simp [show t ≠ 0 from ht]
  exact (tendsto_nhdsWithin_of_tendsto_nhds hc).congr' (eventually_nhdsWithin_of_forall fun t ht => (e t ht).symm)

open MvPolynomial in
def aux_sym_6220 (aux_sym_2504 : Matrix (Fin G ⊕ Fin G) (Fin G ⊕ Fin G) ℂ) :
    Matrix (Fin G ⊕ Fin G) (Fin G) (MvPolynomial (Fin G × Fin G) ℂ) :=
  (aux_sym_2504⁻¹.map C) ⬝ₘ Matrix.fromRows (Matrix.of fun i j => (X (i, j) : MvPolynomial (Fin G × Fin G) ℂ)) 1

def mvpolyMatrixDef_2 (aux_sym_2504 : Matrix (Fin G ⊕ Fin G) (Fin G ⊕ Fin G) ℂ) : Matrix (Fin G) (Fin G) (MvPolynomial (Fin G × Fin G) ℂ) :=
  (aux_sym_6220 aux_sym_2504).toRows₂ * ((aux_sym_6220 aux_sym_2504).toRows₁).adjugate

def aux_sym_8985 (T : Matrix (Fin G) (Fin G) ℂ) : MvPolynomial (Fin G × Fin G) ℂ →+* ℂ := MvPolynomial.eval fun p => T p.1 p.2

theorem matrix_eq_of_complex_lem_9 (aux_sym_2504 : Matrix (Fin G ⊕ Fin G) (Fin G ⊕ Fin G) ℂ) (T : Matrix (Fin G) (Fin G) ℂ) :
    (aux_sym_6220 aux_sym_2504).map (aux_sym_8985 T) = aux_sym_2504⁻¹ ⬝ₘ Matrix.fromRows T 1 := by
  ext a j
  simp only [aux_sym_6220, Matrix.map_apply, Matrix.mul_apply]
  rw [map_sum]
  refine Finset.sum_congr rfl fun k _ => ?_
  rw [map_mul]
  rcases k with k | k <;> simp [aux_sym_8985, Matrix.one_apply, apply_ite]
  all_goals (split_ifs <;> simp_all)

theorem matrix_eq_of_complex_lem_23 (aux_sym_2504 : Matrix (Fin G ⊕ Fin G) (Fin G ⊕ Fin G) ℂ) (T : Matrix (Fin G) (Fin G) ℂ) :
    (mvpolyMatrixDef_2 aux_sym_2504).map (aux_sym_8985 T) = aux_sym_9057 aux_sym_2504 T * (Ab aux_sym_2504 T).adjugate := by
  have h1 : ((aux_sym_6220 aux_sym_2504).toRows₁).map (aux_sym_8985 T) = Ab aux_sym_2504 T := by
    rw [Ab, ← matrix_eq_of_complex_lem_9]; rfl
  have h2 : ((aux_sym_6220 aux_sym_2504).toRows₂).map (aux_sym_8985 T) = aux_sym_9057 aux_sym_2504 T := by
    rw [aux_sym_9057, ← matrix_eq_of_complex_lem_9]; rfl
  rw [mvpolyMatrixDef_2, Matrix.map_mul, ← h1, ← h2]
  congr 1
  exact (RingHom.map_adjugate (aux_sym_8985 T) _)

theorem matrix_sum_eq_of_linear_map_lem_3 (φ : Matrix (Fin G) (Fin G) ℂ →ₗ[ℂ] ℂ) (M : Matrix (Fin G) (Fin G) ℂ) :
    φ M = ∑ i, ∑ j, M i j * φ (Matrix.single i j 1) := by
  conv_lhs => rw [Matrix.matrix_eq_sum_single M]
  simp only [map_sum]
  refine Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j _ => ?_
  rw [← smul_eq_mul, ← map_smul, Matrix.smul_single, smul_eq_mul, mul_one]

def aux_sym_360 (aux_sym_2504 : Matrix (Fin G ⊕ Fin G) (Fin G ⊕ Fin G) ℂ) (φ : Matrix (Fin G) (Fin G) ℂ →ₗ[ℂ] ℂ) :
    MvPolynomial (Fin G × Fin G) ℂ :=
  ∑ i, ∑ j, mvpolyMatrixDef_2 aux_sym_2504 i j * MvPolynomial.C (φ (Matrix.single i j 1))

theorem matrix_eq_of_linear_map_complex_lem_2 (aux_sym_2504 : Matrix (Fin G ⊕ Fin G) (Fin G ⊕ Fin G) ℂ) (φ : Matrix (Fin G) (Fin G) ℂ →ₗ[ℂ] ℂ)
    (T : Matrix (Fin G) (Fin G) ℂ) : aux_sym_8985 T (aux_sym_360 aux_sym_2504 φ) = φ (aux_sym_9057 aux_sym_2504 T * (Ab aux_sym_2504 T).adjugate) := by
  rw [matrix_sum_eq_of_linear_map_lem_3 φ, ← matrix_eq_of_complex_lem_23]
  simp only [aux_sym_360, map_sum, map_mul, Matrix.map_apply]
  refine Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j _ => ?_
  simp [aux_sym_8985]

theorem aux_eq_lem_15334 (aux_sym_2504 : Matrix (Fin G ⊕ Fin G) (Fin G ⊕ Fin G) ℂ) (Δ Δ' : Matrix (Fin G) (Fin G) ℂ) :
    aux_sym_3447 aux_sym_2504 (Δ - Δ') = aux_sym_3447 aux_sym_2504 Δ - aux_sym_3447 aux_sym_2504 Δ' := by
  have e : Matrix.fromRows (Δ - Δ') (0 : Matrix (Fin G) (Fin G) ℂ) = Matrix.fromRows Δ 0 - Matrix.fromRows Δ' 0 := by
    ext a j
    rcases a with a | a <;> simp
  simp only [aux_sym_3447, e, Matrix.mul_sub]
  ext i j
  simp

theorem sum_eq_of_matrix_complex_lem_8 (aux_sym_2504 : Matrix (Fin G ⊕ Fin G) (Fin G ⊕ Fin G) ℂ) (X : Matrix (Fin G) (Fin G) ℂ) (i j : Fin G) :
    aux_sym_3447 aux_sym_2504 X i j = ∑ k, aux_sym_2504⁻¹ (Sum.inr i) (Sum.inl k) * X k j := by
  simp [aux_sym_3447, Matrix.mul_apply, Fintype.sum_sum_type]

theorem eq_of_complex_lem_602 {A k : Matrix (Fin G) (Fin G) ℂ} (h : A * k = 1) : k * A = 1 := by
  have hu : IsUnit A.det := by
    have := congrArg Matrix.det h
    rw [Matrix.det_mul, Matrix.det_one] at this
    exact isUnit_iff_ne_zero.2 (left_ne_zero_of_mul_eq_one this)
  rw [← Matrix.inv_eq_right_inv h]
  exact Matrix.nonsing_inv_mul _ hu

theorem matrix_complex_lem_5 (aux_sym_2504 : Matrix (Fin G ⊕ Fin G) (Fin G ⊕ Fin G) ℂ) : Continuous fun X : Matrix (Fin G) (Fin G) ℂ => Ab aux_sym_2504 X := by
  refine continuous_pi fun a => continuous_pi fun b => ?_
  simp only [Ab, Matrix.toRows₁, Matrix.of_apply, Matrix.mul_apply, Fintype.sum_sum_type, Matrix.fromRows_apply_inl,
    Matrix.fromRows_apply_inr]
  fun_prop

theorem mvpoly_complex_eq_zero_of_matrix_lem {m : ℕ} (aux_sym_2504 : Matrix (Fin G ⊕ Fin G) (Fin G ⊕ Fin G) ℂ) (h_step_34781 : aux_sym_2504.det ≠ 0)
    (T₀ : Matrix (Fin G) (Fin G) ℂ) (hcol : ∀ a j, aux_sym_2504 a (Sum.inl j) = Matrix.fromRows T₀ 1 a j)
    {D' : Set (Fin m → ℂ)} (hD' : IsOpen D') (h0 : (0 : Fin m → ℂ) ∈ D')
    (Φ : (Fin m → ℂ) → Matrix (Fin G) (Fin G) ℂ) (Ξ : Fin m → Matrix (Fin G) (Fin G) ℂ)
    (h_step_53136 : LinearIndependent ℂ Ξ) (han : ∀ i j, AnalyticOnNhd ℂ (fun w => Φ w i j) D') (h_step_6692 : Φ 0 = T₀)
    (aux_sym_8683 : ∀ c ∈ D', ∃ k : Matrix (Fin G) (Fin G) ℂ, k.det ≠ 0 ∧
      Matrix.fromRows (Φ c) 1 ⬝ₘ k = aux_sym_2504 ⬝ₘ Matrix.fromRows 1 (∑ i, c i • Ξ i))
    (V : Set (Matrix (Fin G) (Fin G) ℂ))
    (hV : ∀ Δ, Δ ∈ V ↔ ∃ y, Δ = Matrix.of (fderiv ℂ (fun w i j => Φ w i j) 0 y)) :
    ∃ 𝒬 : Set (MvPolynomial (Fin G × Fin G) ℂ),
      (∀ P ∈ 𝒬, ∀ T ∈ Φ '' D', MvPolynomial.eval (fun p => T p.1 p.2) P = 0) ∧
      ∀ Δ, (∀ P ∈ 𝒬, deriv (fun t : ℂ => MvPolynomial.eval (fun p => (T₀ + t • Δ) p.1 p.2) P) 0 = 0) → Δ ∈ V := by
  classical
  refine ⟨{P | ∃ φ : Matrix (Fin G) (Fin G) ℂ →ₗ[ℂ] ℂ, (∀ i, φ (Ξ i) = 0) ∧ P = aux_sym_360 aux_sym_2504 φ}, ?_, ?_⟩
  · rintro P ⟨φ, hφ, rfl⟩ T ⟨c, hc, rfl⟩
    change aux_sym_8985 (Φ c) (aux_sym_360 aux_sym_2504 φ) = 0
    rw [matrix_eq_of_linear_map_complex_lem_2]
    obtain ⟨k, -, hk⟩ := aux_sym_8683 c hc
    obtain ⟨h1, h2⟩ := aux_sym_110 aux_sym_2504 h_step_34781 (Φ c) k _ hk
    have h3 : k * Ab aux_sym_2504 (Φ c) = 1 := eq_of_complex_lem_602 h1
    have e : aux_sym_9057 aux_sym_2504 (Φ c) * (Ab aux_sym_2504 (Φ c)).adjugate = (Ab aux_sym_2504 (Φ c)).det • ∑ i, c i • Ξ i := by
      calc aux_sym_9057 aux_sym_2504 (Φ c) * (Ab aux_sym_2504 (Φ c)).adjugate
          = aux_sym_9057 aux_sym_2504 (Φ c) * (k * Ab aux_sym_2504 (Φ c)) * (Ab aux_sym_2504 (Φ c)).adjugate := by rw [h3, Matrix.mul_one]
        _ = (aux_sym_9057 aux_sym_2504 (Φ c) * k) * (Ab aux_sym_2504 (Φ c) * (Ab aux_sym_2504 (Φ c)).adjugate) := by simp only [Matrix.mul_assoc]
        _ = _ := by rw [h2, Matrix.mul_adjugate, Matrix.mul_smul, Matrix.mul_one]
    rw [e, map_smul, map_sum]
    simp [hφ]
  · intro Δ hΔ
    obtain ⟨aux_sym_5270, -, aux_sym_6142⟩ := aux_sym_8683 0 h0
    rw [h_step_6692] at aux_sym_6142
    obtain ⟨h_step_37854, hB0⟩ := aux_sym_110 aux_sym_2504 h_step_34781 T₀ aux_sym_5270 _ aux_sym_6142
    simp only [Pi.zero_apply, zero_smul, Finset.sum_const_zero] at hB0
    have h_step_20338 : aux_sym_5270 * Ab aux_sym_2504 T₀ = 1 := eq_of_complex_lem_602 h_step_37854
    have h_step_35633 : aux_sym_9057 aux_sym_2504 T₀ = 0 := by
      calc aux_sym_9057 aux_sym_2504 T₀ = aux_sym_9057 aux_sym_2504 T₀ * (aux_sym_5270 * Ab aux_sym_2504 T₀) := by rw [h_step_20338, Matrix.mul_one]
        _ = (aux_sym_9057 aux_sym_2504 T₀ * aux_sym_5270) * Ab aux_sym_2504 T₀ := by rw [Matrix.mul_assoc]
        _ = 0 := by rw [hB0, Matrix.zero_mul]
    have aux_sym_1012 : (Ab aux_sym_2504 T₀).det ≠ 0 := by
      have := congrArg Matrix.det h_step_37854
      rw [Matrix.det_mul, Matrix.det_one] at this
      exact left_ne_zero_of_mul_eq_one this
    have h_step_10979 : ∀ X : Matrix (Fin G) (Fin G) ℂ, Continuous fun t : ℂ => Ab aux_sym_2504 (T₀ + t • X) := by
      intro X
      simp only [matrix_eq_of_complex_lem_18]
      exact continuous_const.add (continuous_id.smul continuous_const)
    have aux_sym_2511 : ∀ φ : Matrix (Fin G) (Fin G) ℂ →ₗ[ℂ] ℂ,
        deriv (fun t : ℂ => aux_sym_8985 (T₀ + t • Δ) (aux_sym_360 aux_sym_2504 φ)) 0 = φ (aux_sym_3447 aux_sym_2504 Δ * (Ab aux_sym_2504 T₀).adjugate) := by
      intro φ
      have e : ∀ t : ℂ, aux_sym_8985 (T₀ + t • Δ) (aux_sym_360 aux_sym_2504 φ) = t * φ (aux_sym_3447 aux_sym_2504 Δ * (Ab aux_sym_2504 (T₀ + t • Δ)).adjugate) := by
        intro t
        rw [matrix_eq_of_linear_map_complex_lem_2, eq_of_matrix_complex_lem_264, h_step_35633, zero_add, Matrix.smul_mul, map_smul, smul_eq_mul]
      simp only [e]
      have hc : ContinuousAt (fun t : ℂ => φ (aux_sym_3447 aux_sym_2504 Δ * (Ab aux_sym_2504 (T₀ + t • Δ)).adjugate)) 0 :=
        ((LinearMap.continuous_of_finiteDimensional φ).comp
          (continuous_const.matrix_mul (h_step_10979 Δ).matrix_adjugate)).continuousAt
      have k := deriv_of_complex_continuous_lem hc
      simp only [zero_smul, add_zero] at k
      exact k.deriv
    have htan : ∀ y : Fin m → ℂ, aux_sym_3447 aux_sym_2504 (Matrix.of (fderiv ℂ (fun w i j => Φ w i j) 0 y)) =
        (∑ i, y i • Ξ i) * Ab aux_sym_2504 T₀ := by
      intro y
      have hdiff : DifferentiableAt ℂ (fun w i j => Φ w i j) 0 :=
        differentiableAt_pi.2 fun i => differentiableAt_pi.2 fun j => (han i j 0 h0).differentiableAt
      have h_step_39849 : HasDerivAt (fun s : ℂ => fun i j => Φ (s • y) i j) (fderiv ℂ (fun w i j => Φ w i j) 0 y) 0 := by
        have aux_sym_5336 : HasDerivAt (fun s : ℂ => s • y) ((1 : ℂ) • y) 0 := (hasDerivAt_id (0 : ℂ)).smul_const y
        rw [one_smul] at aux_sym_5336
        have aux_sym_5555 : HasFDerivAt (fun w i j => Φ w i j) (fderiv ℂ (fun w i j => Φ w i j) 0) ((0 : ℂ) • y) := by
          rw [zero_smul]
          exact hdiff.hasFDerivAt
        exact aux_sym_5555.comp_hasDerivAt (0 : ℂ) aux_sym_5336
      have aux_sym_398 : ∀ᶠ s in 𝓝 (0 : ℂ), s • y ∈ D' := by
        have : Continuous fun s : ℂ => s • y := continuous_id.smul continuous_const
        exact this.continuousAt.preimage_mem_nhds (by rw [zero_smul]; exact hD'.mem_nhds h0)
      ext i j
      have hL : HasDerivAt (fun s : ℂ => ∑ k, aux_sym_2504⁻¹ (Sum.inr i) (Sum.inl k) * (Φ (s • y) k j - T₀ k j))
          (aux_sym_3447 aux_sym_2504 (Matrix.of (fderiv ℂ (fun w i j => Φ w i j) 0 y)) i j) 0 := by
        rw [sum_eq_of_matrix_complex_lem_8]
        refine HasDerivAt.fun_sum fun k _ => ?_
        have := ((hasDerivAt_pi.1 ((hasDerivAt_pi.1 h_step_39849) k)) j).sub_const (T₀ k j)
        simpa using this.const_mul (aux_sym_2504⁻¹ (Sum.inr i) (Sum.inl k))
      have h_step_44942 : ContinuousAt (fun s : ℂ => ((∑ i, y i • Ξ i) * Ab aux_sym_2504 (Φ (s • y))) i j) 0 := by
        have h_step_7858 : ContinuousAt (fun s : ℂ => Φ (s • y)) 0 :=
          continuousAt_pi.2 fun a => continuousAt_pi.2 fun b =>
            ((hasDerivAt_pi.1 ((hasDerivAt_pi.1 h_step_39849) a)) b).continuousAt
        have h1 : ContinuousAt (fun s : ℂ => Ab aux_sym_2504 (Φ (s • y))) 0 :=
          (matrix_complex_lem_5 aux_sym_2504).continuousAt.comp (f := fun s : ℂ => Φ (s • y)) h_step_7858
        have h2 : Continuous fun M : Matrix (Fin G) (Fin G) ℂ => (∑ i, y i • Ξ i) * M :=
          continuous_const.matrix_mul continuous_id
        have : ContinuousAt (fun s : ℂ => (∑ i, y i • Ξ i) * Ab aux_sym_2504 (Φ (s • y))) 0 :=
          h2.continuousAt.comp (f := fun s : ℂ => Ab aux_sym_2504 (Φ (s • y))) h1
        exact (continuousAt_pi.1 (continuousAt_pi.1 this i)) j
      have hR := deriv_of_complex_continuous_lem h_step_44942
      have h_step_12015 : (fun s : ℂ => ∑ k, aux_sym_2504⁻¹ (Sum.inr i) (Sum.inl k) * (Φ (s • y) k j - T₀ k j)) =ᶠ[𝓝 0]
          fun s => s * ((∑ i, y i • Ξ i) * Ab aux_sym_2504 (Φ (s • y))) i j := by
        filter_upwards [aux_sym_398] with s hs
        obtain ⟨k, -, hk⟩ := aux_sym_8683 (s • y) hs
        obtain ⟨h1, h2⟩ := aux_sym_110 aux_sym_2504 h_step_34781 (Φ (s • y)) k _ hk
        have h3 : k * Ab aux_sym_2504 (Φ (s • y)) = 1 := eq_of_complex_lem_602 h1
        have hB : aux_sym_9057 aux_sym_2504 (Φ (s • y)) = s • ((∑ i, y i • Ξ i) * Ab aux_sym_2504 (Φ (s • y))) := by
          calc aux_sym_9057 aux_sym_2504 (Φ (s • y)) = aux_sym_9057 aux_sym_2504 (Φ (s • y)) * (k * Ab aux_sym_2504 (Φ (s • y))) := by rw [h3, Matrix.mul_one]
            _ = (aux_sym_9057 aux_sym_2504 (Φ (s • y)) * k) * Ab aux_sym_2504 (Φ (s • y)) := by rw [Matrix.mul_assoc]
            _ = _ := by
              rw [h2]
              simp only [Pi.smul_apply, smul_eq_mul, ← smul_smul, ← Finset.smul_sum, Matrix.smul_mul]
        have aux_sym_4104 : aux_sym_9057 aux_sym_2504 (Φ (s • y)) = aux_sym_3447 aux_sym_2504 (Φ (s • y) - T₀) := by
          have := eq_of_matrix_complex_lem_264 aux_sym_2504 T₀ (Φ (s • y) - T₀) 1
          rw [one_smul, add_sub_cancel, h_step_35633, zero_add, one_smul] at this
          exact this
        have := congrFun (congrFun (aux_sym_4104.symm.trans hB) i) j
        rw [sum_eq_of_matrix_complex_lem_8] at this
        simpa [Matrix.smul_apply, smul_eq_mul] using this
      have aux_sym_5336 := hL.congr_of_eventuallyEq h_step_12015.symm
      rw [aux_sym_5336.unique hR]
      simp [h_step_6692]
    set S : Submodule ℂ (Matrix (Fin G) (Fin G) ℂ) := Submodule.span ℂ (Set.range Ξ) with hS
    set ψ : Matrix (Fin G) (Fin G) ℂ → Matrix (Fin G) (Fin G) ℂ := fun X => aux_sym_3447 aux_sym_2504 X * (Ab aux_sym_2504 T₀).adjugate with hψ
    set L : (Fin m → ℂ) →ₗ[ℂ] Matrix (Fin G) (Fin G) ℂ := Fintype.linearCombination ℂ Ξ with h_step_30822
    have hL : ∀ c, L c = ∑ i, c i • Ξ i := fun c => Fintype.linearCombination_apply ℂ Ξ c
    have h_step_2308 : LinearMap.ker L = ⊥ := by
      rw [LinearMap.ker_eq_bot']
      intro c hc
      rw [hL] at hc
      funext i
      exact Fintype.linearIndependent_iff.1 h_step_53136 c hc i
    obtain ⟨π, hπ⟩ := LinearMap.exists_leftInverse_of_injective L h_step_2308
    have h_step_10879 : ∀ c, π (L c) = c := fun c => by simpa using LinearMap.congr_fun hπ c
    have h_step_7747 : ψ Δ ∈ S := by
      by_contra hn
      have aux_sym_6589 : ψ Δ - L (π (ψ Δ)) ≠ 0 := by
        intro e
        apply hn
        rw [sub_eq_zero] at e
        rw [e, hL]
        exact Submodule.sum_mem _ fun i _ => Submodule.smul_mem _ _ (Submodule.subset_span ⟨i, rfl⟩)
      obtain ⟨i, j, hij⟩ : ∃ i j, (ψ Δ - L (π (ψ Δ))) i j ≠ 0 := by
        by_contra hc
        push_neg at hc
        exact aux_sym_6589 (Matrix.ext hc)
      let φ : Matrix (Fin G) (Fin G) ℂ →ₗ[ℂ] ℂ :=
        { toFun := fun M => (M - L (π M)) i j
          map_add' := by intro x y; simp only [map_add, Matrix.sub_apply, Matrix.add_apply]; ring
          map_smul' := by intro c x; simp only [map_smul, Matrix.sub_apply, Matrix.smul_apply, smul_eq_mul,
            RingHom.id_apply]; ring }
      have h_step_20002 : ∀ k, φ (Ξ k) = 0 := by
        intro k
        have e : Ξ k = L (Pi.single k 1) := by
          rw [hL]
          simp [Pi.single_apply]
        simp only [φ, LinearMap.coe_mk, AddHom.coe_mk]
        rw [e, h_step_10879, sub_self, Matrix.zero_apply]
      have k := hΔ (aux_sym_360 aux_sym_2504 φ) ⟨φ, h_step_20002, rfl⟩
      change deriv (fun t : ℂ => aux_sym_8985 (T₀ + t • Δ) (aux_sym_360 aux_sym_2504 φ)) 0 = 0 at k
      rw [aux_sym_2511] at k
      exact hij k
    obtain ⟨y', hy'⟩ := (Submodule.mem_span_range_iff_exists_fun ℂ).1 h_step_7747
    set y : Fin m → ℂ := ((Ab aux_sym_2504 T₀).det)⁻¹ • y' with hy
    have h_step_41890 : ψ (Matrix.of (fderiv ℂ (fun w i j => Φ w i j) 0 y)) = ψ Δ := by
      have h_step_23510 : ∑ i, y' i • Ξ i = aux_sym_3447 aux_sym_2504 Δ * (Ab aux_sym_2504 T₀).adjugate := hy'
      simp only [hψ]
      rw [htan, Matrix.mul_assoc, Matrix.mul_adjugate, Matrix.mul_smul, Matrix.mul_one, ← h_step_23510, Finset.smul_sum]
      refine Finset.sum_congr rfl fun i _ => ?_
      simp only [hy, Pi.smul_apply, smul_eq_mul, smul_smul]
      rw [← mul_assoc, mul_inv_cancel₀ aux_sym_1012, one_mul]
    have hinj : ∀ X X', ψ X = ψ X' → X = X' := by
      intro X X' h
      have hadj : IsUnit (Ab aux_sym_2504 T₀).adjugate.det := by
        rw [Matrix.det_adjugate]
        exact isUnit_iff_ne_zero.2 (pow_ne_zero _ aux_sym_1012)
      have h2 : aux_sym_3447 aux_sym_2504 X = aux_sym_3447 aux_sym_2504 X' := by
        have k := congrArg (· * ((Ab aux_sym_2504 T₀).adjugate)⁻¹) h
        simpa [hψ, Matrix.mul_assoc, Matrix.mul_nonsing_inv _ hadj] using k
      have h3 : aux_sym_3447 aux_sym_2504 (X - X') = 0 := by rw [aux_eq_lem_15334, h2, sub_self]
      exact sub_eq_zero.1 (eq_zero_of_matrix_det_lem_3 aux_sym_2504 h_step_34781 T₀ hcol _ h3)
    rw [hV]
    exact ⟨y, (hinj _ _ h_step_41890).symm⟩


end aux_sym_2832.MvpolyMatrixNs43
