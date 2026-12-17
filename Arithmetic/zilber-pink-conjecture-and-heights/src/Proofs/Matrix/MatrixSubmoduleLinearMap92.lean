import Mathlib
import Proofs.MvPolynomial.MvpolyMatrixTraceEq4
set_option autoImplicit false
set_option linter.deprecated false
noncomputable section
namespace aux_sym_2832.aux_sym_5475
open Matrix Complex Filter Topology Metric aux_sym_9078 aux_sym_9078.aux_sym_5475
variable {G g r : ℕ}

def matrixLinearMapDef_5 (R : Type) [Field R] : aux_sym_8656 g r R →ₗ[R] aux_sym_8656 g r R →ₗ[R] AuxNs4330 r R := LinearMap.mk₂ R aux_sym_6869
  (fun a b c => by simp only [aux_sym_6869, transpose_add, Matrix.add_mul, Matrix.mul_add]; abel)
  (fun a b c => by simp only [aux_sym_6869, transpose_smul, Matrix.smul_mul, Matrix.mul_smul, smul_sub])
  (fun a b c => by simp only [aux_sym_6869, transpose_add, Matrix.add_mul, Matrix.mul_add]; abel)
  (fun a b c => by simp only [aux_sym_6869, transpose_smul, Matrix.smul_mul, Matrix.mul_smul, smul_sub])
theorem aux_eq_lem_16168 {R : Type} [Field R] (x y : aux_sym_8656 g r R) : aux_sym_6869 x y = matrixLinearMapDef_5 R x y := rfl
theorem aux_eq_lem_1383 {R : Type} [Field R] (x y : aux_sym_8656 g r R) : aux_sym_6869 x y = -aux_sym_6869 y x := (neg_sub _ _).symm
theorem aux_eq_lem_9207 {R : Type} [Field R] (γ : aux_sym_5458 g) (x y : aux_sym_8656 g r R) : aux_sym_6869 (aux_sym_2041 R γ * x) (aux_sym_2041 R γ * y) = aux_sym_6869 x y := by
  unfold aux_sym_6869
  conv_rhs => rw [← aux_eq_lem_7439 R γ]
  simp only [transpose_mul, Matrix.mul_assoc]
theorem aux_eq_lem_13702 (x y : aux_sym_8656 g r ℚ) : aux_sym_4062 (aux_sym_6869 x y) = aux_sym_6869 (aux_sym_4062 x) (aux_sym_4062 y) := by
  have aux_sym_5952 : (Matrix.J (Fin g) ℚ).map (Rat.castHom ℝ) = Matrix.J (Fin g) ℝ := by
    ext (i | i) (j | j) <;> simp [Matrix.J, one_apply, apply_ite (Rat.cast : ℚ → ℝ)]
  have h : ∀ x y : aux_sym_8656 g r ℚ, aux_sym_4062 (xᵀ * Matrix.J (Fin g) ℚ * y) = (aux_sym_4062 x)ᵀ * Matrix.J (Fin g) ℝ * aux_sym_4062 y := fun x y => by
    rw [← aux_sym_5952]
    exact (Matrix.map_mul (f := Rat.castHom ℝ)).trans (congrArg (· * aux_sym_4062 y) (Matrix.map_mul (f := Rat.castHom ℝ)))
  rw [aux_sym_6869, eq_of_matrix_lem_375, h, h, aux_sym_6869]
def matrixLinearMapDef (m n : Type) : Matrix m n ℚ →ₗ[ℚ] Matrix m n ℝ where
  toFun := aux_sym_4062
  map_add' := eq_of_matrix_lem_295
  map_smul' := fun c x => by rw [eq_of_matrix_lem_110, Rat.cast_smul_eq_qsmul]; rfl

section
variable {Γ : Type} [Group Γ] {π : Γ →* aux_sym_5458 g}
theorem aux_lem_9155 (π : Γ →* aux_sym_5458 g) (ν : AuxNs196 g ℚ →ₗ[ℚ] ℚ) : (fun γ => ν (aux_sym_2041 ℚ (π γ))) ∈ aux_decl_4 π := by
  have h : (fun γ => ν (aux_sym_2041 ℚ (π γ))) = ∑ i, ∑ j, ν (single i j 1) • fun γ => ((π γ).1 i j : ℚ) := by
    funext γ
    rw [matrix_eq_sum_single (aux_sym_2041 ℚ (π γ))]
    simp only [map_sum, Finset.sum_apply, Pi.smul_apply, smul_eq_mul]
    refine Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j _ => ?_
    rw [mul_comm, ← smul_eq_mul, ← map_smul, smul_single, smul_eq_mul, mul_one]
    rfl
  rw [h]
  exact sum_mem fun i _ => sum_mem fun j _ => Subalgebra.smul_mem _ (Algebra.subset_adjoin (Set.mem_range_self ((i, j) : aux_sym_8611 g × aux_sym_8611 g))) _

theorem eq_zero_of_submodule_linear_map_lem_2 {b : Γ → aux_sym_8656 g r ℚ} {B : Submodule ℚ (aux_sym_8656 g r ℚ)} (hd : submoduleLinearMapDef_12 π b B) (θ : aux_sym_8656 g r ℝ →ₗ[ℝ] ℝ)
    (θ' : AuxNs196 g ℝ →ₗ[ℝ] ℝ) (c : ℝ) (h : ∀ γ, θ (aux_sym_4062 (b γ)) = c - θ' (aux_sym_2041 ℝ (π γ))) : ∀ x ∈ aux_sym_9204 ℝ B, θ x = 0 :=
  of_matrix_submodule_lem_3 ⊥ θ fun x hx => (Module.forall_dual_apply_eq_zero_iff ℚ (θ (aux_sym_4062 x))).1 fun l => by
    refine hd (l ∘ₗ θ.restrictScalars ℚ ∘ₗ matrixLinearMapDef _ _) ?_ x hx
    convert (aux_decl_4 π).sub_mem ((aux_decl_4 π).algebraMap_mem (l c)) (aux_lem_9155 π (l ∘ₗ θ'.restrictScalars ℚ ∘ₗ matrixLinearMapDef _ _)) using 1
    funext γ
    have : aux_sym_4062 (aux_sym_2041 ℚ (π γ)) = aux_sym_2041 ℝ (π γ) := by
      ext i j
      simp [aux_sym_4062, aux_sym_2041]
    show l (θ (aux_sym_4062 (b γ))) = l c - l (θ' (aux_sym_4062 _))
    rw [h, map_sub, this]

theorem mem_of_submodule_lem_110 {B : Submodule ℚ (aux_sym_8656 g r ℚ)} (h : Stab π B) (γ : Γ) : ∀ x ∈ aux_sym_9204 ℝ B, aux_sym_2041 ℝ (π γ) * x ∈ aux_sym_9204 ℝ B :=
  of_matrix_submodule_lem_3 _ (mulLeftLinearMap _ ℝ (aux_sym_2041 ℝ (π γ))) fun x hx => by
    have := mem_of_matrix_lem_39 (h γ x hx)
    rwa [aux_eq_lem_10743] at this
end

theorem eq_zero_of_complex_analytic_lem (u1 : aux_sym_4540) {a b : ℂ → ℝ} {u : ℂ} (hb : AnalyticAt ℝ b u)
    (h : ∀ᶠ z in 𝓝 u, ∀ w, fderiv ℝ b z (I * w) = fderiv ℝ a z w) : aux_sym_2369 a u = 0 := by
  have h1 : ∀ w, (fun z => fderiv ℝ a z w) =ᶠ[𝓝 u] fun z => fderiv ℝ b z (I * w) := fun w =>
    h.mono fun z hz => (hz w).symm
  rw [aux_sym_2369, (h1 1).fderiv_eq, (h1 I).fderiv_eq]
  exact congrFun (congrFun (eq_zero_of_matrix_complex_lem_15 u1 (f := fun z => of fun _ _ : Unit => b z) fun _ _ _ hx => hx ▸ hb) ()) ()

theorem complex_deriv_lem_186 {a b : ℂ → ℝ} {u : ℂ} (ha : DifferentiableAt ℝ a u) (hb : DifferentiableAt ℝ b u)
    (h : ∀ w, fderiv ℝ b u (I * w) = fderiv ℝ a u w) : DifferentiableAt ℂ (fun z => (a z : ℂ) + b z * I) u := by
  have h1 := (ofRealCLM.hasFDerivAt.comp u ha.hasFDerivAt).add
    ((ofRealCLM.hasFDerivAt.comp u hb.hasFDerivAt).mul_const I)
  refine differentiableAt_complex_iff_differentiableAt_real.2 ⟨h1.differentiableAt, ?_⟩
  have h2 := h 1
  have h3 := h I
  rw [I_mul_I, map_neg] at h3
  rw [mul_one] at h2
  rw [show fderiv ℝ (fun z => (a z : ℂ) + b z * I) u = _ from h1.fderiv]
  apply Complex.ext <;> simp [h2, ← h3]

theorem aux_lem_13059 : auxDef_10026 := by
  intro u1 aux_sym_7167 _ _ aux_sym_7886 h_step_12638 aux_sym_9322 aux_sym_8575 aux_sym_10079 G g r d e _ _ h S Γ hc hconn X B y W l χ hl hχ
  obtain ⟨p0, hp0⟩ := hconn.nonempty
  obtain ⟨aux_sym_7835, a1, a2⟩ := aux_lem_29133 X
  have aux_sym_2720 := (aux_sym_8575 G d e h S Γ hc hconn g X.toAuxStruct325).1
  have hb := fun γ => mem_of_matrix_lem_39 (W.mem γ)
  have hby : ∀ γ x, aux_sym_6869 (aux_sym_2041 ℝ (X.π γ) * x) y = aux_sym_6869 x y := fun γ x => by
    conv_lhs => rw [← W.inv γ, aux_eq_lem_9207]
  have hinv : ∀ γ, ∀ x ∈ aux_sym_9204 ℝ B, χ (aux_sym_2041 ℝ (X.π γ) * x) = χ x := fun γ x hx => by
    refine sub_eq_zero.1 (eq_zero_of_submodule_linear_map_lem_2 W.aux_sym_6447 (χ ∘ₗ mulLeftLinearMap _ ℝ (aux_sym_2041 ℝ (X.π γ)) - χ) 0 0 (fun δ => ?_) x hx)
    have h1 := hχ (γ * δ)
    have h2 := hχ γ
    have h3 := hχ δ
    have h4 := hl _ (hb γ) _ (mem_of_submodule_lem_110 W.aux_sym_472 γ _ (hb δ))
    have h5 := hby γ (aux_sym_4062 (X.b δ))
    rw [X.aux_sym_7843.aux_sym_1517, X.aux_sym_7843.aux_sym_828] at h1
    simp only [eq_of_matrix_lem_295, eq_of_matrix_lem_110, aux_eq_lem_13702, aux_eq_lem_10743] at h1
    simp only [aux_eq_lem_16168] at h1 h2 h3 h4 h5
    simp only [map_add, map_smul, LinearMap.add_apply, h4, h5, smul_zero] at h1 h2 h3
    show χ (aux_sym_2041 ℝ (X.π γ) * aux_sym_4062 (X.b δ)) - χ (aux_sym_4062 (X.b δ)) = 0 - 0
    linarith
  let lv : aux_sym_8656 g r ℝ →ₗ[ℝ] ℝ := (2 : ℝ)⁻¹ • l ∘ₗ (matrixLinearMapDef_5 ℝ).flip y
  have hlv : ∀ x, lv x = 2⁻¹ * l (aux_sym_6869 x y) := fun _ => rfl
  have h_step_26775 : ∀ z ∈ aux_sym_9204 ℝ B, ∀ v, v - y ∈ aux_sym_9204 ℝ B → l (aux_sym_6869 z v) = l (aux_sym_6869 z y) := fun z hz v aux_sym_6589 => by
    have := hl z hz _ aux_sym_6589
    rwa [aux_eq_lem_16168, map_sub, map_sub, sub_eq_zero] at this
  let F : (aux_sym_953 G d e → AuxNs4330 r ℝ) → (aux_sym_8656 g r ℝ →ₗ[ℝ] ℝ) → aux_sym_953 G d e → ℝ := fun s θ p => l (s p) + θ (X.v p.2.1)
  have aux_sym_624 : ∀ s θ, matrixDef_329 ℝ s S → ∀ p ∈ S, AnalyticAt ℝ (F s θ) p := fun s θ hs p hp =>
    (of_matrix_linear_map_lem_11 l fun i j => hs i j p hp).fun_add (of_matrix_linear_map_lem_11 θ fun i j => aux_sym_7835 i j p hp)
  have h_step_50911 : ∀ s θ, matrixDef_329 ℝ s S → ∀ {β : ℂ → aux_sym_953 G d e} {u}, AnalyticAt ℂ β u → β u ∈ S →
      AnalyticAt ℝ (fun t => F s θ (β t)) u := fun s θ hs β u hβ hu =>
    AnalyticAt.comp (f := β) (aux_sym_624 s θ hs _ hu) hβ.restrictScalars
  have aux_sym_5884 : ∀ s θ, matrixDef_329 ℝ s S → ∀ {β : ℂ → aux_sym_953 G d e} {u}, AnalyticAt ℂ β u → β u ∈ S → ∀ w,
      fderiv ℝ (fun t => F s θ (β t)) u w = l (aux_sym_1133 ℝ (fun t => s (β t)) u w) + θ (aux_sym_1133 ℝ (fun t => X.v (β t).2.1) u w) :=
    fun s θ hs β u hβ hu w => by
    have h1 := fun i j => of_matrix_complex_lem_12 hs hβ hu i j u rfl
    have h2 := fun i j => of_matrix_complex_lem_12 aux_sym_7835 hβ hu i j u rfl
    rw [← deriv_eq_of_matrix_linear_map_lem l fun i j => (h1 i j).differentiableAt, ← deriv_eq_of_matrix_linear_map_lem θ fun i j => (h2 i j).differentiableAt]
    exact congrArg (fun L => L w) (fderiv_fun_add (of_matrix_linear_map_lem_11 l h1).differentiableAt (of_matrix_linear_map_lem_11 θ h2).differentiableAt)
  have cr : ∀ θ θ' : aux_sym_8656 g r ℝ →ₗ[ℝ] ℝ, (∀ p ∈ S, ∀ z ∈ aux_sym_9204 ℝ B, lv z - θ' (aux_sym_10930 (X.pr p.2.1) * z) = θ z) →
      ∀ {β : ℂ → aux_sym_953 G d e} {u}, AnalyticAt ℂ β u → (∀ᶠ t in 𝓝 u, β t ∈ S) → ∀ w,
        fderiv ℝ (fun t => F (fun p => X.s₂ p.2.1) θ' (β t)) u (I * w) =
          fderiv ℝ (fun t => F (fun p => X.s₁ p.2.1) θ (β t)) u w := fun θ θ' hθ β u hβ hS w => by
    have hu := hS.self_of_nhds
    have hz := mem_of_matrix_submodule_lem_11 _ (fun i j => (of_matrix_complex_lem_12 aux_sym_7835 hβ hu i j u rfl).differentiableAt) y
      (hS.mono fun t ht => (W.pt _ ht).1) w
    rw [aux_sym_5884 _ _ a1 hβ hu, aux_sym_5884 _ _ a2 hβ hu, (eq_of_complex_analytic_lem_2 X hβ hu w).1, (eq_of_complex_analytic_lem_2 X hβ hu w).2, ← hθ _ hu _ hz, hlv,
      map_neg, map_sub, map_smul, aux_eq_lem_1383 (X.v _), map_neg, h_step_26775 _ hz _ (W.pt _ hu).1, smul_eq_mul]
    ring
  have aux_sym_5952 : ∀ p ∈ S, aux_sym_10930 (X.pr p.2.1) * aux_sym_10930 (X.pr p.2.1) = -1 := fun p hp => (aux_sym_7167 g _ (X.aux_sym_5420 p hp).2).2.1.1
  have hpos : ∀ p ∈ S, (aux_sym_774 (X.pr p.2.1)).PosDef := fun p hp => (aux_sym_7167 g _ (X.aux_sym_5420 p hp).2).2.1.2.2
  let h_step_20005 : aux_sym_8656 g r ℝ →ₗ[ℝ] ℝ := χ ∘ₗ mulLeftLinearMap _ ℝ (aux_sym_10930 (X.pr p0.2.1))
  have h_step_44575 : ∀ p ∈ S, ∀ z ∈ aux_sym_9204 ℝ B, h_step_20005 (aux_sym_10930 (X.pr p.2.1) * z) = -χ z := fun p hp z hz => by
    have := eq_zero_of_linear_map_lem_3 (aux_sym_2720 p0 hp0 p hp) χ fun γ => hinv γ _ ((W.pt p hp).2 z hz)
    rw [Matrix.sub_mul, map_sub, sub_eq_zero, ← Matrix.mul_assoc (aux_sym_10930 (X.pr p.2.1)), aux_sym_5952 p hp, Matrix.neg_mul,
      Matrix.one_mul, map_neg] at this
    exact this
  have h_step_46605 := @cr (lv - χ) (-h_step_20005) fun p hp z hz => by
    rw [LinearMap.neg_apply, h_step_44575 p hp z hz, neg_neg, LinearMap.sub_apply]
  have hφ := aux_sym_7886 G d e h S Γ hc hconn.isPreconnected _ (aux_sym_624 _ (lv - χ) a1) (fun γ hγ p hp => by
      obtain ⟨h1, -, h2⟩ := X.law ⟨γ, hγ⟩ p hp
      have h3 := hχ ⟨γ, hγ⟩
      have h4 := hinv ⟨γ, hγ⟩ _ (W.pt p hp).1
      have h5 := mem_of_submodule_lem_110 W.aux_sym_472 ⟨γ, hγ⟩ _ (W.pt p hp).1
      rw [Matrix.mul_sub, W.inv] at h4 h5
      show l (X.s₁ (auxDef_2809 γ p.2.1)) + (lv - χ) (X.v (auxDef_2809 γ p.2.1)) = l _ + _
      rw [h1, h2]
      simp only [map_add, map_sub, map_smul, LinearMap.sub_apply, hlv, hby, h_step_26775 _ (hb _) _ h5, smul_eq_mul] at h3 h4 ⊢
      linarith)
    (fun β u hβ hS => (eq_zero_of_complex_analytic_lem u1 (h_step_50911 _ _ a2 hβ hS.self_of_nhds)
      ((hβ.eventually_analyticAt.and hS.eventually_nhds).mono fun z hz => h_step_46605 hz.1 hz.2)).ge) fun β hβ => by
      obtain ⟨C, hC⟩ := X.aux_sym_6938 β hβ
      obtain ⟨C', hC'⟩ := aux_sym_10079 G g r d e h S Γ hc hconn X B W.aux_sym_472 χ hinv
      have o : IsOpen AuxNs14 := isOpen_lt continuous_const continuous_im
      have l1 := h_step_12638 (fun u => (F (fun p => X.s₁ p.2.1) lv (β u) : ℂ) + F (fun p => X.s₂ p.2.1) 0 (β u) * I)
        (fun u hu => (complex_deriv_lem_186 (h_step_50911 _ _ a1 (hβ.aux_sym_5420 u hu) (hβ.mem u hu)).differentiableAt
          (h_step_50911 _ _ a2 (hβ.aux_sym_5420 u hu) (hβ.mem u hu)).differentiableAt (cr lv 0 (fun _ _ _ _ => sub_zero _) (hβ.aux_sym_5420 u hu)
            (Filter.mem_of_superset (o.mem_nhds hu) hβ.mem))).differentiableWithinAt)
        ⟨C * ∑ i, ∑ j, |l (single i j 1)|, fun u hu => by
          have : ((F (fun p => X.s₁ p.2.1) lv (β u) : ℂ) + F (fun p => X.s₂ p.2.1) 0 (β u) * I).im =
              l (X.s₂ (β u).2.1) := by simp [F]
          rw [this, sum_eq_of_matrix_linear_map_lem_3 l, mul_right_comm, Finset.mul_sum]
          refine (Finset.abs_sum_le_sum_abs _ _).trans (Finset.sum_le_sum fun i _ => ?_)
          rw [Finset.mul_sum]
          refine (Finset.abs_sum_le_sum_abs _ _).trans (Finset.sum_le_sum fun j _ => ?_)
          rw [abs_mul]
          exact mul_le_mul_of_nonneg_right ((hC u hu).2 i j) (abs_nonneg _)⟩
      have aux_sym_1247 : complexDef_487 fun u => -χ (X.v (β u).2.1) := of_complex_lem_776
        (C := 2 * χ y ^ 2 + 2 * (|C'| * (2 * C + 2 * traceDef_9 (aux_sym_774 (X.pr p0.2.1)) y y))) fun u hu => by
          have hm := hβ.mem u hu
          have h1 := hC' _ hm _ (W.pt _ hm).1
          have h2 := (trace_eq_zero_of_matrix_lem_3 (hpos _ hm) (X.v (β u).2.1 + y)).1
          have h3 := (trace_eq_zero_of_matrix_lem_3 (hpos _ hm) (X.v (β u).2.1 - y)).1
          have h4 := (trace_eq_zero_of_matrix_lem_3 (hpos _ hm) y).1
          have h5 := (hC u hu).1
          have hk := aux_le_lem_10672 hu
          rw [aux_eq_lem_12464 (aux_sym_2720 p0 hp0 _ hm) W.inv]
          rw [← trace_eq_lem_88] at h3 h4
          have aux_sym_10106 : traceDef_9 (aux_sym_774 (X.pr (β u).2.1)) (X.v (β u).2.1 - y) (X.v (β u).2.1 - y) ≤
              (2 * C + 2 * traceDef_9 (aux_sym_774 (X.pr (β u).2.1)) y y) * aux_sym_10288 u := by
            have := le_mul_of_one_le_right h4 hk
            simp only [trace_eq_lem_88, transpose_add, transpose_sub, Matrix.add_mul, Matrix.mul_add, Matrix.sub_mul,
              Matrix.mul_sub, trace_add, trace_sub] at h2 h5 this ⊢
            linarith
          have h7 := h1.trans (mul_le_mul (le_abs_self C') aux_sym_10106 h3 (abs_nonneg _))
          rw [map_sub] at h7
          nlinarith [sq_nonneg (χ (X.v (β u).2.1) - 2 * χ y), le_mul_of_one_le_right (sq_nonneg (χ y)) hk]
      intro ε hε
      obtain ⟨aux_sym_6754, h1⟩ := l1 (ε / 2) (half_pos hε)
      obtain ⟨aux_sym_10151, h2⟩ := aux_sym_1247 (ε / 2) (half_pos hε)
      refine ⟨max aux_sym_6754 aux_sym_10151, fun u hx hy => ?_⟩
      have h3 := (le_abs_self _).trans (h1 u hx ((le_max_left _ _).trans hy))
      have h4 := h2 u hx ((le_max_right _ _).trans hy)
      simp only [add_re, mul_re, ofReal_re, ofReal_im, I_re, I_im] at h3
      simp only [F, LinearMap.sub_apply] at h3 ⊢
      linarith
  have hψ := aux_sym_9322 G d e h S Γ hc hconn.isPreconnected _ (aux_sym_624 _ (-h_step_20005) a2) fun β hβ hS => by
    have h1 := h_step_46605 hβ hS (-I)
    rw [mul_neg, I_mul_I, neg_neg, Filter.EventuallyEq.fderiv_eq (f := fun _ => _)
      (hS.mono fun t ht => hφ _ ht p0 hp0)] at h1
    simpa using h1
  have hz := eq_zero_of_submodule_linear_map_lem_2 W.aux_sym_6447 h_step_20005 (h_step_20005 ∘ₗ mulRightLinearMap _ ℝ (X.v p0.2.1)) (h_step_20005 (X.v p0.2.1)) fun γ => by
    obtain ⟨h1, h2, -⟩ := X.law γ p0 hp0
    have h3 : l (X.s₂ (auxDef_2809 γ.1 p0.2.1)) + -h_step_20005 (X.v (auxDef_2809 γ.1 p0.2.1)) = l _ + -h_step_20005 _ :=
      hψ _ (hc.aux_sym_940 γ.1 γ.2 p0 hp0) p0 hp0
    rw [h1, h2, map_add] at h3
    show _ = _ - h_step_20005 (aux_sym_2041 ℝ (X.π γ) * X.v p0.2.1)
    linarith
  have hz' : ∀ x ∈ aux_sym_9204 ℝ B, χ x = 0 := fun x hx =>
    neg_eq_zero.1 ((h_step_44575 p0 hp0 x hx).symm.trans (hz _ ((W.pt p0 hp0).2 x hx)))
  refine ⟨hz', fun p hp q hq => ?_⟩
  have h1 := (aux_sym_9204 ℝ B).sub_mem (W.pt p hp).1 (W.pt q hq).1
  rw [sub_sub_sub_cancel_right] at h1
  have h2 := hz _ h1
  have h3 := hz' _ h1
  have h4 := hφ p hp q hq
  have h5 := hψ p hp q hq
  rw [map_add, map_smul, smul_eq_mul, ← hlv]
  simp only [F, LinearMap.sub_apply, LinearMap.neg_apply, map_sub] at h2 h3 h4 h5 ⊢
  constructor <;> linarith

end aux_sym_2832.aux_sym_5475
