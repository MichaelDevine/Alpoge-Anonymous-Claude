import Mathlib
import Proofs.Matrix.MatrixDetSubmodule72
import Proofs.Matrix.MatrixSubmonoidComplex3
set_option autoImplicit false
set_option linter.deprecated false
noncomputable section
namespace aux_sym_2832.aux_sym_5475
open Matrix Complex Filter Topology Metric aux_sym_9078 aux_sym_9078.aux_sym_5475
variable {G g r : ℕ}

theorem trace_eq_lem_88 (H : AuxNs196 g ℝ) (x y : aux_sym_8656 g r ℝ) : traceDef_9 H x y = (xᵀ * (H * y)).trace := by rw [traceDef_9, Matrix.mul_assoc]

theorem of_complex_lem_776 {φ : ℂ → ℝ} {C : ℝ} (h : ∀ u ∈ AuxNs14, φ u ^ 2 ≤ C * aux_sym_10288 u) : complexDef_487 φ := fun ε hε => by
  refine ⟨max 1 (5 * |C| / ε ^ 2), fun u hx hy => ?_⟩
  have a1 := (le_max_left _ _).trans hy
  have a2 := (div_le_iff₀ (by positivity)).1 ((le_max_right _ _).trans hy)
  have hu : u ∈ AuxNs14 := zero_lt_one.trans_le a1
  have a3 : aux_sym_10288 u ≤ 5 * u.im := by
    rw [aux_sym_10288, div_le_iff₀ hu, Complex.sq_norm, normSq_apply]
    simp only [add_re, add_im, I_re, I_im]
    nlinarith [abs_le.1 hx]
  have aux_sym_6438 := mul_le_mul (le_abs_self C) a3 (zero_le_one.trans (aux_le_lem_10672 hu)) (abs_nonneg C)
  exact aux_le_lem_9343 (by nlinarith [h u hu]) (by positivity)
where aux_le_lem_9343 {a b : ℝ} (h : a ^ 2 ≤ b ^ 2) (hb : 0 ≤ b) : a ≤ b := (abs_le_of_sq_le_sq' h hb).2

theorem eq_zero_of_complex_eventually_lem_4 {f : ℂ → ℝ} {u : ℂ} {c : ℝ} (h : ∀ᶠ z in 𝓝 u, f z = c) : aux_sym_2369 f u = 0 := by
  have hz : ∀ s : ℂ, (fun z => fderiv ℝ f z s) =ᶠ[𝓝 u] fun _ => 0 := fun s =>
    (Filter.EventuallyEq.fderiv (𝕜 := ℝ) (f := fun _ => c) h).mono fun z hz => by simp [hz]
  rw [aux_sym_2369, (hz 1).fderiv_eq, (hz I).fderiv_eq]
  simp

theorem aux_le_lem_3912 {H : AuxNs196 g ℝ} (hH : H.PosDef) (P : aux_sym_8656 g r ℝ →ₗ[ℝ] aux_sym_8656 g r ℝ) (h1 : ∀ x, P (P x) = P x)
    (h2 : ∀ x y, traceDef_9 H (P x) y = traceDef_9 H x (P y)) (x : aux_sym_8656 g r ℝ) : traceDef_9 H (x - P x) (x - P x) ≤ traceDef_9 H x x := by
  have a1 := h2 x (P x)
  have a2 := h2 x x
  have a3 := (trace_eq_zero_of_matrix_lem_3 hH (P x)).1
  simp only [trace_eq_lem_88, h1, transpose_sub, Matrix.sub_mul, Matrix.mul_sub, trace_sub] at *
  linarith

theorem aux_eq_lem_11604 (R : Type) [CommRing R] (γ δ : aux_sym_5458 g) : aux_sym_2041 R (γ * δ) = aux_sym_2041 R γ * aux_sym_2041 R δ :=
  Matrix.map_mul (f := Int.castRingHom R)
theorem aux_eq_lem_12577 (R : Type) [CommRing R] : aux_sym_2041 R (1 : aux_sym_5458 g) = 1 := Matrix.map_one _ Int.cast_zero Int.cast_one
theorem aux_eq_lem_10743 (γ : aux_sym_5458 g) (x : aux_sym_8656 g r ℚ) : aux_sym_4062 (aux_sym_2041 ℚ γ * x) = aux_sym_2041 ℝ γ * aux_sym_4062 x := by
  ext i j
  simp [aux_sym_4062, aux_sym_2041, Matrix.mul_apply]
theorem eq_of_matrix_lem_375 {m n : Type} (x y : Matrix m n ℚ) : aux_sym_4062 (x - y) = aux_sym_4062 x - aux_sym_4062 y := by
  ext i j
  simp [aux_sym_4062]
theorem eq_of_matrix_lem_295 {m n : Type} (x y : Matrix m n ℚ) : aux_sym_4062 (x + y) = aux_sym_4062 x + aux_sym_4062 y := by
  ext i j
  simp [aux_sym_4062]
theorem eq_of_matrix_lem_110 {m n : Type} (c : ℚ) (x : Matrix m n ℚ) : aux_sym_4062 (c • x) = (c : ℝ) • aux_sym_4062 x := by
  ext i j
  simp [aux_sym_4062]
theorem mem_of_matrix_lem_39 {m n : Type} {K : Submodule ℚ (Matrix m n ℚ)} {x : Matrix m n ℚ} (h : x ∈ K) : aux_sym_4062 x ∈ aux_sym_9204 ℝ K :=
  Submodule.subset_span ⟨x, h, rfl⟩
theorem of_matrix_submodule_lem_3 {m n V : Type} [AddCommGroup V] [Module ℝ V] {K : Submodule ℚ (Matrix m n ℚ)} (N : Submodule ℝ V)
    (T : Matrix m n ℝ →ₗ[ℝ] V) (h : ∀ x ∈ K, T (aux_sym_4062 x) ∈ N) : ∀ x ∈ aux_sym_9204 ℝ K, T x ∈ N := fun _ hx =>
  Submodule.span_le (p := N.comap T) |>.2 (Set.image_subset_iff.2 h) hx
theorem eq_zero_of_linear_map_lem_3 {Γ V : Type} [Group Γ] [AddCommGroup V] [Module ℝ V] {π : Γ →* aux_sym_5458 g} {a : AuxNs196 g ℝ} (h : finsetSumDef_98 π ℝ a)
    (χ : aux_sym_8656 g r ℝ →ₗ[ℝ] V) {x : aux_sym_8656 g r ℝ} (hx : ∀ γ, χ (aux_sym_2041 ℝ (π γ) * x) = χ x) : χ (a * x) = 0 := by
  obtain ⟨s, t, rfl, -⟩ := h
  simp only [Matrix.sum_mul, Matrix.smul_mul, Matrix.sub_mul, Matrix.one_mul, map_sum, map_smul, map_sub, hx,
    sub_self, smul_zero, Finset.sum_const_zero]
theorem aux_eq_lem_12464 {Γ : Type} [Group Γ] {π : Γ →* aux_sym_5458 g} {v v' : complexDef_360 g} (h : finsetSumDef_98 π ℝ (aux_sym_10930 v - aux_sym_10930 v'))
    {x : aux_sym_8656 g r ℝ} (hx : ∀ γ, aux_sym_2041 ℝ (π γ) * x = x) : traceDef_9 (aux_sym_774 v) x x = traceDef_9 (aux_sym_774 v') x x := by
  have := eq_zero_of_linear_map_lem_3 h LinearMap.id hx
  rw [LinearMap.id_apply, Matrix.sub_mul, sub_eq_zero] at this
  simp only [trace_eq_lem_88, aux_sym_774, Matrix.neg_mul, Matrix.mul_assoc, this]

section
variable {d e : Type} [Fintype d] [Fintype e] {h : MvPolynomial d ℂ} {S : Set (aux_sym_953 G d e)} {Γ : Subgroup (aux_sym_5458 G)}
  (X : MvpolySubgroupComplexStruct h S Γ g r)
theorem aux_lem_29133 : matrixDef_329 ℝ (fun p : aux_sym_953 G d e => X.v p.2.1) S ∧ matrixDef_329 ℝ (fun p : aux_sym_953 G d e => X.s₁ p.2.1) S ∧
    matrixDef_329 ℝ (fun p : aux_sym_953 G d e => X.s₂ p.2.1) S :=
  have a : ∀ p : aux_sym_953 G d e, AnalyticAt ℂ (fun p : aux_sym_953 G d e => p.2.1) p := fun _ => analyticAt_fst.comp analyticAt_snd
  ⟨fun i j p hp => of_matrix_complex_lem_12 (X.ran p hp).1 (a p) rfl i j p rfl,
    fun i j p hp => of_matrix_complex_lem_12 (X.ran p hp).2.1 (a p) rfl i j p rfl,
    fun i j p hp => of_matrix_complex_lem_12 (X.ran p hp).2.2.1 (a p) rfl i j p rfl⟩
theorem eq_of_complex_analytic_lem_2 {β : ℂ → aux_sym_953 G d e} {u : ℂ} (hβ : AnalyticAt ℂ β u) (hu : β u ∈ S) (w : ℂ) :
    aux_sym_1133 ℝ (fun t => X.v (β t).2.1) u (I * w) = -(aux_sym_10930 (X.pr (β u).2.1) * aux_sym_1133 ℝ (fun t => X.v (β t).2.1) u w) ∧
    aux_sym_1133 ℝ (fun t => X.s₂ (β t).2.1) u (I * w) = aux_sym_1133 ℝ (fun t => X.s₁ (β t).2.1) u w -
      (2 : ℝ)⁻¹ • aux_sym_6869 (X.v (β u).2.1) (aux_sym_1133 ℝ (fun t => X.v (β t).2.1) u w) := by
  have a : AnalyticAt ℂ (fun t => (β t).2.1) u := analyticAt_fst.comp (analyticAt_snd.comp hβ)
  obtain ⟨h1, h2, h3, -⟩ := X.ran _ hu
  rw [(complex_deriv_eq_of_matrix_lem_7 h1 a rfl w).1, (complex_deriv_eq_of_matrix_lem_7 h1 a rfl w).2, (complex_deriv_eq_of_matrix_lem_7 h2 a rfl w).1, (complex_deriv_eq_of_matrix_lem_7 h3 a rfl w).2]
  exact X.cr _ hu _
end

theorem aux_lem_14795 : auxDef_6469 := by
  intro u1 aux_sym_7167 aux_sym_725 aux_sym_5151 aux_sym_7886 sq aux_sym_9322 h_step_17121 G g r d e _ _ h S Γ hc hconn X K hK hb
  obtain ⟨P, p1, p2, aux_sym_838, aux_sym_2364⟩ := h_step_17121 G g r d e h S Γ hc hconn X K hK
  let Q : aux_sym_8656 g r ℝ →ₗ[ℝ] aux_sym_8656 g r ℝ := LinearMap.id - P
  have hQ : ∀ x, Q x = x - P x := fun _ => rfl
  let T : aux_sym_8656 g r ℝ →ₗ[ℝ] aux_sym_8656 g r ℝ :=
    { toFun := fun z => of fun i j => traceDef_9 (Matrix.J (Fin g) ℝ) (Q (single i j 1)) z
      map_add' := fun x y => by ext i j; simp [traceDef_9, Matrix.mul_add]
      map_smul' := fun c x => by ext i j; simp [traceDef_9] }
  have hT : ∀ p ∈ S, ∀ x, aux_sym_774 (X.pr p.2.1) * Q x = T (-(aux_sym_10930 (X.pr p.2.1) * x)) := fun p hp x => by
    ext i j
    have h1 := aux_sym_2364 p hp (single i j 1) x
    have h2 : (aux_sym_774 (X.pr p.2.1) * Q x) i j = traceDef_9 (aux_sym_774 (X.pr p.2.1)) (single i j 1) (Q x) := by
      rw [trace_eq_lem_88, transpose_single, trace_single_mul, one_smul]
    rw [h2]
    show _ = traceDef_9 _ _ _
    simp only [hQ, trace_eq_lem_88, aux_sym_774, transpose_sub, Matrix.sub_mul, Matrix.mul_sub, trace_sub, Matrix.neg_mul,
      Matrix.mul_neg, trace_neg, Matrix.mul_assoc] at h1 ⊢
    linarith
  have hpos : ∀ p ∈ S, (aux_sym_774 (X.pr p.2.1)).PosDef := fun p hp => (aux_sym_7167 g _ (X.aux_sym_5420 p hp).2).2.1.2.2
  have aux_sym_7835 := (aux_lem_29133 X).1
  have aux_sym_3718 : matrixDef_329 ℝ (fun p : aux_sym_953 G d e => aux_sym_10930 (X.pr p.2.1)) S := fun i j p hp =>
    of_matrix_complex_lem_12 (aux_sym_725 g).2.1 (complex_analytic_of_subgroup_lem X.toAuxStruct325 hp) (X.aux_sym_5420 p hp).2 i j p rfl
  have aH : matrixDef_329 ℝ (fun p : aux_sym_953 G d e => aux_sym_774 (X.pr p.2.1)) S := (eq_of_matrix_linear_map_lem_18 (-mulLeftLinearMap _ ℝ (Matrix.J (Fin g) ℝ)) aux_sym_3718).1
  have ay := (eq_of_matrix_linear_map_lem_18 Q aux_sym_7835).1
  have hy : ∀ γ : Γ, ∀ p ∈ S, Q (X.v (auxDef_2809 γ.1 p.2.1)) = aux_sym_2041 ℝ (X.π γ) * Q (X.v p.2.1) := fun γ p hp => by
    rw [(X.law γ p hp).1, map_add, hQ, hQ, hQ, aux_sym_838, p2 _ (mem_of_matrix_lem_39 (hb γ)), sub_self, add_zero, Matrix.mul_sub]
  let φ : aux_sym_953 G d e → ℝ := fun p => √(1 + traceDef_9 (aux_sym_774 (X.pr p.2.1)) (Q (X.v p.2.1)) (Q (X.v p.2.1)))
  have h0 : ∀ p ∈ S, 0 ≤ traceDef_9 (aux_sym_774 (X.pr p.2.1)) (Q (X.v p.2.1)) (Q (X.v p.2.1)) := fun p hp =>
    trace_eq_lem_88 _ _ _ ▸ (trace_eq_zero_of_matrix_lem_3 (hpos p hp) _).1
  have key : ∀ (β : ℂ → aux_sym_953 G d e) (u : ℂ), AnalyticAt ℂ β u → (∀ᶠ t in 𝓝 u, β t ∈ S) →
      0 ≤ aux_sym_2369 (fun t => φ (β t)) u ∧ (aux_sym_2369 (fun t => φ (β t)) u = 0 → aux_sym_1133 ℝ (fun t => Q (X.v (β t).2.1)) u 1 = 0) :=
    fun β u hβ hS => by
    have hu := hS.self_of_nhds
    refine sq _ _ _ _ _ _ u (of_matrix_complex_lem_12 aH hβ hu) (of_matrix_complex_lem_12 aux_sym_3718 hβ hu) (of_matrix_complex_lem_12 ay hβ hu)
      (of_matrix_complex_lem_12 (eq_of_matrix_linear_map_lem_18 T aux_sym_7835).1 hβ hu) ?_
    filter_upwards [hS, hβ.eventually_analyticAt] with t ht hβ'
    refine ⟨hpos _ ht, fun w => ⟨?_, ?_⟩⟩
    · have hτ : AnalyticAt ℂ (fun t => X.pr (β t).2.1) t := AnalyticAt.comp (f := β) (complex_analytic_of_subgroup_lem X.toAuxStruct325 ht) hβ'
      obtain ⟨h1, h2⟩ := complex_deriv_eq_of_matrix_lem_7 (aux_sym_725 g).2.1 hτ (X.aux_sym_5420 _ ht).2 w
      have h3 : aux_sym_10930 (X.pr (β t).2.1) * aux_sym_10930 (X.pr (β t).2.1) = -1 := (aux_sym_7167 g _ (X.aux_sym_5420 _ ht).2).2.1.1
      refine ((eq_of_matrix_linear_map_lem_18 (-mulLeftLinearMap _ ℝ (Matrix.J (Fin g) ℝ)) (of_matrix_complex_lem_12 aux_sym_3718 hβ' ht)).2 t rfl w).trans ?_
      rw [h2, (aux_sym_5151 g _ (X.aux_sym_5420 _ ht).2 _).1, ← h1, aux_sym_774, neg_mul_neg, Matrix.mul_assoc, ← Matrix.mul_assoc (aux_sym_10930 _), h3,
        neg_one_mul, mul_neg]
      rfl
    · rw [(eq_of_matrix_linear_map_lem_18 Q (of_matrix_complex_lem_12 aux_sym_7835 hβ' ht)).2 t rfl, (eq_of_matrix_linear_map_lem_18 T (of_matrix_complex_lem_12 aux_sym_7835 hβ' ht)).2 t rfl,
        (eq_of_complex_analytic_lem_2 X hβ' ht w).1, hT _ ht]
  have hφ := aux_sym_7886 G d e h S Γ hc hconn.isPreconnected φ (fun p hp => by
      have h1 := ((u1 ℝ _ S).1 _ _ _ _ _ ((u1 ℝ _ S).1 _ _ _ (fun p : aux_sym_953 G d e => (Q (X.v p.2.1))ᵀ) _
        (fun i j => ay j i) aH).1 ay).1
      have h2 := analyticAt_const (v := (1 : ℝ)).fun_add (of_matrix_linear_map_lem_11 (traceLinearMap _ ℝ ℝ) fun i j => h1 i j p hp)
      exact ((h2.contDiffAt (n := ⊤)).sqrt (add_pos_of_pos_of_nonneg one_pos (h0 p hp)).ne').analyticAt)
    (fun γ hγ p hp => by
      have h1 : aux_sym_2041 ℝ (X.π ⟨γ, hγ⟩)⁻¹ * aux_sym_2041 ℝ (X.π ⟨γ, hγ⟩) = 1 := by rw [← aux_eq_lem_11604, inv_mul_cancel, aux_eq_lem_12577]
      have h2 : (aux_sym_2041 ℝ (X.π ⟨γ, hγ⟩))ᵀ * aux_sym_774 (X.pr (auxDef_2809 γ p.2.1)) * aux_sym_2041 ℝ (X.π ⟨γ, hγ⟩) = aux_sym_774 (X.pr p.2.1) := by
        rw [X.aux_sym_2144 ⟨γ, hγ⟩ p hp, aux_sym_774, aux_sym_774, ((aux_sym_725 g).2.2 _).2 _ (X.aux_sym_5420 p hp).2, auxDef_13176]
        conv_rhs => rw [← aux_eq_lem_7439 ℝ (X.π ⟨γ, hγ⟩)]
        simp only [Matrix.mul_neg, Matrix.neg_mul, Matrix.mul_assoc, h1, Matrix.mul_one]
      simp only [φ, aux_sym_5466]
      rw [hy ⟨γ, hγ⟩ p hp, ← h2]
      simp only [traceDef_9, transpose_mul, Matrix.mul_assoc])
    (fun β u hβ hS => (key β u hβ hS).1) fun β hβ => by
      obtain ⟨C, hC⟩ := X.aux_sym_6938 β hβ
      refine of_complex_lem_776 (C := 1 + C) fun u hu => ?_
      have h1 := aux_le_lem_3912 (hpos _ (hβ.mem u hu)) P (fun x => p2 _ (p1 x)) (aux_sym_2364 _ (hβ.mem u hu)) (X.v (β u).2.1)
      rw [Real.sq_sqrt (add_nonneg zero_le_one (h0 _ (hβ.mem u hu))), hQ]
      linarith [(hC u hu).1, aux_le_lem_10672 hu]
  obtain ⟨p0, hp0⟩ := hconn.nonempty
  have hcst : ∀ p ∈ S, Q (X.v p0.2.1) = Q (X.v p.2.1) := fun p hp => by
    ext i j
    exact aux_sym_9322 G d e h S Γ hc hconn.isPreconnected (fun p => Q (X.v p.2.1) i j) (ay i j) (fun β hβ hS =>
      congrFun (congrFun ((key β 0 hβ hS).2 (eq_zero_of_complex_eventually_lem_4 (hS.mono fun t ht => hφ _ ht p0 hp0))) i) j) p0 hp0 p hp
  refine ⟨Q (X.v p0.2.1), fun γ => (hy γ p0 hp0).symm.trans (hcst _ (hc.aux_sym_940 γ.1 γ.2 p0 hp0)).symm, fun p hp => ?_⟩
  rw [hcst p hp, hQ, sub_sub_cancel]
  exact p1 _

theorem aux_lem_835 : auxDef_4418 := by
  intro aux_sym_7167 aux_sym_8575 h_step_17121 G g r d e _ _ h S Γ hc hconn X B _ χ hχ
  let K : Submodule ℚ (aux_sym_8656 g r ℚ) := Submodule.span ℚ {z | ∃ γ, ∃ x ∈ B, z = aux_sym_2041 ℚ (X.π γ) * x - x}
  have hK : ∀ γ, ∀ x ∈ B, aux_sym_2041 ℚ (X.π γ) * x - x ∈ K := fun γ x hx => Submodule.subset_span ⟨γ, x, hx, rfl⟩
  obtain ⟨P, p1, p2, aux_sym_838, aux_sym_2364⟩ := h_step_17121 G g r d e h S Γ hc hconn X K fun δ z hz => by
    refine Submodule.span_le (p := K.comap (mulLeftLinearMap _ ℚ (aux_sym_2041 ℚ (X.π δ)))) |>.2 ?_ hz
    rintro _ ⟨γ, x, hx, rfl⟩
    have := K.sub_mem (hK (δ * γ) x hx) (hK δ x hx)
    rw [sub_sub_sub_cancel_right, map_mul, aux_eq_lem_11604, Matrix.mul_assoc, ← Matrix.mul_sub] at this
    exact this
  have h1 : ∀ z ∈ aux_sym_9204 ℝ K, χ z = 0 := of_matrix_submodule_lem_3 ⊥ χ fun z hz => by
    show χ (aux_sym_4062 z) = 0
    induction hz using Submodule.span_induction with
    | mem z hz =>
      obtain ⟨γ, x, hx, rfl⟩ := hz
      rw [eq_of_matrix_lem_375, aux_eq_lem_10743, map_sub, hχ γ _ (mem_of_matrix_lem_39 hx), sub_self]
    | zero => rw [← sub_self 0, eq_of_matrix_lem_375, sub_self, map_zero]
    | add x y _ _ hx hy => rw [eq_of_matrix_lem_295, map_add, hx, hy, add_zero]
    | smul c x _ hx => rw [eq_of_matrix_lem_110, map_smul, hx, smul_zero]
  have h2 : ∀ γ, ∀ x ∈ aux_sym_9204 ℝ B, aux_sym_2041 ℝ (X.π γ) * x - x ∈ aux_sym_9204 ℝ K := fun γ =>
    of_matrix_submodule_lem_3 _ (mulLeftLinearMap _ ℝ (aux_sym_2041 ℝ (X.π γ)) - LinearMap.id) fun x hx => by
      have := mem_of_matrix_lem_39 (hK γ x hx)
      rwa [eq_of_matrix_lem_375, aux_eq_lem_10743] at this
  obtain ⟨p0, hp0⟩ := hconn.nonempty
  have hpos : ∀ p ∈ S, (aux_sym_774 (X.pr p.2.1)).PosDef := fun p hp => (aux_sym_7167 g _ (X.aux_sym_5420 p hp).2).2.1.2.2
  obtain ⟨μ, hμ⟩ : ∃ μ : aux_sym_8656 g r ℝ, ∀ z, χ z = (zᵀ * (aux_sym_774 (X.pr p0.2.1) * μ)).trace :=
    ⟨(aux_sym_774 (X.pr p0.2.1))⁻¹ * of fun i j => χ (single i j 1), fun z => by
      rw [mul_nonsing_inv_cancel_left _ _ (hpos p0 hp0).det_pos.ne'.isUnit, sum_eq_of_matrix_linear_map_lem_3 χ z, Finset.sum_comm]
      rfl⟩
  refine ⟨(μᵀ * (aux_sym_774 (X.pr p0.2.1) * μ)).trace, fun p hp x hx => ?_⟩
  have h3 : ∀ γ, aux_sym_2041 ℝ (X.π γ) * (x - P x) = x - P x := fun γ => by
    have := p2 _ (h2 γ x hx)
    rw [map_sub, aux_sym_838, sub_eq_sub_iff_sub_eq_sub, ← neg_inj, neg_sub, neg_sub] at this
    rw [Matrix.mul_sub, this]
  have h4 := trace_le_of_matrix_lem_2 (hpos p0 hp0) (x - P x) μ
  rw [← hμ, map_sub, h1 _ (p1 x), sub_zero, ← trace_eq_lem_88,
    aux_eq_lem_12464 ((aux_sym_8575 G d e h S Γ hc hconn g X.toAuxStruct325).1 p0 hp0 p hp) h3, mul_comm] at h4
  exact h4.trans (mul_le_mul_of_nonneg_left (aux_le_lem_3912 (hpos p hp) P (fun x => p2 _ (p1 x)) (aux_sym_2364 p hp) x)
    (trace_eq_zero_of_matrix_lem_3 (hpos p0 hp0) μ).1)

end aux_sym_2832.aux_sym_5475
