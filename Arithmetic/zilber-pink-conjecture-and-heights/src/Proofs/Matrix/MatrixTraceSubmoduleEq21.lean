import Mathlib
import Proofs.Matrix.MatrixTraceSubmoduleEq18
set_option autoImplicit false
set_option linter.deprecated false
noncomputable section
namespace aux_sym_2832.aux_sym_5475
open Matrix Complex Filter Topology Metric aux_sym_9078 aux_sym_9078.aux_sym_5475
variable {g r : ℕ}

section
variable {m n : Type} [Fintype m] [Fintype n]
theorem linear_map_finset_eq_of_matrix_lem (x : Matrix m n ℝ) : ∃ (ι : Type) (s : Finset ι) (b : ι → ℝ) (l : ι → ℝ →ₗ[ℚ] ℚ),
    x = ∑ k ∈ s, b k • aux_sym_4062 (x.map (l k)) := by
  classical
  let b := Module.Basis.ofVectorSpace ℚ ℝ
  refine ⟨_, Finset.univ.biUnion fun p : m × n => (b.repr (x p.1 p.2)).support, b, b.coord, ?_⟩
  ext i j
  conv_lhs => rw [← b.linearCombination_repr (x i j), Finsupp.linearCombination_apply, Finsupp.sum_of_support_subset (b.repr (x i j))
    (Finset.subset_biUnion_of_mem (fun p : m × n => (b.repr (x p.1 p.2)).support) (Finset.mem_univ (i, j)))
    (fun k a => a • b k) fun _ _ => zero_smul _ _]
  simp only [Matrix.sum_apply, Matrix.smul_apply, aux_sym_4062, map_apply, Module.Basis.coord_apply, Rat.smul_def, smul_eq_mul,
    mul_comm]
theorem trace_eq_of_matrix_lem_9 {R : Type} [CommRing R] (a b : Matrix m n R) : (aᵀ * b).trace = (bᵀ * a).trace := by
  rw [← trace_transpose, transpose_mul, transpose_transpose]
theorem matrix_trace_eq_of_linear_map_lem {R : Type} [Field R] (ν : Matrix m n R →ₗ[R] R) : ∃ μ : Matrix m n R, ∀ x, ν x = (μᵀ * x).trace := by
  classical
  refine ⟨of fun i j => ν (single i j 1), fun x => ?_⟩
  conv_lhs => rw [matrix_eq_sum_single x]
  simp only [map_sum, trace, diag, Matrix.mul_apply, transpose_apply, of_apply]
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun j _ => Finset.sum_congr rfl fun i _ => ?_
  rw [mul_comm, ← smul_eq_mul, ← map_smul, smul_single, smul_eq_mul, mul_one]
theorem trace_eq_of_matrix_lem_15 (μ x : Matrix m n ℚ) : ((aux_sym_4062 μ)ᵀ * aux_sym_4062 x).trace = ((μᵀ * x).trace : ℚ) := by
  simp [trace, aux_sym_4062, Matrix.mul_apply]
omit [Fintype m] [Fintype n] in
theorem matrix_linear_map_eq_lem_6 : ∃ l : ℝ →ₗ[ℚ] ℚ, ∀ A : Matrix m n ℚ, (aux_sym_4062 A).map l = A := by
  obtain ⟨l, hl⟩ : ∃ l : ℝ →ₗ[ℚ] ℚ, l 1 = 1 := Module.Projective.exists_dual_eq_one ℚ (one_ne_zero (α := ℝ))
  refine ⟨l, fun A => ?_⟩
  ext i j
  have := aux_eq_lem_5611 l (A i j) 1
  rwa [mul_one, hl, mul_one] at this
def aux_sym_4508 {R : Type} [CommRing R] (μ : Matrix m n R) : Matrix m n R →ₗ[R] R :=
  traceLinearMap _ R R ∘ₗ mulLeftLinearMap _ R μᵀ
omit [Fintype m] [Fintype n] in
theorem eq_of_matrix_norm_lem {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E] {f f' : E → Matrix m n ℝ} {u : E}
    (h : matrixDef_329 ℝ f {u}) (h' : matrixDef_329 ℝ f' {u}) :
    matrixDef_329 ℝ (fun z => f z - f' z) {u} ∧ ∀ w, aux_sym_1133 ℝ (fun z => f z - f' z) u w = aux_sym_1133 ℝ f u w - aux_sym_1133 ℝ f' u w := by
  refine ⟨fun i j => (h i j).sub (h' i j), fun w => ?_⟩
  ext i j
  simp only [aux_sym_1133, of_apply, Matrix.sub_apply]
  rw [fderiv_fun_sub (h i j u rfl).differentiableAt (h' i j u rfl).differentiableAt]
  rfl
end

theorem aux_lem_14028 : aux_sym_3376 := by
  intro m n _ _
  have h1 : ∀ (K : Submodule ℚ (Matrix m n ℚ)) (x : Matrix m n ℝ), (∀ l : ℝ →ₗ[ℚ] ℚ, x.map l ∈ K) → x ∈ aux_sym_9204 ℝ K :=
    fun K x h => by
      obtain ⟨ι, s, b, l, e⟩ := linear_map_finset_eq_of_matrix_lem x
      rw [e]
      exact Submodule.sum_mem _ fun k _ => Submodule.smul_mem _ _ (mem_of_matrix_lem_39 (h _))
  refine ⟨fun K x => ⟨fun hx => ?_, h1 K x⟩, fun N hN => ⟨(N.restrictScalars ℚ).comap (matrixLinearMapDef m n), le_antisymm
    (of_matrix_submodule_lem_3 N LinearMap.id fun _ h => h) fun x hx => h1 _ x fun l => mem_of_submodule_linear_map_lem_11 N (aux_sym_4062 (x.map l)) fun φ hφ => ?_⟩⟩
  · induction hx using Submodule.span_induction with
    | mem x hx =>
      obtain ⟨A, hA, rfl⟩ := hx
      refine fun l => Set.mem_of_eq_of_mem ?_ (K.smul_mem (l 1) hA)
      ext i j
      exact (congrArg l (mul_one _).symm).trans ((aux_eq_lem_5611 l (A i j) 1).trans (mul_comm _ _))
    | zero => exact fun l => Matrix.map_zero l (map_zero l) ▸ K.zero_mem
    | add x y _ _ hx hy => exact fun l => Matrix.map_add l (map_add l) x y ▸ K.add_mem (hx l) (hy l)
    | smul c x _ hx => exact fun l => hx (l ∘ₗ LinearMap.mulLeft ℚ c)
  · obtain ⟨μ, hμ⟩ := matrix_trace_eq_of_linear_map_lem φ
    obtain ⟨ι, s, b, l', e⟩ := linear_map_finset_eq_of_matrix_lem μ
    rw [hμ, trace_eq_of_matrix_lem_9, e, Matrix.mul_sum, trace_sum]
    refine Finset.sum_eq_zero fun k _ => ?_
    rw [Matrix.mul_smul, trace_smul, trace_eq_of_matrix_lem_8, trace_eq_of_matrix_lem_9, hN μ (fun y hy => (hμ y).symm.trans (hφ y hy)) _ x hx, map_zero,
      Rat.cast_zero, smul_zero]

theorem aux_lem_24943 : auxDef_1518 := by
  intro aux_sym_7167 aux_sym_3657 G g r d e _ _ h S Γ hc hconn X v₀
  have z : ∀ {R : Type} [Field R] (u : aux_sym_8656 g r R), matrixLinearMapDef_5 R u u = 0 := fun u => sub_self _
  have aux_sym_6589 := fun p hp => eq_of_matrix_norm_lem (f' := fun _ => aux_sym_4062 v₀) (X.ran p hp).1 fun _ _ => analyticOnNhd_const
  have hb := fun p hp => eq_of_matrix_linear_map_lem_18 ((2 : ℝ)⁻¹ • matrixLinearMapDef_5 ℝ (aux_sym_4062 v₀)) (X.ran p hp).1
  have hs := fun p hp => eq_of_matrix_norm_lem (X.ran p hp).2.1 (hb p hp).1
  refine ⟨⟨X.toAuxStruct325, fun x => X.v x - aux_sym_4062 v₀, fun x => X.s₁ x - (2 : ℝ)⁻¹ • aux_sym_6869 (aux_sym_4062 v₀) (X.v x), X.s₂,
    fun γ => X.b γ + aux_sym_2041 ℚ (X.π γ) * v₀ - v₀, fun γ => X.c γ + (2 : ℚ)⁻¹ • aux_sym_6869 (X.b γ) (aux_sym_2041 ℚ (X.π γ) * v₀) -
      (2 : ℚ)⁻¹ • aux_sym_6869 v₀ (X.b γ + aux_sym_2041 ℚ (X.π γ) * v₀), ⟨fun γ => ?_, fun γ δ => ?_, fun γ δ => ?_⟩,
    fun p hp => ⟨(aux_sym_6589 p hp).1, (hs p hp).1, (X.ran p hp).2.2.1,
      (X.ran p hp).2.2.2.1.sub (IsSymm.smul (aux_lem_19593 _ _) _), (X.ran p hp).2.2.2.2⟩, fun γ p hp => ?_,
    fun p hp w => ?_, fun β hβ => ?_⟩, rfl, fun _ => ⟨rfl, rfl, rfl⟩, fun _ => ⟨rfl, rfl⟩⟩
  · exact ((X.aux_sym_7843.aux_sym_4960 γ).add (IsSymm.smul (aux_lem_19593 _ _) _)).sub (IsSymm.smul (aux_lem_19593 _ _) _)
  · simp only [X.aux_sym_7843.aux_sym_1517, map_mul, aux_eq_lem_11604, Matrix.mul_add, Matrix.mul_sub, Matrix.mul_assoc]
    abel
  · rw [← aux_eq_lem_9207 (X.π γ) (X.b δ), ← aux_eq_lem_9207 (X.π γ) v₀ (X.b δ + _)]
    simp only [X.aux_sym_7843.aux_sym_1517, X.aux_sym_7843.aux_sym_828, map_mul, aux_eq_lem_11604, Matrix.mul_add, Matrix.mul_sub, Matrix.mul_assoc, aux_eq_lem_16168,
      map_add, map_sub, LinearMap.add_apply, LinearMap.sub_apply, z]
    module
  · obtain ⟨h1, h2, h3⟩ := X.law γ p hp
    refine ⟨?_, h2, ?_⟩
    · rw [h1, eq_of_matrix_lem_375, eq_of_matrix_lem_295, aux_eq_lem_10743, Matrix.mul_sub]
      abel
    · rw [h1, h3, ← aux_eq_lem_9207 (X.π γ) (aux_sym_4062 v₀) (X.v p.2.1)]
      simp only [eq_of_matrix_lem_375, eq_of_matrix_lem_295, eq_of_matrix_lem_110, aux_eq_lem_13702, aux_eq_lem_10743, Rat.cast_inv, Rat.cast_ofNat]
      simp only [Matrix.mul_sub, aux_eq_lem_16168, map_add, map_sub, LinearMap.add_apply, LinearMap.sub_apply, z]
      module
  · have h0 : ∀ w, aux_sym_1133 ℝ (fun x => X.v x - aux_sym_4062 v₀) p.2.1 w = aux_sym_1133 ℝ X.v p.2.1 w := fun w => by
      rw [(aux_sym_6589 p hp).2]
      ext i j
      simp [aux_sym_1133]
    rw [h0, h0]
    refine ⟨(X.cr p hp w).1, ?_⟩
    rw [(X.cr p hp w).2, show aux_sym_1133 ℝ (fun x => X.s₁ x - (2 : ℝ)⁻¹ • aux_sym_6869 (aux_sym_4062 v₀) (X.v x)) p.2.1 w = _ from (hs p hp).2 w,
      (hb p hp).2 _ rfl]
    simp only [aux_eq_lem_16168, map_sub, LinearMap.sub_apply, LinearMap.smul_apply]
    module
  · obtain ⟨C, hC⟩ := X.aux_sym_6938 β hβ
    obtain ⟨C', hC'⟩ := aux_sym_3657 g (fun u => X.pr (β u).2.1)
      (fun u hu => AnalyticAt.comp (f := β) (complex_analytic_of_subgroup_lem X.toAuxStruct325 (hβ.mem u hu)) (hβ.aux_sym_5420 u hu))
      fun u hu => (X.aux_sym_5420 _ (hβ.mem u hu)).2
    let l : AuxNs196 g ℝ →ₗ[ℝ] ℝ := aux_sym_4508 (aux_sym_4062 v₀) ∘ₗ mulRightLinearMap _ ℝ (aux_sym_4062 v₀) ∘ₗ
      (-mulLeftLinearMap _ ℝ (Matrix.J (Fin g) ℝ))
    refine ⟨max C (2 * C + 2 * (C' * ∑ i, ∑ j, |l (single i j 1)|)), fun u hu => ⟨le_trans ?_
      (mul_le_mul_of_nonneg_right (le_max_right _ _) (zero_le_one.trans (aux_le_lem_10672 hu))), fun i j => ((hC u hu).2 i j).trans
      (mul_le_mul_of_nonneg_right (le_max_left _ _) (add_nonneg zero_le_one (le_of_lt hu)))⟩⟩
    have h1 : ((aux_sym_4062 v₀)ᵀ * (aux_sym_774 (X.pr (β u).2.1) * aux_sym_4062 v₀)).trace ≤ (C' * ∑ i, ∑ j, |l (single i j 1)|) * aux_sym_10288 u := by
      refine (sum_eq_of_matrix_linear_map_lem_3 l (aux_sym_10930 (X.pr (β u).2.1))).trans_le ?_
      rw [mul_right_comm, Finset.mul_sum]
      refine Finset.sum_le_sum fun i _ => ?_
      rw [Finset.mul_sum]
      refine Finset.sum_le_sum fun j _ => (le_abs_self _).trans ?_
      rw [abs_mul]
      exact mul_le_mul_of_nonneg_right ((hC' u hu).2 i j) (abs_nonneg _)
    have h2 := (trace_eq_zero_of_matrix_lem_3 (M := aux_sym_774 (X.pr (β u).2.1)) (aux_sym_7167 g _ (X.aux_sym_5420 _ (hβ.mem u hu)).2).2.1.2.2
      (X.v (β u).2.1 + aux_sym_4062 v₀)).1
    have h3 := (hC u hu).1
    simp only [trace_eq_lem_88, transpose_add, transpose_sub, Matrix.add_mul, Matrix.mul_add, Matrix.sub_mul,
      Matrix.mul_sub, trace_add, trace_sub] at h2 h3 ⊢
    linarith

theorem aux_lem_22270 : auxDef_5796 := by
  intro co mean aux_sym_10413 aux_sym_509 aux_sym_9100 G g r d e _ _ h S Γ hc hconn X
  refine ⟨fun μ hμ p hp q hq => ?_, fun μ hμ l => ?_⟩
  · let L : Γ → aux_sym_8656 g r ℚ →ₗ[ℚ] ℚ := fun γ => aux_sym_4508 μ ∘ₗ mulLeftLinearMap _ ℚ (aux_sym_2041 ℚ (X.π γ))
    have hK : ∀ x, x ∈ ⨅ γ, LinearMap.ker (L γ) ↔ ∀ γ, aux_sym_4508 μ (aux_sym_2041 ℚ (X.π γ) * x) = 0 := fun x => Submodule.mem_iInf _
    obtain ⟨v₀, h0⟩ := aux_sym_10413 g r Γ X.π X.b (⨅ γ, LinearMap.ker (L γ)) (mean G d e h S Γ hc hconn g X.toAuxStruct325) X.aux_sym_7843.aux_sym_1517
      fun ν hν => by
        have h1 := FiniteDimensional.mem_span_of_iInf_ker_le_ker (K := ν) hν
        clear hν
        induction h1 using Submodule.span_induction with
        | mem ν hν =>
          obtain ⟨γ, rfl⟩ := hν
          refine Set.mem_of_eq_of_mem (funext fun δ => ?_)
            ((aux_decl_4 X.π).sub_mem ((co g Γ X.π _ hμ).2.1 γ 1) ((aux_decl_4 X.π).algebraMap_mem (aux_sym_4508 μ (X.b γ))))
          show aux_sym_4508 μ _ = aux_sym_4508 μ _ - aux_sym_4508 μ _
          rw [mul_one, X.aux_sym_7843.aux_sym_1517, map_add, add_sub_cancel_left]
          rfl
        | zero => exact (aux_decl_4 X.π).zero_mem
        | add x y _ _ hx hy => exact (aux_decl_4 X.π).add_mem hx hy
        | smul c x _ hx => exact (aux_decl_4 X.π).smul_mem hx c
    obtain ⟨Y, t1, t2, aux_sym_9222⟩ := aux_sym_509 G g r d e h S Γ hc hconn X v₀
    obtain ⟨y, -, hy⟩ := aux_sym_9100 G g r d e h S Γ hc hconn Y (⨅ γ, LinearMap.ker (L γ)) (fun δ x hx => (hK _).2 fun γ => by
      rw [show Y.π = X.π from congrArg AuxStruct325.π t1, ← Matrix.mul_assoc, ← aux_eq_lem_11604, ← map_mul]
      exact (hK _).1 hx _) fun γ => (aux_sym_9222 γ).1 ▸ h0 γ
    have h1 := Submodule.sub_mem _ (hy p hp) (hy q hq)
    rw [(t2 _).1, (t2 _).1, sub_sub_sub_cancel_right, sub_sub_sub_cancel_right] at h1
    refine of_matrix_submodule_lem_3 ⊥ (aux_sym_4508 (aux_sym_4062 μ)) (fun x hx => (trace_eq_of_matrix_lem_15 μ x).trans (Rat.cast_eq_zero.2 ?_)) _ h1
    have := (hK _).1 hx 1
    rwa [map_one, aux_eq_lem_12577, Matrix.one_mul] at this
  · obtain ⟨p, hp⟩ := hconn.nonempty
    refine Set.mem_of_eq_of_mem (funext fun γ => ?_) ((aux_decl_4 X.π).sub_mem ((aux_decl_4 X.π).algebraMap_mem
      (l (aux_sym_4508 μ (X.v p.2.1)))) (aux_lem_9155 X.π (l ∘ₗ (aux_sym_4508 μ ∘ₗ mulRightLinearMap _ ℝ (X.v p.2.1)).restrictScalars ℚ ∘ₗ matrixLinearMapDef _ _)))
    have h1 : aux_sym_4508 μ (X.v (auxDef_2809 γ.1 p.2.1) - _) = 0 := hμ _ (hc.aux_sym_940 γ.1 γ.2 p hp) p hp
    have h2 : aux_sym_4062 (aux_sym_2041 ℚ (X.π γ)) = aux_sym_2041 ℝ (X.π γ) := by
      ext i j
      simp [aux_sym_4062, aux_sym_2041]
    have h3 := (trace_eq_of_matrix_lem_15 _ _).symm.trans (trace_eq_of_matrix_lem_8 l μ (X.b γ))
    rw [(X.law γ p hp).1, map_sub, map_add] at h1
    refine (Rat.cast_injective h3).trans ?_
    show l (aux_sym_4508 μ _) = l _ - l (aux_sym_4508 μ (aux_sym_4062 (aux_sym_2041 ℚ (X.π γ)) * X.v p.2.1))
    rw [← map_sub, h2]
    exact congrArg l (by linarith)

theorem aux_lem_30408 : auxDef_13652 := by
  intro aux_sym_9322 aux_sym_8575 G g r d e _ _ h S Γ hc hconn X
  set N := Submodule.span ℝ {x | ∃ p ∈ S, ∃ q ∈ S, x = X.v p.2.1 - X.v q.2.1} with hN
  have n1 : ∀ p ∈ S, ∀ q ∈ S, X.v p.2.1 - X.v q.2.1 ∈ N := fun p hp q hq => Submodule.subset_span ⟨p, hp, q, hq, rfl⟩
  have aux_sym_6544 : ∀ A : AuxNs196 g ℝ, (∀ p ∈ S, ∀ q ∈ S, A * (X.v p.2.1 - X.v q.2.1) ∈ N) → ∀ x ∈ N, A * x ∈ N := fun A hA x hx =>
    Submodule.span_le (p := N.comap (mulLeftLinearMap _ ℝ A)) |>.2 (by
      rintro _ ⟨p, hp, q, hq, rfl⟩
      exact hA p hp q hq) hx
  have aux_sym_1186 := fun γ : Γ => aux_sym_6544 (aux_sym_2041 ℝ (X.π γ)) fun p hp q hq => by
    have : X.v (auxDef_2809 γ.1 p.2.1) - X.v (auxDef_2809 γ.1 q.2.1) ∈ N := n1 _ (hc.aux_sym_940 γ.1 γ.2 p hp) _ (hc.aux_sym_940 γ.1 γ.2 q hq)
    rwa [(X.law γ p hp).1, (X.law γ q hq).1, add_sub_add_right_eq_sub, ← Matrix.mul_sub] at this
  have aux_sym_7835 := (aux_lem_29133 X).1
  refine fun x hx => ⟨fun γ => aux_sym_1186 γ x hx, fun p0 hp0 => aux_sym_6544 _ (fun p hp q hq => mem_of_submodule_linear_map_lem_11 N _ fun l hl => ?_) x hx⟩
  rw [Matrix.mul_sub, map_sub, sub_eq_zero]
  refine aux_sym_9322 G d e h S Γ hc hconn.isPreconnected (fun p => (l ∘ₗ mulLeftLinearMap _ ℝ (aux_sym_10930 (X.pr p0.2.1))) (X.v p.2.1))
    (fun p hp => of_matrix_linear_map_lem_11 _ fun i j => aux_sym_7835 i j p hp) (fun β hβ hS => ?_) p hp q hq
  have hu := hS.self_of_nhds
  have hd := fun i j => (of_matrix_complex_lem_12 aux_sym_7835 hβ hu i j 0 rfl).differentiableAt
  have hz := mem_of_matrix_submodule_lem_11 N hd _ (hS.mono fun t ht => n1 _ ht _ hu)
  have h1 := eq_zero_of_linear_map_lem_3 ((aux_sym_8575 G d e h S Γ hc hconn g X.toAuxStruct325).1 p0 hp0 _ hu) l fun γ =>
    (hl _ (aux_sym_1186 γ _ (hz 1))).trans (hl _ (hz 1)).symm
  have h2 := hl _ (hz (I * 1))
  rw [(eq_of_complex_analytic_lem_2 X hβ hu 1).1, map_neg, neg_eq_zero] at h2
  rw [Matrix.sub_mul, map_sub, h2, sub_zero] at h1
  exact (deriv_eq_of_matrix_linear_map_lem _ hd 1).trans h1

theorem aux_lem_9763 : auxDef_11158 := by
  intro mean aux_sym_816 aux_sym_10413 aux_sym_509 aux_sym_9100 d0 h_step_11310 G g r d e _ _ h S Γ hc hconn X
  have hj := h_step_11310 G g r d e h S Γ hc hconn X
  obtain ⟨d1, d2⟩ := d0 G g r d e h S Γ hc hconn X
  set N := Submodule.span ℝ {x | ∃ p ∈ S, ∃ q ∈ S, x = X.v p.2.1 - X.v q.2.1} with hN
  have n1 : ∀ μ : aux_sym_8656 g r ℝ, (∀ x ∈ N, (μᵀ * x).trace = 0) ↔
      ∀ p ∈ S, ∀ q ∈ S, (μᵀ * (X.v p.2.1 - X.v q.2.1)).trace = 0 := fun μ =>
    ⟨fun h p hp q hq => h _ (Submodule.subset_span ⟨p, hp, q, hq, rfl⟩), fun h x hx =>
      Submodule.span_le (p := LinearMap.ker (aux_sym_4508 μ)) |>.2 (by
        rintro _ ⟨p, hp, q, hq, rfl⟩
        exact h p hp q hq) hx⟩
  obtain ⟨B, hB⟩ := (aux_sym_816 _ _).2 N fun μ hμ l => (n1 _).2 (d1 _ (d2 μ ((n1 μ).1 hμ) l))
  obtain ⟨aux_sym_7933, h_step_17229⟩ := matrix_linear_map_eq_lem_6 (m := aux_sym_6975 g) (n := Fin r)
  have hst : Stab X.π B := fun γ x hx => by
    have := ((aux_sym_816 _ _).1 B _).1 (hB.ge ((hj _ (hB.le (mem_of_matrix_lem_39 hx))).1 γ)) aux_sym_7933
    rwa [← aux_eq_lem_10743, h_step_17229] at this
  obtain ⟨v₀, h0⟩ := aux_sym_10413 g r Γ X.π X.b B (mean G d e h S Γ hc hconn g X.toAuxStruct325) X.aux_sym_7843.aux_sym_1517 fun ν hν => by
    obtain ⟨μ, hμ⟩ := matrix_trace_eq_of_linear_map_lem ν
    have := d2 (aux_sym_4062 μ) ((n1 _).1 (hB ▸ of_matrix_submodule_lem_3 ⊥ (aux_sym_4508 (aux_sym_4062 μ)) fun x hx =>
      (trace_eq_of_matrix_lem_15 μ x).trans (Rat.cast_eq_zero.2 ((hμ x).symm.trans (hν x hx))))) aux_sym_7933
    simpa only [h_step_17229, hμ] using this
  obtain ⟨Y, t1, t2, aux_sym_9222⟩ := aux_sym_509 G g r d e h S Γ hc hconn X v₀
  have h_step_3313 : Y.π = X.π := congrArg AuxStruct325.π t1
  have aux_sym_2 : Y.pr = X.pr := congrArg AuxStruct325.pr t1
  obtain ⟨y, aux_sym_2778, y2⟩ := aux_sym_9100 G g r d e h S Γ hc hconn Y B (h_step_3313 ▸ hst) fun γ => (aux_sym_9222 γ).1 ▸ h0 γ
  refine ⟨v₀, Y, B, y, ⟨t1, t2, aux_sym_9222⟩, h_step_3313 ▸ hst, fun γ => (aux_sym_9222 γ).1 ▸ h0 γ, fun ν hν x hx => ?_, aux_sym_2778,
    fun p hp => ⟨y2 p hp, fun x hx => ?_⟩⟩
  · obtain ⟨μ, hμ⟩ := matrix_trace_eq_of_linear_map_lem ν
    have h1 := (d0 G g r d e h S Γ hc hconn Y).1 μ (by simpa only [hμ] using hν)
    simp only [fun x => (t2 x).1, sub_sub_sub_cancel_right] at h1
    have h2 := (n1 _).2 h1 _ (hB ▸ mem_of_matrix_lem_39 hx)
    rwa [trace_eq_of_matrix_lem_15, Rat.cast_eq_zero, ← hμ] at h2
  · rw [hB] at hx ⊢
    exact aux_sym_2 ▸ (hj x hx).2 p hp

end aux_sym_2832.aux_sym_5475
