import Proofs.MatrixLinear.PolynomialRingsNs58MatrixLinearNs44

set_option autoImplicit false
noncomputable section
namespace OptimalSubvarieties.PolynomialRingsNs58
open Matrix Complex MatrixLinearNs2372 MvPolynomial
attribute [local instance] LieRing.ofAssociativeRing LieAlgebra.ofAssociativeAlgebra
variable {g r : ℕ}

def IsDiffOnDiffMatrixMemPred4 (f : ArtinGaloisNs1088 (g + r) → ℂ) : Prop :=
  DifferentiableOn ℂ (fun T : Fin (g + r) → Fin (g + r) → ℂ => f (Matrix.of T)) {T | Matrix.of T ∈ absDef_574 g r}
def matrix_linear_eventually_lem_106 (μ : MatrixLinearNs1734 r ℚ) (S : ArtinGaloisNs1088 r) : ℂ := complexAnalyticDef_42 (μ.map (Rat.cast : ℚ → ℂ) * S).trace
theorem matrix_eq_lem_1172 (μ : MatrixLinearNs1734 r ℚ) (S S' : ArtinGaloisNs1088 r) : matrix_linear_eventually_lem_106 μ (S + S') = matrix_linear_eventually_lem_106 μ S * matrix_linear_eventually_lem_106 μ S' := by
  rw [matrix_linear_eventually_lem_106, Matrix.mul_add, trace_add]; exact PolynomialRingsNs244.artin_galois_eq_lem_10166 _ _
theorem matrix_eq_lem_286 (μ μ' : MatrixLinearNs1734 r ℚ) (S : ArtinGaloisNs1088 r) : matrix_linear_eventually_lem_106 (μ + μ') S = matrix_linear_eventually_lem_106 μ S * matrix_linear_eventually_lem_106 μ' S := by
  rw [matrix_linear_eventually_lem_106, Matrix.map_add _ Rat.cast_add, Matrix.add_mul, trace_add]; exact PolynomialRingsNs244.artin_galois_eq_lem_10166 _ _
theorem matrix_linear_eq_lem_8746 (S : ArtinGaloisNs1088 r) : matrix_linear_eventually_lem_106 0 S = 1 := by simp [matrix_linear_eventually_lem_106, complexAnalyticDef_42]
theorem exp_norm_eq_lem_58 (μ : MatrixLinearNs1734 r ℚ) : matrix_linear_eventually_lem_106 μ 0 = 1 := by simp [matrix_linear_eventually_lem_106, complexAnalyticDef_42]
theorem matrix_exp_norm_le_lem (μ : MatrixLinearNs1734 r ℚ) (S : ArtinGaloisNs1088 r) : ‖matrix_linear_eventually_lem_106 μ S‖ = Real.exp (-(2 * Real.pi * (submoduleMatrixMatrixDef_2 μ * S.map im).trace)) := by
  rw [matrix_linear_eventually_lem_106, complexAnalyticDef_42, Complex.norm_exp]; congr 1
  simp [Matrix.trace, Matrix.mul_apply, submoduleMatrixMatrixDef_2, im_sum, re_sum]
theorem exp_norm_abs_le_lem_46 (μ : MatrixLinearNs1734 r ℚ) (S : ArtinGaloisNs1088 r) {b : ℝ} (h : ∀ i j, |(S i j).im| ≤ b) :
    ‖matrix_linear_eventually_lem_106 μ S‖ ≤ Real.exp (2 * Real.pi * (∑ i, ∑ j, |(μ i j : ℝ)|) * b) := by
  rw [matrix_exp_norm_le_lem, mul_assoc _ _ b, ← mul_neg]
  refine Real.exp_le_exp.2 (mul_le_mul_of_nonneg_left ((neg_le_abs _).trans ?_) (by positivity))
  simp only [Matrix.trace, Matrix.diag, Matrix.mul_apply, Finset.sum_mul]
  refine (Finset.abs_sum_le_sum_abs _ _).trans (Finset.sum_le_sum fun i _ =>
    (Finset.abs_sum_le_sum_abs _ _).trans (Finset.sum_le_sum fun j _ => ?_))
  rw [abs_mul]; exact mul_le_mul_of_nonneg_left (h j i) (abs_nonneg _)

structure SchemesCurvesNs410 (M k : ℕ) (μ : MatrixLinearNs1734 r ℚ) (f : ArtinGaloisNs1088 (g + r) → ℂ) : Prop where
  artin_galois_prop_lem_1672 : IsDiffOnDiffMatrixMemPred4 f
  idx : ∀ T ∈ absDef_574 g r, ∀ S : ArtinGaloisNs1088 r, S.IsSymm → f (T + IsMatrixCoeffMatrixEqZeroPred g S) = matrix_linear_eventually_lem_106 μ S * f T
  IsMvpolyPolyCardExistsPred10 : ∃ C : ℝ, 0 ≤ C ∧ ∀ T ∈ absDef_574 g r, ‖f T‖ ≤ C * ‖matrix_linear_eq_zero_of_mvpoly_poly_lem_124 M (tau_2 T)‖ ^ k * ‖matrix_linear_eventually_lem_106 μ (matrixLinearDef_1370 T)‖
variable {M k k' : ℕ} {μ μ' : MatrixLinearNs1734 r ℚ} {f f' : ArtinGaloisNs1088 (g + r) → ℂ} {Q Q' Q'' : Set (MatrixLinearNs1734 r ℚ)}
theorem SchemesCurvesNs410.add (h : SchemesCurvesNs410 M k μ f) (h' : SchemesCurvesNs410 M k μ f') : SchemesCurvesNs410 M k μ (f + f') := by
  obtain ⟨C, p, b⟩ := h.IsMvpolyPolyCardExistsPred10
  obtain ⟨C', p', b'⟩ := h'.IsMvpolyPolyCardExistsPred10
  refine ⟨h.artin_galois_prop_lem_1672.add h'.artin_galois_prop_lem_1672, fun T a S s => by simp only [Pi.add_apply, h.idx T a S s, h'.idx T a S s, mul_add],
    C + C', add_nonneg p p', fun T a => (norm_add_le _ _).trans ?_⟩
  rw [add_mul, add_mul]; exact add_le_add (b T a) (b' T a)
theorem SchemesCurvesNs410.mul (h : SchemesCurvesNs410 M k μ f) (h' : SchemesCurvesNs410 M k' μ' f') : SchemesCurvesNs410 M (k + k') (μ + μ') (f * f') := by
  obtain ⟨C, p, b⟩ := h.IsMvpolyPolyCardExistsPred10
  obtain ⟨C', p', b'⟩ := h'.IsMvpolyPolyCardExistsPred10
  refine ⟨h.artin_galois_prop_lem_1672.mul h'.artin_galois_prop_lem_1672, fun T a S s => by simp only [Pi.mul_apply, h.idx T a S s, h'.idx T a S s, matrix_eq_lem_286]; ring,
    C * C', mul_nonneg p p', fun T a => ?_⟩
  rw [Pi.mul_apply, norm_mul, matrix_eq_lem_286, norm_mul, pow_add]
  exact (mul_le_mul (b T a) (b' T a) (norm_nonneg _) (by positivity)).trans_eq (by ring)
theorem SchemesCurvesNs410.const (c : ℂ) : SchemesCurvesNs410 M 0 0 (fun _ : ArtinGaloisNs1088 (g + r) => c) :=
  ⟨differentiableOn_const _, by simp [matrix_linear_eq_lem_8746], ‖c‖, norm_nonneg _, by simp [matrix_linear_eq_lem_8746]⟩
theorem SchemesCurvesNs410.mvpoly_poly_eq_lem : SchemesCurvesNs410 M 0 0 (1 : ArtinGaloisNs1088 (g + r) → ℂ) := SchemesCurvesNs410.const 1
theorem SchemesCurvesNs410.mvpoly_poly_eq_lem_20 : SchemesCurvesNs410 M k μ (0 : ArtinGaloisNs1088 (g + r) → ℂ) := ⟨differentiableOn_const _, by simp, 0, le_rfl, by simp⟩
theorem SchemesCurvesNs410.smul (c : ℂ) (h : SchemesCurvesNs410 M k μ f) : SchemesCurvesNs410 M k μ (c • f) := by
  have := (SchemesCurvesNs410.const c).mul h
  rwa [zero_add, zero_add] at this
theorem SchemesCurvesNs410.pow (h : SchemesCurvesNs410 M k μ f) (n : ℕ) : SchemesCurvesNs410 M (n * k) (n • μ) (f ^ n) := by
  induction n with
  | zero => simpa using SchemesCurvesNs410.mvpoly_poly_eq_lem
  | succ n ih => rw [pow_succ, succ_nsmul, Nat.succ_mul]; exact ih.mul h
theorem SchemesCurvesNs410.sum_prod_mem_of_mvpoly_poly_lem {ι : Type} (s : Finset ι) {k : ι → ℕ} {μ : ι → MatrixLinearNs1734 r ℚ} {f : ι → ArtinGaloisNs1088 (g + r) → ℂ}
    (h : ∀ i, SchemesCurvesNs410 M (k i) (μ i) (f i)) : SchemesCurvesNs410 M (∑ i ∈ s, k i) (∑ i ∈ s, μ i) (∏ i ∈ s, f i) := by
  classical
  induction s using Finset.induction_on with
  | empty => simpa using SchemesCurvesNs410.mvpoly_poly_eq_lem
  | insert a s ha ih => simp only [Finset.sum_insert ha, Finset.prod_insert ha]; exact (h a).mul ih

def CoreArithmeticNs3754 (g M k : ℕ) (Q : Set (MatrixLinearNs1734 r ℚ)) : Submodule ℂ (ArtinGaloisNs1088 (g + r) → ℂ) := Submodule.span ℂ {f | ∃ μ ∈ Q, SchemesCurvesNs410 M k μ f}
theorem SchemesCurvesNs410.submoduleAbsDef (h : SchemesCurvesNs410 M k μ f) (m : μ ∈ Q) : f ∈ CoreArithmeticNs3754 g M k Q := Submodule.subset_span ⟨μ, m, h⟩
theorem matrix_linear_mem_lem_644 (φ : (ArtinGaloisNs1088 (g + r) → ℂ) →ₗ[ℂ] ArtinGaloisNs1088 (g + r) → ℂ) (h : ∀ μ ∈ Q, ∀ f, SchemesCurvesNs410 M k μ f → φ f ∈ CoreArithmeticNs3754 g M k' Q')
    (m : f ∈ CoreArithmeticNs3754 g M k Q) : φ f ∈ CoreArithmeticNs3754 g M k' Q' :=
  (Submodule.span_le (p := (CoreArithmeticNs3754 g M k' Q').comap φ)).2 (by rintro f ⟨μ, a, b⟩; exact h μ a f b) m
theorem matrix_linear_mem_lem_2362 (h : f ∈ CoreArithmeticNs3754 g M k Q) (h' : f' ∈ CoreArithmeticNs3754 g M k' Q') (q : ∀ a ∈ Q, ∀ b ∈ Q', a + b ∈ Q'') :
    f * f' ∈ CoreArithmeticNs3754 g M (k + k') Q'' :=
  matrix_linear_mem_lem_644 (LinearMap.mulRight ℂ f') (fun μ a f b => matrix_linear_mem_lem_644 (LinearMap.mulLeft ℂ f)
    (fun μ' a' _ b' => (b.mul b').submoduleAbsDef (q μ a μ' a')) h') h
def MatrixLinearNs1280 (𝒬 : ℕ → Set (MatrixLinearNs1734 r ℚ)) : Prop := 0 ∈ 𝒬 0 ∧ ∀ i j, ∀ a ∈ 𝒬 i, ∀ b ∈ 𝒬 j, a + b ∈ 𝒬 (i + j)
theorem sum_prod_mem_lem_52 {𝒬 : ℕ → Set (MatrixLinearNs1734 r ℚ)} (q : MatrixLinearNs1280 𝒬) {ι : Type} (s : Finset ι) {k d : ι → ℕ} {f : ι → ArtinGaloisNs1088 (g + r) → ℂ}
    (h : ∀ i ∈ s, f i ∈ CoreArithmeticNs3754 g M (k i) (𝒬 (d i))) : ∏ i ∈ s, f i ∈ CoreArithmeticNs3754 g M (∑ i ∈ s, k i) (𝒬 (∑ i ∈ s, d i)) := by
  classical
  induction s using Finset.induction_on with
  | empty => simpa using SchemesCurvesNs410.mvpoly_poly_eq_lem.submoduleAbsDef q.1
  | insert a s ha ih =>
    simp only [Finset.sum_insert ha, Finset.prod_insert ha]
    exact matrix_linear_mem_lem_2362 (h a (Finset.mem_insert_self _ _)) (ih fun i hi => h i (Finset.mem_insert_of_mem hi)) (q.2 _ _)
theorem matrix_linear_mem_lem_1442 {𝒬 : ℕ → Set (MatrixLinearNs1734 r ℚ)} (q : MatrixLinearNs1280 𝒬) {d : ℕ} (h : f ∈ CoreArithmeticNs3754 g M k (𝒬 d)) (n : ℕ) :
    f ^ n ∈ CoreArithmeticNs3754 g M (n * k) (𝒬 (n * d)) := by
  simpa using sum_prod_mem_lem_52 q (Finset.range n) (k := fun _ => k) (d := fun _ => d) (f := fun _ => f) fun _ _ => h
theorem matrix_linear_mem_of_mvpoly_poly_lem_86 {𝒬 : ℕ → Set (MatrixLinearNs1734 r ℚ)} (q : MatrixLinearNs1280 𝒬) {κ : Type} [Fintype κ] {d n : ℕ} {x : ArtinGaloisNs1088 (g + r) → κ → ℂ}
    (h : ∀ i, (fun T => x T i) ∈ CoreArithmeticNs3754 g M k (𝒬 d)) {P : MvPolynomial κ ℂ} (hP : P.IsHomogeneous n) :
    (fun T => eval (x T) P) ∈ CoreArithmeticNs3754 g M (n * k) (𝒬 (n * d)) := by
  have : (fun T => eval (x T) P) = ∑ m ∈ P.support, P.coeff m • ∏ i, (fun T => x T i) ^ m i := by
    funext T; simp [eval_eq']
  rw [this]
  refine Submodule.sum_mem _ fun m hm => Submodule.smul_mem _ _ ?_
  have e : ∑ i, m i = n := by
    have := hP (mem_support_iff.1 hm)
    rw [Finsupp.weight_apply, Finsupp.sum_fintype _ _ (by simp)] at this
    simpa using this
  rw [← e, Finset.sum_mul, Finset.sum_mul]
  exact sum_prod_mem_lem_52 q _ fun i _ => matrix_linear_mem_lem_1442 q (h i) _
theorem supp_sum_mem_lem_4 (h : f ∈ CoreArithmeticNs3754 g M k Q) : ∃ c : MatrixLinearNs1734 r ℚ →₀ (ArtinGaloisNs1088 (g + r) → ℂ), (∀ μ, SchemesCurvesNs410 M k μ (c μ)) ∧
    (∀ μ ∈ c.support, μ ∈ Q) ∧ f = ∑ μ ∈ c.support, c μ := by
  classical
  change ∃ c : MatrixLinearNs1734 r ℚ →₀ (ArtinGaloisNs1088 (g + r) → ℂ), _ ∧ _ ∧ f = c.sum fun _ u => u
  induction h using Submodule.span_induction with
  | mem f hf =>
    obtain ⟨μ, a, b⟩ := hf
    refine ⟨Finsupp.single μ f, fun ν => ?_, fun ν h => ?_, by simp⟩
    · rw [Finsupp.single_apply]; split_ifs with e
      exacts [e ▸ b, SchemesCurvesNs410.mvpoly_poly_eq_lem_20]
    · exact Finset.mem_singleton.1 (Finsupp.support_single_subset h) ▸ a
  | zero => exact ⟨0, fun _ => SchemesCurvesNs410.mvpoly_poly_eq_lem_20, by simp, by simp⟩
  | add _ _ _ _ a b =>
    obtain ⟨c, x, y, rfl⟩ := a
    obtain ⟨c', x', y', rfl⟩ := b
    exact ⟨c + c', fun μ => (x μ).add (x' μ), fun μ h => (Finset.mem_union.1 (Finsupp.support_add h)).elim (y μ) (y' μ),
      (Finsupp.sum_add_index' (fun _ => rfl) fun _ _ _ => rfl).symm⟩
  | smul t _ _ a =>
    obtain ⟨c, x, y, rfl⟩ := a
    exact ⟨t • c, fun μ => (x μ).smul t, fun μ h => y μ (Finsupp.support_smul h), by
      rw [Finsupp.sum_smul_index' fun _ => rfl, Finsupp.smul_sum]⟩

def polynomial_rings_prop_of_mvpoly_poly_lem_412 (μ : MatrixLinearNs1734 r ℚ) : Multiplicative (ArtinGaloisNs1088 r) →* ℂ where
  toFun S := matrix_linear_eventually_lem_106 μ (S.toAdd + S.toAddᵀ)
  map_one' := by simp [exp_norm_eq_lem_58]
  map_mul' S S' := by rw [← matrix_eq_lem_1172, toAdd_mul, transpose_add]; congr 1; abel
theorem matrix_linear_eq_lem_3498 (h : μ.IsSymm) (h' : μ'.IsSymm) (e : polynomial_rings_prop_of_mvpoly_poly_lem_412 μ = polynomial_rings_prop_of_mvpoly_poly_lem_412 μ') : μ = μ' := by
  ext i j
  have := congrArg norm (DFunLike.congr_fun e (Multiplicative.ofAdd (Matrix.single j i I)))
  have k : ∀ ν : MatrixLinearNs1734 r ℚ, ν.IsSymm → (submoduleMatrixMatrixDef_2 ν * (Matrix.single j i I + (Matrix.single j i I)ᵀ).map im).trace =
      2 * (ν i j : ℝ) := fun ν s => by
    have : (Matrix.single j i I + (Matrix.single j i I)ᵀ).map im = Matrix.single j i 1 + Matrix.single i j 1 := by
      ext a b; simp [Matrix.single_apply, apply_ite im, and_comm]
    rw [this, Matrix.mul_add, trace_add, trace_mul_single, trace_mul_single]
    simp [submoduleMatrixMatrixDef_2, s.apply i j, two_mul]
  change ‖matrix_linear_eventually_lem_106 μ _‖ = ‖matrix_linear_eventually_lem_106 μ' _‖ at this
  rw [matrix_exp_norm_le_lem, matrix_exp_norm_le_lem, Real.exp_eq_exp, toAdd_ofAdd, k μ h, k μ' h'] at this
  have p := Real.pi_pos
  exact_mod_cast (by nlinarith : (μ i j : ℝ) = μ' i j)

def MatrixLinearNs92 (Γ : Subgroup (IsMultiplicativeSpectrumPoint (g + r))) (k : ℕ) (f : ArtinGaloisNs1088 (g + r) → ℂ) : Prop :=
  ∀ γ ∈ Γ, ∀ T ∈ absDef_574 g r, f (arithmeticAction γ.1 T) = (den γ.1 T).det ^ k * f T
theorem split (H : MatrixLinearNs44) {Γ : Subgroup (IsMultiplicativeSpectrumPoint (g + r))} (hΓ : ∀ γ ∈ Γ, MatrixLinearNs1276 γ) (h : f ∈ CoreArithmeticNs3754 g M k' Q) (q : ∀ μ ∈ Q, μ.IsSymm)
    (i : MatrixLinearNs92 Γ k f) : ∃ (s : Finset (MatrixLinearNs1734 r ℚ)) (c : MatrixLinearNs1734 r ℚ → ArtinGaloisNs1088 (g + r) → ℂ),
      (∀ μ ∈ s, μ ∈ Q ∧ SchemesCurvesNs410 M k' μ (c μ) ∧ MatrixLinearNs92 Γ k (c μ)) ∧ f = ∑ μ ∈ s, c μ := by
  obtain ⟨c, w, m, rfl⟩ := supp_sum_mem_lem_4 h
  refine ⟨_, c, fun μ hμ => ⟨m μ hμ, w μ, fun γ hγ T hT => sub_eq_zero.1 ?_⟩, rfl⟩
  have li := (linearIndependent_monoidHom (Multiplicative (ArtinGaloisNs1088 r)) ℂ).comp (fun ν : c.support => polynomial_rings_prop_of_mvpoly_poly_lem_412 ν.1)
    fun a b e => Subtype.ext (matrix_linear_eq_lem_3498 (q _ (m _ a.2)) (q _ (m _ b.2)) e)
  refine Fintype.linearIndependent_iff.1 li (fun ν => c ν (arithmeticAction γ.1 T) - (den γ.1 T).det ^ k * c ν T)
    (funext fun S => ?_) ⟨μ, hμ⟩
  have IsMatrixSumEqPred2 := isSymm_add_transpose_self S.toAdd
  obtain ⟨a, -, -, b⟩ := H.artin_galois_exists_lem_268 hT IsMatrixSumEqPred2
  have := i γ hγ _ a
  rw [(b γ (hΓ γ hγ)).1, (b γ (hΓ γ hγ)).2, ← sub_eq_zero, Finset.sum_apply, Finset.sum_apply, Finset.mul_sum,
    ← Finset.sum_sub_distrib, ← Finset.sum_coe_sort] at this
  rw [Finset.sum_apply, Pi.zero_apply, ← this]
  refine Finset.sum_congr rfl fun ν _ => ?_
  rw [(w ν).idx _ (H.mvpoly_poly_val_exists_lem_10 (hΓ γ hγ) hT) _ IsMatrixSumEqPred2, (w ν).idx _ hT _ IsMatrixSumEqPred2]
  change _ * matrix_linear_eventually_lem_106 _ _ = _
  ring

def idealIdealDef (k : ℕ) (γ : IsMultiplicativeSpectrumPoint (g + r)) : (ArtinGaloisNs1088 (g + r) → ℂ) →ₗ[ℂ] ArtinGaloisNs1088 (g + r) → ℂ where
  toFun f T := f (arithmeticAction γ.1 T) / (den γ.1 T).det ^ k
  map_add' _ _ := funext fun _ => add_div _ _ _
  map_smul' _ _ := funext fun _ => mul_div_assoc _ _ _
theorem SchemesCurvesNs410.idealIdealDef (H : MatrixLinearNs44) {𝒯} (l : ConvexMeasureCellNs8 g M 𝒯) {γ : IsMultiplicativeSpectrumPoint (g + r)} (p : MatrixLinearNs1276 γ) (h : SchemesCurvesNs410 M (2 * k) μ f) :
    SchemesCurvesNs410 M (2 * k) μ (idealIdealDef k γ f) := by
  obtain ⟨C, c0, b⟩ := h.IsMvpolyPolyCardExistsPred10
  refine ⟨((h.artin_galois_prop_lem_1672.comp (diff_on_diff_eq_of_det_lem γ.1 fun T a => H.lin_indep_det_exists_of_matrix_lem p a) fun T a => H.mvpoly_poly_val_exists_lem_10 p a).mul
    (((diff_det_eq_of_matrix_lem_2 (A := fun T => den γ.1 (Matrix.of T)) (diff_on_diff_matrix_eq_lem _ _ _)).pow k).inv
      fun T a => pow_ne_zero _ (H.lin_indep_det_exists_of_matrix_lem p a))).congr fun T _ => div_eq_mul_inv _ _,
    fun T a S s => ?_, C, c0, fun T a => ?_⟩
  · change f _ / _ = _ * (f _ / _)
    rw [((H.artin_galois_exists_lem_268 a s).2.2.2 γ p).1, ((H.artin_galois_exists_lem_268 a s).2.2.2 γ p).2, h.idx _ (H.mvpoly_poly_val_exists_lem_10 p a) S s, mul_div_assoc]
  · have := b _ (H.mvpoly_poly_val_exists_lem_10 p a)
    rw [H.det_norm_eq_lem_20 l p a, matrix_exp_norm_le_lem, H.matrix_linear_eq_lem_7178 p a, ← matrix_exp_norm_le_lem] at this
    change ‖f _ / _‖ ≤ _
    rw [norm_div, norm_pow, div_le_iff₀ (pow_pos (norm_pos_iff.2 (H.lin_indep_det_exists_of_matrix_lem p a)) k)]
    exact this.trans_eq (by ring)

theorem exp_norm_eq_lem_4 (H : MatrixLinearNs44) {𝒯} (l : ConvexMeasureCellNs8 g M 𝒯) {Γ Γ₁ : Subgroup (IsMultiplicativeSpectrumPoint (g + r))} (hΓ : ∀ γ ∈ Γ, MatrixLinearNs1276 γ)
    (artin_galois_mem_lem_526 : ∃ G : Set (IsMultiplicativeSpectrumPoint (g + r)), G.Finite ∧ ∀ γ ∈ Γ, ∃ γ' ∈ G, γ' ∈ Γ ∧ γ'⁻¹ * γ ∈ Γ₁)
    {𝒬 : ℕ → Set (MatrixLinearNs1734 r ℚ)} (q : MatrixLinearNs1280 𝒬) {d : ℕ} (h : f ∈ CoreArithmeticNs3754 g M (2 * k) (𝒬 d)) (i : MatrixLinearNs92 Γ₁ k f) :
    ∃ n, ∃ F ∈ CoreArithmeticNs3754 g M (2 * (n * k)) (𝒬 (n * d)), MatrixLinearNs92 Γ (n * k) F ∧
      ∀ T ∈ absDef_574 g r, F T = 0 ↔ ∃ γ ∈ Γ, f (arithmeticAction γ.1 T) = 0 := by
  obtain ⟨G, mvpolyPolyAbsDef_50, artin_galois_mem_lem_526⟩ := artin_galois_mem_lem_526
  have : Finite (Γ ⧸ Γ₁.subgroupOf Γ) := Set.finite_univ_iff.1
    (((mvpolyPolyAbsDef_50.preimage Subtype.val_injective.injOn).image QuotientGroup.mk).subset fun x _ => by
      obtain ⟨γ, rfl⟩ := QuotientGroup.mk_surjective x
      obtain ⟨γ', a, b, c⟩ := artin_galois_mem_lem_526 γ γ.2
      exact ⟨⟨γ', b⟩, a, QuotientGroup.eq.2 c⟩)
  have := Fintype.ofFinite (Γ ⧸ Γ₁.subgroupOf Γ)
  have linear_recurrence_eq_lem_486 : ∀ γ ∈ Γ, ∀ δ ∈ Γ, ∀ T ∈ absDef_574 g r, idealIdealDef k δ f (arithmeticAction γ.1 T) = (den γ.1 T).det ^ k * idealIdealDef k (δ * γ) f T :=
    fun γ a δ b T t => by
      change f _ / _ = _ * (f _ / _)
      have := H.lin_indep_det_exists_of_matrix_lem (hΓ γ a) t
      rw [H.linear_recurrence_eq_lem_954 (hΓ γ a) (hΓ δ b) t, H.det_eq_lem_2 (hΓ γ a) (hΓ δ b) t, mul_pow]; field_simp
  have linear_recurrence_eq_lem_500 : ∀ γ : Γ, ∀ T ∈ absDef_574 g r,
      idealIdealDef k ((QuotientGroup.mk γ : Γ ⧸ Γ₁.subgroupOf Γ).out : Γ).1⁻¹ f T = idealIdealDef k γ.1⁻¹ f T := fun γ T t => by
    obtain ⟨η, e⟩ := QuotientGroup.mk_out_eq_mul (Γ₁.subgroupOf Γ) γ
    have a := hΓ _ (Γ.inv_mem γ.2)
    have b := hΓ _ (Γ.inv_mem η.1.2)
    have := H.lin_indep_det_exists_of_matrix_lem b (H.mvpoly_poly_val_exists_lem_10 a t)
    rw [e, Subgroup.coe_mul, _root_.mul_inv_rev]
    change f _ / _ = f _ / _
    rw [H.linear_recurrence_eq_lem_954 a b t, H.det_eq_lem_2 a b t, i η.1.1⁻¹ (Γ₁.inv_mem η.2) _ (H.mvpoly_poly_val_exists_lem_10 a t), mul_pow, mul_div_mul_left _ _ (pow_ne_zero k this)]
  refine ⟨Fintype.card (Γ ⧸ Γ₁.subgroupOf Γ), ∏ x : Γ ⧸ Γ₁.subgroupOf Γ, idealIdealDef k (x.out : Γ).1⁻¹ f, ?_, fun γ a T t => ?_,
    fun T t => ?_⟩
  · have := sum_prod_mem_lem_52 q Finset.univ (k := fun _ => 2 * k) (d := fun _ => d) fun (x : Γ ⧸ Γ₁.subgroupOf Γ) _ =>
      matrix_linear_mem_lem_644 (idealIdealDef k (x.out : Γ).1⁻¹) (fun μ a f b => (b.idealIdealDef H l (hΓ _ (Γ.inv_mem x.out.2))).submoduleAbsDef a) h
    simpa only [Finset.sum_const, Finset.card_univ, smul_eq_mul, mul_left_comm] using this
  · rw [Finset.prod_apply, Finset.prod_apply, ← Equiv.prod_comp (MulAction.toPerm (⟨γ, a⟩⁻¹ : Γ)) fun x => idealIdealDef k _ f T,
      mul_comm _ k, pow_mul, ← Finset.card_univ, ← Finset.prod_const, ← Finset.prod_mul_distrib]
    refine Finset.prod_congr rfl fun x _ => ?_
    rw [linear_recurrence_eq_lem_486 γ a _ (Γ.inv_mem x.out.2) T t, MulAction.toPerm_apply, ← MulAction.Quotient.mk_smul_out, linear_recurrence_eq_lem_500 _ T t]
    simp
  · rw [Finset.prod_apply, Finset.prod_eq_zero_iff]
    have z : ∀ γ ∈ Γ, idealIdealDef k γ f T = 0 ↔ f (arithmeticAction γ.1 T) = 0 := fun γ a =>
      div_eq_zero_iff.trans (or_iff_left (pow_ne_zero _ (H.lin_indep_det_exists_of_matrix_lem (hΓ γ a) t)))
    exact ⟨fun ⟨x, _, e⟩ => ⟨_, Γ.inv_mem x.out.2, (z _ (Γ.inv_mem x.out.2)).1 e⟩, fun ⟨γ, a, e⟩ =>
      ⟨QuotientGroup.mk ⟨γ⁻¹, Γ.inv_mem a⟩, Finset.mem_univ _, by rw [linear_recurrence_eq_lem_500 _ T t, inv_inv]; exact (z γ a).2 e⟩⟩

end OptimalSubvarieties.PolynomialRingsNs58
