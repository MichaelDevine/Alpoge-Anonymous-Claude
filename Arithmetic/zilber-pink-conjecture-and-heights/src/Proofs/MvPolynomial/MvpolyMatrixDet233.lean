import Proofs.MvPolynomial.MvpolyMatrixDetDefs14

set_option autoImplicit false
noncomputable section
namespace aux_sym_2832.aux_sym_220
open Matrix Complex aux_sym_9078 MvPolynomial
attribute [local instance] LieRing.ofAssociativeRing LieAlgebra.ofAssociativeAlgebra
variable {g r : ℕ}

def matrixComplexDerivDef_19 (f : aux_sym_3628 (g + r) → ℂ) : Prop :=
  DifferentiableOn ℂ (fun T : Fin (g + r) → Fin (g + r) → ℂ => f (Matrix.of T)) {T | Matrix.of T ∈ aux_sym_10858 g r}
def aux_sym_6144 (μ : AuxNs4330 r ℚ) (S : aux_sym_3628 r) : ℂ := aux_sym_2758 (μ.map (Rat.cast : ℚ → ℂ) * S).trace
theorem aux_eq_lem_6301 (μ : AuxNs4330 r ℚ) (S S' : aux_sym_3628 r) : aux_sym_6144 μ (S + S') = aux_sym_6144 μ S * aux_sym_6144 μ S' := by
  rw [aux_sym_6144, Matrix.mul_add, trace_add]; exact aux_sym_918.aux_lem_32162 _ _
theorem aux_eq_lem_1420 (μ μ' : AuxNs4330 r ℚ) (S : aux_sym_3628 r) : aux_sym_6144 (μ + μ') S = aux_sym_6144 μ S * aux_sym_6144 μ' S := by
  rw [aux_sym_6144, Matrix.map_add _ Rat.cast_add, Matrix.add_mul, trace_add]; exact aux_sym_918.aux_lem_32162 _ _
theorem aux_eq_lem_10267 (S : aux_sym_3628 r) : aux_sym_6144 0 S = 1 := by simp [aux_sym_6144, aux_sym_2758]
theorem aux_eq_lem_15726 (μ : AuxNs4330 r ℚ) : aux_sym_6144 μ 0 = 1 := by simp [aux_sym_6144, aux_sym_2758]
theorem trace_norm_eq_lem (μ : AuxNs4330 r ℚ) (S : aux_sym_3628 r) : ‖aux_sym_6144 μ S‖ = Real.exp (-(2 * Real.pi * (aux_sym_4062 μ * S.map im).trace)) := by
  rw [aux_sym_6144, aux_sym_2758, Complex.norm_exp]; congr 1
  simp [Matrix.trace, Matrix.mul_apply, aux_sym_4062, im_sum, re_sum]
theorem norm_exp_le_lem_43 (μ : AuxNs4330 r ℚ) (S : aux_sym_3628 r) {b : ℝ} (h : ∀ i j, |(S i j).im| ≤ b) :
    ‖aux_sym_6144 μ S‖ ≤ Real.exp (2 * Real.pi * (∑ i, ∑ j, |(μ i j : ℝ)|) * b) := by
  rw [trace_norm_eq_lem, mul_assoc _ _ b, ← mul_neg]
  refine Real.exp_le_exp.2 (mul_le_mul_of_nonneg_left ((neg_le_abs _).trans ?_) (by positivity))
  simp only [Matrix.trace, Matrix.diag, Matrix.mul_apply, Finset.sum_mul]
  refine (Finset.abs_sum_le_sum_abs _ _).trans (Finset.sum_le_sum fun i _ =>
    (Finset.abs_sum_le_sum_abs _ _).trans (Finset.sum_le_sum fun j _ => ?_))
  rw [abs_mul]; exact mul_le_mul_of_nonneg_left (h j i) (abs_nonneg _)

structure aux_sym_4396 (M k : ℕ) (μ : AuxNs4330 r ℚ) (f : aux_sym_3628 (g + r) → ℂ) : Prop where
  aux_sym_5811 : matrixComplexDerivDef_19 f
  idx : ∀ T ∈ aux_sym_10858 g r, ∀ S : aux_sym_3628 r, S.IsSymm → f (T + aux_sym_161 g S) = aux_sym_6144 μ S * f T
  aux_sym_2926 : ∃ C : ℝ, 0 ≤ C ∧ ∀ T ∈ aux_sym_10858 g r, ‖f T‖ ≤ C * ‖aux_sym_9136 M (aux_sym_358 T)‖ ^ k * ‖aux_sym_6144 μ (aux_sym_9323 T)‖
variable {M k k' : ℕ} {μ μ' : AuxNs4330 r ℚ} {f f' : aux_sym_3628 (g + r) → ℂ} {Q Q' Q'' : Set (AuxNs4330 r ℚ)}
theorem aux_sym_4396.add (h : aux_sym_4396 M k μ f) (h' : aux_sym_4396 M k μ f') : aux_sym_4396 M k μ (f + f') := by
  obtain ⟨C, p, b⟩ := h.aux_sym_2926
  obtain ⟨C', p', b'⟩ := h'.aux_sym_2926
  refine ⟨h.aux_sym_5811.add h'.aux_sym_5811, fun T a S s => by simp only [Pi.add_apply, h.idx T a S s, h'.idx T a S s, mul_add],
    C + C', add_nonneg p p', fun T a => (norm_add_le _ _).trans ?_⟩
  rw [add_mul, add_mul]; exact add_le_add (b T a) (b' T a)
theorem aux_sym_4396.mul (h : aux_sym_4396 M k μ f) (h' : aux_sym_4396 M k' μ' f') : aux_sym_4396 M (k + k') (μ + μ') (f * f') := by
  obtain ⟨C, p, b⟩ := h.aux_sym_2926
  obtain ⟨C', p', b'⟩ := h'.aux_sym_2926
  refine ⟨h.aux_sym_5811.mul h'.aux_sym_5811, fun T a S s => by simp only [Pi.mul_apply, h.idx T a S s, h'.idx T a S s, aux_eq_lem_1420]; ring,
    C * C', mul_nonneg p p', fun T a => ?_⟩
  rw [Pi.mul_apply, norm_mul, aux_eq_lem_1420, norm_mul, pow_add]
  exact (mul_le_mul (b T a) (b' T a) (norm_nonneg _) (by positivity)).trans_eq (by ring)
theorem aux_sym_4396.const (c : ℂ) : aux_sym_4396 M 0 0 (fun _ : aux_sym_3628 (g + r) => c) :=
  ⟨differentiableOn_const _, by simp [aux_eq_lem_10267], ‖c‖, norm_nonneg _, by simp [aux_eq_lem_10267]⟩
theorem aux_sym_4396.aux_sym_62 : aux_sym_4396 M 0 0 (1 : aux_sym_3628 (g + r) → ℂ) := aux_sym_4396.const 1
theorem aux_sym_4396.aux_sym_256 : aux_sym_4396 M k μ (0 : aux_sym_3628 (g + r) → ℂ) := ⟨differentiableOn_const _, by simp, 0, le_rfl, by simp⟩
theorem aux_sym_4396.smul (c : ℂ) (h : aux_sym_4396 M k μ f) : aux_sym_4396 M k μ (c • f) := by
  have := (aux_sym_4396.const c).mul h
  rwa [zero_add, zero_add] at this
theorem aux_sym_4396.pow (h : aux_sym_4396 M k μ f) (n : ℕ) : aux_sym_4396 M (n * k) (n • μ) (f ^ n) := by
  induction n with
  | zero => simpa using aux_sym_4396.aux_sym_62
  | succ n ih => rw [pow_succ, succ_nsmul, Nat.succ_mul]; exact ih.mul h
theorem aux_sym_4396.aux_decl_100 {ι : Type} (s : Finset ι) {k : ι → ℕ} {μ : ι → AuxNs4330 r ℚ} {f : ι → aux_sym_3628 (g + r) → ℂ}
    (h : ∀ i, aux_sym_4396 M (k i) (μ i) (f i)) : aux_sym_4396 M (∑ i ∈ s, k i) (∑ i ∈ s, μ i) (∏ i ∈ s, f i) := by
  classical
  induction s using Finset.induction_on with
  | empty => simpa using aux_sym_4396.aux_sym_62
  | insert a s ha ih => simp only [Finset.sum_insert ha, Finset.prod_insert ha]; exact (h a).mul ih

def aux_sym_10315 (g M k : ℕ) (Q : Set (AuxNs4330 r ℚ)) : Submodule ℂ (aux_sym_3628 (g + r) → ℂ) := Submodule.span ℂ {f | ∃ μ ∈ Q, aux_sym_4396 M k μ f}
theorem aux_sym_4396.aux_sym_179 (h : aux_sym_4396 M k μ f) (m : μ ∈ Q) : f ∈ aux_sym_10315 g M k Q := Submodule.subset_span ⟨μ, m, h⟩
theorem mem_of_linear_map_complex_lem_2 (φ : (aux_sym_3628 (g + r) → ℂ) →ₗ[ℂ] aux_sym_3628 (g + r) → ℂ) (h : ∀ μ ∈ Q, ∀ f, aux_sym_4396 M k μ f → φ f ∈ aux_sym_10315 g M k' Q')
    (m : f ∈ aux_sym_10315 g M k Q) : φ f ∈ aux_sym_10315 g M k' Q' :=
  (Submodule.span_le (p := (aux_sym_10315 g M k' Q').comap φ)).2 (by rintro f ⟨μ, a, b⟩; exact h μ a f b) m
theorem aux_mem_lem_2324 (h : f ∈ aux_sym_10315 g M k Q) (h' : f' ∈ aux_sym_10315 g M k' Q') (q : ∀ a ∈ Q, ∀ b ∈ Q', a + b ∈ Q'') :
    f * f' ∈ aux_sym_10315 g M (k + k') Q'' :=
  mem_of_linear_map_complex_lem_2 (LinearMap.mulRight ℂ f') (fun μ a f b => mem_of_linear_map_complex_lem_2 (LinearMap.mulLeft ℂ f)
    (fun μ' a' _ b' => (b.mul b').aux_sym_179 (q μ a μ' a')) h') h
def AuxNs3239 (𝒬 : ℕ → Set (AuxNs4330 r ℚ)) : Prop := 0 ∈ 𝒬 0 ∧ ∀ i j, ∀ a ∈ 𝒬 i, ∀ b ∈ 𝒬 j, a + b ∈ 𝒬 (i + j)
theorem sum_prod_mem_of_complex_lem {𝒬 : ℕ → Set (AuxNs4330 r ℚ)} (q : AuxNs3239 𝒬) {ι : Type} (s : Finset ι) {k d : ι → ℕ} {f : ι → aux_sym_3628 (g + r) → ℂ}
    (h : ∀ i ∈ s, f i ∈ aux_sym_10315 g M (k i) (𝒬 (d i))) : ∏ i ∈ s, f i ∈ aux_sym_10315 g M (∑ i ∈ s, k i) (𝒬 (∑ i ∈ s, d i)) := by
  classical
  induction s using Finset.induction_on with
  | empty => simpa using aux_sym_4396.aux_sym_62.aux_sym_179 q.1
  | insert a s ha ih =>
    simp only [Finset.sum_insert ha, Finset.prod_insert ha]
    exact aux_mem_lem_2324 (h a (Finset.mem_insert_self _ _)) (ih fun i hi => h i (Finset.mem_insert_of_mem hi)) (q.2 _ _)
theorem aux_mem_lem_1417 {𝒬 : ℕ → Set (AuxNs4330 r ℚ)} (q : AuxNs3239 𝒬) {d : ℕ} (h : f ∈ aux_sym_10315 g M k (𝒬 d)) (n : ℕ) :
    f ^ n ∈ aux_sym_10315 g M (n * k) (𝒬 (n * d)) := by
  simpa using sum_prod_mem_of_complex_lem q (Finset.range n) (k := fun _ => k) (d := fun _ => d) (f := fun _ => f) fun _ _ => h
theorem eval_mem_of_mvpoly_complex_lem {𝒬 : ℕ → Set (AuxNs4330 r ℚ)} (q : AuxNs3239 𝒬) {κ : Type} [Fintype κ] {d n : ℕ} {x : aux_sym_3628 (g + r) → κ → ℂ}
    (h : ∀ i, (fun T => x T i) ∈ aux_sym_10315 g M k (𝒬 d)) {P : MvPolynomial κ ℂ} (hP : P.IsHomogeneous n) :
    (fun T => eval (x T) P) ∈ aux_sym_10315 g M (n * k) (𝒬 (n * d)) := by
  have : (fun T => eval (x T) P) = ∑ m ∈ P.support, P.coeff m • ∏ i, (fun T => x T i) ^ m i := by
    funext T; simp [eval_eq']
  rw [this]
  refine Submodule.sum_mem _ fun m hm => Submodule.smul_mem _ _ ?_
  have e : ∑ i, m i = n := by
    have := hP (mem_support_iff.1 hm)
    rw [Finsupp.weight_apply, Finsupp.sum_fintype _ _ (by simp)] at this
    simpa using this
  rw [← e, Finset.sum_mul, Finset.sum_mul]
  exact sum_prod_mem_of_complex_lem q _ fun i _ => aux_mem_lem_1417 q (h i) _
theorem complex_sum_eq_lem_11 (h : f ∈ aux_sym_10315 g M k Q) : ∃ c : AuxNs4330 r ℚ →₀ (aux_sym_3628 (g + r) → ℂ), (∀ μ, aux_sym_4396 M k μ (c μ)) ∧
    (∀ μ ∈ c.support, μ ∈ Q) ∧ f = ∑ μ ∈ c.support, c μ := by
  classical
  change ∃ c : AuxNs4330 r ℚ →₀ (aux_sym_3628 (g + r) → ℂ), _ ∧ _ ∧ f = c.sum fun _ u => u
  induction h using Submodule.span_induction with
  | mem f hf =>
    obtain ⟨μ, a, b⟩ := hf
    refine ⟨Finsupp.single μ f, fun ν => ?_, fun ν h => ?_, by simp⟩
    · rw [Finsupp.single_apply]; split_ifs with e
      exacts [e ▸ b, aux_sym_4396.aux_sym_256]
    · exact Finset.mem_singleton.1 (Finsupp.support_single_subset h) ▸ a
  | zero => exact ⟨0, fun _ => aux_sym_4396.aux_sym_256, by simp, by simp⟩
  | add _ _ _ _ a b =>
    obtain ⟨c, x, y, rfl⟩ := a
    obtain ⟨c', x', y', rfl⟩ := b
    exact ⟨c + c', fun μ => (x μ).add (x' μ), fun μ h => (Finset.mem_union.1 (Finsupp.support_add h)).elim (y μ) (y' μ),
      (Finsupp.sum_add_index' (fun _ => rfl) fun _ _ _ => rfl).symm⟩
  | smul t _ _ a =>
    obtain ⟨c, x, y, rfl⟩ := a
    exact ⟨t • c, fun μ => (x μ).smul t, fun μ h => y μ (Finsupp.support_smul h), by
      rw [Finsupp.sum_smul_index' fun _ => rfl, Finsupp.smul_sum]⟩

def aux_sym_4076 (μ : AuxNs4330 r ℚ) : Multiplicative (aux_sym_3628 r) →* ℂ where
  toFun S := aux_sym_6144 μ (S.toAdd + S.toAddᵀ)
  map_one' := by simp [aux_eq_lem_15726]
  map_mul' S S' := by rw [← aux_eq_lem_6301, toAdd_mul, transpose_add]; congr 1; abel
theorem aux_eq_lem_4235 (h : μ.IsSymm) (h' : μ'.IsSymm) (e : aux_sym_4076 μ = aux_sym_4076 μ') : μ = μ' := by
  ext i j
  have := congrArg norm (DFunLike.congr_fun e (Multiplicative.ofAdd (Matrix.single j i I)))
  have k : ∀ ν : AuxNs4330 r ℚ, ν.IsSymm → (aux_sym_4062 ν * (Matrix.single j i I + (Matrix.single j i I)ᵀ).map im).trace =
      2 * (ν i j : ℝ) := fun ν s => by
    have : (Matrix.single j i I + (Matrix.single j i I)ᵀ).map im = Matrix.single j i 1 + Matrix.single i j 1 := by
      ext a b; simp [Matrix.single_apply, apply_ite im, and_comm]
    rw [this, Matrix.mul_add, trace_add, trace_mul_single, trace_mul_single]
    simp [aux_sym_4062, s.apply i j, two_mul]
  change ‖aux_sym_6144 μ _‖ = ‖aux_sym_6144 μ' _‖ at this
  rw [trace_norm_eq_lem, trace_norm_eq_lem, Real.exp_eq_exp, toAdd_ofAdd, k μ h, k μ' h'] at this
  have p := Real.pi_pos
  exact_mod_cast (by nlinarith : (μ i j : ℝ) = μ' i j)

def AuxNs262 (Γ : Subgroup (aux_sym_5458 (g + r))) (k : ℕ) (f : aux_sym_3628 (g + r) → ℂ) : Prop :=
  ∀ γ ∈ Γ, ∀ T ∈ aux_sym_10858 g r, f (aux_sym_47 γ.1 T) = (den γ.1 T).det ^ k * f T
theorem split (H : AuxNs165) {Γ : Subgroup (aux_sym_5458 (g + r))} (hΓ : ∀ γ ∈ Γ, AuxNs3229 γ) (h : f ∈ aux_sym_10315 g M k' Q) (q : ∀ μ ∈ Q, μ.IsSymm)
    (i : AuxNs262 Γ k f) : ∃ (s : Finset (AuxNs4330 r ℚ)) (c : AuxNs4330 r ℚ → aux_sym_3628 (g + r) → ℂ),
      (∀ μ ∈ s, μ ∈ Q ∧ aux_sym_4396 M k' μ (c μ) ∧ AuxNs262 Γ k (c μ)) ∧ f = ∑ μ ∈ s, c μ := by
  obtain ⟨c, w, m, rfl⟩ := complex_sum_eq_lem_11 h
  refine ⟨_, c, fun μ hμ => ⟨m μ hμ, w μ, fun γ hγ T hT => sub_eq_zero.1 ?_⟩, rfl⟩
  have li := (linearIndependent_monoidHom (Multiplicative (aux_sym_3628 r)) ℂ).comp (fun ν : c.support => aux_sym_4076 ν.1)
    fun a b e => Subtype.ext (aux_eq_lem_4235 (q _ (m _ a.2)) (q _ (m _ b.2)) e)
  refine Fintype.linearIndependent_iff.1 li (fun ν => c ν (aux_sym_47 γ.1 T) - (den γ.1 T).det ^ k * c ν T)
    (funext fun S => ?_) ⟨μ, hμ⟩
  have aux_sym_4960 := isSymm_add_transpose_self S.toAdd
  obtain ⟨a, -, -, b⟩ := H.aux_sym_3150 hT aux_sym_4960
  have := i γ hγ _ a
  rw [(b γ (hΓ γ hγ)).1, (b γ (hΓ γ hγ)).2, ← sub_eq_zero, Finset.sum_apply, Finset.sum_apply, Finset.mul_sum,
    ← Finset.sum_sub_distrib, ← Finset.sum_coe_sort] at this
  rw [Finset.sum_apply, Pi.zero_apply, ← this]
  refine Finset.sum_congr rfl fun ν _ => ?_
  rw [(w ν).idx _ (H.aux_sym_7798 (hΓ γ hγ) hT) _ aux_sym_4960, (w ν).idx _ hT _ aux_sym_4960]
  change _ * aux_sym_6144 _ _ = _
  ring

def aux_sym_120 (k : ℕ) (γ : aux_sym_5458 (g + r)) : (aux_sym_3628 (g + r) → ℂ) →ₗ[ℂ] aux_sym_3628 (g + r) → ℂ where
  toFun f T := f (aux_sym_47 γ.1 T) / (den γ.1 T).det ^ k
  map_add' _ _ := funext fun _ => add_div _ _ _
  map_smul' _ _ := funext fun _ => mul_div_assoc _ _ _
theorem aux_sym_4396.aux_sym_120 (H : AuxNs165) {𝒯} (l : AuxNs5727 g M 𝒯) {γ : aux_sym_5458 (g + r)} (p : AuxNs3229 γ) (h : aux_sym_4396 M (2 * k) μ f) :
    aux_sym_4396 M (2 * k) μ (aux_sym_120 k γ f) := by
  obtain ⟨C, c0, b⟩ := h.aux_sym_2926
  refine ⟨((h.aux_sym_5811.comp (matrix_complex_of_det_lem_3 γ.1 fun T a => H.aux_sym_8781 p a) fun T a => H.aux_sym_7798 p a).mul
    (((det_complex_of_matrix_lem_6 (A := fun T => den γ.1 (Matrix.of T)) (matrix_complex_lem_9 _ _ _)).pow k).inv
      fun T a => pow_ne_zero _ (H.aux_sym_8781 p a))).congr fun T _ => div_eq_mul_inv _ _,
    fun T a S s => ?_, C, c0, fun T a => ?_⟩
  · change f _ / _ = _ * (f _ / _)
    rw [((H.aux_sym_3150 a s).2.2.2 γ p).1, ((H.aux_sym_3150 a s).2.2.2 γ p).2, h.idx _ (H.aux_sym_7798 p a) S s, mul_div_assoc]
  · have := b _ (H.aux_sym_7798 p a)
    rw [H.det_norm_eq_of_finset_lem_2 l p a, trace_norm_eq_lem, H.aux_lem_16850 p a, ← trace_norm_eq_lem] at this
    change ‖f _ / _‖ ≤ _
    rw [norm_div, norm_pow, div_le_iff₀ (pow_pos (norm_pos_iff.2 (H.aux_sym_8781 p a)) k)]
    exact this.trans_eq (by ring)

theorem aux_lem_1349 (H : AuxNs165) {𝒯} (l : AuxNs5727 g M 𝒯) {Γ Γ₁ : Subgroup (aux_sym_5458 (g + r))} (hΓ : ∀ γ ∈ Γ, AuxNs3229 γ)
    (aux_sym_4494 : ∃ G : Set (aux_sym_5458 (g + r)), G.Finite ∧ ∀ γ ∈ Γ, ∃ γ' ∈ G, γ' ∈ Γ ∧ γ'⁻¹ * γ ∈ Γ₁)
    {𝒬 : ℕ → Set (AuxNs4330 r ℚ)} (q : AuxNs3239 𝒬) {d : ℕ} (h : f ∈ aux_sym_10315 g M (2 * k) (𝒬 d)) (i : AuxNs262 Γ₁ k f) :
    ∃ n, ∃ F ∈ aux_sym_10315 g M (2 * (n * k)) (𝒬 (n * d)), AuxNs262 Γ (n * k) F ∧
      ∀ T ∈ aux_sym_10858 g r, F T = 0 ↔ ∃ γ ∈ Γ, f (aux_sym_47 γ.1 T) = 0 := by
  obtain ⟨G, aux_sym_6904, aux_sym_4494⟩ := aux_sym_4494
  have : Finite (Γ ⧸ Γ₁.subgroupOf Γ) := Set.finite_univ_iff.1
    (((aux_sym_6904.preimage Subtype.val_injective.injOn).image QuotientGroup.mk).subset fun x _ => by
      obtain ⟨γ, rfl⟩ := QuotientGroup.mk_surjective x
      obtain ⟨γ', a, b, c⟩ := aux_sym_4494 γ γ.2
      exact ⟨⟨γ', b⟩, a, QuotientGroup.eq.2 c⟩)
  have := Fintype.ofFinite (Γ ⧸ Γ₁.subgroupOf Γ)
  have aux_sym_5336 : ∀ γ ∈ Γ, ∀ δ ∈ Γ, ∀ T ∈ aux_sym_10858 g r, aux_sym_120 k δ f (aux_sym_47 γ.1 T) = (den γ.1 T).det ^ k * aux_sym_120 k (δ * γ) f T :=
    fun γ a δ b T t => by
      change f _ / _ = _ * (f _ / _)
      have := H.aux_sym_8781 (hΓ γ a) t
      rw [H.aux_lem_31527 (hΓ γ a) (hΓ δ b) t, H.det_eq_lem (hΓ γ a) (hΓ δ b) t, mul_pow]; field_simp
  have aux_sym_5555 : ∀ γ : Γ, ∀ T ∈ aux_sym_10858 g r,
      aux_sym_120 k ((QuotientGroup.mk γ : Γ ⧸ Γ₁.subgroupOf Γ).out : Γ).1⁻¹ f T = aux_sym_120 k γ.1⁻¹ f T := fun γ T t => by
    obtain ⟨η, e⟩ := QuotientGroup.mk_out_eq_mul (Γ₁.subgroupOf Γ) γ
    have a := hΓ _ (Γ.inv_mem γ.2)
    have b := hΓ _ (Γ.inv_mem η.1.2)
    have := H.aux_sym_8781 b (H.aux_sym_7798 a t)
    rw [e, Subgroup.coe_mul, _root_.mul_inv_rev]
    change f _ / _ = f _ / _
    rw [H.aux_lem_31527 a b t, H.det_eq_lem a b t, i η.1.1⁻¹ (Γ₁.inv_mem η.2) _ (H.aux_sym_7798 a t), mul_pow, mul_div_mul_left _ _ (pow_ne_zero k this)]
  refine ⟨Fintype.card (Γ ⧸ Γ₁.subgroupOf Γ), ∏ x : Γ ⧸ Γ₁.subgroupOf Γ, aux_sym_120 k (x.out : Γ).1⁻¹ f, ?_, fun γ a T t => ?_,
    fun T t => ?_⟩
  · have := sum_prod_mem_of_complex_lem q Finset.univ (k := fun _ => 2 * k) (d := fun _ => d) fun (x : Γ ⧸ Γ₁.subgroupOf Γ) _ =>
      mem_of_linear_map_complex_lem_2 (aux_sym_120 k (x.out : Γ).1⁻¹) (fun μ a f b => (b.aux_sym_120 H l (hΓ _ (Γ.inv_mem x.out.2))).aux_sym_179 a) h
    simpa only [Finset.sum_const, Finset.card_univ, smul_eq_mul, mul_left_comm] using this
  · rw [Finset.prod_apply, Finset.prod_apply, ← Equiv.prod_comp (MulAction.toPerm (⟨γ, a⟩⁻¹ : Γ)) fun x => aux_sym_120 k _ f T,
      mul_comm _ k, pow_mul, ← Finset.card_univ, ← Finset.prod_const, ← Finset.prod_mul_distrib]
    refine Finset.prod_congr rfl fun x _ => ?_
    rw [aux_sym_5336 γ a _ (Γ.inv_mem x.out.2) T t, MulAction.toPerm_apply, ← MulAction.Quotient.mk_smul_out, aux_sym_5555 _ T t]
    simp
  · rw [Finset.prod_apply, Finset.prod_eq_zero_iff]
    have z : ∀ γ ∈ Γ, aux_sym_120 k γ f T = 0 ↔ f (aux_sym_47 γ.1 T) = 0 := fun γ a =>
      div_eq_zero_iff.trans (or_iff_left (pow_ne_zero _ (H.aux_sym_8781 (hΓ γ a) t)))
    exact ⟨fun ⟨x, _, e⟩ => ⟨_, Γ.inv_mem x.out.2, (z _ (Γ.inv_mem x.out.2)).1 e⟩, fun ⟨γ, a, e⟩ =>
      ⟨QuotientGroup.mk ⟨γ⁻¹, Γ.inv_mem a⟩, Finset.mem_univ _, by rw [aux_sym_5555 _ T t, inv_inv]; exact (z γ a).2 e⟩⟩

end aux_sym_2832.aux_sym_220
