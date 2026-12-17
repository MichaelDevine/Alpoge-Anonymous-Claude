import Proofs.MvPolynomial.MvpolyMatrixDetEq63

set_option autoImplicit false

noncomputable section
namespace aux_sym_2832.aux_sym_7877
open Matrix Complex aux_sym_9078 MvPolynomial aux_sym_2832.aux_sym_220
attribute [local instance] LieRing.ofAssociativeRing LieAlgebra.ofAssociativeAlgebra
variable {g n M k m : ℕ} {c : ℝ} {𝒯 : Finset (Finset (aux_sym_6119 g M))}

theorem of_subgroup_complex_lem_21 {Γ : Subgroup (aux_sym_5458 g)} {f f' : aux_sym_3628 g → (Fin g → ℂ) → ℂ} (h : MatrixDetSubgroupStruct Γ k m f) (h' : MatrixDetSubgroupStruct Γ k m f') :
    MatrixDetSubgroupStruct Γ k m (f + f') := by
  refine ⟨h.holo.add h'.holo, fun γ a τ b z => ?_, fun τ b z x y => ?_, fun γ c c0 => ?_⟩
  · simp only [Pi.add_apply, h.inv γ a τ b, h'.inv γ a τ b, mul_add]
  · show f τ _ + f' τ _ = _ * (f τ z + f' τ z)
    rw [h.aux_sym_3447 τ b, h'.aux_sym_3447 τ b, mul_add]
  · obtain ⟨C, hC⟩ := h.bdd γ c c0
    obtain ⟨C', hC'⟩ := h'.bdd γ c c0
    refine ⟨C + C', fun τ a b z => (norm_add_le _ _).trans ?_⟩
    rw [add_mul, add_mul]
    exact add_le_add (hC τ a b z) (hC' τ a b z)

theorem sum_mem_of_subgroup_complex_lem_2 {Γ : Subgroup (aux_sym_5458 g)} {ι : Type} (s : Finset ι) {f : ι → aux_sym_3628 g → (Fin g → ℂ) → ℂ}
    (h : ∀ i ∈ s, MatrixDetSubgroupStruct Γ k m (f i)) : MatrixDetSubgroupStruct Γ k m (∑ i ∈ s, f i) :=
  Finset.sum_induction _ _ (fun _ _ => of_subgroup_complex_lem_21)
    ⟨differentiableOn_const 0, by simp, by simp, fun _ _ _ => ⟨0, by simp⟩⟩ h

theorem eq_of_complex_lem_878 (μ : AuxNs4330 (n + 1) ℚ) (t : ℂ) : aux_sym_6144 μ (t • single 0 0 1) = aux_sym_2758 (μ 0 0 * t) := by
  rw [aux_sym_6144, Matrix.mul_smul, trace_smul, trace_mul_single]
  simp [mul_comm]

theorem aux_sym_1385 : aux_sym_6360 (1 : Fin n → ℂ) = 0 := by
  ext i j
  refine Fin.cases ?_ (fun i => ?_) i <;> simp [aux_sym_6360, diagonal_apply]

theorem aux_eq_lem_15575 (p : complexDef_126 g n) : aux_sym_178 p = aux_sym_178 (p.1, p.2.1, 1) + aux_sym_161 g (aux_sym_6360 p.2.2) := by
  ext i j
  obtain ⟨i, rfl⟩ := finSumFinEquiv.surjective i
  obtain ⟨j, rfl⟩ := finSumFinEquiv.surjective j
  simp only [aux_sym_178, aux_sym_161, aux_sym_1385, Matrix.add_apply, reindex_apply, submatrix_apply, Equiv.symm_apply_apply]
  rcases i with i | i <;> rcases j with j | j <;> simp

theorem prod_eq_of_complex_lem_20 (μ : AuxNs4330 (n + 1) ℚ) (α : Fin n → ℕ) (h : ∀ j, μ j.succ j.succ = α j / 2) {y : Fin n → ℂ}
    (hy : ∀ j, y j ≠ 0) : aux_sym_6144 μ (aux_sym_6360 y) = ∏ j, y j ^ α j := by
  have : (Real.pi : ℂ) ≠ 0 := ofReal_ne_zero.2 Real.pi_ne_zero
  simp only [aux_sym_6144, aux_sym_6360, trace, diag_apply, mul_diagonal, Fin.sum_univ_succ, Fin.cons_zero, Fin.cons_succ, mul_zero,
    zero_add, Matrix.map_apply, h, aux_sym_2758, Finset.mul_sum, exp_sum]
  refine Finset.prod_congr rfl fun j _ => ?_
  conv_rhs => rw [← exp_log (hy j), ← exp_nat_mul]
  congr 1
  push_cast
  field_simp

theorem complex_lem_361 (H : AuxNs165) {γ : aux_sym_5458 (g + (n + 1))} {γ₀ : aux_sym_5458 g} {l : aux_sym_6975 g → ℤ} {κ} (d : AuxNs998 γ γ₀ (aux_sym_3836 n l) κ) {τ : aux_sym_3628 g}
    (hτ : τ ∈ aux_sym_5808 g) (v : aux_sym_6975 g → ℝ) {s : aux_sym_3628 (n + 1)} (hs : s.IsSymm) : aux_sym_47 γ.1 (aux_sym_283 τ (aux_sym_3836 n v) s) =
      aux_sym_283 (aux_sym_47 γ₀.1 τ) (aux_sym_3836 n (toR (aux_sym_345 γ₀.1) *ᵥ v + fun i => (l i : ℝ))) (s + aux_sym_267 (aux_sym_4062 κ) +
        (-(aux_sym_165 (fun i => (l i : ℝ)) (toR (aux_sym_345 γ₀.1) *ᵥ v) : ℂ)) • single 0 0 1) := by
  have e : aux_sym_4062 (aux_sym_6010 (aux_sym_3836 n l)) = aux_sym_3836 n fun i => (l i : ℝ) := by
    rw [aux_sym_6010, aux_sym_4062, aux_eq_lem_9478 _ Int.cast_zero, aux_eq_lem_9478 _ Rat.cast_zero]
    simp
  rw [H.aux_lem_22877 hτ _ hs d, aux_sym_76, e, eq_of_matrix_lem_222, aux_eq_lem_14184, aux_sym_6869, Matrix.mul_assoc, Matrix.mul_assoc, eq_of_matrix_lem_222 (J _ _), eq_of_matrix_lem_222 (J _ _),
    aux_eq_lem_5497, aux_eq_lem_5497, add_assoc]
  congr 2
  have := aux_sym_524 (fun i => (l i : ℝ)) (toR (aux_sym_345 γ₀.1) *ᵥ v)
  rw [aux_sym_165] at this
  rw [this, aux_sym_165]
  ext i j
  simp only [aux_sym_267, Matrix.map_apply, Matrix.add_apply, Matrix.smul_apply, Matrix.sub_apply, Matrix.single_apply]
  split_ifs <;> simp
  ring

theorem aux_lem_32401 (H : AuxNs165) (aux_sym_5344 : matrixNormDef) (aux_sym_2324 : matrixSubgroupComplexDef_3) (l : AuxNs5727 g M 𝒯) {Γ : Subgroup (aux_sym_5458 g)} {aux_sym_5986 : Subgroup (aux_sym_5458 (g + (n + 1)))}
    (ex : ∀ γ₀ ∈ Γ, ∀ x : aux_sym_6975 g → ℤ, ∃ γ ∈ aux_sym_5986, AuxNs998 γ γ₀ (aux_sym_3836 n x) 0) {μ : AuxNs4330 (n + 1) ℚ} {u : aux_sym_3628 (g + (n + 1)) → ℂ}
    (h : aux_sym_4396 M (2 * k) μ u) (i : AuxNs262 aux_sym_5986 k u) (hm : μ 0 0 = m) : MatrixDetSubgroupStruct Γ k m fun τ z => u (aux_sym_178 (τ, z, 1)) := by
  have h_step_18719 : ∀ τ ∈ aux_sym_5808 g, ∀ (v : aux_sym_6975 g → ℝ) (t : ℂ),
      u (aux_sym_283 τ (aux_sym_3836 n v) (0 + t • single 0 0 1)) = aux_sym_2758 (m * t) * u (aux_sym_283 τ (aux_sym_3836 n v) 0) := fun τ a v t => by
    rw [H.aux_eq_lem_15556 a _ isSymm_zero, h.idx _ (H.aux_sym_208 a _ isSymm_zero) _ (of_complex_lem_280 t), eq_of_complex_lem_878, hm, Rat.cast_natCast]
  have e0 : aux_sym_2758 0 = 1 := by simp [aux_sym_2758]
  have aux_sym_7117 : ∀ τ ∈ aux_sym_5808 g, ∀ v, aux_sym_10603 m (fun τ z => u (aux_sym_178 (τ, z, 1))) τ v = u (aux_sym_283 τ (aux_sym_3836 n v) 0) := fun τ a v => by
    rw [aux_sym_10603, eq_of_complex_lem_151, aux_sym_1385, h_step_18719 τ a, mul_right_comm, ← aux_eq_lem_4171, add_neg_cancel, e0, one_mul]
  have law : ∀ γ₀ ∈ Γ, ∀ (x : aux_sym_6975 g → ℤ), ∀ τ ∈ aux_sym_5808 g, ∀ v,
      u (aux_sym_283 (aux_sym_47 γ₀.1 τ) (aux_sym_3836 n (toR (aux_sym_345 γ₀.1) *ᵥ v + fun i => (x i : ℝ))) 0) =
        aux_sym_2758 (m * (aux_sym_165 (fun i => (x i : ℝ)) (toR (aux_sym_345 γ₀.1) *ᵥ v) : ℝ)) * ((den γ₀.1 τ).det ^ k * u (aux_sym_283 τ (aux_sym_3836 n v) 0)) := by
    intro γ₀ a x τ b v
    obtain ⟨γ, p, d⟩ := ex γ₀ a x
    have := i γ p _ (H.aux_sym_208 b (aux_sym_3836 n v) isSymm_zero)
    rw [H.aux_lem_137 d, H.aux_eq_lem_6941 b _ isSymm_zero, complex_lem_361 H d b v isSymm_zero,
      show (0 : aux_sym_3628 (n + 1)) + aux_sym_267 (aux_sym_4062 (0 : AuxNs4330 (n + 1) ℚ)) = 0 by ext; simp [aux_sym_267, aux_sym_4062],
      h_step_18719 _ (aux_sym_918.aux_sym_9938 H.aux_sym_1247 γ₀ b)] at this
    rw [← this, ← mul_assoc, ← aux_eq_lem_4171, mul_neg, add_neg_cancel, e0, one_mul]
  refine ((aux_sym_2324 g).2 Γ k m _).2 ⟨h.aux_sym_5811.comp (f := fun (p : (Fin g → Fin g → ℂ) × (Fin g → ℂ)) i j =>
    aux_sym_178 (Matrix.of p.1, p.2, (1 : Fin n → ℂ)) i j) (Differentiable.differentiableOn (differentiable_pi.2 fun i =>
      differentiable_pi.2 fun j => ?_)) fun p a => (aux_lem_31915 H aux_sym_2324 (p := (Matrix.of p.1, p.2, 1))
        ⟨a, fun _ => one_ne_zero⟩).1, fun γ a τ b v => ?_, fun τ b v x => ?_, fun γ c c0 => ?_⟩
  · obtain ⟨i, rfl⟩ := finSumFinEquiv.surjective i
    obtain ⟨j, rfl⟩ := finSumFinEquiv.surjective j
    have aux_sym_7769 : ∀ a b, Differentiable ℂ fun p : (Fin g → Fin g → ℂ) × (Fin g → ℂ) => aux_sym_3836 n p.2 a b := fun a b => by
      refine Fin.cases ?_ (fun b => ?_) b
      · show Differentiable ℂ fun p : (Fin g → Fin g → ℂ) × (Fin g → ℂ) => p.2 a
        fun_prop
      · exact differentiable_const (0 : ℂ)
    simp only [aux_sym_178, reindex_apply, submatrix_apply, Equiv.symm_apply_apply]
    rcases i with i | i <;> rcases j with j | j
    · show Differentiable ℂ fun p : (Fin g → Fin g → ℂ) × (Fin g → ℂ) => p.1 i j
      fun_prop
    · exact aux_sym_7769 i j
    · exact aux_sym_7769 j i
    · exact differentiable_const (aux_sym_6360 1 i j)
  · have := law γ a 0 τ b v
    rw [show (fun i => (((0 : aux_sym_6975 g → ℤ) i : ℤ) : ℝ)) = 0 by funext i; simp, add_zero, aux_sym_165, zero_dotProduct, ofReal_zero,
      mul_zero, e0, one_mul] at this
    rw [aux_sym_7117 _ (aux_sym_918.aux_sym_9938 H.aux_sym_1247 γ b), aux_sym_7117 τ b, this]
  · have := law 1 Γ.one_mem x τ b v
    have d1 : den (1 : aux_sym_5458 g).1 τ = 1 := by
      ext i j
      simp [den, toBlocks₂₁, toBlocks₂₂, Matrix.mul_apply, one_apply]
    rw [aux_sym_918.aux_sym_324 H.aux_sym_1247, show toR (aux_sym_345 (1 : aux_sym_5458 g).1) = 1 by ext i j; simp [toR, aux_sym_345, one_apply, apply_ite], one_mulVec, d1,
      det_one, one_pow, one_mul] at this
    rw [aux_sym_7117 τ b, aux_sym_7117 τ b, this, aux_sym_165]
  · obtain ⟨C, C0, b⟩ := h.aux_sym_2926
    choose D hD using fun x : aux_sym_6119 g M => aux_sym_5344 g (fun i => ((x i : ℕ) : ℚ) / M) c c0
    obtain ⟨γ', d⟩ := H.aux_sym_8502 γ (0 : aux_sym_8656 g (n + 1) ℤ) isSymm_zero fun i j => ⟨0, by simp [aux_sym_6010]⟩
    refine ⟨C * ‖D‖ ^ (2 * k), fun τ t aux_sym_6886 v => ?_⟩
    have a := aux_sym_918.aux_sym_9938 H.aux_sym_1247 γ t
    have t0 := H.aux_sym_208 t (0 : aux_sym_8656 g (n + 1) ℝ) isSymm_zero
    have n0 := H.det_norm_eq_of_finset_lem_2 l d.aux_sym_5410 t0 k
    rw [H.aux_eq_lem_10667 d t0, H.aux_lem_137 d, H.aux_eq_lem_6941 t _ isSymm_zero] at n0
    have n1 : ‖aux_sym_9136 M τ‖ ≤ ‖D‖ := (pi_norm_le_iff_of_nonneg (norm_nonneg _)).2 fun x =>
      (hD x _ t aux_sym_6886).trans ((le_abs_self _).trans (norm_le_pi_norm D x))
    rw [aux_sym_7117 _ a]
    refine (b _ (H.aux_sym_208 a _ isSymm_zero)).trans ?_
    rw [H.aux_eq_lem_5798 a _ isSymm_zero, H.aux_eq_lem_6941 a _ isSymm_zero, aux_eq_lem_15726, norm_one, mul_one, n0, mul_comm (‖_‖ ^ k),
      ← mul_assoc]
    gcongr

def aux_sym_3956 (n d : ℕ) : Set (AuxNs4330 (n + 1) ℚ) := {μ | μ.IsSymm ∧ μ 0 0 = d / 2 ∧ ∀ j : Fin n, ∃ a : ℕ, μ j.succ j.succ = a / 2}

theorem aux_lem_20537 : AuxNs3239 (aux_sym_3956 n) := by
  refine ⟨⟨isSymm_zero, by simp, fun _ => ⟨0, by simp⟩⟩, fun i j a x b y => ⟨x.1.add y.1, ?_, fun l => ?_⟩⟩
  · rw [Matrix.add_apply, x.2.1, y.2.1, Nat.cast_add, add_div]
  · obtain ⟨p, hp⟩ := x.2.2 l
    obtain ⟨q, hq⟩ := y.2.2 l
    exact ⟨p + q, by rw [Matrix.add_apply, hp, hq, Nat.cast_add, add_div]⟩

theorem complex_eq_lem_594 (H : AuxNs165) (aux_sym_8407 : aux_sym_10729) (G : aux_sym_8606 g M c 𝒯) (aux_sym_9404 : DetComplexDerivStruct g (n + 1) M 𝒯) (D : AuxNs462 g (n + 1) M (aux_sym_1326 n)) :
    ∃ d₀ m₀ : ℕ, (∀ i, (fun T => D.θ T i) ∈ aux_sym_10315 g M d₀ (aux_sym_3956 n m₀)) ∧
      ∀ (s : ℂ) x, aux_sym_176 D.α (s • x) = s ^ d₀ • aux_sym_176 D.α x := by
  have : ∀ (o : aux_sym_6554 (n + 1)) i, ∃ a : ℕ, aux_sym_317 o i * aux_sym_317 o i = a := fun o i => by
    rcases o with _ | p
    · exact ⟨0, by simp [aux_sym_317]⟩
    · simp only [aux_sym_317, Option.elim]
      split_ifs
      exacts [⟨1, by simp⟩, ⟨0, by simp⟩]
  choose aux_sym_8261 h_step_48919 using this
  obtain ⟨d₀, m₀, h⟩ : ∃ d₀ m₀ : ℕ, ∀ i, ∑ x ∈ (D.α i).support, D.α i x = d₀ ∧
      ∑ x ∈ (D.α i).support, D.α i x * aux_sym_8261 x.1 0 = m₀ := by
    rcases isEmpty_or_nonempty (Fin D.n) with e | ⟨⟨i₀⟩⟩
    · exact ⟨0, 0, fun i => e.elim i⟩
    refine ⟨_, _, fun i => ⟨(D.hom i i₀).1, Nat.cast_injective (R := ℚ) (a₂ := ∑ x ∈ (D.α i₀).support,
      D.α i₀ x * aux_sym_8261 x.1 0) ?_⟩⟩
    have := (D.hom i i₀).2 _ (Submodule.mem_span_singleton_self _)
    have e : ∀ y : Fin (n + 1) → ℚ, y ⬝ᵥ (single 0 0 1 : AuxNs4330 (n + 1) ℚ) *ᵥ y = y 0 * y 0 := fun y => by
      simp [dotProduct, mulVec, Matrix.single_apply, ite_and]
    simpa only [Finsupp.sum, e, h_step_48919, Nat.cast_sum, Nat.cast_mul] using this
  refine ⟨d₀, m₀, fun i => ?_, fun s x => funext fun i => ?_⟩
  · have := sum_prod_mem_of_complex_lem aux_lem_20537 (D.α i).support fun x _ => aux_mem_lem_1417 aux_lem_20537 ((aux_lem_5727 H aux_sym_8407 G aux_sym_9404 x).aux_sym_179 (Q := aux_sym_3956 n (aux_sym_8261 x.1 0))
      ⟨Matrix.IsSymm.ext fun a b => by simp [aux_sym_220.aux_sym_255, mul_comm], by simp [aux_sym_220.aux_sym_255, h_step_48919], fun j => ⟨aux_sym_8261 x.1 j.succ, by
        simp [aux_sym_220.aux_sym_255, h_step_48919]⟩⟩) (D.α i x)
    simp only [mul_one, (h i).1, (h i).2] at this
    convert this using 1
    funext T
    simp [AuxNs462.θ, aux_sym_176, Finsupp.prod]
  · simp only [aux_sym_176, Finsupp.prod, Pi.smul_apply, smul_eq_mul, mul_pow, Finset.prod_mul_distrib,
      Finset.prod_pow_eq_pow_sum, (h i).1]

theorem iff_of_subgroup_complex_lem_4 (H : AuxNs165) (st : mvpolySubgroupComplexDef_13) (aux_sym_5344 : matrixNormDef) (aux_sym_8407 : aux_sym_10729) (aux_sym_2324 : matrixSubgroupComplexDef_3) (G : aux_sym_8606 g M c 𝒯) (aux_sym_9404 : DetComplexDerivStruct g (n + 1) M 𝒯)
    (D : AuxNs462 g (n + 1) M (aux_sym_1326 n)) {Γ : Subgroup (aux_sym_5458 g)} {aux_sym_5986 : Subgroup (aux_sym_5458 (g + (n + 1)))} (hP : ∀ γ ∈ aux_sym_5986, AuxNs3229 γ)
    (ex : ∀ γ₀ ∈ Γ, ∀ x : aux_sym_6975 g → ℤ, ∃ γ ∈ aux_sym_5986, AuxNs998 γ γ₀ (aux_sym_3836 n x) 0) {h : aux_sym_3628 (g + (n + 1)) → ℂ} (hh : h ∈ F.aux_sym_4243 D.θ) :
    ∃ f ∈ subgroupComplexFinsetDef Γ n, ∀ p ∈ aux_decl g n, f p = 0 ↔ ∃ γ ∈ aux_sym_5986, h (aux_sym_47 γ.1 (aux_sym_178 p)) = 0 := by
  classical
  obtain ⟨k, P, hom, -, rfl⟩ := hh
  obtain ⟨d₀, m₀, t1, t2⟩ := complex_eq_lem_594 H aux_sym_8407 G aux_sym_9404 D
  obtain ⟨e, e0, aux_sym_6602⟩ := wt H st G.aux_sym_5190 (θ := co (r := n + 1) M) fun T t x => aux_eq_lem_8891 aux_sym_8407 t x
  obtain ⟨S, hS⟩ := aux_sym_9404.fin
  have w := aux_mem_lem_1417 aux_lem_20537 (eval_mem_of_mvpoly_complex_lem aux_lem_20537 t1 hom) (2 * e)
  rw [mul_assoc] at w
  obtain ⟨j, Φ, a, b, d⟩ := aux_lem_1349 H G.aux_sym_5190 hP (Γ₁ := aux_sym_5353 g (n + 1) M) (mem_of_subgroup_lem_27 S.finite_toSet fun γ m =>
    ((hS γ (hP γ m)).2).imp fun _ x => ⟨x.1, x.2.2⟩) aux_lem_20537 w fun γ m T t => by
      obtain ⟨m1, aux_sym_1112⟩ := (aux_sym_9404.mem γ).1 m
      obtain ⟨s, -, hs⟩ := aux_sym_1112 T t
      have : eval (s ^ d₀ • aux_sym_176 D.α (co M T)) P = (s ^ d₀) ^ k * eval (aux_sym_176 D.α (co M T)) P :=
        aux_sym_918.of_mvpoly_lem_378 hom (RingHom.id ℂ) (s ^ d₀) _
      change eval (aux_sym_176 _ _) P ^ _ = _ * eval (aux_sym_176 _ _) P ^ _
      rw [pow_mul _ e, ← aux_sym_6602 γ m1 aux_sym_1112 T t s hs, hs, t2, this]
      ring
  obtain ⟨s, u, x, rfl⟩ := split H hP a (fun μ h => h.1) b
  have : ∀ μ : AuxNs4330 (n + 1) ℚ, ∃ α : Fin n → ℕ, μ ∈ s → ∀ j, μ j.succ j.succ = α j / 2 := fun μ => by
    by_cases m : μ ∈ s
    · choose α hα using (x μ m).1.2.2
      exact ⟨α, fun _ => hα⟩
    · exact ⟨0, fun k => absurd k m⟩
  choose α hα using this
  refine ⟨_, ⟨_, j * (e * (k * m₀)), s.image α, fun a => ∑ μ ∈ s.filter fun μ => α μ = a, fun τ z => u μ (aux_sym_178 (τ, z, 1)),
    fun a _ => sum_mem_of_subgroup_complex_lem_2 _ fun μ m => aux_lem_32401 H aux_sym_5344 aux_sym_2324 G.aux_sym_5190 ex (x μ (Finset.mem_filter.1 m).1).2.1
      (x μ (Finset.mem_filter.1 m).1).2.2 (by
        rw [(x μ (Finset.mem_filter.1 m).1).1.2.1]
        push_cast
        ring), rfl⟩, fun p hp => Iff.trans (Eq.congr_left ?_) ((d _ (aux_lem_31915 H aux_sym_2324 hp).1).trans (by simp [e0.ne']))⟩
  rw [Finset.sum_apply, ← Finset.sum_fiberwise_of_maps_to fun μ m => Finset.mem_image_of_mem α m]
  refine Finset.sum_congr rfl fun a _ => ?_
  simp only [Finset.sum_apply, Finset.sum_mul]
  refine Finset.sum_congr rfl fun μ m => ?_
  obtain ⟨m1, rfl⟩ := Finset.mem_filter.1 m
  rw [aux_eq_lem_15575 p, (x μ m1).2.1.idx _ (aux_lem_31915 H aux_sym_2324 (p := (p.1, p.2.1, 1)) ⟨hp.1, fun _ => one_ne_zero⟩).1 (aux_sym_6360 p.2.2)
    (isSymm_diagonal _), prod_eq_of_complex_lem_20 μ _ (hα μ m1) hp.2, mul_comm]

end aux_sym_2832.aux_sym_7877
