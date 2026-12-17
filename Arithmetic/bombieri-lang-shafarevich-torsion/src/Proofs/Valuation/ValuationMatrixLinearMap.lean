import Proofs.NumberField.NumberFieldMatrixComplexEq

namespace AuxNs4304

open AuxNs2092.K AuxNs2092.K.aux_sym_6445 Matrix

theorem of_complex_sum_lem_4 {ι α : Type} [Finite ι] [Fintype α] {y : ι → ℂ}
    (h : ∀ i, ∃ (c : α → ℂ) (r : α → ι), (∀ a, IsAlgebraic ℚ (c a)) ∧ y i ^ 4 = ∑ a, c a * y (r a)) (i : ι) :
    IsAlgebraic ℚ (y i) := by
  by_contra hi
  obtain ⟨W, hW, hy⟩ := Subring.exists_le_valuationSubring_of_isIntegrallyClosedIn
    (R := (integralClosure ℚ ℂ).toSubring) (x := y i) fun h => hi (IsIntegral.isAlgebraic h)
  have := Nonempty.intro i
  obtain ⟨j, hj⟩ := Finite.exists_max fun j => W.valuation (y j)
  have lt : 1 < W.valuation (y j) := (not_le.1 (mt (W.valuation_le_one_iff _).1 hy)).trans_le (hj i)
  obtain ⟨c, r, hc, e⟩ := h j
  have le : W.valuation (y j ^ 4) ≤ W.valuation (y j) := by
    rw [e]
    refine Valuation.map_sum_le _ fun a _ => ?_
    rw [map_mul]
    exact (mul_le_of_le_one_left' ((W.valuation_le_one_iff _).2 (hW (hc a).isIntegral))).trans (hj _)
  rw [map_pow] at le
  exact le.not_gt (by simpa using pow_lt_pow_right₀ lt (show 1 < 4 by norm_num))

variable {ν : Type} [Fintype ν] [DecidableEq ν] {Ω : Matrix ν ν ℂ}

theorem complex_card_eq_lem_3 (h : aux_sym_4990 Ω) : ∃ c : aux_sym_6119 ν 2 → ℂ,
    (∀ x, Fintype.card (aux_sym_6119 ν 2) * aux_sym_4578 Ω ((1 / 2 : ℝ) • x) ^ 4 = ∑ b, c b * aux_sym_296 2 Ω x b) ∧
      ∀ b, c b * aux_sym_4578 Ω (aux_sym_283 b) = ∑ d : aux_sym_6119 ν 2,
        ex (-2 * sym (aux_sym_283 b) (aux_sym_5846 (up d))) * (ex ((up d).1 ⬝ᵥ (up d).2 : ℤ) * aux_sym_4578 Ω (aux_sym_283 d) ^ 4) := by
  have aux_sym_5811 : aux_sym_8435 Ω 1 fun x => aux_sym_4578 Ω ((1 / 2 : ℝ) • x) ^ 4 := by
    simpa only [add_zero, pow_succ, pow_zero, one_mul] using aux_lem_19747 h (a := 0) (b := 0) (c := 0) (d := 0) (by simp)
  choose c hc using aux_sym_5281 (m := 2) h even_two aux_sym_5811 fun l => funext fun x => by
    rw [aux_sym_79, smul_add, smul_smul, Nat.cast_ofNat, one_div_mul_cancel two_ne_zero, one_smul, complex_eq_lem_355 h, ← aux_lem_5761,
      ← aux_lem_32162, mul_pow, ← mul_assoc, ← zpow_natCast (ex _), ← eq_of_complex_lem_414, ← aux_lem_32162,
      eq_of_complex_lem_13 (t := 0) (2 * (l.1 ⬝ᵥ l.2)), aux_eq_lem_5043, one_mul]
    rw [aux_eq_lem_6377, aux_eq_lem_9227]
    push_cast
    ring
  refine ⟨c, fun x => ?_, fun b => ?_⟩
  · exact (congrFun (complex_card_eq_lem_9 (m := 2) (F := fun x => aux_sym_4578 Ω ((1 / 2 : ℝ) • x) ^ 4)) x).symm.trans
      ((Finset.sum_apply _ _ _).trans (Finset.sum_congr rfl fun b _ => aux_eq_lem_13289 h x b ▸ congrFun (hc b) x))
  · simpa [P, S, aux_sym_79, aux_eq_zero_lem_719, aux_eq_lem_5043, aux_sym_10726] using (congrFun (hc b) 0).symm

theorem of_complex_lem_420 (h : aux_sym_4990 Ω) {κ : ℂ} (aux_sym_6518 : κ ≠ 0) (alg : ∀ d : aux_sym_6119 ν 2, IsAlgebraic ℚ (aux_sym_4578 Ω (aux_sym_283 d) / κ))
    (odd : ∀ b : aux_sym_6119 ν 2, aux_sym_4578 Ω (aux_sym_283 b) = 0 → ∀ x, aux_sym_296 2 Ω (-x) b = -aux_sym_296 2 Ω x b) {M : ℕ} (M₀ : M ≠ 0) (hM : 2 ∣ M)
    (r : aux_sym_6119 ν M) : IsAlgebraic ℚ (aux_sym_1156 M Ω r / κ) := by
  obtain ⟨c, hc, hc'⟩ := complex_card_eq_lem_3 h
  have card : (Fintype.card (aux_sym_6119 ν 2) : ℂ) ≠ 0 := Nat.cast_ne_zero.2 Fintype.card_ne_zero
  let c' := fun b => c b * aux_sym_4578 Ω (aux_sym_283 b) / κ ^ 4 / (aux_sym_4578 Ω (aux_sym_283 b) / κ) / ((2 * Fintype.card (aux_sym_6119 ν 2) : ℕ) : ℂ)
  have aux_sym_7668 : ∀ b (n : ℤ), IsAlgebraic ℚ (c' b * ex (1 / M ^ 2) ^ n) := fun b n => by
    refine ((IsAlgebraic.mul ?_ (alg b).inv).mul (isAlgebraic_natCast _).inv).mul ?_
    · rw [hc', Finset.sum_div]
      refine Finset.sum_induction _ _ (fun _ _ => IsAlgebraic.add) isAlgebraic_zero fun d _ => ?_
      rw [mul_div_assoc, mul_div_assoc, ← div_pow]
      exact IsAlgebraic.mul (by simpa using aux_lem_29474 (aux_lem_7882 b) (aux_lem_4014 (up d)) (-2))
        (IsAlgebraic.mul (by simpa using aux_lem_23223 ((up d).1 ⬝ᵥ (up d).2 : ℤ)) ((alg d).pow 4))
    · rw [← eq_of_complex_lem_414]
      simpa using aux_lem_23223 (n * (1 / M ^ (2 : ℕ)))
  refine of_complex_sum_lem_4 (α := aux_sym_6119 ν 2 ⊕ aux_sym_6119 ν 2) (y := fun r => aux_sym_1156 M Ω r / κ) (fun r => ?_) r
  choose n₁ r₁ h₁ using eq_of_matrix_complex_lem_154 h M₀ hM ((2 : ℤ) • up r)
  choose n₂ r₂ h₂ using eq_of_matrix_complex_lem_154 h M₀ hM ((-2 : ℤ) • up r)
  rw [aux_decl_185, aux_eq_lem_10001, smul_comm, ← aux_sym_10726] at h₁ h₂
  rw [Int.cast_neg, neg_smul] at h₂
  have e₁ := hc (((2 : ℤ) : ℝ) • aux_sym_283 r)
  have e₂ := hc (-(((2 : ℤ) : ℝ) • aux_sym_283 r))
  rw [smul_neg, aux_eq_lem_15567] at e₂
  rw [smul_smul, show (1 / 2 : ℝ) * (2 : ℤ) = 1 by norm_num, one_smul] at e₁ e₂
  refine ⟨Sum.elim (fun b => c' b * ex (1 / M ^ 2) ^ n₁ b) fun b => c' b * ex (1 / M ^ 2) ^ n₂ b, Sum.elim r₁ r₂,
    fun a => a.rec (fun b => aux_sym_7668 b _) fun b => aux_sym_7668 b _, ?_⟩
  have e : (aux_sym_1156 M Ω r / κ) ^ 4 = (Fintype.card (aux_sym_6119 ν 2) * aux_sym_4578 Ω (aux_sym_283 r) ^ 4 + Fintype.card (aux_sym_6119 ν 2) * aux_sym_4578 Ω (aux_sym_283 r) ^ 4) /
      (κ ^ 4 * (2 * Fintype.card (aux_sym_6119 ν 2))) := by
    rw [aux_sym_1156]
    field_simp
    ring
  simp only [Fintype.sum_sum_type, Sum.elim_inl, Sum.elim_inr]
  rw [e, congrArg₂ (· + ·) e₁ e₂, ← Finset.sum_add_distrib, ← Finset.sum_add_distrib, Finset.sum_div]
  refine Finset.sum_congr rfl fun b _ => ?_
  by_cases hb : aux_sym_4578 Ω (aux_sym_283 b) = 0
  · rw [odd b hb]
    simp [c', hb]
  · simp only [c', h₁, h₂]
    push_cast
    field_simp

omit [Fintype ν] in
theorem aux_lem_29866 [Finite ν] {τ : ℂ} (h : 0 < τ.im) : aux_sym_4990 (diagonal fun _ : ν => τ) :=
  ⟨isSymm_diagonal _, by
    rw [diagonal_map Complex.zero_im]
    exact posDef_diagonal_iff.2 fun _ => h⟩

theorem prod_lem_53 {τ : ℂ} (h : 0 < τ.im) : ∃ c : ℂ, c ≠ 0 ∧ ∀ a : V ν, aux_sym_4578 (diagonal fun _ => τ) a =
    c * ∏ i, aux_sym_4578 (diagonal fun _ : Unit => τ) (fun _ => a.1 i, fun _ => a.2 i) := by
  have h₁ := aux_lem_29866 (ν := Unit) h
  have h₂ := aux_lem_29866 (ν := ν) h
  let T : ν → V ν →ₗ[ℝ] V Unit := fun i =>
    { toFun a := (fun _ => a.1 i, fun _ => a.2 i)
      map_add' _ _ := rfl
      map_smul' _ _ := rfl }
  have hs : ∀ a b, ∑ i, sym (T i a) (T i b) = sym a b := fun a b => by simp [T, sym, dotProduct]
  obtain ⟨c, hc⟩ := h₂.aux_lem_392 (aux_sym_8435.aux_decl_100 h₂ (k := 1) (fun _ => h₁) (fun _ => h₁.aux_sym_5811) T
    (fun i => of fun _ => Pi.single i 1) (fun i a => by ext; simp [T, aux_sym_5201, aux_sym_822, mulVec])
    (by simpa using hs)) fun l => funext fun a => by
      have e : ∀ i, T i (aux_sym_5846 l) = aux_sym_5846 (fun _ => l.1 i, fun _ => l.2 i) := fun i => rfl
      simp only [aux_sym_79, map_add, e, complex_eq_lem_355 h₁, ← aux_lem_5761, ← aux_lem_32162, Finset.prod_mul_distrib, ← sum_prod_eq_of_complex_lem,
        ← mul_assoc, Pi.smul_apply, smul_eq_mul, ← hs (aux_sym_5846 l)]
      congr 2
      simp [Finset.sum_add_distrib, dotProduct]
  obtain ⟨x, hx⟩ := Function.ne_iff.1 h₁.aux_ne_zero_lem_255
  have c₀ : c ≠ 0 := left_ne_zero_of_mul ((congrFun hc (fun _ => x.1 (), fun _ => x.2 ())).symm.trans_ne
    (Finset.prod_ne_zero_iff.2 fun _ _ => hx))
  exact ⟨c⁻¹, inv_ne_zero c₀, fun a => (eq_inv_mul_iff_mul_eq₀ c₀).2 (congrFun hc a).symm⟩

end AuxNs4304
