import Proofs.Valuation.ValuationMatrixLinearMap
import Proofs.Matrix.MatrixComplexDeriv13

namespace AuxNs4304

open AuxNs2092.K AuxNs2092.K.aux_sym_6445 Matrix Complex Topology

def numberFieldDef_142 : Prop := ∀ g M, M ≠ 0 → 2 ∣ M →
  (∃ (L : Type) (_ : Field L) (_ : NumberField L), Nonempty (AuxNs4635 g M L)) ∧ (g ≠ 0 → Set.Infinite
    {u | ∃ (L : Type) (_ : Field L) (_ : NumberField L) (z : AuxNs4635 g M L), ∃ b b', u = z.i (z.y b / z.y b')})

def aux_sym_8482 (s t : Fin 2) : aux_sym_6119 Unit 2 := (fun _ => s, fun _ => t)

noncomputable def aux_decl_943 (s t : Fin 2) (τ : ℂ) : ℂ := aux_sym_4578 (diagonal fun _ : Unit => τ) (aux_sym_283 (aux_sym_8482 s t))

variable {τ : ℂ}

theorem eq_of_matrix_complex_lem_60 {Ω : Matrix Unit Unit ℂ} (h : aux_sym_4990 Ω) (x : V Unit) :
    aux_sym_296 2 Ω (-x) (aux_sym_8482 1 1) = -aux_sym_296 2 Ω x (aux_sym_8482 1 1) := by
  have e : x + aux_sym_283 (aux_sym_8482 1 1) = -(-x + aux_sym_283 (aux_sym_8482 1 1)) + aux_sym_5846 (1, 1) := by ext <;> simp [aux_sym_8482, aux_sym_283, aux_sym_5846] <;> ring
  rw [aux_eq_lem_13289 h, aux_eq_lem_13289 h, aux_sym_79, aux_sym_79, e, complex_eq_lem_355 h, aux_eq_lem_15567, ← aux_lem_5761, ← aux_lem_32162, ← mul_assoc, ← aux_lem_32162,
    ← neg_mul, ← neg_one_mul (ex _), ← zpow_one (-1 : ℂ), ← aux_lem_5761, ← aux_lem_32162, eq_of_complex_lem_13 (-1)]
  simp [sym, aux_sym_8482, aux_sym_283, aux_sym_5846, dotProduct]
  ring

theorem aux_eq_zero_lem_705 (h : 0 < τ.im) : aux_decl_943 1 1 τ = 0 ∧ aux_decl_943 0 0 τ ^ 4 = aux_decl_943 1 0 τ ^ 4 + aux_decl_943 0 1 τ ^ 4 := by
  have h₁ := aux_lem_29866 (ν := Unit) h
  have e : aux_decl_943 1 1 τ = 0 := by
    have := eq_of_matrix_complex_lem_60 h₁ 0
    rw [neg_zero, aux_eq_lem_13289 h₁, aux_sym_79, zero_add, CharZero.eq_neg_self_iff, mul_eq_zero_iff_left (aux_ne_zero_lem_866 _)] at this
    exact this
  obtain ⟨c, -, hc⟩ := complex_card_eq_lem_3 h₁
  have e₁ := hc (aux_sym_8482 1 1)
  rw [← ((Equiv.funUnique Unit (Fin 2)).prodCongr (Equiv.funUnique Unit (Fin 2))).symm.sum_comp,
    Fintype.sum_prod_type] at e₁
  change c _ * aux_decl_943 1 1 τ = ∑ s, ∑ t, ex (-2 * sym (aux_sym_283 (aux_sym_8482 1 1)) (aux_sym_5846 (up (aux_sym_8482 s t)))) *
    (ex ((up (aux_sym_8482 s t)).1 ⬝ᵥ (up (aux_sym_8482 s t)).2 : ℤ) * aux_decl_943 s t τ ^ 4) at e₁
  have p : ex 1 = -1 := by simpa using aux_lem_5761 1
  have m : ex (-1) = -1 := by simpa using aux_lem_5761 (-1)
  simp [e, sym, aux_sym_8482, aux_sym_283, aux_sym_5846, up, dotProduct, aux_eq_lem_5043, p, m] at e₁
  exact ⟨e, by linear_combination -e₁⟩

theorem sum_eq_lem_125 (s : Fin 2) : aux_decl_943 s 0 τ = ∑' l : Unit → ℤ, ex ((l () + (s : ℕ) / 2) ^ 2 * τ) := by
  rw [aux_decl_943, ← aux_eq_lem_12187 (isSymm_diagonal _), aux_sym_3864]
  refine tsum_congr fun l => ?_
  rw [Option.elim, one_mul]
  congr 1
  simp [aux_sym_8482, aux_sym_283, aux_sym_822, dotProduct, mulVec]
  ring

theorem aux_eq_lem_13045 (s : Fin 2) : aux_decl_943 s 0 (τ + 2) = ex ((s : ℕ) ^ 2 / 2) * aux_decl_943 s 0 τ := by
  rw [sum_eq_lem_125, sum_eq_lem_125, ← tsum_mul_left]
  refine tsum_congr fun l => ?_
  rw [← aux_lem_32162]
  exact eq_of_complex_lem_13 (l () ^ 2 + l () * (s : ℕ)) (by push_cast; ring)

theorem aux_ne_zero_lem_455 (s : Fin 2) : aux_decl_943 s 0 I ≠ 0 := by
  have h := norm_of_option_lem (aux_lem_29866 (ν := Unit) (τ := I) (by simp)).2 (aux_sym_283 (aux_sym_8482 s 0)) none
  simp only [Option.elim, one_mul, norm_lem_20] at h
  refine ne_of_eq_of_ne ?_ (ofReal_ne_zero.2 (h.tsum_pos (fun _ => (Real.exp_pos _).le) 0 (Real.exp_pos _)).ne')
  rw [sum_eq_lem_125, ofReal_tsum]
  refine tsum_congr fun l => ?_
  rw [ex, ofReal_exp]
  congr 1
  simp [aux_sym_8482, aux_sym_283, dotProduct, mulVec]
  linear_combination Real.pi * (l () + (s : ℕ) / 2) ^ 2 * I_sq

theorem complex_lt_lem_31 (s t : Fin 2) : AnalyticOnNhd ℂ (aux_decl_943 s t) {τ | 0 < τ.im} := by
  have := complex_of_matrix_deriv_lem_5 (W := fun τ : ℂ => diagonal fun _ : Unit => τ) (isOpen_lt continuous_const continuous_im)
    (fun _ _ => differentiableOn_id) (fun _ h => (aux_lem_29866 h).2) (aux_sym_283 (aux_sym_8482 s t)) none
  simp only [aux_eq_lem_12187 (isSymm_diagonal _)] at this
  exact this

theorem nhds_lt_lem : (fun τ => aux_decl_943 1 0 τ / aux_decl_943 0 0 τ) '' {τ | 0 < τ.im} ∈ 𝓝 (aux_decl_943 1 0 I / aux_decl_943 0 0 I) := by
  have m : I ∈ {τ : ℂ | 0 < τ.im} := by simp
  have a := complex_lt_lem_31
  have n := aux_ne_zero_lem_455
  refine ((a 1 0 I m).fun_div (a 0 0 I m) (n 0)).eventually_constant_or_nhds_le_map_nhds.resolve_left (fun e => ?_)
    (Filter.image_mem_map ((isOpen_lt continuous_const continuous_im).mem_nhds m))
  have e₁ := (a 1 0).eqOn_of_preconnected_of_eventuallyEq
    ((analyticOnNhd_const (v := aux_decl_943 1 0 I / aux_decl_943 0 0 I)).mul (a 0 0)) (convex_halfSpace_im_gt 0).isPreconnected m
    (by
      filter_upwards [e, (a 0 0 I m).continuousAt.eventually_ne (n 0)] with τ h h₀
      rw [← h, div_mul_cancel₀ _ h₀]) (show I + 2 ∈ _ by simp)
  simp only [aux_eq_lem_13045] at e₁
  obtain ⟨k, hk⟩ := eq_of_complex_lem_481 (r := 1 / 4) (mul_right_cancel₀ (n 1) (by
    convert e₁ using 1
    · norm_num
    · simp [aux_eq_lem_5043, n 0]))
  have : (1 : ℝ) = 4 * k := by linarith
  have : (1 : ℤ) = 4 * k := by exact_mod_cast this
  omega

theorem complex_lem_296 : Dense {u : ℂ | IsAlgebraic ℚ u} := by
  have i : IsAlgebraic ℚ I := .of_pow two_pos (I_sq ▸ isAlgebraic_one.neg)
  refine (equivRealProdCLM.symm.surjective.denseRange.comp
    ((Rat.denseRange_cast (𝕜 := ℝ)).prodMap Rat.denseRange_cast) equivRealProdCLM.symm.continuous).mono ?_
  rintro _ ⟨⟨a, b⟩, rfl⟩
  simpa [equivRealProdCLM_symm_apply] using (isAlgebraic_ratCast ℚ a).add ((isAlgebraic_ratCast ℚ b).mul i)

theorem number_field_eq_lem_6 (h : 0 < τ.im) (alg : IsAlgebraic ℚ (aux_decl_943 1 0 τ / aux_decl_943 0 0 τ))
    (ne : (aux_decl_943 1 0 τ / aux_decl_943 0 0 τ) ^ 5 ≠ aux_decl_943 1 0 τ / aux_decl_943 0 0 τ) (g : ℕ) {M : ℕ} (M₀ : M ≠ 0) (hM : 2 ∣ M) :
    ∃ (L : Type) (_ : Field L) (_ : NumberField L) (z : AuxNs4635 g M L), z.Ω = diagonal fun _ => τ := by
  have h₁ := aux_lem_29866 (ν := Unit) h
  obtain ⟨e₁, e₂⟩ := aux_eq_zero_lem_705 h
  obtain ⟨n₁, n₀⟩ : aux_decl_943 1 0 τ ≠ 0 ∧ aux_decl_943 0 0 τ ≠ 0 := div_ne_zero_iff.1 fun e => ne (by simp [e])
  have e₃ : (aux_decl_943 0 1 τ / aux_decl_943 0 0 τ) ^ 4 = 1 - (aux_decl_943 1 0 τ / aux_decl_943 0 0 τ) ^ 4 := by
    field_simp
    linear_combination -e₂
  have all : ∀ s t, IsAlgebraic ℚ (aux_decl_943 s t τ / aux_decl_943 0 0 τ) ∧ (aux_decl_943 s t τ = 0 → aux_sym_8482 s t = aux_sym_8482 1 1) := by
    simp only [Fin.forall_fin_two]
    exact ⟨⟨⟨div_self n₀ ▸ isAlgebraic_one, (absurd · n₀)⟩,
      .of_pow (n := 4) (by norm_num) (e₃ ▸ isAlgebraic_one.sub (alg.pow 4)), fun e => (ne (by
        rw [e] at e₃
        linear_combination aux_decl_943 1 0 τ / aux_decl_943 0 0 τ * e₃)).elim⟩,
      ⟨alg, (absurd · n₁)⟩, by simpa [e₁] using isAlgebraic_zero, fun _ => trivial⟩
  have one := of_complex_lem_420 h₁ n₀ (fun d => (all (d.1 ()) (d.2 ())).1)
    (fun b e => (show b = aux_sym_8482 1 1 from (all (b.1 ()) (b.2 ())).2 e) ▸ eq_of_matrix_complex_lem_60 h₁) M₀ hM
  obtain ⟨c, c₀, hc⟩ := prod_lem_53 (ν := Fin g) h
  let y := fun b : aux_sym_6119 (Fin g) M => ∏ i, aux_sym_1156 M (diagonal fun _ => τ) (fun _ : Unit => b.1 i, fun _ => b.2 i) / aux_decl_943 0 0 τ
  let L := IntermediateField.adjoin ℚ (insert (ex (1 / M ^ 2)) (Set.range y))
  have : FiniteDimensional ℚ L := IntermediateField.finiteDimensional_adjoin (by
    rintro _ (rfl | ⟨b, rfl⟩)
    · simpa using (aux_lem_23223 (1 / M ^ (2 : ℕ))).isIntegral
    · exact IsIntegral.prod _ fun i _ => (one _).isIntegral)
  refine ⟨L, inferInstance, {}, ⟨_, algebraMap L ℂ, fun b => ⟨y b, IntermediateField.subset_adjoin _ _ (by simp)⟩,
    aux_lem_29866 h, ⟨⟨_, IntermediateField.subset_adjoin _ _ (Set.mem_insert _ _)⟩, rfl⟩,
    c * ∏ _ : Fin g, aux_decl_943 0 0 τ, mul_ne_zero c₀ (Finset.prod_ne_zero_iff.2 fun _ _ => n₀), funext fun b => ?_⟩, rfl⟩
  change _ = _ * y b
  rw [aux_sym_1156, hc, mul_assoc, ← Finset.prod_mul_distrib]
  exact congrArg _ (Finset.prod_congr rfl fun i _ => (mul_div_cancel₀ _ n₀).symm)

theorem number_field_ne_zero_of_complex_lem {S : Set ℂ} (hS : S.Finite) : ∃ τ, 0 < τ.im ∧ aux_decl_943 0 0 τ ≠ 0 ∧
    aux_decl_943 1 0 τ / aux_decl_943 0 0 τ ∉ S ∧ ∀ g M, M ≠ 0 → 2 ∣ M →
      ∃ (L : Type) (_ : Field L) (_ : NumberField L) (z : AuxNs4635 g M L), z.Ω = diagonal fun _ => τ := by
  have aux_sym_8494 : {u : ℂ | u ^ 5 = u}.Finite := by
    refine (Polynomial.finite_setOfPred_isRoot (p := .X ^ 5 - .X) fun e => ?_).subset fun u hu => by simpa [sub_eq_zero]
    simpa [Polynomial.coeff_X] using congrArg (·.coeff 5) e
  obtain ⟨_, ⟨⟨alg, ne⟩, hS⟩, τ, h, rfl⟩ :=
    ((complex_lem_296.sdiff_finite aux_sym_8494).sdiff_finite hS).inter_nhds_nonempty nhds_lt_lem
  exact ⟨τ, h, fun e => ne (by simp [e]), hS, fun g _ => number_field_eq_lem_6 h alg ne g⟩

theorem aux_lem_9239 : numberFieldDef_142 := by
  intro g M M₀ hM
  refine ⟨?_, fun g₀ hS => ?_⟩
  · obtain ⟨_, -, -, -, key⟩ := number_field_ne_zero_of_complex_lem Set.finite_empty
    obtain ⟨L, _, _, z, -⟩ := key g M M₀ hM
    exact ⟨L, _, ‹_›, ⟨z⟩⟩
  obtain ⟨τ, h, n₀, hS, key⟩ := number_field_ne_zero_of_complex_lem hS
  obtain ⟨L, _, _, z, hz⟩ := key g M M₀ hM
  obtain ⟨g, rfl⟩ := Nat.exists_eq_succ_of_ne_zero g₀
  obtain ⟨j, rfl⟩ := hM
  have := NeZero.mk M₀
  have j₀ : (j : ℝ) ≠ 0 := Nat.cast_ne_zero.2 (right_ne_zero_of_mul M₀)
  obtain ⟨κ, aux_sym_6518, hκ⟩ := z.aux_sym_8965
  obtain ⟨c, c₀, hc⟩ := prod_lem_53 (ν := Fin (g + 1)) h
  have e : ∀ s : Fin 2, κ * z.i (z.y (Fin.cons ⟨s * j, by fin_cases s <;> simp <;> omega⟩ 0, 0)) =
      c * (aux_decl_943 s 0 τ * ∏ _ : Fin g, aux_decl_943 0 0 τ) := fun s => by
    refine (congrFun hκ _).symm.trans ?_
    rw [hz, aux_sym_1156, hc, Fin.prod_univ_succ]
    simp [aux_decl_943, aux_sym_283, aux_sym_8482, mul_div_mul_right _ _ j₀]
  have e' := congrArg₂ (· / ·) (e 1) (e 0)
  simp only [mul_div_mul_left _ _ aux_sym_6518, mul_div_mul_left _ _ c₀, ← map_div₀] at e'
  rw [mul_div_mul_right _ _ (Finset.prod_ne_zero_iff.2 fun _ _ => n₀)] at e'
  exact hS ⟨L, _, ‹_›, z, _, _, e'.symm⟩

end AuxNs4304
