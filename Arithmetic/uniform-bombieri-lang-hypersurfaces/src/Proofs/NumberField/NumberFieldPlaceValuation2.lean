import Proofs.Finset.ExpLogFinset6

set_option autoImplicit false

noncomputable section
namespace AuxNs604.aux_sym_956
open Finset Real NumberField Height Module Filter

variable {F : Type} [Field F] [NumberField F] {r m : ℕ}

open Classical in
def placeIdealLogDef_4 (z : Fin (m + 3) → F) (a : InfinitePlace F → Fin m → Fin (m + 3))
    (b : FinitePlace F → Fin m → Fin (m + 3)) : ℝ :=
  ∑ v : InfinitePlace F, v.mult * log (v (∏ k, (z (aux_decl_202 k) - z (a v k)))⁻¹) +
    ∑ᶠ w : FinitePlace F, (log (w (∏ k, (z (aux_decl_202 k) - z (b w k)))⁻¹) -
      if ∃ k, w (z (aux_decl_202 k) - z (b w k)) ≠ 1 then log (Ideal.absNorm w.maximalIdeal.asIdeal) else 0)

theorem ideal_log_le_lem_10 (w : FinitePlace F) {x : F} (hx : x ≠ 0) (h : w x ≠ 1) :
    log (Ideal.absNorm w.maximalIdeal.asIdeal) ≤ |log (w x)| := by
  have aux_sym_6589 : w.maximalIdeal.valuation F x ≠ 0 := (Valuation.ne_zero_iff _).2 hx
  obtain ⟨e, he⟩ : ∃ e : ℤ, w x = (Ideal.absNorm w.maximalIdeal.asIdeal : ℝ) ^ e :=
    ⟨(WithZero.unzero aux_sym_6589).toAdd, by
      rw [← FinitePlace.norm_embedding_eq, FinitePlace.norm_embedding', WithZeroMulInt.toNNReal_neg_apply _ aux_sym_6589,
        NNReal.coe_zpow, NNReal.coe_natCast]⟩
  have he0 : e ≠ 0 := fun h0 => h (by rw [he, h0, zpow_zero])
  have h1 : (1 : ℝ) ≤ |(e : ℝ)| := by exact_mod_cast Int.one_le_abs he0
  rw [he, log_zpow, abs_mul, abs_of_nonneg (log_natCast_nonneg _)]
  exact le_mul_of_one_le_left (log_natCast_nonneg _) h1

theorem place_eventually_ne_zero_lem {ι : Type} [Finite ι] (x : ι → F) :
    ∀ᶠ w : FinitePlace F in cofinite, ∀ i, x i ≠ 0 → w (x i) = 1 := by
  refine eventually_all.2 fun i => ?_
  by_cases h : x i = 0
  · exact .of_forall fun _ h' => absurd h h'
  · exact (eventually_cofinite.2 (FinitePlace.hasFiniteMulSupport h)).mono fun _ hw _ => hw

theorem place_log_eq_lem {ι : Type} [Finite ι] [Nonempty ι] {x : ι → F} (hx : ∀ i, x i ≠ 0) (S : Finset (FinitePlace F))
    (hS : ∀ w ∉ S, ∀ i, w (x i) = 1) :
    logHeight x = ∑ v : InfinitePlace F, v.mult * log (⨆ i, v (x i)) + ∑ w ∈ S, log (⨆ i, w (x i)) := by
  obtain ⟨i₀⟩ := ‹Nonempty ι›
  have hinf : ∀ v : InfinitePlace F, 0 < ⨆ i, v (x i) := fun v =>
    (v.pos_iff.2 (hx i₀)).trans_le (le_ciSup (f := fun i => v (x i)) (Finite.bddAbove_range _) i₀)
  have hfin : ∀ w : FinitePlace F, 0 < ⨆ i, w (x i) := fun w =>
    (FinitePlace.pos_iff.2 (hx i₀)).trans_le (le_ciSup (f := fun i => w (x i)) (Finite.bddAbove_range _) i₀)
  rw [logHeight_eq_log_mulHeight, NumberField.mulHeight_eq fun h => hx i₀ (congrFun h i₀),
    finprod_eq_prod_of_mulSupport_subset _ (s := S) ?_,
    log_mul (prod_ne_zero_iff.2 fun v _ => pow_ne_zero _ (hinf v).ne') (prod_ne_zero_iff.2 fun w _ => (hfin w).ne'),
    log_prod (fun v _ => pow_ne_zero _ (hinf v).ne'), log_prod (fun w _ => (hfin w).ne')]
  · simp only [log_pow]
  · intro w hw
    by_contra h_step_53232
    exact hw (by simp [hS w h_step_53232])

variable {y : Fin (m + 3) → F} (hy : Function.Injective y)
include hy

omit [NumberField F] in
theorem log_i_sup_ne_zero_of_exp_lem (hr : 5 ≤ r) (τ₁ : Fin r ⊕ Fin r ≃ Fin (m + 3)) (v : AbsoluteValue F ℝ) {κ : ℝ} (hκ : 0 ≤ κ)
    (aux_sym_6589 : ∀ a b, v (a + b) ≤ exp κ * max (v a) (v b)) :
    ∃ p : Fin m → Fin (m + 3), (∀ k, p k < aux_decl_202 k ∧ aux_sym_243 y (aux_decl_202 k) - aux_sym_243 y (p k) ≠ 0) ∧
      ∀ c : ℝ, (c ≤ 0 ∨ ∃ k, c ≤ |log (v (aux_sym_243 y (aux_decl_202 k) - aux_sym_243 y (p k)))|) →
        (r - 1) * log (⨆ τ : Fin r ⊕ Fin r ≃ Fin (m + 3), v (prodDef_76 y τ)) ≤
          3 * log (⨆ τ : Fin r ⊕ Fin r ≃ Fin (m + 3), v (prodDef_6 y τ)) + (r - 1) * log (v (aux_sym_257 y)) +
            (r - 1) * (log (v (∏ k, (aux_sym_243 y (aux_decl_202 k) - aux_sym_243 y (p k)))⁻¹) - c) + 32 * r ^ 4 * κ := by
  have : Nonempty (Fin r ⊕ Fin r ≃ Fin (m + 3)) := ⟨τ₁⟩
  obtain ⟨p, τ₀, hp, h⟩ := log_sum_ne_zero_of_exp_lem hy hr τ₁ v hκ aux_sym_6589
  have aux_sym_8036 : ∀ k, aux_sym_243 y (aux_decl_202 k) - aux_sym_243 y (p k) ≠ 0 := fun k =>
    aux_ne_zero_lem_508 hy (Fin.succ_ne_zero k.succ.succ) (hp k).1 (hp k).2.ne'
  refine ⟨p, fun k => ⟨(hp k).2, aux_sym_8036 k⟩, fun c hc => ?_⟩
  obtain ⟨τ, hτ⟩ := exists_eq_ciSup_of_finite (f := fun τ : Fin r ⊕ Fin r ≃ Fin (m + 3) => v (prodDef_76 y τ))
  have h0 := log_le_log (v.pos (aux_ne_zero_lem_703 hy τ₀))
    (le_ciSup (f := fun τ : Fin r ⊕ Fin r ≃ Fin (m + 3) => v (prodDef_6 y τ)) (Finite.bddAbove_range _) τ₀)
  rw [← hτ, map_inv₀, log_inv, map_prod, log_prod fun k _ => v.ne_zero (aux_sym_8036 k)]
  linarith [h τ c hc]

theorem place_finrank_ne_zero_lem_2 (hr : 5 ≤ r) (τ₁ : Fin r ⊕ Fin r ≃ Fin (m + 3)) :
    ∃ (a : InfinitePlace F → Fin m → Fin (m + 3)) (b : FinitePlace F → Fin m → Fin (m + 3)),
      (∀ v k, a v k < aux_decl_202 k ∧ aux_sym_243 y (aux_decl_202 k) - aux_sym_243 y (a v k) ≠ 0) ∧
      (∀ w k, b w k < aux_decl_202 k ∧ aux_sym_243 y (aux_decl_202 k) - aux_sym_243 y (b w k) ≠ 0) ∧
      (r - 1) * logHeight (prodDef_76 (r := r) y) ≤ 3 * logHeight (prodDef_6 (r := r) y) + (r - 1) * placeIdealLogDef_4 (aux_sym_243 y) a b +
        finrank ℚ F * (32 * r ^ 4) := by
  classical
  have : Nonempty (Fin r ⊕ Fin r ≃ Fin (m + 3)) := ⟨τ₁⟩
  choose a ha hA using fun v : InfinitePlace F => log_i_sup_ne_zero_of_exp_lem hy hr τ₁ v.1 zero_le_one fun s t => by
    have h1 := add_one_le_exp (1 : ℝ)
    have h2 := le_max_left (v.1 s) (v.1 t)
    have h3 := le_max_right (v.1 s) (v.1 t)
    nlinarith [v.1.add_le s t, v.1.nonneg s]
  choose b hb hB using fun w : FinitePlace F => log_i_sup_ne_zero_of_exp_lem hy hr τ₁ w.1 le_rfl fun s t => by
    rw [exp_zero, one_mul]
    exact w.add_le s t
  refine ⟨a, b, ha, hb, ?_⟩
  have aux_sym_398 := eventually_cofinite.1 (((place_eventually_ne_zero_lem (prodDef_76 (r := r) y)).and (place_eventually_ne_zero_lem (prodDef_6 (r := r) y))).and
    ((place_eventually_ne_zero_lem fun _ : Unit => aux_sym_257 y).and
      (place_eventually_ne_zero_lem fun q : Fin (m + 3) × Fin (m + 3) => aux_sym_243 y q.1 - aux_sym_243 y q.2)))
  set S := aux_sym_398.toFinset with h_step_38171
  have hS := fun w (hw : w ∉ S) => not_not.1 (aux_sym_398.mem_toFinset.not.1 hw)
  have hM := place_log_eq_lem (aux_ne_zero_lem_1039 hy (r := r)) S fun w hw τ => (hS w hw).1.1 τ (aux_ne_zero_lem_1039 hy τ)
  have hH := place_log_eq_lem (aux_ne_zero_lem_703 hy (r := r)) S fun w hw τ => (hS w hw).1.2 τ (aux_ne_zero_lem_703 hy τ)
  have hξ := place_log_eq_lem (x := fun _ : Unit => aux_sym_257 y) (fun _ => aux_ne_zero_lem_1011 hy) S
    fun w hw u => (hS w hw).2.1 u (aux_ne_zero_lem_1011 hy)
  rw [logHeight_eq_zero_of_subsingleton] at hξ
  simp only [ciSup_const] at hξ
  have hd : ∑ v : InfinitePlace F, (v.mult : ℝ) = finrank ℚ F := by exact_mod_cast InfinitePlace.sum_mult_eq
  have h1 := sum_le_sum fun (v : InfinitePlace F) (_ : v ∈ univ) =>
    mul_le_mul_of_nonneg_left (hA v 0 (.inl le_rfl)) (Nat.cast_nonneg v.mult)
  have h2 := sum_le_sum fun (w : FinitePlace F) (_ : w ∈ S) => hB w
    (if ∃ k, w (aux_sym_243 y (aux_decl_202 k) - aux_sym_243 y (b w k)) ≠ 1 then log (Ideal.absNorm w.maximalIdeal.asIdeal) else 0) (by
      split_ifs with h
      · obtain ⟨k, hk⟩ := h
        exact .inr ⟨k, ideal_log_le_lem_10 w (hb w k).2 hk⟩
      · exact .inl le_rfl)
  rw [placeIdealLogDef_4, finsum_eq_sum_of_support_subset _ (s := S) fun w hw => by
    by_contra h_step_53232
    have hu := fun k => (hS w h_step_53232).2.2 (aux_decl_202 k, b w k) (hb w k).2
    exact hw (by simp [map_prod, hu]), hM, hH, ← hd]
  simp only [← InfinitePlace.coe_apply, ← FinitePlace.coe_apply, sub_zero, mul_one, mul_zero, add_zero, mul_add,
    mul_left_comm (InfinitePlace.mult _ : ℝ), sum_add_distrib, ← mul_sum, ← sum_mul] at h1 h2
  have h3 := congrArg (((r : ℝ) - 1) * ·) hξ
  simp only [mul_add, mul_zero] at h3 ⊢
  linarith

theorem aux_le_lem_287 (hr : 2 ≤ r) (τ₁ : Fin r ⊕ Fin r ≃ Fin (m + 3)) (k : Fin m) :
    logHeight₁ (aux_sym_243 y (aux_decl_202 k)) ≤ logHeight (prodDef_76 (r := r) y) := by
  obtain ⟨s, t, hst⟩ : ∃ s t : Fin r, s ≠ t := ⟨⟨0, by omega⟩, ⟨1, by omega⟩, by simp⟩
  have hf : Function.Injective (![.inl s, .inr s, .inl t, .inr t] : Fin 4 → Fin r ⊕ Fin r) := by
    intro i j h
    fin_cases i <;> fin_cases j <;> simp_all [eq_comm]
  have hg : Function.Injective (![aux_decl_202 k, 1, 2, 0] : Fin 4 → Fin (m + 3)) := by
    have aux_sym_6589 : Fin.val ∘ (![aux_decl_202 k, 1, 2, 0] : Fin 4 → Fin (m + 3)) = ![k.val + 3, 1, 2, 0] := by
      funext i
      fin_cases i
      exacts [rfl, Fin.val_one _, Fin.val_two, rfl]
    refine .of_comp (f := Fin.val) (aux_sym_6589 ▸ fun i j h => ?_)
    fin_cases i <;> fin_cases j <;> first | rfl | simp at h
  obtain ⟨σ, hσ⟩ := Equiv.Perm.exists_extending_pair _ _ (τ₁.injective.comp hf) hg
  set τ := τ₁.trans σ with hτ
  have e0 : τ (.inl s) = aux_decl_202 k := hσ 0
  have e1 : τ (.inr s) = 1 := hσ 1
  have e2 : τ (.inl t) = 2 := hσ 2
  have aux_sym_7858 : τ (.inr t) = 0 := hσ 3
  clear_value τ
  set τ' := (Equiv.swap (.inr s) (.inr t)).trans τ with hτ'
  have hq : prodDef_76 y τ / prodDef_76 y τ' = aux_sym_243 y (aux_decl_202 k) := by
    rw [prodDef_76, prodDef_76, ← prod_div_distrib, Fintype.prod_eq_mul s t hst fun x hx => ?_]
    · simp only [hτ', Equiv.trans_apply, Equiv.swap_apply_left, Equiv.swap_apply_right,
        Equiv.swap_apply_of_ne_of_ne Sum.inl_ne_inr Sum.inl_ne_inr, e0, e1, e2, aux_sym_7858]
      rw [aux_sym_243, div_mul_div_comm]
    · simp only [hτ', Equiv.trans_apply, Equiv.swap_apply_of_ne_of_ne Sum.inl_ne_inr Sum.inl_ne_inr,
        Equiv.swap_apply_of_ne_of_ne (Sum.inr_injective.ne hx.1) (Sum.inr_injective.ne hx.2)]
      exact div_self (aux_ne_zero_lem_726 hy τ x)
  have h : ![prodDef_76 y τ / prodDef_76 y τ', 1] = (prodDef_76 y τ')⁻¹ • (prodDef_76 y ∘ ![τ, τ']) := by
    funext j
    fin_cases j
    · simp [div_eq_inv_mul]
    · simp [aux_ne_zero_lem_1039 hy τ']
  rw [← hq, logHeight₁_eq_logHeight, h, logHeight_smul_eq_logHeight _ (inv_ne_zero (aux_ne_zero_lem_1039 hy τ'))]
  exact logHeight_comp_le _ _

end AuxNs604.aux_sym_956
