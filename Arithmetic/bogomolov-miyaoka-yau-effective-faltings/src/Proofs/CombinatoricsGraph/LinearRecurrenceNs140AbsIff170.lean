import Proofs.CoreArithmetic.LinearRecurrenceNs140CoreArithmeticEqPart7
import Proofs.CoreArithmetic.CoreArithmeticNs3998CoreArithmeticEq
import Proofs.CoreArithmetic.CoreArithmeticNs250CoreArithmeticEq

noncomputable section

open Set Filter Topology Metric Polynomial Equiv

namespace Arithmetic2.MilnorWood.LinearRecurrenceNs140
open Order CoreArithmeticNs52 Complex CoreArithmeticNs250 CoreArithmeticNs3998

variable {d : ℕ}

private theorem abs_iff_lem_170 (a b : ℂ) : toLex (a.re, a.im) < toLex (b.re, b.im) ↔ IsCoreArithmeticEqZeroPred22 (b - a) := by
  rw [Prod.Lex.toLex_lt_toLex]
  simp only [IsCoreArithmeticEqZeroPred22, sub_re, sub_im, sub_pos, sub_eq_zero]
  constructor
  · rintro (h | ⟨h, h'⟩)
    · exact Or.inl h
    · exact Or.inr ⟨h.symm, h'⟩
  · rintro (h | ⟨h, h'⟩)
    · exact Or.inl h
    · exact Or.inr ⟨h.symm, h'⟩

private theorem combinatorics_graph_eq_lem_3790 {σ τ : Perm (Fin d)} (h : ∀ i j, σ i < σ j ↔ τ i < τ j) : σ = τ := by
  have hm : StrictMono (σ * τ⁻¹ : Perm (Fin d)) := fun a b hab => by
    have := (h (τ⁻¹ a) (τ⁻¹ b)).2 (by simpa using hab)
    simpa [Perm.mul_apply] using this
  have h1 : ∀ i, (σ * τ⁻¹ : Perm (Fin d)) i = i := fun i => by
    have e := congrArg (fun e : Fin d ≃o Fin d => e i)
      (Subsingleton.elim (StrictMono.orderIsoOfSurjective _ hm (Equiv.surjective _)) (OrderIso.refl _))
    simpa using e
  ext i
  have := h1 (τ i)
  simp [Perm.mul_apply] at this
  rw [this]

private theorem combinatorics_graph_eq_of_prod_lem_10 {u v : Fin d → ℂ} (core_arithmetic_eq_lem_15176 : Function.Injective v)
    (h : ∏ i, (X - C (u i)) = ∏ i, (X - C (v i))) : ∃ σ : Perm (Fin d), ∀ i, u (σ i) = v i := by
  have hm : ∀ w : Fin d → ℂ, (∏ i, (X - C (w i))).roots = Finset.univ.val.map w := fun w => by
    rw [Finset.prod_eq_multiset_prod, show (fun i => X - C (w i)) = (fun a => X - C a) ∘ w from rfl,
      ← Multiset.map_map, roots_multiset_prod_X_sub_C]
  have hroots := congrArg Polynomial.roots h
  rw [hm, hm] at hroots
  have hex : ∀ i, ∃ j, u j = v i := fun i => by
    have : v i ∈ Finset.univ.val.map u := hroots ▸ Multiset.mem_map_of_mem _ (Finset.mem_univ_val i)
    obtain ⟨j, -, hj⟩ := Multiset.mem_map.1 this
    exact ⟨j, hj⟩
  choose s hs using hex
  have hinj : Function.Injective s := fun i j hij => core_arithmetic_eq_lem_15176 (by rw [← hs i, ← hs j, hij])
  exact ⟨Equiv.ofBijective s (Finite.injective_iff_bijective.1 hinj), fun i => hs i⟩

theorem combinatorics_graph_eq_lem_5782 : IsContMonoNormLtPred := by
  intro d R x col c m g hx hcol hc hsep h_step_hyp_17298 hg
  obtain ⟨f, hf, core_arithmetic_eq_zero_lem_46, hf2⟩ := hg
  set y := R.y (x 0) with hy
  set z : ℝ → Fin d → ℂ := fun θ i => c i + exp (m * θ * I) * (y i - c i) with hz
  have h_inj_hyp_86 : Function.Injective y := fun i j hij => (R.sorted (x 0)).injective (by simp only [← hy, hij])
  have h_step_hyp_48052 : ∀ θ i j, col i = col j → z θ j - z θ i = exp (((m : ℝ) * θ : ℝ) * I) * (y j - y i) := by
    intro θ i j hij
    simp only [hz, hc i j hij]
    push_cast
    ring
  have h_lt_hyp_1754 : ∀ θ i j, col i < col j → (z θ i).re < (z θ j).re := by
    intro θ i j hij
    have hn : ∀ k, ‖exp (m * θ * I) * (y k - c k)‖ = ‖y k - c k‖ := fun k => by
      rw [norm_mul, show (m : ℂ) * θ * I = ((m * θ : ℝ) : ℂ) * I by push_cast; ring, norm_exp_ofReal_mul_I, one_mul]
    have hi := (re_le_norm (exp (m * θ * I) * (y i - c i)))
    have hj := (abs_le.1 (abs_re_le_norm (exp (m * θ * I) * (y j - c j)))).1
    rw [hn] at hi hj
    have := hsep i j hij
    simp only [hz, add_re]
    linarith
  have h_inj_hyp_276 : ∀ θ, Function.Injective (z θ) := by
    intro θ i j hij
    rcases lt_trichotomy (col i) (col j) with h | h | h
    · exact absurd (congrArg re hij) (h_lt_hyp_1754 θ i j h).ne
    · have := h_step_hyp_48052 θ i j h
      rw [hij, sub_self, eq_comm, mul_eq_zero] at this
      rcases this with h' | h'
      · exact absurd h' (exp_ne_zero _)
      · exact (h_inj_hyp_86 (sub_eq_zero.1 h')).symm
    · exact absurd (congrArg re hij) (h_lt_hyp_1754 θ j i h).ne'
  have hσ : ∀ θ, ∃ σ : Perm (Fin d), ∀ i, R.y (x θ) (σ i) = z θ i := fun θ =>
    combinatorics_graph_eq_of_prod_lem_10 (h_inj_hyp_276 θ) ((R.prod (x θ)).symm.trans (h_step_hyp_17298 θ))
  choose σ hσ using hσ
  have hlt : ∀ θ i j, σ θ i < σ θ j ↔ IsCoreArithmeticEqZeroPred22 (z θ j - z θ i) := by
    intro θ i j
    rw [← (R.sorted (x θ)).lt_iff_lt, hσ, hσ, abs_iff_lem_170]
  choose L hL using fun π : Perm (Fin d) => core_arithmetic_lt_lem_260 π
  have val_fld_5668 : L 1 = 1 := core_arithmetic_eq_lem_4898 (hL 1) core_arithmetic_lt_lem_788
  have hm0 : (0 : ℝ) ≤ m := Nat.cast_nonneg m
  have deriv_card_coeff_prop_lem : ∀ i, Continuous fun θ : ℝ => z θ i := fun i => by
    simp only [hz]
    fun_prop
  have hK : ∀ θ, ∀ᶠ θ' in 𝓝 θ, R.K (x θ) (x θ') = L (σ θ' * (σ θ)⁻¹) := by
    intro θ
    have h_step_hyp_47996 : ∀ i, Tendsto (fun θ' => R.y (x θ') (R.π (x θ) (x θ') (σ θ i))) (𝓝 θ) (𝓝 (z θ i)) :=
      fun i => by
        rw [← hσ θ i]
        exact (R.sum_ne_zero_of_abs_lem (x θ) (σ θ i)).comp (hx.tendsto θ)
    have matrix_linear_eq_of_mvpoly_poly_lem_12 : ∀ᶠ θ' in 𝓝 θ, ∀ i j, i ≠ j → R.y (x θ') (R.π (x θ) (x θ') (σ θ i)) ≠ z θ' j := by
      simp only [eventually_all]
      intro i j hij
      exact ((h_step_hyp_47996 i).prodMk_nhds ((deriv_card_coeff_prop_lem j).tendsto θ)).eventually
        ((isOpen_ne_fun continuous_fst continuous_snd).mem_nhds ((h_inj_hyp_276 θ).ne hij))
    filter_upwards [matrix_linear_eq_of_mvpoly_poly_lem_12] with θ' h
    have hπ : R.π (x θ) (x θ') = σ θ' * (σ θ)⁻¹ := by
      refine Equiv.ext fun p => ?_
      obtain ⟨i, rfl⟩ := (σ θ).surjective p
      simp only [Perm.mul_apply, Perm.inv_def, Equiv.symm_apply_apply]
      by_contra coeff_ne_zero_of_val_lem
      obtain ⟨j, hj⟩ := (σ θ').surjective (R.π (x θ) (x θ') (σ θ i))
      have hji : j ≠ i := fun e => coeff_ne_zero_of_val_lem (by rw [← hj, e])
      exact h i j (Ne.symm hji) (by rw [← hj, hσ])
    rw [core_arithmetic_eq_lem_4898 (R.lift (x θ) (x θ')) (hL _), hπ]
  have hpos : ∀ θ i j, col i < col j → IsCoreArithmeticEqZeroPred22 (z θ j - z θ i) := fun θ i j h =>
    Or.inl (by rw [sub_re, sub_pos]; exact h_lt_hyp_1754 θ i j h)
  have hneg : ∀ θ i j, col i < col j → ¬IsCoreArithmeticEqZeroPred22 (z θ i - z θ j) := fun θ i j h => by
    have := h_lt_hyp_1754 θ i j h
    rintro (h' | ⟨h', -⟩) <;> rw [sub_re] at h' <;> linarith
  have h_step_hyp_18170 : ∀ θ i j, ∀ᶠ θ' in 𝓝[≤] θ, (IsCoreArithmeticEqZeroPred22 (z θ' j - z θ' i) ↔ IsCoreArithmeticEqZeroPred22 (z θ j - z θ i)) := by
    intro θ i j
    rcases lt_trichotomy (col i) (col j) with h | h | h
    · exact Eventually.of_forall fun θ' => iff_of_true (hpos θ' i j h) (hpos θ i j h)
    · have ht : Tendsto (fun θ' : ℝ => (m : ℝ) * θ') (𝓝[≤] θ) (𝓝[≤] ((m : ℝ) * θ)) :=
        tendsto_nhdsWithin_of_tendsto_nhds_of_eventually_within _
          (((continuous_const.mul continuous_id).tendsto θ).mono_left nhdsWithin_le_nhds)
          (eventually_nhdsWithin_of_forall fun θ' h_step_hyp_27092 => mul_le_mul_of_nonneg_left h_step_hyp_27092 hm0)
      filter_upwards [ht.eventually (core_arithmetic_iff_lem_826 (y j - y i) (m * θ))] with θ' h'
      rw [h_step_hyp_48052 θ' i j h, h_step_hyp_48052 θ i j h]
      exact h'
    · exact Eventually.of_forall fun θ' => iff_of_false (hneg θ' j i h) (hneg θ j i h)
  have hleft : ∀ θ, ∀ᶠ θ' in 𝓝[≤] θ, σ θ' = σ θ := by
    intro θ
    have : ∀ᶠ θ' in 𝓝[≤] θ, ∀ i j, (IsCoreArithmeticEqZeroPred22 (z θ' j - z θ' i) ↔ IsCoreArithmeticEqZeroPred22 (z θ j - z θ i)) := by
      simp only [eventually_all]
      exact h_step_hyp_18170 θ
    filter_upwards [this] with θ' h
    exact combinatorics_graph_eq_lem_3790 fun i j => by rw [hlt, hlt, h]
  have h_le_hyp_1688 : ∀ val_fld_6330 θ₁ θ₂, val_fld_6330 ≤ θ₁ → θ₁ ≤ θ₂ → (m : ℝ) * (θ₂ - val_fld_6330) ≤ Real.pi →
      IsCoreArithmeticLtPred52 (σ θ₁ * (σ val_fld_6330)⁻¹) (σ θ₂ * (σ θ₁)⁻¹) := by
    intro val_fld_6330 θ₁ θ₂ matrix_linear_le_lem_662 h12 hpi p q hpq hqp
    obtain ⟨i, rfl⟩ := (σ val_fld_6330).surjective p
    obtain ⟨j, rfl⟩ := (σ val_fld_6330).surjective q
    simp only [Perm.mul_apply, Perm.inv_def, Equiv.symm_apply_apply] at hqp ⊢
    rw [hlt] at hpq hqp ⊢
    rcases lt_trichotomy (col i) (col j) with h | h | h
    · exact absurd hqp (hneg θ₁ i j h)
    · have core_arithmetic_eq_lem_15176 : y j - y i ≠ 0 := by
        intro h0
        have e : i = j := h_inj_hyp_86 (sub_eq_zero.1 h0).symm
        subst e
        simp [IsCoreArithmeticEqZeroPred22] at hpq
      have coeff_ne_zero_of_val_lem : ∀ t : ℝ, exp ((t : ℂ) * I) * (y j - y i) ≠ 0 := fun t => mul_ne_zero (exp_ne_zero _) core_arithmetic_eq_lem_15176
      rw [h_step_hyp_48052 val_fld_6330 i j h] at hpq
      rw [← neg_sub, h_step_hyp_48052 θ₁ i j h, abs_iff_lem_120 (coeff_ne_zero_of_val_lem _)] at hqp
      rw [← neg_sub, h_step_hyp_48052 θ₂ i j h, abs_iff_lem_120 (coeff_ne_zero_of_val_lem _)]
      have hc' : (m : ℝ) * θ₂ ≤ m * val_fld_6330 + Real.pi := by rw [mul_sub] at hpi; linarith
      exact core_arithmetic_not_lem_10 core_arithmetic_eq_lem_15176 (mul_le_mul_of_nonneg_left matrix_linear_le_lem_662 hm0)
        (mul_le_mul_of_nonneg_left h12 hm0) hc' hpq hqp
    · exact hpos θ₂ j i h
  have hint : ∀ val_fld_6330 θ₂, val_fld_6330 ≤ θ₂ → (m : ℝ) * (θ₂ - val_fld_6330) ≤ Real.pi → f θ₂ = L (σ θ₂ * (σ val_fld_6330)⁻¹) * f val_fld_6330 := by
    intro val_fld_6330 θ₂ h_ne_hyp_266 hpi
    let _ : TopologicalSpace (MulAut (CoreArithmeticNs212 d)) := ⊥
    have : DiscreteTopology (MulAut (CoreArithmeticNs212 d)) := ⟨rfl⟩
    set G : ℝ → MulAut (CoreArithmeticNs212 d) := fun θ => (L (σ θ * (σ val_fld_6330)⁻¹))⁻¹ * f θ with hG
    have hloc : ∀ p ∈ Icc val_fld_6330 θ₂, ∀ᶠ p' in 𝓝[Icc val_fld_6330 θ₂] p, G p' = G p := by
      intro p hp
      have hl := hleft p
      rw [eventually_nhdsWithin_iff] at hl
      filter_upwards [nhdsWithin_le_nhds (hf p), nhdsWithin_le_nhds (hK p), nhdsWithin_le_nhds hl,
        self_mem_nhdsWithin] with p' h1 h2 h3 h4
      rw [h2] at h1
      simp only [hG, h1]
      rcases le_total p' p with h | h
      · rw [h3 h, mul_inv_cancel, val_fld_5668, one_mul]
      · have hle : (m : ℝ) * (p' - val_fld_6330) ≤ Real.pi :=
          (mul_le_mul_of_nonneg_left (sub_le_sub_right h4.2 _) hm0).trans hpi
        have matrix_linear_le_lem_250 := h_le_hyp_1688 val_fld_6330 p p' hp.1 h hle
        have e : σ p' * (σ val_fld_6330)⁻¹ = σ p' * (σ p)⁻¹ * (σ p * (σ val_fld_6330)⁻¹) := by group
        rw [e, core_arithmetic_eq_lem_4898 (hL _) (core_arithmetic_prop_lem_692 (hL _) (hL _) matrix_linear_le_lem_250)]
        group
    have hcont : ContinuousOn G (Icc val_fld_6330 θ₂) := fun p hp => by
      rw [ContinuousWithinAt, nhds_discrete, tendsto_pure]
      exact hloc p hp
    have := isPreconnected_Icc.constant hcont ⟨le_rfl, h_ne_hyp_266⟩ ⟨h_ne_hyp_266, le_rfl⟩
    simp only [hG, mul_inv_cancel, val_fld_5668, inv_one, one_mul] at this
    rw [this, mul_inv_cancel_left]
  have h_step_hyp_21172 : ∀ θ, m = 0 → z θ = y := fun θ hm => by
    funext i
    simp [hz, hm]
  rcases Nat.eq_zero_or_pos m with hm | hm
  · have hσ1 : ∀ θ, σ θ = 1 := by
      have h0 : σ 0 = 1 := Equiv.ext fun i => h_inj_hyp_86 ((hσ 0 i).trans (by simp [h_step_hyp_21172 0 hm]))
      intro θ
      rw [← h0]
      exact combinatorics_graph_eq_lem_3790 fun i j => by rw [hlt, hlt, h_step_hyp_21172 θ hm, h_step_hyp_21172 0 hm]
    have e := hint 0 (2 * Real.pi) (by positivity) (by simp [hm]; positivity)
    rw [hσ1, hσ1, mul_inv_cancel, val_fld_5668, core_arithmetic_eq_zero_lem_46, one_mul, hf2] at e
    subst e
    intro i
    simp [hm]
  have h_abs_hyp_162 : (0 : ℝ) < m := Nat.cast_pos.2 hm
  have h_lt_hyp_1426 : (m : ℂ) ≠ 0 := Nat.cast_ne_zero.2 hm.ne'
  set h := Real.pi / m with hh
  have h_le_hyp_5840 : (m : ℝ) * h = Real.pi := by rw [hh]; field_simp
  have h_le_hyp_11494 : σ 0 = 1 := Equiv.ext fun i => h_inj_hyp_86 ((hσ 0 i).trans (by simp [hz]))
  have hper : ∀ θ, σ (θ + (h + h)) = σ θ := by
    intro θ
    have h_norm_lt_hyp_2 : z (θ + (h + h)) = z θ := by
      funext i
      have he : (m : ℂ) * ((θ + (h + h) : ℝ) : ℂ) * I = m * θ * I + 2 * Real.pi * I := by
        have : ((m : ℝ) * (θ + (h + h)) : ℝ) = m * θ + 2 * Real.pi := by rw [mul_add, ← two_mul, mul_left_comm, h_le_hyp_5840]
        have := congrArg (fun r : ℝ => (r : ℂ) * I) this
        push_cast at this ⊢
        linear_combination this
      simp only [hz, he, exp_add, exp_two_pi_mul_I, mul_one]
    exact combinatorics_graph_eq_lem_3790 fun i j => by rw [hlt, hlt, h_norm_lt_hyp_2]
  have hR1 : ∀ i j, col i < col j → σ h i < σ h j := fun i j hij => (hlt h i j).2 (hpos h i j hij)
  have h_le_hyp_668 : ∀ i j, col i = col j → i < j → σ h j < σ h i := by
    intro i j hij hij'
    rw [hlt, h_step_hyp_48052 _ j i hij.symm, h_le_hyp_5840, exp_pi_mul_I, neg_one_mul, neg_sub]
    exact (abs_iff_lem_170 _ _).1 (R.sorted (x 0) hij')
  have hk : ∀ k : ℕ, σ (k * (h + h)) = 1 ∧ σ (k * (h + h) + h) = σ h := by
    intro k
    induction k with
    | zero => simp [h_le_hyp_11494]
    | succ k ih =>
      have e : ((k + 1 : ℕ) : ℝ) * (h + h) = k * (h + h) + (h + h) := by push_cast; ring
      refine ⟨by rw [e, hper, ih.1], ?_⟩
      rw [e, show k * (h + h) + (h + h) + h = k * (h + h) + h + (h + h) by ring, hper, ih.2]
  have h_inj_hyp_240 : ∀ k : ℕ, f (k * (h + h)) = (L (σ h)⁻¹ * L (σ h)) ^ k := by
    intro k
    induction k with
    | zero => simp [core_arithmetic_eq_zero_lem_46]
    | succ k ih =>
      have h_le_hyp_2020 : 0 ≤ h := by positivity
      have e : ((k + 1 : ℕ) : ℝ) * (h + h) = k * (h + h) + h + h := by push_cast; ring
      have h1 := hint (k * (h + h)) (k * (h + h) + h) (by linarith) (by rw [add_sub_cancel_left, h_le_hyp_5840])
      have h2 := hint (k * (h + h) + h) (k * (h + h) + h + h) (by linarith)
        (by rw [add_sub_cancel_left, h_le_hyp_5840])
      rw [e, h2, h1, ih, (hk k).1, (hk k).2, show k * (h + h) + h + h = ((k + 1 : ℕ) : ℝ) * (h + h) by
        push_cast; ring, (hk (k + 1)).1, one_mul, inv_one, mul_one, pow_succ', mul_assoc]
  have e2 : 2 * Real.pi = (m : ℕ) * (h + h) := by rw [← two_mul, mul_left_comm, h_le_hyp_5840]
  rw [← hf2, e2, h_inj_hyp_240]
  exact core_arithmetic_prop_of_mono_lem_2 hcol hR1 h_le_hyp_668 (hL _) (hL _) m

end Arithmetic2.MilnorWood.LinearRecurrenceNs140
