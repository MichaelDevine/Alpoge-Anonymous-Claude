import Proofs.General.AuxLemmas957
import Proofs.Finset.FinsetListEq3
import Proofs.Topology.ComplexEventuallyNhds

noncomputable section

open Set Filter Topology Metric Polynomial Equiv

namespace aux_sym_5167.aux_sym_7962.AuxNs5779
open Order AuxNs102 Complex ComplexEventuallyNs FinsetListNs4

variable {d : ℕ}

private theorem iff_of_complex_lem_94 (a b : ℂ) : toLex (a.re, a.im) < toLex (b.re, b.im) ↔ complexDef_280 (b - a) := by
  rw [Prod.Lex.toLex_lt_toLex]
  simp only [complexDef_280, sub_re, sub_im, sub_pos, sub_eq_zero]
  constructor
  · rintro (h | ⟨h, h'⟩)
    · exact Or.inl h
    · exact Or.inr ⟨h.symm, h'⟩
  · rintro (h | ⟨h, h'⟩)
    · exact Or.inl h
    · exact Or.inr ⟨h.symm, h'⟩

private theorem aux_eq_lem_10141 {σ τ : Perm (Fin d)} (h : ∀ i j, σ i < σ j ↔ τ i < τ j) : σ = τ := by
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

private theorem eq_of_complex_prod_lem_4 {u v : Fin d → ℂ} (aux_sym_6589 : Function.Injective v)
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
  have hinj : Function.Injective s := fun i j hij => aux_sym_6589 (by rw [← hs i, ← hs j, hij])
  exact ⟨Equiv.ofBijective s (Finite.injective_iff_bijective.1 hinj), fun i => hs i⟩

theorem aux_lem_30351 : complexContinuousNormDef_3 := by
  intro d R x col c m g hx hcol hc hsep h_step_15263 hg
  obtain ⟨f, hf, aux_sym_706, hf2⟩ := hg
  set y := R.y (x 0) with hy
  set z : ℝ → Fin d → ℂ := fun θ i => c i + exp (m * θ * I) * (y i - c i) with hz
  have h_step_14541 : Function.Injective y := fun i j hij => (R.sorted (x 0)).injective (by simp only [← hy, hij])
  have h_step_42513 : ∀ θ i j, col i = col j → z θ j - z θ i = exp (((m : ℝ) * θ : ℝ) * I) * (y j - y i) := by
    intro θ i j hij
    simp only [hz, hc i j hij]
    push_cast
    ring
  have h_step_42001 : ∀ θ i j, col i < col j → (z θ i).re < (z θ j).re := by
    intro θ i j hij
    have hn : ∀ k, ‖exp (m * θ * I) * (y k - c k)‖ = ‖y k - c k‖ := fun k => by
      rw [norm_mul, show (m : ℂ) * θ * I = ((m * θ : ℝ) : ℂ) * I by push_cast; ring, norm_exp_ofReal_mul_I, one_mul]
    have hi := (re_le_norm (exp (m * θ * I) * (y i - c i)))
    have hj := (abs_le.1 (abs_re_le_norm (exp (m * θ * I) * (y j - c j)))).1
    rw [hn] at hi hj
    have := hsep i j hij
    simp only [hz, add_re]
    linarith
  have h_step_43805 : ∀ θ, Function.Injective (z θ) := by
    intro θ i j hij
    rcases lt_trichotomy (col i) (col j) with h | h | h
    · exact absurd (congrArg re hij) (h_step_42001 θ i j h).ne
    · have := h_step_42513 θ i j h
      rw [hij, sub_self, eq_comm, mul_eq_zero] at this
      rcases this with h' | h'
      · exact absurd h' (exp_ne_zero _)
      · exact (h_step_14541 (sub_eq_zero.1 h')).symm
    · exact absurd (congrArg re hij) (h_step_42001 θ j i h).ne'
  have hσ : ∀ θ, ∃ σ : Perm (Fin d), ∀ i, R.y (x θ) (σ i) = z θ i := fun θ =>
    eq_of_complex_prod_lem_4 (h_step_43805 θ) ((R.prod (x θ)).symm.trans (h_step_15263 θ))
  choose σ hσ using hσ
  have hlt : ∀ θ i j, σ θ i < σ θ j ↔ complexDef_280 (z θ j - z θ i) := by
    intro θ i j
    rw [← (R.sorted (x θ)).lt_iff_lt, hσ, hσ, iff_of_complex_lem_94]
  choose L hL using fun π : Perm (Fin d) => aux_exists_lem_178 π
  have aux_sym_9303 : L 1 = 1 := aux_eq_lem_3296 (hL 1) aux_lem_28803
  have hm0 : (0 : ℝ) ≤ m := Nat.cast_nonneg m
  have aux_sym_1439 : ∀ i, Continuous fun θ : ℝ => z θ i := fun i => by
    simp only [hz]
    fun_prop
  have hK : ∀ θ, ∀ᶠ θ' in 𝓝 θ, R.K (x θ) (x θ') = L (σ θ' * (σ θ)⁻¹) := by
    intro θ
    have h_step_42453 : ∀ i, Tendsto (fun θ' => R.y (x θ') (R.π (x θ) (x θ') (σ θ i))) (𝓝 θ) (𝓝 (z θ i)) :=
      fun i => by
        rw [← hσ θ i]
        exact (R.aux_sym_3679 (x θ) (σ θ i)).comp (hx.tendsto θ)
    have aux_sym_398 : ∀ᶠ θ' in 𝓝 θ, ∀ i j, i ≠ j → R.y (x θ') (R.π (x θ) (x θ') (σ θ i)) ≠ z θ' j := by
      simp only [eventually_all]
      intro i j hij
      exact ((h_step_42453 i).prodMk_nhds ((aux_sym_1439 j).tendsto θ)).eventually
        ((isOpen_ne_fun continuous_fst continuous_snd).mem_nhds ((h_step_43805 θ).ne hij))
    filter_upwards [aux_sym_398] with θ' h
    have hπ : R.π (x θ) (x θ') = σ θ' * (σ θ)⁻¹ := by
      refine Equiv.ext fun p => ?_
      obtain ⟨i, rfl⟩ := (σ θ).surjective p
      simp only [Perm.mul_apply, Perm.inv_def, Equiv.symm_apply_apply]
      by_contra aux_sym_8036
      obtain ⟨j, hj⟩ := (σ θ').surjective (R.π (x θ) (x θ') (σ θ i))
      have hji : j ≠ i := fun e => aux_sym_8036 (by rw [← hj, e])
      exact h i j (Ne.symm hji) (by rw [← hj, hσ])
    rw [aux_eq_lem_3296 (R.lift (x θ) (x θ')) (hL _), hπ]
  have hpos : ∀ θ i j, col i < col j → complexDef_280 (z θ j - z θ i) := fun θ i j h =>
    Or.inl (by rw [sub_re, sub_pos]; exact h_step_42001 θ i j h)
  have hneg : ∀ θ i j, col i < col j → ¬complexDef_280 (z θ i - z θ j) := fun θ i j h => by
    have := h_step_42001 θ i j h
    rintro (h' | ⟨h', -⟩) <;> rw [sub_re] at h' <;> linarith
  have h_step_16059 : ∀ θ i j, ∀ᶠ θ' in 𝓝[≤] θ, (complexDef_280 (z θ' j - z θ' i) ↔ complexDef_280 (z θ j - z θ i)) := by
    intro θ i j
    rcases lt_trichotomy (col i) (col j) with h | h | h
    · exact Eventually.of_forall fun θ' => iff_of_true (hpos θ' i j h) (hpos θ i j h)
    · have ht : Tendsto (fun θ' : ℝ => (m : ℝ) * θ') (𝓝[≤] θ) (𝓝[≤] ((m : ℝ) * θ)) :=
        tendsto_nhdsWithin_of_tendsto_nhds_of_eventually_within _
          (((continuous_const.mul continuous_id).tendsto θ).mono_left nhdsWithin_le_nhds)
          (eventually_nhdsWithin_of_forall fun θ' h_step_23956 => mul_le_mul_of_nonneg_left h_step_23956 hm0)
      filter_upwards [ht.eventually (eventually_nhds_iff_of_complex_lem_2 (y j - y i) (m * θ))] with θ' h'
      rw [h_step_42513 θ' i j h, h_step_42513 θ i j h]
      exact h'
    · exact Eventually.of_forall fun θ' => iff_of_false (hneg θ' j i h) (hneg θ j i h)
  have hleft : ∀ θ, ∀ᶠ θ' in 𝓝[≤] θ, σ θ' = σ θ := by
    intro θ
    have : ∀ᶠ θ' in 𝓝[≤] θ, ∀ i j, (complexDef_280 (z θ' j - z θ' i) ↔ complexDef_280 (z θ j - z θ i)) := by
      simp only [eventually_all]
      exact h_step_16059 θ
    filter_upwards [this] with θ' h
    exact aux_eq_lem_10141 fun i j => by rw [hlt, hlt, h]
  have h_step_6306 : ∀ aux_sym_10320 θ₁ θ₂, aux_sym_10320 ≤ θ₁ → θ₁ ≤ θ₂ → (m : ℝ) * (θ₂ - aux_sym_10320) ≤ Real.pi →
      auxDef_8143 (σ θ₁ * (σ aux_sym_10320)⁻¹) (σ θ₂ * (σ θ₁)⁻¹) := by
    intro aux_sym_10320 θ₁ θ₂ aux_sym_3145 h12 hpi p q hpq hqp
    obtain ⟨i, rfl⟩ := (σ aux_sym_10320).surjective p
    obtain ⟨j, rfl⟩ := (σ aux_sym_10320).surjective q
    simp only [Perm.mul_apply, Perm.inv_def, Equiv.symm_apply_apply] at hqp ⊢
    rw [hlt] at hpq hqp ⊢
    rcases lt_trichotomy (col i) (col j) with h | h | h
    · exact absurd hqp (hneg θ₁ i j h)
    · have aux_sym_6589 : y j - y i ≠ 0 := by
        intro h0
        have e : i = j := h_step_14541 (sub_eq_zero.1 h0).symm
        subst e
        simp [complexDef_280] at hpq
      have aux_sym_8036 : ∀ t : ℝ, exp ((t : ℂ) * I) * (y j - y i) ≠ 0 := fun t => mul_ne_zero (exp_ne_zero _) aux_sym_6589
      rw [h_step_42513 aux_sym_10320 i j h] at hpq
      rw [← neg_sub, h_step_42513 θ₁ i j h, iff_of_complex_lem_62 (aux_sym_8036 _)] at hqp
      rw [← neg_sub, h_step_42513 θ₂ i j h, iff_of_complex_lem_62 (aux_sym_8036 _)]
      have hc' : (m : ℝ) * θ₂ ≤ m * aux_sym_10320 + Real.pi := by rw [mul_sub] at hpi; linarith
      exact exp_of_complex_lem_3 aux_sym_6589 (mul_le_mul_of_nonneg_left aux_sym_3145 hm0)
        (mul_le_mul_of_nonneg_left h12 hm0) hc' hpq hqp
    · exact hpos θ₂ j i h
  have hint : ∀ aux_sym_10320 θ₂, aux_sym_10320 ≤ θ₂ → (m : ℝ) * (θ₂ - aux_sym_10320) ≤ Real.pi → f θ₂ = L (σ θ₂ * (σ aux_sym_10320)⁻¹) * f aux_sym_10320 := by
    intro aux_sym_10320 θ₂ h_step_32407 hpi
    let _ : TopologicalSpace (MulAut (aux_sym_348 d)) := ⊥
    have : DiscreteTopology (MulAut (aux_sym_348 d)) := ⟨rfl⟩
    set G : ℝ → MulAut (aux_sym_348 d) := fun θ => (L (σ θ * (σ aux_sym_10320)⁻¹))⁻¹ * f θ with hG
    have hloc : ∀ p ∈ Icc aux_sym_10320 θ₂, ∀ᶠ p' in 𝓝[Icc aux_sym_10320 θ₂] p, G p' = G p := by
      intro p hp
      have hl := hleft p
      rw [eventually_nhdsWithin_iff] at hl
      filter_upwards [nhdsWithin_le_nhds (hf p), nhdsWithin_le_nhds (hK p), nhdsWithin_le_nhds hl,
        self_mem_nhdsWithin] with p' h1 h2 h3 h4
      rw [h2] at h1
      simp only [hG, h1]
      rcases le_total p' p with h | h
      · rw [h3 h, mul_inv_cancel, aux_sym_9303, one_mul]
      · have hle : (m : ℝ) * (p' - aux_sym_10320) ≤ Real.pi :=
          (mul_le_mul_of_nonneg_left (sub_le_sub_right h4.2 _) hm0).trans hpi
        have aux_sym_1264 := h_step_6306 aux_sym_10320 p p' hp.1 h hle
        have e : σ p' * (σ aux_sym_10320)⁻¹ = σ p' * (σ p)⁻¹ * (σ p * (σ aux_sym_10320)⁻¹) := by group
        rw [e, aux_eq_lem_3296 (hL _) (aux_lem_5816 (hL _) (hL _) aux_sym_1264)]
        group
    have hcont : ContinuousOn G (Icc aux_sym_10320 θ₂) := fun p hp => by
      rw [ContinuousWithinAt, nhds_discrete, tendsto_pure]
      exact hloc p hp
    have := isPreconnected_Icc.constant hcont ⟨le_rfl, h_step_32407⟩ ⟨h_step_32407, le_rfl⟩
    simp only [hG, mul_inv_cancel, aux_sym_9303, inv_one, one_mul] at this
    rw [this, mul_inv_cancel_left]
  have h_step_18726 : ∀ θ, m = 0 → z θ = y := fun θ hm => by
    funext i
    simp [hz, hm]
  rcases Nat.eq_zero_or_pos m with hm | hm
  · have hσ1 : ∀ θ, σ θ = 1 := by
      have h0 : σ 0 = 1 := Equiv.ext fun i => h_step_14541 ((hσ 0 i).trans (by simp [h_step_18726 0 hm]))
      intro θ
      rw [← h0]
      exact aux_eq_lem_10141 fun i j => by rw [hlt, hlt, h_step_18726 θ hm, h_step_18726 0 hm]
    have e := hint 0 (2 * Real.pi) (by positivity) (by simp [hm]; positivity)
    rw [hσ1, hσ1, mul_inv_cancel, aux_sym_9303, aux_sym_706, one_mul, hf2] at e
    subst e
    intro i
    simp [hm]
  have h_step_53201 : (0 : ℝ) < m := Nat.cast_pos.2 hm
  have h_step_34844 : (m : ℂ) ≠ 0 := Nat.cast_ne_zero.2 hm.ne'
  set h := Real.pi / m with hh
  have h_step_20972 : (m : ℝ) * h = Real.pi := by rw [hh]; field_simp
  have h_step_41279 : σ 0 = 1 := Equiv.ext fun i => h_step_14541 ((hσ 0 i).trans (by simp [hz]))
  have hper : ∀ θ, σ (θ + (h + h)) = σ θ := by
    intro θ
    have h_step_2415 : z (θ + (h + h)) = z θ := by
      funext i
      have he : (m : ℂ) * ((θ + (h + h) : ℝ) : ℂ) * I = m * θ * I + 2 * Real.pi * I := by
        have : ((m : ℝ) * (θ + (h + h)) : ℝ) = m * θ + 2 * Real.pi := by rw [mul_add, ← two_mul, mul_left_comm, h_step_20972]
        have := congrArg (fun r : ℝ => (r : ℂ) * I) this
        push_cast at this ⊢
        linear_combination this
      simp only [hz, he, exp_add, exp_two_pi_mul_I, mul_one]
    exact aux_eq_lem_10141 fun i j => by rw [hlt, hlt, h_step_2415]
  have hR1 : ∀ i j, col i < col j → σ h i < σ h j := fun i j hij => (hlt h i j).2 (hpos h i j hij)
  have h_step_2433 : ∀ i j, col i = col j → i < j → σ h j < σ h i := by
    intro i j hij hij'
    rw [hlt, h_step_42513 _ j i hij.symm, h_step_20972, exp_pi_mul_I, neg_one_mul, neg_sub]
    exact (iff_of_complex_lem_94 _ _).1 (R.sorted (x 0) hij')
  have hk : ∀ k : ℕ, σ (k * (h + h)) = 1 ∧ σ (k * (h + h) + h) = σ h := by
    intro k
    induction k with
    | zero => simp [h_step_41279]
    | succ k ih =>
      have e : ((k + 1 : ℕ) : ℝ) * (h + h) = k * (h + h) + (h + h) := by push_cast; ring
      refine ⟨by rw [e, hper, ih.1], ?_⟩
      rw [e, show k * (h + h) + (h + h) + h = k * (h + h) + h + (h + h) by ring, hper, ih.2]
  have h_step_40333 : ∀ k : ℕ, f (k * (h + h)) = (L (σ h)⁻¹ * L (σ h)) ^ k := by
    intro k
    induction k with
    | zero => simp [aux_sym_706]
    | succ k ih =>
      have h_step_7459 : 0 ≤ h := by positivity
      have e : ((k + 1 : ℕ) : ℝ) * (h + h) = k * (h + h) + h + h := by push_cast; ring
      have h1 := hint (k * (h + h)) (k * (h + h) + h) (by linarith) (by rw [add_sub_cancel_left, h_step_20972])
      have h2 := hint (k * (h + h) + h) (k * (h + h) + h + h) (by linarith)
        (by rw [add_sub_cancel_left, h_step_20972])
      rw [e, h2, h1, ih, (hk k).1, (hk k).2, show k * (h + h) + h + h = ((k + 1 : ℕ) : ℝ) * (h + h) by
        push_cast; ring, (hk (k + 1)).1, one_mul, inv_one, mul_one, pow_succ', mul_assoc]
  have e2 : 2 * Real.pi = (m : ℕ) * (h + h) := by rw [← two_mul, mul_left_comm, h_step_20972]
  rw [← hf2, e2, h_step_40333]
  exact aux_lem_24586 hcol hR1 h_step_2433 (hL _) (hL _) m

end aux_sym_5167.aux_sym_7962.AuxNs5779
