module

public import Proofs.CoreArithmetic.LiouvilleMeasureExtractiTendstoLogLe
public import Proofs.CoreArithmetic.LiouvilleMeasureExtractiCoreArithmetic1034

@[expose] public section

open Finset Filter Topology
noncomputable section
namespace PlacedTensorLiouville.LiouvilleMeasureExtraction.CoreArithmeticNs2668
variable {V M P : Type} {X : V → Type} [Fintype V] [DecidableEq V] [∀ v, Fintype (X v)] [Fintype M]
  [DecidableEq M] {T : M → (∀ v, X v) → ℚ} {S : Finset V} {m₀ : M}

omit [∀ v, Fintype (X v)] in
theorem core_arithmetic_mem_lem_980 {u₀ : V} (h_ne_zero_hyp_810 : u₀ ∈ S) (z : ∀ v, X v × M) : coreArithmeticDef_1034 S m₀ T z =
    if (∀ u ∈ S, (z u).2 = (z u₀).2) ∧ (∀ u ∉ S, (z u).2 = m₀) then T (z u₀).2 fun v => (z v).1 else 0 :=
  sum_eq_single _ (fun _ _ hm => ite_eq_right fun h => hm (h.1 u₀ h_ne_zero_hyp_810).symm) fun h => (h (mem_univ _)).elim

omit [∀ v, Fintype (X v)] in
theorem core_arithmetic_ne_zero_lem_142 (hS : S.Nonempty) (hT : T m₀ ≠ 0) : coreArithmeticDef_1034 S m₀ T ≠ 0 := by
  obtain ⟨x, hx⟩ := Function.ne_iff.1 hT
  obtain ⟨u₀, h_ne_zero_hyp_810⟩ := hS
  refine Function.ne_iff.2 ⟨fun v => (x v, m₀), ?_⟩
  rw [core_arithmetic_mem_lem_980 h_ne_zero_hyp_810]
  exact ite_ne_right_iff.2 ⟨⟨fun _ _ => rfl, fun _ _ => rfl⟩, hx⟩

omit [Fintype V] in
theorem core_arithmetic_eq_lem_12808 (F : LogPlacedTensorCost P) (y : V → P) (hg : 0 < F.g fun v : S => y v) : S.Nonempty := by
  refine nonempty_iff_ne_empty.2 fun h => hg.ne' ?_
  subst h
  rw [LogPlacedTensorCost.g, F.matrix_linear_prop_lem_2592 _ _ fun u => (notMem_empty _ u.2).elim, zero_div]

def slice (T : M → (∀ v, X v) → ℚ) (w : M → ∀ v, X v → ℝ) (c : V → ℝ) {n : ℕ} (ω : Fin n → M)
    (x : ∀ v, Fin n → X v) : ℚ :=
  open Classical in
  if ∀ v, ∑ i, w (ω i) v (x v i) = c v then ∏ i, T (ω i) fun v => x v i else 0

omit [Fintype M] in
theorem core_arithmetic_eq_of_abs_lem_12 {n : ℕ} (ω : Fin n → M) {τ : M → ℕ} (h : ∀ m, #{i | ω i = m} = τ m) :
    ∃ e : (Σ m, Fin (τ m)) ≃ Fin n, ∀ p, ω (e p) = p.1 := by
  have e m : Fin (τ m) ≃ {i // ω i = m} := (Fintype.equivFinOfCardEq (by rw [Fintype.card_subtype, h])).symm
  exact ⟨(Equiv.sigmaCongrRight e).trans (Equiv.sigmaFiberEquiv ω), fun p => (e p.1 p.2).2⟩

theorem sum_eq_of_abs_lem_14 (w : M → ∀ v, X v → ℝ) {n : ℕ} (ω : Fin n → M) {τ : M → ℕ} (h : ∀ m, #{i | ω i = m} = τ m)
    (σ : M → ∀ v, X v → ℕ) : TensorRestricts (sum_eq_lem_390 fun m => poly_tot_deg_mem_of_mvpoly_lem (fun _ a => a) (T m) (τ m) (σ m))
      (slice T w (fun v => ∑ m, ∑ l, w m v l * σ m v l) ω) := by
  obtain ⟨e, he⟩ := core_arithmetic_eq_of_abs_lem_12 ω h
  refine core_arithmetic_prop_lem_1096 (fun v a => ∀ m, CoreArithmeticNs840 (a m) (σ m v)) (fun _ a i => a (e.symm i).1 (e.symm i).2)
    (fun z hz => ?_) fun z hz v m => (core_arithmetic_ne_zero_lem_434 (prod_ne_zero_iff.1 hz m (mem_univ m))).1 v
  rw [slice, ite_eq_left fun v => ?_, ← e.prod_comp, Fintype.prod_sigma]
  · refine prod_congr rfl fun m _ => ?_
    refine (core_arithmetic_eq_lem_1154 ..).trans ((ite_eq_left fun v => hz v m).trans ?_)
    exact prod_congr rfl fun j _ => by rw [he, e.symm_apply_apply]
  · rw [← e.sum_comp, Fintype.sum_sigma]
    refine sum_congr rfl fun m _ => ?_
    rw [← (hz v m).sum_mem_lem_2]
    exact sum_congr rfl fun j _ => by rw [he, e.symm_apply_apply]

theorem sum_le_of_inj_lem_20 (φ : CoreArithmeticNs1488 V) (hS : S.Nonempty) (hT : T m₀ ≠ 0) (wt : ∀ v, X v × M → ℝ) (c : V → ℝ) {n : ℕ}
    {W : Type} [Fintype W] [DecidableEq W] (word : W → Fin n → M) (h_step_hyp_38392 : Function.Injective word) (h_step_hyp_41136 : W)
    (h0 : slice T (fun m v a => wt v (a, if v ∈ S then m else m₀)) c (word h_step_hyp_41136) ≠ 0) :
    φ.val (coreArithmeticDef_1034 S h_step_hyp_41136 fun ω => slice T (fun m v a => wt v (a, if v ∈ S then m else m₀)) c (word ω)) + ∑ v, c v ≤
      n * φ.IsAbsExistsPred88 (coreArithmeticDef_1034 S m₀ T) wt := by
  obtain ⟨u₀, h_ne_zero_hyp_810⟩ := id hS
  have key (z : ∀ v, (Fin n → X v) × W) (hz : coreArithmeticDef_1034 S h_step_hyp_41136 (fun ω =>
      slice T (fun m v a => wt v (a, if v ∈ S then m else m₀)) c (word ω)) z ≠ 0) (v : V) :
      (v ∉ S → (z v).2 = h_step_hyp_41136) ∧ ∑ i, wt v ((z v).1 i, if v ∈ S then word (z v).2 i else m₀) = c v := by
    rw [core_arithmetic_mem_lem_980 h_ne_zero_hyp_810] at hz
    obtain ⟨⟨h1, h2⟩, h3⟩ := ite_ne_right_iff.1 hz
    refine ⟨h2 v, Eq.trans (sum_congr rfl fun i _ => ?_) ((ite_ne_right_iff.1 h3).1 v)⟩
    exact congrArg (fun m => wt v ((z v).1 i, m)) (ite_congr rfl (fun core_arithmetic_eq_lem_15176 => by rw [h1 v core_arithmetic_eq_lem_15176]) fun _ => rfl)
  refine φ.core_arithmetic_le_of_sum_lem_24 (Z := fun v => (Fin n → X v) × W) (core_arithmetic_ne_zero_lem_142 hS hT) wt
    (core_arithmetic_ne_zero_lem_142 (m₀ := h_step_hyp_41136) hS (by exact h0))
    (fun v a => (v ∉ S → a.2 = h_step_hyp_41136) ∧ ∑ i, wt v (a.1 i, if v ∈ S then word a.2 i else m₀) = c v)
    (fun v a i => (a.1 i, if v ∈ S then word a.2 i else m₀)) (fun z hz => ?_) key
    fun z hz => (sum_congr rfl fun v _ => (key z hz v).2).ge
  simp only [tensorPower, core_arithmetic_mem_lem_980 h_ne_zero_hyp_810, h_ne_zero_hyp_810, ite_true]
  by_cases h : ∀ u ∈ S, (z u).2 = (z u₀).2
  · rw [ite_eq_left ⟨h, fun u hu => (hz u).1 hu⟩, slice, ite_eq_left fun v => ?_]
    · exact prod_congr rfl fun i _ => (ite_eq_left
        ⟨fun u hu => by rw [ite_eq_left hu, h u hu], fun u hu => ite_eq_right hu⟩).symm
    · refine Eq.trans (sum_congr rfl fun i _ => ?_) (hz v).2
      exact congrArg (fun m => wt v ((z v).1 i, m)) (ite_congr rfl (fun core_arithmetic_eq_lem_15176 => by rw [h v core_arithmetic_eq_lem_15176]) fun _ => rfl)
  · rw [ite_eq_right fun h' => h h'.1]
    simp only [not_forall] at h
    obtain ⟨u, hu, h⟩ := h
    obtain ⟨i, hi⟩ := Function.ne_iff.1 (h_step_hyp_38392.ne h)
    exact (prod_eq_zero (mem_univ i) (ite_eq_right fun h' => hi ((ite_eq_left hu).symm.trans (h'.1 u hu)))).symm

theorem card_sum_le_of_abs_prod_lem (E : M → ℝ) (n : ℕ) {B : ℝ} (hB : 0 ≤ B)
    (h : ∀ h_step_hyp_41136 : Fin n → M, #{ω : Fin n → M | ∀ m, #{i | ω i = m} = #{i | h_step_hyp_41136 i = m}} * ∏ i, E (h_step_hyp_41136 i) ≤ B) :
    (∑ m, E m) ^ n ≤ (n + 1) ^ Fintype.card M * B := by
  let ty (ω : Fin n → M) (m : M) : Fin (n + 1) :=
    ⟨#{i | ω i = m}, Nat.lt_succ_of_le ((card_filter_le ..).trans (card_fin n).le)⟩
  have hE (ω : Fin n → M) : ∏ i, E (ω i) = ∏ m, E m ^ (ty ω m : ℕ) := by
    rw [← prod_fiberwise univ ω]
    refine prod_congr rfl fun m _ => ?_
    rw [prod_congr rfl (g := fun _ => E m) fun i hi => by rw [(mem_filter.1 hi).2], prod_const]
  rw [← Fin.prod_const, Fintype.prod_sum, ← sum_fiberwise univ ty]
  refine (sum_le_card_nsmul _ _ B fun t _ => ?_).trans (by simp)
  rcases ({ω | ty ω = t} : Finset (Fin n → M)).eq_empty_or_nonempty with ht | ⟨h_step_hyp_41136, ht⟩
  · rwa [ht, sum_empty]
  · obtain rfl := (mem_filter.1 ht).2
    rw [sum_congr rfl (g := fun _ => ∏ i, E (h_step_hyp_41136 i)) fun ω hω => by rw [hE, hE, (mem_filter.1 hω).2], sum_const,
      nsmul_eq_mul]
    refine le_of_eq_of_le ?_ (h h_step_hyp_41136)
    simp only [ty, funext_iff, Fin.mk.injEq]

variable (F : LogPlacedTensorCost P)

theorem log_card_abs_le_lem (y : V → P) (hS : S.Nonempty) (hT : ∀ m, T m ≠ 0) (wt : ∀ v, X v × M → ℝ) {n : ℕ} (h_step_hyp_41136 : Fin n → M) :
    ∑ i, (coreArithmeticDef_2422 F y).IsAbsExistsPred88 (T (h_step_hyp_41136 i)) (fun v a => wt v (a, if v ∈ S then h_step_hyp_41136 i else m₀)) + (F.g fun v : S => y v) *
      Real.log #{ω : Fin n → M | ∀ m, #{i | ω i = m} = #{i | h_step_hyp_41136 i = m}} ≤ n * (coreArithmeticDef_2422 F y).IsAbsExistsPred88 (coreArithmeticDef_1034 S m₀ T) wt +
        F.g y * (∑ v, (Fintype.card (X v) : ℝ)) * Fintype.card M * Real.log (n + 1) := by
  set w : M → ∀ v, X v → ℝ := fun m v a => wt v (a, if v ∈ S then m else m₀)
  set τ : M → ℕ := fun m => #{i | h_step_hyp_41136 i = m}
  choose σ hσ htop using fun m => (coreArithmeticDef_2422 F y).matrix_linear_exists_lem_8 (fun _ a => a) (w m) (hT m) (τ m)
  set c : V → ℝ := fun v => ∑ m, ∑ l, w m v l * σ m v l
  have hres (ω : {ω : Fin n → M // ∀ m, #{i | ω i = m} = τ m}) := sum_eq_of_abs_lem_14 (T := T) w ω.1 ω.2 σ
  have coeff_ne_zero_of_val_lem (ω : {ω : Fin n → M // ∀ m, #{i | ω i = m} = τ m}) := (hres ω).matrix_linear_ne_zero_lem_18 (core_arithmetic_ne_zero_lem_310 hσ)
  have h1 := F.log_card_sum_le_lem (fun ω : {ω : Fin n → M // ∀ m, #{i | ω i = m} = τ m} => slice T w c ω.1) y S hS
    (fun ω => ⟨coeff_ne_zero_of_val_lem ω, (F.sum_eq_lem_390 _ hσ y).ge.trans (F.tensor_liouville_le_lem_2 (hres ω) y)⟩) ⟨h_step_hyp_41136, fun _ => rfl⟩
  have h2 := sum_le_of_inj_lem_20 (coreArithmeticDef_2422 F y) hS (hT m₀) wt c
    (Subtype.val : {ω : Fin n → M // ∀ m, #{i | ω i = m} = τ m} → _) Subtype.val_injective ⟨h_step_hyp_41136, fun _ => rfl⟩
    (coeff_ne_zero_of_val_lem _)
  have h3 : ∑ i, (coreArithmeticDef_2422 F y).IsAbsExistsPred88 (T (h_step_hyp_41136 i)) (w (h_step_hyp_41136 i)) ≤
      ∑ m, (F.val (core_arithmetic_eq_lem_4396 (poly_tot_deg_mem_of_mvpoly_lem (fun _ a => a) (T m) (τ m) (σ m)) y) + IsSumEqPred24 (w m) (σ m) +
        F.g y * (∑ v, (Fintype.card (X v) : ℝ)) * Real.log (n + 1)) := by
    rw [abs_sum_eq_lem_4 (fun m => (coreArithmeticDef_2422 F y).IsAbsExistsPred88 (T m) (w m)) h_step_hyp_41136]
    refine sum_le_sum fun m _ => (mul_comm ..).trans_le ((htop m).trans ?_)
    have hτ : (τ m : ℝ) ≤ n := Nat.cast_le.2 ((card_filter_le ..).trans (card_fin n).le)
    have hg := F.log_le_lem_16 y
    rw [core_arithmetic_eq_lem_6898, core_arithmetic_eq_lem_17070, mul_assoc (F.g y)]
    gcongr
  have h4 : ∑ m, IsSumEqPred24 (w m) (σ m) = ∑ v, c v := sum_comm
  rw [Fintype.card_subtype] at h1
  rw [sum_add_distrib, sum_add_distrib, h4, sum_const, card_univ, nsmul_eq_mul] at h3
  have h5 := add_le_add h1 (le_refl (∑ v, c v)) |>.trans h2
  linarith

theorem log_exp_sum_le_lem_4 (y : V → P) (hT : ∀ m, T m ≠ 0) (hg : 0 < F.g fun v : S => y v) (wt : ∀ v, X v × M → ℝ) :
    (F.g fun v : S => y v) * Real.log (∑ m, Real.exp
      ((coreArithmeticDef_2422 F y).IsAbsExistsPred88 (T m) (fun v a => wt v (a, if v ∈ S then m else m₀)) / F.g fun v : S => y v)) ≤
      (coreArithmeticDef_2422 F y).IsAbsExistsPred88 (coreArithmeticDef_1034 S m₀ T) wt := by
  have h_step_hyp_8866 := fun n => log_card_abs_le_lem (m₀ := m₀) (n := n) F y (core_arithmetic_eq_lem_12808 F y hg) hT wt
  set g := F.g fun v : S => y v
  set γ : M → ℝ := fun m => (coreArithmeticDef_2422 F y).IsAbsExistsPred88 (T m) fun v a => wt v (a, if v ∈ S then m else m₀)
  set Γ := (coreArithmeticDef_2422 F y).IsAbsExistsPred88 (coreArithmeticDef_1034 S m₀ T) wt
  set C := F.g y * (∑ v, (Fintype.card (X v) : ℝ)) * Fintype.card M
  refine tendsto_log_le_lem_4 (C := C + g * Fintype.card M) fun n => ?_
  have h1 := card_sum_le_of_abs_prod_lem (fun m => Real.exp (γ m / g)) n (Real.exp_pos ((n * Γ + C * Real.log (n + 1)) / g)).le
    fun h_step_hyp_41136 => by
      have hpos : (0 : ℝ) < #{ω : Fin n → M | ∀ m, #{i | ω i = m} = #{i | h_step_hyp_41136 i = m}} :=
        Nat.cast_pos.2 (card_pos.2 ⟨h_step_hyp_41136, mem_filter.2 ⟨mem_univ _, fun _ => rfl⟩⟩)
      rw [← Real.exp_log hpos, ← Real.exp_sum, ← Real.exp_add, Real.exp_le_exp, ← sum_div, le_div_iff₀ hg, add_mul,
        div_mul_cancel₀ _ hg.ne']
      linarith [h_step_hyp_8866 n h_step_hyp_41136]
  have hsum : 0 < ∑ m, Real.exp (γ m / g) := sum_pos (fun _ _ => Real.exp_pos _) ⟨m₀, mem_univ _⟩
  have h2 := mul_le_mul_of_nonneg_left (Real.log_le_log (pow_pos hsum n) h1) hg.le
  rw [Real.log_mul (by positivity) (Real.exp_pos _).ne', Real.log_pow, Real.log_pow, Real.log_exp, mul_add,
    mul_div_cancel₀ _ hg.ne'] at h2
  linarith

end PlacedTensorLiouville.LiouvilleMeasureExtraction.CoreArithmeticNs2668
