module

public import Proofs.Topology.TendstoNhdsFilterLe9
public import Proofs.Finset.FinsetSum13

@[expose] public section

open Finset Filter Topology
noncomputable section
namespace aux_sym_4249.AuxNs65.AuxNs4565
variable {V M P : Type} {X : V → Type} [Fintype V] [DecidableEq V] [∀ v, Fintype (X v)] [Fintype M]
  [DecidableEq M] {T : M → (∀ v, X v) → ℚ} {S : Finset V} {m₀ : M}

omit [∀ v, Fintype (X v)] in
theorem aux_eq_lem_12249 {u₀ : V} (h_step_22970 : u₀ ∈ S) (z : ∀ v, X v × M) : finsetSumDef_51 S m₀ T z =
    if (∀ u ∈ S, (z u).2 = (z u₀).2) ∧ (∀ u ∉ S, (z u).2 = m₀) then T (z u₀).2 fun v => (z v).1 else 0 :=
  sum_eq_single _ (fun _ _ hm => ite_eq_right fun h => hm (h.1 u₀ h_step_22970).symm) fun h => (h (mem_univ _)).elim

omit [∀ v, Fintype (X v)] in
theorem aux_ne_zero_lem_200 (hS : S.Nonempty) (hT : T m₀ ≠ 0) : finsetSumDef_51 S m₀ T ≠ 0 := by
  obtain ⟨x, hx⟩ := Function.ne_iff.1 hT
  obtain ⟨u₀, h_step_22970⟩ := hS
  refine Function.ne_iff.2 ⟨fun v => (x v, m₀), ?_⟩
  rw [aux_eq_lem_12249 h_step_22970]
  exact ite_ne_right_iff.2 ⟨⟨fun _ _ => rfl, fun _ _ => rfl⟩, hx⟩

omit [Fintype V] in
theorem aux_nonempty_lem_55 (F : AuxStruct18 P) (y : V → P) (hg : 0 < F.g fun v : S => y v) : S.Nonempty := by
  refine nonempty_iff_ne_empty.2 fun h => hg.ne' ?_
  subst h
  rw [AuxStruct18.g, F.aux_sym_10984 _ _ fun u => (notMem_empty _ u.2).elim, zero_div]

def slice (T : M → (∀ v, X v) → ℚ) (w : M → ∀ v, X v → ℝ) (c : V → ℝ) {n : ℕ} (ω : Fin n → M)
    (x : ∀ v, Fin n → X v) : ℚ :=
  open Classical in
  if ∀ v, ∑ i, w (ω i) v (x v i) = c v then ∏ i, T (ω i) fun v => x v i else 0

omit [Fintype M] in
theorem aux_eq_lem_2982 {n : ℕ} (ω : Fin n → M) {τ : M → ℕ} (h : ∀ m, #{i | ω i = m} = τ m) :
    ∃ e : (Σ m, Fin (τ m)) ≃ Fin n, ∀ p, ω (e p) = p.1 := by
  have e m : Fin (τ m) ≃ {i // ω i = m} := (Fintype.equivFinOfCardEq (by rw [Fintype.card_subtype, h])).symm
  exact ⟨(Equiv.sigmaCongrRight e).trans (Equiv.sigmaFiberEquiv ω), fun p => (e p.1 p.2).2⟩

theorem sum_lem_154 (w : M → ∀ v, X v → ℝ) {n : ℕ} (ω : Fin n → M) {τ : M → ℕ} (h : ∀ m, #{i | ω i = m} = τ m)
    (σ : M → ∀ v, X v → ℕ) : AuxNs451 (aux_decl_529 fun m => aux_decl_365 (fun _ a => a) (T m) (τ m) (σ m))
      (slice T w (fun v => ∑ m, ∑ l, w m v l * σ m v l) ω) := by
  obtain ⟨e, he⟩ := aux_eq_lem_2982 ω h
  refine aux_lem_9178 (fun v a => ∀ m, AuxNs1568 (a m) (σ m v)) (fun _ a i => a (e.symm i).1 (e.symm i).2)
    (fun z hz => ?_) fun z hz v m => (aux_ne_zero_lem_631 (prod_ne_zero_iff.1 hz m (mem_univ m))).1 v
  rw [slice, ite_eq_left fun v => ?_, ← e.prod_comp, Fintype.prod_sigma]
  · refine prod_congr rfl fun m _ => ?_
    refine (aux_sym_760 ..).trans ((ite_eq_left fun v => hz v m).trans ?_)
    exact prod_congr rfl fun j _ => by rw [he, e.symm_apply_apply]
  · rw [← e.sum_comp, Fintype.sum_sigma]
    refine sum_congr rfl fun m _ => ?_
    rw [← (hz v m).sum_lem_2]
    exact sum_congr rfl fun j _ => by rw [he, e.symm_apply_apply]

theorem sum_le_lem_293 (φ : AuxNs2581 V) (hS : S.Nonempty) (hT : T m₀ ≠ 0) (wt : ∀ v, X v × M → ℝ) (c : V → ℝ) {n : ℕ}
    {W : Type} [Fintype W] [DecidableEq W] (word : W → Fin n → M) (h_step_33896 : Function.Injective word) (h_step_36316 : W)
    (h0 : slice T (fun m v a => wt v (a, if v ∈ S then m else m₀)) c (word h_step_36316) ≠ 0) :
    φ.val (finsetSumDef_51 S h_step_36316 fun ω => slice T (fun m v a => wt v (a, if v ∈ S then m else m₀)) c (word ω)) + ∑ v, c v ≤
      n * φ.auxDef_2674 (finsetSumDef_51 S m₀ T) wt := by
  obtain ⟨u₀, h_step_22970⟩ := id hS
  have key (z : ∀ v, (Fin n → X v) × W) (hz : finsetSumDef_51 S h_step_36316 (fun ω =>
      slice T (fun m v a => wt v (a, if v ∈ S then m else m₀)) c (word ω)) z ≠ 0) (v : V) :
      (v ∉ S → (z v).2 = h_step_36316) ∧ ∑ i, wt v ((z v).1 i, if v ∈ S then word (z v).2 i else m₀) = c v := by
    rw [aux_eq_lem_12249 h_step_22970] at hz
    obtain ⟨⟨h1, h2⟩, h3⟩ := ite_ne_right_iff.1 hz
    refine ⟨h2 v, Eq.trans (sum_congr rfl fun i _ => ?_) ((ite_ne_right_iff.1 h3).1 v)⟩
    exact congrArg (fun m => wt v ((z v).1 i, m)) (ite_congr rfl (fun aux_sym_6589 => by rw [h1 v aux_sym_6589]) fun _ => rfl)
  refine φ.le_of_sum_lem_16 (Z := fun v => (Fin n → X v) × W) (aux_ne_zero_lem_200 hS hT) wt
    (aux_ne_zero_lem_200 (m₀ := h_step_36316) hS (by exact h0))
    (fun v a => (v ∉ S → a.2 = h_step_36316) ∧ ∑ i, wt v (a.1 i, if v ∈ S then word a.2 i else m₀) = c v)
    (fun v a i => (a.1 i, if v ∈ S then word a.2 i else m₀)) (fun z hz => ?_) key
    fun z hz => (sum_congr rfl fun v _ => (key z hz v).2).ge
  simp only [aux_sym_9569, aux_eq_lem_12249 h_step_22970, h_step_22970, ite_true]
  by_cases h : ∀ u ∈ S, (z u).2 = (z u₀).2
  · rw [ite_eq_left ⟨h, fun u hu => (hz u).1 hu⟩, slice, ite_eq_left fun v => ?_]
    · exact prod_congr rfl fun i _ => (ite_eq_left
        ⟨fun u hu => by rw [ite_eq_left hu, h u hu], fun u hu => ite_eq_right hu⟩).symm
    · refine Eq.trans (sum_congr rfl fun i _ => ?_) (hz v).2
      exact congrArg (fun m => wt v ((z v).1 i, m)) (ite_congr rfl (fun aux_sym_6589 => by rw [h v aux_sym_6589]) fun _ => rfl)
  · rw [ite_eq_right fun h' => h h'.1]
    simp only [not_forall] at h
    obtain ⟨u, hu, h⟩ := h
    obtain ⟨i, hi⟩ := Function.ne_iff.1 (h_step_33896.ne h)
    exact (prod_eq_zero (mem_univ i) (ite_eq_right fun h' => hi ((ite_eq_left hu).symm.trans (h'.1 u hu)))).symm

theorem sum_le_lem_466 (E : M → ℝ) (n : ℕ) {B : ℝ} (hB : 0 ≤ B)
    (h : ∀ h_step_36316 : Fin n → M, #{ω : Fin n → M | ∀ m, #{i | ω i = m} = #{i | h_step_36316 i = m}} * ∏ i, E (h_step_36316 i) ≤ B) :
    (∑ m, E m) ^ n ≤ (n + 1) ^ Fintype.card M * B := by
  let ty (ω : Fin n → M) (m : M) : Fin (n + 1) :=
    ⟨#{i | ω i = m}, Nat.lt_succ_of_le ((card_filter_le ..).trans (card_fin n).le)⟩
  have hE (ω : Fin n → M) : ∏ i, E (ω i) = ∏ m, E m ^ (ty ω m : ℕ) := by
    rw [← prod_fiberwise univ ω]
    refine prod_congr rfl fun m _ => ?_
    rw [prod_congr rfl (g := fun _ => E m) fun i hi => by rw [(mem_filter.1 hi).2], prod_const]
  rw [← Fin.prod_const, Fintype.prod_sum, ← sum_fiberwise univ ty]
  refine (sum_le_card_nsmul _ _ B fun t _ => ?_).trans (by simp)
  rcases ({ω | ty ω = t} : Finset (Fin n → M)).eq_empty_or_nonempty with ht | ⟨h_step_36316, ht⟩
  · rwa [ht, sum_empty]
  · obtain rfl := (mem_filter.1 ht).2
    rw [sum_congr rfl (g := fun _ => ∏ i, E (h_step_36316 i)) fun ω hω => by rw [hE, hE, (mem_filter.1 hω).2], sum_const,
      nsmul_eq_mul]
    refine le_of_eq_of_le ?_ (h h_step_36316)
    simp only [ty, funext_iff, Fin.mk.injEq]

variable (F : AuxStruct18 P)

theorem log_card_le_lem_4 (y : V → P) (hS : S.Nonempty) (hT : ∀ m, T m ≠ 0) (wt : ∀ v, X v × M → ℝ) {n : ℕ} (h_step_36316 : Fin n → M) :
    ∑ i, (auxDef_11793 F y).auxDef_2674 (T (h_step_36316 i)) (fun v a => wt v (a, if v ∈ S then h_step_36316 i else m₀)) + (F.g fun v : S => y v) *
      Real.log #{ω : Fin n → M | ∀ m, #{i | ω i = m} = #{i | h_step_36316 i = m}} ≤ n * (auxDef_11793 F y).auxDef_2674 (finsetSumDef_51 S m₀ T) wt +
        F.g y * (∑ v, (Fintype.card (X v) : ℝ)) * Fintype.card M * Real.log (n + 1) := by
  set w : M → ∀ v, X v → ℝ := fun m v a => wt v (a, if v ∈ S then m else m₀)
  set τ : M → ℕ := fun m => #{i | h_step_36316 i = m}
  choose σ hσ htop using fun m => (auxDef_11793 F y).aux_lem_187 (fun _ a => a) (w m) (hT m) (τ m)
  set c : V → ℝ := fun v => ∑ m, ∑ l, w m v l * σ m v l
  have hres (ω : {ω : Fin n → M // ∀ m, #{i | ω i = m} = τ m}) := sum_lem_154 (T := T) w ω.1 ω.2 σ
  have aux_sym_8036 (ω : {ω : Fin n → M // ∀ m, #{i | ω i = m} = τ m}) := (hres ω).aux_sym_356 (aux_ne_zero_lem_475 hσ)
  have h1 := F.aux_decl_49 (fun ω : {ω : Fin n → M // ∀ m, #{i | ω i = m} = τ m} => slice T w c ω.1) y S hS
    (fun ω => ⟨aux_sym_8036 ω, (F.aux_decl_529 _ hσ y).ge.trans (F.aux_sym_81 (hres ω) y)⟩) ⟨h_step_36316, fun _ => rfl⟩
  have h2 := sum_le_lem_293 (auxDef_11793 F y) hS (hT m₀) wt c
    (Subtype.val : {ω : Fin n → M // ∀ m, #{i | ω i = m} = τ m} → _) Subtype.val_injective ⟨h_step_36316, fun _ => rfl⟩
    (aux_sym_8036 _)
  have h3 : ∑ i, (auxDef_11793 F y).auxDef_2674 (T (h_step_36316 i)) (w (h_step_36316 i)) ≤
      ∑ m, (F.val (aux_sym_2072 (aux_decl_365 (fun _ a => a) (T m) (τ m) (σ m)) y) + sumDef_80 (w m) (σ m) +
        F.g y * (∑ v, (Fintype.card (X v) : ℝ)) * Real.log (n + 1)) := by
    rw [sum_eq_lem_217 (fun m => (auxDef_11793 F y).auxDef_2674 (T m) (w m)) h_step_36316]
    refine sum_le_sum fun m _ => (mul_comm ..).trans_le ((htop m).trans ?_)
    have hτ : (τ m : ℝ) ≤ n := Nat.cast_le.2 ((card_filter_le ..).trans (card_fin n).le)
    have hg := F.aux_sym_342 y
    rw [aux_eq_lem_4486, aux_eq_lem_11016, mul_assoc (F.g y)]
    gcongr
  have h4 : ∑ m, sumDef_80 (w m) (σ m) = ∑ v, c v := sum_comm
  rw [Fintype.card_subtype] at h1
  rw [sum_add_distrib, sum_add_distrib, h4, sum_const, card_univ, nsmul_eq_mul] at h3
  have h5 := add_le_add h1 (le_refl (∑ v, c v)) |>.trans h2
  linarith

theorem exp_log_le_lem_106 (y : V → P) (hT : ∀ m, T m ≠ 0) (hg : 0 < F.g fun v : S => y v) (wt : ∀ v, X v × M → ℝ) :
    (F.g fun v : S => y v) * Real.log (∑ m, Real.exp
      ((auxDef_11793 F y).auxDef_2674 (T m) (fun v a => wt v (a, if v ∈ S then m else m₀)) / F.g fun v : S => y v)) ≤
      (auxDef_11793 F y).auxDef_2674 (finsetSumDef_51 S m₀ T) wt := by
  have h_step_7797 := fun n => log_card_le_lem_4 (m₀ := m₀) (n := n) F y (aux_nonempty_lem_55 F y hg) hT wt
  set g := F.g fun v : S => y v
  set γ : M → ℝ := fun m => (auxDef_11793 F y).auxDef_2674 (T m) fun v a => wt v (a, if v ∈ S then m else m₀)
  set Γ := (auxDef_11793 F y).auxDef_2674 (finsetSumDef_51 S m₀ T) wt
  set C := F.g y * (∑ v, (Fintype.card (X v) : ℝ)) * Fintype.card M
  refine le_of_log_lem_17 (C := C + g * Fintype.card M) fun n => ?_
  have h1 := sum_le_lem_466 (fun m => Real.exp (γ m / g)) n (Real.exp_pos ((n * Γ + C * Real.log (n + 1)) / g)).le
    fun h_step_36316 => by
      have hpos : (0 : ℝ) < #{ω : Fin n → M | ∀ m, #{i | ω i = m} = #{i | h_step_36316 i = m}} :=
        Nat.cast_pos.2 (card_pos.2 ⟨h_step_36316, mem_filter.2 ⟨mem_univ _, fun _ => rfl⟩⟩)
      rw [← Real.exp_log hpos, ← Real.exp_sum, ← Real.exp_add, Real.exp_le_exp, ← sum_div, le_div_iff₀ hg, add_mul,
        div_mul_cancel₀ _ hg.ne']
      linarith [h_step_7797 n h_step_36316]
  have hsum : 0 < ∑ m, Real.exp (γ m / g) := sum_pos (fun _ _ => Real.exp_pos _) ⟨m₀, mem_univ _⟩
  have h2 := mul_le_mul_of_nonneg_left (Real.log_le_log (pow_pos hsum n) h1) hg.le
  rw [Real.log_mul (by positivity) (Real.exp_pos _).ne', Real.log_pow, Real.log_pow, Real.log_exp, mul_add,
    mul_div_cancel₀ _ hg.ne'] at h2
  linarith

end aux_sym_4249.AuxNs65.AuxNs4565
