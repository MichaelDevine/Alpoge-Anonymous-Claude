module

public import Proofs.Topology.FilterLogFinsetLe6
public import Proofs.Finset.FinsetSum36

@[expose] public section

open Finset Filter Topology
noncomputable section
namespace aux_sym_4249.AuxNs65.AuxNs4565
variable {V M P : Type} {X : V → Type} [Fintype V] [DecidableEq V] [∀ v, Fintype (X v)] [Fintype M]
  [DecidableEq M] {T : M → (∀ v, X v) → ℚ} {S : Finset V} {m₀ : M}

omit [∀ v, Fintype (X v)] in
theorem aux_eq_lem_12249 {u₀ : V} (h_step_22970 : u₀ ∈ S) (z : ∀ v, X v × M) : finsetSumDef_51 S m₀ T z =
    if (∀ u ∈ S, (z u).2 = (z u₀).2) ∧ (∀ u ∉ S, (z u).2 = m₀) then T (z u₀).2 fun v => (z v).1
    else 0 := by
  rw [finsetSumDef_51, Finset.sum_eq_single (z u₀).2 (fun m _ hm => if_neg fun h => hm (h.1 u₀ h_step_22970).symm)
    (by simp)]

omit [∀ v, Fintype (X v)] in
theorem aux_ne_zero_lem_200 (hS : S.Nonempty) (hT : T m₀ ≠ 0) : finsetSumDef_51 S m₀ T ≠ 0 := by
  obtain ⟨x, hx⟩ := Function.ne_iff.1 hT
  exact Function.ne_iff.2 ⟨fun v => (x v, m₀), by
    rw [aux_eq_lem_12249 hS.choose_spec]; simpa using hx⟩

omit [Fintype V] in
theorem aux_nonempty_lem_55 (F : AuxStruct18 P) (y : V → P) (hg : 0 < F.g fun v : S => y v) :
    S.Nonempty := by
  rw [Finset.nonempty_iff_ne_empty]
  rintro rfl
  rw [AuxStruct18.g, F.aux_sym_10984 _ _ fun u => by simpa using u.2] at hg
  simp at hg

def slice (T : M → (∀ v, X v) → ℚ) (w : M → ∀ v, X v → ℝ) (c : V → ℝ) {n : ℕ} (ω : Fin n → M)
    (x : ∀ v, Fin n → X v) : ℚ :=
  open Classical in
  if ∀ v, ∑ i, w (ω i) v (x v i) = c v then ∏ i, T (ω i) fun v => x v i else 0

omit [Fintype M] in
theorem aux_eq_lem_2982 {n : ℕ} (ω : Fin n → M) {τ : M → ℕ} (h : ∀ m, #{i | ω i = m} = τ m) :
    ∃ e : (Σ m, Fin (τ m)) ≃ Fin n, ∀ p, ω (e p) = p.1 := by
  let f : ∀ m, Fin (τ m) ≃ {i // ω i = m} := fun m =>
    (Fintype.equivFinOfCardEq (by rw [Fintype.card_subtype, h])).symm
  exact ⟨(Equiv.sigmaCongrRight f).trans (Equiv.sigmaFiberEquiv ω), fun p => (f p.1 p.2).2⟩

theorem sum_lem_154 (w : M → ∀ v, X v → ℝ) {n : ℕ} (ω : Fin n → M) {τ : M → ℕ}
    (h : ∀ m, #{i | ω i = m} = τ m) (σ : M → ∀ v, X v → ℕ) :
    AuxNs451 (aux_decl_529 fun m => aux_decl_365 (fun _ a => a) (T m) (τ m) (σ m))
      (slice T w (fun v => ∑ m, ∑ l, w m v l * σ m v l) ω) := by
  obtain ⟨e, he⟩ := aux_eq_lem_2982 ω h
  refine aux_lem_9178 (fun v z => ∀ m, AuxNs1568 (z m) (σ m v))
    (fun v z i => z (e.symm i).1 (e.symm i).2)
    (fun x hx => ?_) fun x hx v m => (aux_ne_zero_lem_631 (prod_ne_zero_iff.1 hx m (mem_univ _))).1 v
  have hω : ∀ i, ω i = (e.symm i).1 := fun i => by rw [← he, e.apply_symm_apply]
  have key : ∀ v, ∑ i, w (ω i) v (x v (e.symm i).1 (e.symm i).2) = ∑ m, ∑ l, w m v l * σ m v l :=
    fun v => by
      simp only [hω]
      exact (e.symm.sum_comp fun p => w p.1 v (x v p.1 p.2)).trans
        ((Fintype.sum_sigma _).trans (sum_congr rfl fun m _ => (hx v m).sum_lem_2 (w m v)))
  simp only [slice]
  rw [if_pos key]
  simp only [hω, aux_decl_529]
  refine Eq.trans ?_ (e.symm.prod_comp fun p : Σ m, Fin (τ m) => T p.1 fun v => x v p.1 p.2).symm
  rw [Fintype.prod_sigma]
  exact prod_congr rfl fun m _ => by rw [aux_sym_760, if_pos fun v => hx v m]; rfl

theorem sum_le_lem_293 (φ : AuxNs2581 V) (hS : S.Nonempty) (hT : T m₀ ≠ 0) (wt : ∀ v, X v × M → ℝ)
    (c : V → ℝ) {n : ℕ} {W : Type} [Fintype W] [DecidableEq W] (word : W → Fin n → M)
    (h_step_33896 : Function.Injective word) (h_step_36316 : W)
    (h0 : slice T (fun m v a => wt v (a, if v ∈ S then m else m₀)) c (word h_step_36316) ≠ 0) :
    φ.val (finsetSumDef_51 S h_step_36316 fun ω =>
        slice T (fun m v a => wt v (a, if v ∈ S then m else m₀)) c (word ω)) + ∑ v, c v ≤
      n * φ.auxDef_2674 (finsetSumDef_51 S m₀ T) wt := by
  obtain ⟨u₀, h_step_22970⟩ := hS
  have supp : ∀ z : ∀ v, (Fin n → X v) × W,
      finsetSumDef_51 S h_step_36316 (fun ω => slice T (fun m v a => wt v (a, if v ∈ S then m else m₀)) c (word ω)) z
        ≠ 0 →
      ∀ v, (v ∉ S → (z v).2 = h_step_36316) ∧
        ∑ i, wt v ((z v).1 i, if v ∈ S then word (z v).2 i else m₀) = c v := by
    intro z hz
    rw [aux_eq_lem_12249 h_step_22970] at hz
    split_ifs at hz with hc
    · simp only [slice] at hz
      split_ifs at hz with hs
      · refine fun v => ⟨hc.2 v, ?_⟩
        rw [← hs v]
        by_cases aux_sym_6589 : v ∈ S <;> simp [aux_sym_6589, hc.1 v]
      · exact absurd rfl hz
    · exact absurd rfl hz
  refine φ.le_of_sum_lem_16 (aux_ne_zero_lem_200 ⟨u₀, h_step_22970⟩ hT) wt (aux_ne_zero_lem_200 (m₀ := h_step_36316)
    (T := fun ω => slice T (fun m v a => wt v (a, if v ∈ S then m else m₀)) c (word ω))
    ⟨u₀, h_step_22970⟩ h0)
    (fun v a => (v ∉ S → a.2 = h_step_36316) ∧ ∑ i, wt v (a.1 i, if v ∈ S then word a.2 i else m₀) = c v)
    (fun v a i => (a.1 i, if v ∈ S then word a.2 i else m₀)) (fun z hp => ?_) supp
    fun z hz => le_of_eq (sum_congr rfl fun v _ => (supp z hz v).2.symm)
  simp only [aux_sym_9569, aux_eq_lem_12249 h_step_22970, slice]
  by_cases h_step_30175 : ∀ u ∈ S, (z u).2 = (z u₀).2
  · rw [if_pos ⟨h_step_30175, fun v aux_sym_6589 => (hp v).1 aux_sym_6589⟩, if_pos fun v => ?_]
    · refine prod_congr rfl fun i _ => ?_
      rw [if_pos ⟨fun u hu => by simp [hu, h_step_22970, h_step_30175 u hu], fun u hu => by simp [hu]⟩]
      simp [h_step_22970]
    · rw [← (hp v).2]
      by_cases aux_sym_6589 : v ∈ S <;> simp [aux_sym_6589, h_step_30175 v]
  · rw [if_neg fun h => h_step_30175 h.1]
    push_neg at h_step_30175
    obtain ⟨u, hu, aux_sym_8036⟩ := h_step_30175
    obtain ⟨i, hi⟩ := Function.ne_iff.1 (h_step_33896.ne aux_sym_8036)
    exact (prod_eq_zero (mem_univ i) (if_neg fun h => hi (by simpa [hu, h_step_22970] using h.1 u hu))).symm

theorem sum_le_lem_466 (E : M → ℝ) (n : ℕ) {B : ℝ} (hB : 0 ≤ B)
    (h : ∀ h_step_36316 : Fin n → M,
      #{ω : Fin n → M | ∀ m, #{i | ω i = m} = #{i | h_step_36316 i = m}} * ∏ i, E (h_step_36316 i) ≤ B) :
    (∑ m, E m) ^ n ≤ (n + 1) ^ Fintype.card M * B := by
  let t : (Fin n → M) → M → Fin (n + 1) := fun ω m =>
    ⟨#{i | ω i = m}, Nat.lt_succ_of_le ((card_filter_le _ _).trans_eq (card_fin n))⟩
  have hp : ∀ ω : Fin n → M, ∏ i, E (ω i) = ∏ m, E m ^ #{i | ω i = m} := fun ω => by
    rw [← prod_fiberwise univ ω]
    exact prod_congr rfl fun m _ => prod_eq_pow_card fun i hi => by rw [(mem_filter.1 hi).2]
  rw [Fintype.sum_pow, ← sum_fiberwise univ t]
  calc _ ≤ ∑ h_step_19962 : M → Fin (n + 1), B := sum_le_sum fun τ _ => ?_
    _ = _ := by simp
  by_cases aux_sym_8036 : (univ.filter fun ω => t ω = τ).Nonempty
  · obtain ⟨h_step_36316, h_step_46737⟩ := aux_sym_8036
    have hf : (univ.filter fun ω => t ω = τ) =
        univ.filter fun ω : Fin n → M => ∀ m, #{i | ω i = m} = #{i | h_step_36316 i = m} := by
      ext ω
      simp only [mem_filter, mem_univ, true_and, ← (mem_filter.1 h_step_46737).2, t, funext_iff, Fin.ext_iff]
    have hc : ∀ ω ∈ ({ω : Fin n → M | ∀ m, #{i | ω i = m} = #{i | h_step_36316 i = m}} : Finset _),
        ∏ i, E (ω i) = ∏ i, E (h_step_36316 i) := fun ω hω => by
      rw [hp, hp h_step_36316]
      exact prod_congr rfl fun m _ => by rw [(mem_filter.1 hω).2 m]
    rw [hf, sum_congr rfl hc, sum_const, nsmul_eq_mul]
    exact h h_step_36316
  · rw [not_nonempty_iff_eq_empty.1 aux_sym_8036, sum_empty]
    exact hB

variable (F : AuxStruct18 P)

theorem log_card_le_lem_4 (y : V → P) (hS : S.Nonempty) (hT : ∀ m, T m ≠ 0) (wt : ∀ v, X v × M → ℝ) {n : ℕ}
    (h_step_36316 : Fin n → M) :
    ∑ i, (auxDef_11793 F y).auxDef_2674 (T (h_step_36316 i)) (fun v a => wt v (a, if v ∈ S then h_step_36316 i else m₀)) +
      (F.g fun v : S => y v) * Real.log #{ω : Fin n → M | ∀ m, #{i | ω i = m} = #{i | h_step_36316 i = m}} ≤
      n * (auxDef_11793 F y).auxDef_2674 (finsetSumDef_51 S m₀ T) wt +
        F.g y * (∑ v, (Fintype.card (X v) : ℝ)) * Fintype.card M * Real.log (n + 1) := by
  choose σ h_step_41279 hσ using fun m => (auxDef_11793 F y).aux_lem_187 (fun _ a => a)
    (fun v a => wt v (a, if v ∈ S then m else m₀)) (hT m) #{i | h_step_36316 i = m}
  let W := {ω : Fin n → M // ∀ m, #{i | ω i = m} = #{i | h_step_36316 i = m}}
  let c : V → ℝ := fun v => ∑ m, ∑ l, wt v (l, if v ∈ S then m else m₀) * σ m v l
  have hR := fun ω : W =>
    sum_lem_154 (T := T) (fun m v a => wt v (a, if v ∈ S then m else m₀)) ω.1 ω.2 σ
  have hU : ∀ ω : W, slice T (fun m v a => wt v (a, if v ∈ S then m else m₀)) c ω.1 ≠ 0 :=
    fun ω hω => by
    simp only [c] at hω
    choose x hx using fun m => Function.ne_iff.1 (h_step_41279 m)
    obtain ⟨A, hA⟩ := hR ω
    exact prod_ne_zero_iff.2 (fun m _ => hx m) ((hA fun v m => x m v).trans (by simp [hω, aux_decl_727]))
  have hchain := F.aux_decl_49 _ y S hS (fun ω => ⟨hU ω, F.aux_sym_81 (hR ω) y⟩) ⟨h_step_36316, fun _ => rfl⟩
  have aux_sym_1515 := sum_le_lem_293 (auxDef_11793 F y) hS (hT m₀) wt c Subtype.val Subtype.val_injective
    ⟨h_step_36316, fun _ => rfl⟩ (hU _)
  have hc : ∑ v, c v = ∑ m, sumDef_80 (fun v a => wt v (a, if v ∈ S then m else m₀)) (σ m) := sum_comm
  have hsum := sum_le_sum fun m (_ : m ∈ univ) => (hσ m).trans (add_le_add le_rfl
    (mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left (Real.log_le_log (y := n + 1)
      (by positivity) (by gcongr; exact_mod_cast (card_filter_le _ _).trans_eq (card_fin n))) (by
        positivity))
      (F.aux_sym_342 y)))
  rw [F.aux_decl_529 _ h_step_41279] at hchain
  simp only [sum_add_distrib, sum_const, card_univ, nsmul_eq_mul] at hsum
  unfold finsetSumDef_51 at aux_sym_1515 ⊢
  rw [sum_eq_lem_217 (fun m => (auxDef_11793 F y).auxDef_2674 (T m) fun v a => wt v (a, if v ∈ S then m else m₀)) h_step_36316,
    Fintype.card_subtype] at *
  simp only [aux_eq_lem_4486, aux_eq_lem_11016, mul_comm (Nat.cast _)] at *
  linarith

theorem exp_log_le_lem_106 (y : V → P) (hT : ∀ m, T m ≠ 0) (hg : 0 < F.g fun v : S => y v)
    (wt : ∀ v, X v × M → ℝ) :
    (F.g fun v : S => y v) * Real.log (∑ m, Real.exp
      ((auxDef_11793 F y).auxDef_2674 (T m) (fun v a => wt v (a, if v ∈ S then m else m₀)) /
        F.g fun v : S => y v)) ≤
      (auxDef_11793 F y).auxDef_2674 (finsetSumDef_51 S m₀ T) wt := by
  have hS := aux_nonempty_lem_55 F y hg
  set g := F.g fun v : S => y v
  set C := F.g y * (∑ v, (Fintype.card (X v) : ℝ)) * Fintype.card M
  refine le_of_log_lem_17 (C := C + g * Fintype.card M) fun n => ?_
  have : Nonempty M := ⟨m₀⟩
  have key := sum_le_lem_466 (fun m => Real.exp ((auxDef_11793 F y).auxDef_2674 (T m)
    (fun v a => wt v (a, if v ∈ S then m else m₀)) / g)) n (Real.exp_pos _).le
    (B := Real.exp ((n * (auxDef_11793 F y).auxDef_2674 (finsetSumDef_51 S m₀ T) wt + C * Real.log (n + 1)) / g))
    fun h_step_36316 => by
      have hc := log_card_le_lem_4 (m₀ := m₀) F y hS hT wt h_step_36316
      have hpos : (0 : ℝ) < #{ω : Fin n → M | ∀ m, #{i | ω i = m} = #{i | h_step_36316 i = m}} := by
        exact_mod_cast card_pos.2 ⟨h_step_36316, mem_filter.2 ⟨mem_univ _, fun _ => rfl⟩⟩
      rw [← Real.exp_sum, ← Real.exp_log hpos, ← Real.exp_add, Real.exp_le_exp, ← sum_div,
        le_div_iff₀ hg,
        add_mul, div_mul_cancel₀ _ hg.ne']
      linarith
  have h1 := Real.log_le_log (by positivity) key
  rw [Real.log_pow, Real.log_mul (by positivity) (Real.exp_pos _).ne', Real.log_pow,
    Real.log_exp] at h1
  have h2 := mul_le_mul_of_nonneg_left h1 hg.le
  rw [mul_add, mul_div_cancel₀ _ hg.ne'] at h2
  nlinarith

end aux_sym_4249.AuxNs65.AuxNs4565
