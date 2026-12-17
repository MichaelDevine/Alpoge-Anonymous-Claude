module

public import Proofs.Matrix.MatrixTendstoEventually2
public import Proofs.Matrix.MatrixTendstoEventuallyDefs

@[expose] public section

open Finset Filter Topology
noncomputable section
namespace aux_sym_4249.AuxNs65.AuxNs4245
variable {ρ κ : Type} [Fintype ρ] [DecidableEq ρ] [Fintype κ] {I : Finset auxDef_9505} {E : Finset ℝ}

theorem eventually_le_lem_6 : ∀ᶠ p in aux_sym_7389, (2 : ℝ) ≤ p.1 ∧ #I ≤ p.2 := by
  rw [aux_sym_7389, eventually_curry_iff]
  filter_upwards [eventually_ge_atTop 2] with L hL
  filter_upwards [Nat.hyperfilter_le_atTop (eventually_ge_atTop #I)] with j hj
  exact ⟨by exact_mod_cast hL, hj⟩

theorem tendsto_filter_lem_12 : Tendsto (fun p : ℕ × ℕ => (p.1 : ℝ)) aux_sym_7389 atTop := by
  refine tendsto_atTop.2 fun a => ?_
  rw [aux_sym_7389, eventually_curry_iff]
  filter_upwards [tendsto_natCast_atTop_atTop.eventually_ge_atTop a] with L hL
  exact Eventually.of_forall fun _ => hL

theorem filter_le_lem_4 : (auxDef_5681 : Filter (ℕ × ℕ)) ≤ aux_sym_7389 := Ultrafilter.of_le _

theorem tendsto_nhds_lem_129 (K : ℝ) : Tendsto (fun p : ℕ × ℕ => K / (p.1 : ℝ)) auxDef_5681 (𝓝 0) :=
  tendsto_const_nhds.div_atTop (tendsto_filter_lem_12.mono_left filter_le_lem_4)

omit [Fintype ρ] [Fintype κ] in
theorem aux_lem_20595 {s : aux_sym_10109 auxDef_9505 ρ κ} {Q : aux_sym_1917 auxDef_9505 → Prop} (hs : s.AuxNs91 Q) (β : κ → ℝ) :
    (s.aux_sym_2890 β).AuxNs91 Q := hs

theorem aux_sym_7123 {V : Type} {X Λ : V → Type} [Fintype V] [DecidableEq V] [∀ v, Fintype (X v)]
    (c : ∀ v, X v → Λ v) {T : (∀ v, X v) → ℚ} (hT : Integral T) (n : ℕ) (τ : ∀ v, Λ v → ℕ) :
    Integral (aux_decl_365 c T n τ) := by
  intro z
  unfold aux_decl_365
  split_ifs
  · exact hT.aux_sym_9569 n z
  · exact ⟨0, by simp⟩

omit [DecidableEq ρ] in
theorem aux_eq_zero_lem_762 [IsEmpty ρ] (φ : AuxNs2581 (finsetDef_450 E)) (s : aux_sym_10109 auxDef_9505 ρ κ) (j : ℕ) (L : ℝ) :
    logFinsetCardDef_15 φ s I j L = 0 := by simp [logFinsetCardDef_15]

theorem aux_le_lem_8282 {φ ψ : AuxNs2581 (finsetDef_450 E)} {s : aux_sym_10109 auxDef_9505 ρ κ} {Q : aux_sym_1917 auxDef_9505 → Prop} (hs : s.AuxNs91 Q) {j : ℕ}
    (hj : #I ≤ j) (L : ℝ) (h : ∀ {X : finsetDef_450 E → Type} [∀ v, Fintype (X v)] (T : (∀ v, X v) → ℚ), Integral T →
      T ≠ 0 → φ.val T ≤ ψ.val T) : logFinsetCardDef_15 φ s I j L ≤ logFinsetCardDef_15 ψ s I j L := by
  classical
  rcases isEmpty_or_nonempty ρ with hρ | hρ
  · simp [aux_eq_zero_lem_762]
  refine mul_le_mul_of_nonneg_left (sub_le_sub_right ?_ _) (Nat.cast_nonneg _)
  exact φ.aux_le_lem_955 ψ (aux_ne_zero_lem_342 hs hj) _ fun n τ hτ =>
    h _ (aux_sym_7123 _ (aux_lem_6884 s j) n τ) hτ

omit [DecidableEq ρ] in
theorem sum_lem_222 (s : aux_sym_10109 auxDef_9505 ρ κ) (j : ℕ) (τ : finsetDef_450 E → κ ⊕ ρ → ℕ) :
    sumDef_80 (Λ := fun _ => κ ⊕ ρ) (finsetDef_121 s I E j) τ =
      ∑ i, auxDef_4518 τ i * s.β i - ∑ i, auxDef_4518 τ i * integralFinsetDef_2 (s.x i) I j := by
  simp [sumDef_80, Fintype.sum_sum_type, finsetDef_121, ← sum_sub_distrib, mul_sub, mul_comm]

def logFinsetCardDef_11 (φ : AuxNs2581 (finsetDef_450 E)) (s : aux_sym_10109 auxDef_9505 ρ κ) (I : Finset auxDef_9505) (j : ℕ) (L : ℝ) (n : ℕ)
    (τ : finsetDef_450 E → κ ⊕ ρ → ℕ) : ℝ :=
  (φ.val (aux_sym_1848 s I E j n τ) - ∑ i, auxDef_4518 τ i * integralFinsetDef_2 (s.x i) I j) / n -
    L * (Real.log (Fintype.card ρ) + aux_sym_2064 I j)

theorem card_sum_le_lem_46 (φ : AuxNs2581 (finsetDef_450 E)) (s : aux_sym_10109 auxDef_9505 ρ κ) {j n : ℕ} (L : ℝ) {τ : finsetDef_450 E → κ ⊕ ρ → ℕ} (hn : 0 < n)
    (h : aux_sym_1848 s I E j n τ ≠ 0) (β : κ → ℝ) :
    Fintype.card ρ * (logFinsetCardDef_11 φ s I j L n τ + ∑ i, auxDef_4518 τ i / n * β i) ≤ logFinsetCardDef_15 φ (s.aux_sym_2890 β) I j L := by
  have hn' : (0 : ℝ) < n := by exact_mod_cast hn
  have h1 := φ.aux_le_lem_2868 (Λ := fun _ => κ ⊕ ρ) (fun _ a => a.1) (finsetDef_121 (s.aux_sym_2890 β) I E j) (aux_sym_2084 s I E j) n τ h
  rw [sum_lem_222, ← aux_eq_lem_10506, ← div_le_iff₀' hn'] at h1
  refine mul_le_mul_of_nonneg_left ?_ (Nat.cast_nonneg _)
  simp only [logFinsetCardDef_11, div_mul_eq_mul_div, ← sum_div]
  change (_ + (∑ i, auxDef_4518 τ i * β i - ∑ i, auxDef_4518 τ i * integralFinsetDef_2 (s.x i) I j)) / _ ≤
    φ.auxDef_2674 (aux_sym_2084 (s.aux_sym_2890 β) I E j) _ at h1
  rw [add_div, sub_div] at h1
  rw [sub_div]
  linarith

theorem log_le_lem_557 (C : ℝ) {η : ℝ} (hη : 0 < η) : ∃ n : ℕ, 0 < n ∧ C * Real.log (n + 1) ≤ η * n := by
  have h1 : Tendsto (fun n : ℕ => C * (Real.log ((n : ℝ) + 1) / n)) atTop (𝓝 (C * 0)) := by
    refine Tendsto.const_mul C ?_
    have h2 : Tendsto (fun n : ℕ => Real.log ((n : ℝ) + 1) ^ 1 / (1 * ((n : ℝ) + 1) + -1)) atTop (𝓝 0) :=
      (Real.tendsto_pow_log_div_mul_add_atTop 1 (-1) 1 one_ne_zero).comp
        (tendsto_atTop_add_const_right _ 1 tendsto_natCast_atTop_atTop)
    simpa using h2
  obtain ⟨n, hn, aux_sym_1930⟩ := ((h1.eventually (gt_mem_nhds (by simpa using hη))).and (eventually_gt_atTop 0)).exists
  refine ⟨n, aux_sym_1930, ?_⟩
  rw [← mul_div_assoc, div_lt_iff₀ (by exact_mod_cast aux_sym_1930)] at hn
  exact hn.le

structure AuxNs103 (φ : AuxNs2581 (finsetDef_450 E)) (s : aux_sym_10109 auxDef_9505 ρ κ) (I : Finset auxDef_9505) (j : ℕ) (L : ℝ) (n : ℕ)
    (τ : finsetDef_450 E → κ ⊕ ρ → ℕ) : Prop where
  pos : 0 < n
  ne : aux_sym_1848 s I E j n τ ≠ 0
  top : logFinsetCardDef_15 φ s I j L ≤ Fintype.card ρ * (logFinsetCardDef_11 φ s I j L n τ + ∑ i, auxDef_4518 τ i / n * s.β i + 1 / L)

theorem aux_lem_25391 [Nonempty ρ] (φ : AuxNs2581 (finsetDef_450 E)) {s : aux_sym_10109 auxDef_9505 ρ κ} {Q : aux_sym_1917 auxDef_9505 → Prop} (hs : s.AuxNs91 Q)
    {j : ℕ} (hj : #I ≤ j) {L : ℝ} (hL : 0 < L) (C : ℝ) :
    ∃ n τ, AuxNs103 φ s I j L n τ ∧ C * Real.log (n + 1) ≤ n / L := by
  classical
  set G := φ.G * ∑ _v : finsetDef_450 E, (Fintype.card (κ ⊕ ρ) : ℝ)
  obtain ⟨n, hn, aux_sym_5417⟩ := log_le_lem_557 (max C G) (one_div_pos.2 hL)
  have hn' : (0 : ℝ) < n := by exact_mod_cast hn
  have hl : 0 ≤ Real.log ((n : ℝ) + 1) := Real.log_nonneg (by linarith)
  obtain ⟨τ, hτ, htop⟩ := φ.aux_lem_187 (Λ := fun _ => κ ⊕ ρ) (fun _ a => a.1) (finsetDef_121 s I E j) (aux_ne_zero_lem_342 hs hj) n
  refine ⟨n, τ, ⟨hn, hτ, mul_le_mul_of_nonneg_left ?_ (Nat.cast_nonneg _)⟩, ?_⟩
  · rw [sum_lem_222, ← aux_eq_lem_10506, ← mul_assoc] at htop
    have h1 := htop.trans (add_le_add_right ((mul_le_mul_of_nonneg_right (le_max_right C G) hl).trans aux_sym_5417) _)
    rw [← le_div_iff₀' hn', add_div, mul_div_cancel_right₀ _ hn'.ne', add_div, sub_div] at h1
    simp only [logFinsetCardDef_11, div_mul_eq_mul_div, ← sum_div, sub_div]
    linarith
  · rw [div_eq_mul_one_div, mul_comm (n : ℝ)]
    exact (mul_le_mul_of_nonneg_right (le_max_left C G) hl).trans aux_sym_5417

structure AuxNs2069 (v : Matrix ρ κ ℤ) (τ : finsetDef_450 E → κ ⊕ ρ → ℕ) (π : ρ → κ → ℕ) : Prop where
  supp : ∀ r i, v r i = 0 → π r i = 0
  row : ∀ r, ∑ i, π r i = auxDef_1875 τ r
  col : ∀ i, ∑ r, π r i = auxDef_4518 τ i

theorem aux_exists_lem_52 {s : aux_sym_10109 auxDef_9505 ρ κ} {j n : ℕ} {τ : finsetDef_450 E → κ ⊕ ρ → ℕ} (h : aux_sym_1848 s I E j n τ ≠ 0) :
    ∃ π, AuxNs2069 s.v τ π := by
  classical
  obtain ⟨z, hz⟩ := Function.ne_iff.1 h
  simp only [aux_decl_365, Pi.zero_apply, ne_eq, ite_eq_right_iff, Classical.not_imp] at hz
  obtain ⟨hτ, hz⟩ := hz
  have hm (m : Fin n) : ∃ r i ω, (fun v => z v m) = aux_sym_3773 s I E j r i ω ∧ s.v r i ≠ 0 := by
    obtain ⟨r, -, h1⟩ := exists_ne_zero_of_sum_ne_zero (prod_ne_zero_iff.1 hz m (mem_univ m))
    obtain ⟨i, -, h2⟩ := exists_ne_zero_of_sum_ne_zero h1
    obtain ⟨ω, -, h3⟩ := exists_ne_zero_of_sum_ne_zero h2
    exact ⟨r, i, ω, by simpa using h3⟩
  choose r i ω h_step_26269 aux_sym_6589 using hm
  have hr (m : Fin n) : (z (.inl true) m).1 = .inr (r m) := congrArg Prod.fst (congrFun (h_step_26269 m) _)
  have hi (m : Fin n) : (z (.inl false) m).1 = .inl (i m) := congrArg Prod.fst (congrFun (h_step_26269 m) _)
  refine ⟨fun a c => #{m | r m = a ∧ i m = c}, fun a c h0 => ?_, fun a => ?_, fun c => ?_⟩
  · refine card_eq_zero.2 (filter_eq_empty_iff.2 fun m _ hm => aux_sym_6589 m ?_)
    rw [hm.1, hm.2, h0]
  · rw [auxDef_1875, ← hτ, card_eq_sum_card_fiberwise (f := i) (t := univ) fun _ _ => mem_univ _]
    exact sum_congr rfl fun c _ => congrArg card (by ext m; simp [hr])
  · rw [auxDef_4518, ← hτ, card_eq_sum_card_fiberwise (f := r) (t := univ) fun _ _ => mem_univ _]
    exact sum_congr rfl fun a _ => congrArg card (by ext m; simp [hi, and_comm])

def aux_sym_2922 (π : ρ → κ → ℕ) (n : ℕ) : ρ → κ → ℝ := fun r i => π r i / n

section aux_sym_2922
variable {s : aux_sym_10109 auxDef_9505 ρ κ} {j n : ℕ} {τ : finsetDef_450 E → κ ⊕ ρ → ℕ} {π : ρ → κ → ℕ}

omit [DecidableEq ρ] in
theorem AuxNs2069.sum_eq_lem_561 (h : AuxNs2069 s.v τ π) (r : ρ) : ∑ i, aux_sym_2922 π n r i = auxDef_1875 τ r / n := by
  simp only [aux_sym_2922, ← sum_div, ← h.row, Nat.cast_sum]

omit [DecidableEq ρ] in
theorem AuxNs2069.sum_eq_lem_820 (h : AuxNs2069 s.v τ π) (i : κ) : ∑ r, aux_sym_2922 π n r i = auxDef_4518 τ i / n := by
  simp only [aux_sym_2922, ← sum_div, ← h.col, Nat.cast_sum]

omit [DecidableEq ρ] in
theorem AuxNs2069.sum_eq_lem_758 (h : AuxNs2069 s.v τ π) :
    sumDef_23 (aux_sym_2922 π n) = ∑ r, Real.negMulLog (auxDef_1875 τ r / n) := by
  simp only [sumDef_23, h.sum_eq_lem_561]

theorem AuxNs2069.aux_lem_30149 (h : AuxNs2069 s.v τ π) (hn : 0 < n) (h0 : aux_sym_1848 s I E j n τ ≠ 0) :
    AuxNs1735 s.v (aux_sym_2922 π n) := by
  classical
  refine ⟨fun r i => by unfold aux_sym_2922; positivity, fun r i aux_sym_6589 => by simp [aux_sym_2922, h.supp r i aux_sym_6589], ?_⟩
  simp only [h.sum_eq_lem_561, ← sum_div]
  rw [← Nat.cast_sum, (sum_eq_lem_726 h0).2, div_self (by exact_mod_cast hn.ne')]
end aux_sym_2922

end aux_sym_4249.AuxNs65.AuxNs4245
