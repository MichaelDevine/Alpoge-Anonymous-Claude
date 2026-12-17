module

public import Proofs.Matrix.MatrixTendstoEventually11
public import Proofs.Matrix.MatrixTendstoEventuallyDefs2
import Proofs.Finset.FinsetProdEq6
import Proofs.Topology.PrimeFilterExpLe6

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

theorem tendsto_filter_lem_12 : Tendsto (fun p : ℕ × ℕ => (p.1 : ℝ)) aux_sym_7389 atTop :=
  (tendsto_natCast_atTop_atTop.comp tendsto_fst).mono_left curry_le_prod

theorem filter_le_lem_4 : (auxDef_5681 : Filter (ℕ × ℕ)) ≤ aux_sym_7389 := Ultrafilter.of_le _

theorem tendsto_nhds_lem_129 (K : ℝ) :
    Tendsto (fun p : ℕ × ℕ => K / (p.1 : ℝ)) auxDef_5681 (𝓝 0) :=
  tendsto_const_nhds.div_atTop (tendsto_filter_lem_12.mono_left filter_le_lem_4)

omit [Fintype ρ] [Fintype κ] in
theorem aux_lem_20595 {s : aux_sym_10109 auxDef_9505 ρ κ} {Q : aux_sym_1917 auxDef_9505 → Prop} (hs : s.AuxNs91 Q) (β : κ → ℝ) :
    (s.aux_sym_2890 β).AuxNs91 Q := hs

theorem aux_sym_7123 {V : Type} {X Λ : V → Type} [Fintype V] [DecidableEq V]
    [∀ v, Fintype (X v)] (c : ∀ v, X v → Λ v) {T : (∀ v, X v) → ℚ} (hT : Integral T) (n : ℕ)
    (τ : ∀ v, Λ v → ℕ) : Integral (aux_decl_365 c T n τ) := fun z => by
  choose f hf using fun i => hT fun v => z v i
  unfold aux_decl_365; split_ifs
  exacts [⟨∏ i, f i, by simp [aux_sym_9569, hf]⟩, ⟨0, by simp⟩]

omit [DecidableEq ρ] in
theorem aux_eq_zero_lem_762 [IsEmpty ρ] (φ : AuxNs2581 (finsetDef_450 E)) (s : aux_sym_10109 auxDef_9505 ρ κ) (j : ℕ)
    (L : ℝ) : logFinsetCardDef_15 φ s I j L = 0 := by
  simp [logFinsetCardDef_15]

theorem aux_le_lem_8282 {φ ψ : AuxNs2581 (finsetDef_450 E)} {s : aux_sym_10109 auxDef_9505 ρ κ} {Q : aux_sym_1917 auxDef_9505 → Prop}
    (hs : s.AuxNs91 Q) {j : ℕ} (hj : #I ≤ j) (L : ℝ)
    (h : ∀ {X : finsetDef_450 E → Type} [∀ v, Fintype (X v)] (T : (∀ v, X v) → ℚ), Integral T →
      T ≠ 0 → φ.val T ≤ ψ.val T) : logFinsetCardDef_15 φ s I j L ≤ logFinsetCardDef_15 ψ s I j L := by
  classical
  rcases isEmpty_or_nonempty ρ with hρ | hρ
  · simp [logFinsetCardDef_15]
  unfold logFinsetCardDef_15
  gcongr
  exact φ.aux_le_lem_955 ψ (aux_ne_zero_lem_342 hs hj) _ fun n τ hp =>
    h _ (aux_sym_7123 _ (aux_lem_6884 s j) n τ) hp

omit [DecidableEq ρ] in
theorem sum_lem_222 (s : aux_sym_10109 auxDef_9505 ρ κ) (j : ℕ) (τ : finsetDef_450 E → κ ⊕ ρ → ℕ) :
    sumDef_80 (Λ := fun _ => κ ⊕ ρ) (finsetDef_121 s I E j) τ =
      ∑ i, auxDef_4518 τ i * s.β i - ∑ i, auxDef_4518 τ i * integralFinsetDef_2 (s.x i) I j := by
  simp [sumDef_80, finsetDef_121, Fintype.sum_sum_type, mul_sub, sum_sub_distrib, mul_comm]

def logFinsetCardDef_11 (φ : AuxNs2581 (finsetDef_450 E)) (s : aux_sym_10109 auxDef_9505 ρ κ) (I : Finset auxDef_9505) (j : ℕ) (L : ℝ) (n : ℕ)
    (τ : finsetDef_450 E → κ ⊕ ρ → ℕ) : ℝ :=
  (φ.val (aux_sym_1848 s I E j n τ) - ∑ i, auxDef_4518 τ i * integralFinsetDef_2 (s.x i) I j) / n -
    L * (Real.log (Fintype.card ρ) + aux_sym_2064 I j)

theorem card_sum_le_lem_46 (φ : AuxNs2581 (finsetDef_450 E)) (s : aux_sym_10109 auxDef_9505 ρ κ) {j n : ℕ} (L : ℝ)
    {τ : finsetDef_450 E → κ ⊕ ρ → ℕ} (hn : 0 < n) (h : aux_sym_1848 s I E j n τ ≠ 0) (β : κ → ℝ) :
    Fintype.card ρ * (logFinsetCardDef_11 φ s I j L n τ + ∑ i, auxDef_4518 τ i / n * β i) ≤
      logFinsetCardDef_15 φ (s.aux_sym_2890 β) I j L := by
  replace h : aux_sym_1848 (s.aux_sym_2890 β) I E j n τ ≠ 0 := h
  show (Fintype.card ρ : ℝ) * (logFinsetCardDef_11 φ (s.aux_sym_2890 β) I j L n τ +
    ∑ i, (auxDef_4518 τ i : ℝ) / n * (s.aux_sym_2890 β).β i) ≤ _
  generalize s.aux_sym_2890 β = t at h ⊢
  have key := φ.aux_le_lem_2868 _ (finsetDef_121 t I E j) _ n τ h
  rw [sum_lem_222] at key
  unfold logFinsetCardDef_15 logFinsetCardDef_11
  rw [aux_eq_lem_10506]
  refine mul_le_mul_of_nonneg_left ?_ (Nat.cast_nonneg _)
  simp only [div_mul_eq_mul_div, ← sum_div]
  rw [sub_add_eq_add_sub, sub_le_sub_iff_right, ← add_div,
    div_le_iff₀' (by exact_mod_cast hn)]
  linarith

structure AuxNs103 (φ : AuxNs2581 (finsetDef_450 E)) (s : aux_sym_10109 auxDef_9505 ρ κ) (I : Finset auxDef_9505) (j : ℕ) (L : ℝ) (n : ℕ)
    (τ : finsetDef_450 E → κ ⊕ ρ → ℕ) : Prop where
  pos : 0 < n
  ne : aux_sym_1848 s I E j n τ ≠ 0
  top : logFinsetCardDef_15 φ s I j L ≤
    Fintype.card ρ * (logFinsetCardDef_11 φ s I j L n τ + ∑ i, auxDef_4518 τ i / n * s.β i + 1 / L)

theorem aux_lem_25391 [Nonempty ρ] (φ : AuxNs2581 (finsetDef_450 E)) {s : aux_sym_10109 auxDef_9505 ρ κ}
    {Q : aux_sym_1917 auxDef_9505 → Prop} (hs : s.AuxNs91 Q) {j : ℕ} (hj : #I ≤ j) {L : ℝ} (hL : 0 < L) (C : ℝ) :
    ∃ n τ, AuxNs103 φ s I j L n τ ∧ C * Real.log (n + 1) ≤ n / L := by
  classical
  obtain ⟨n, -, hn, -, hl⟩ := AuxNs1352.log_le_lem_179
    (max C (φ.G * ∑ _v : finsetDef_450 E, (Fintype.card (κ ⊕ ρ) : ℝ))) (one_div_pos.2 hL) one_pos 0
  obtain ⟨τ, aux_sym_8036, ht⟩ := φ.aux_lem_187 (fun _ a => a.1) (finsetDef_121 s I E j) (aux_ne_zero_lem_342 hs hj) n
  rw [sum_lem_222] at ht
  have h_step_17229 : 0 ≤ Real.log (n + 1) := Real.log_nonneg (by simp)
  have hm := hl n le_rfl
  refine ⟨n, τ, ⟨hn, aux_sym_8036, ?_⟩, ?_⟩
  · unfold logFinsetCardDef_15 logFinsetCardDef_11
    rw [aux_eq_lem_10506]
    refine mul_le_mul_of_nonneg_left ?_ (Nat.cast_nonneg _)
    simp only [div_mul_eq_mul_div, ← sum_div]
    rw [sub_add_eq_add_sub, sub_add_eq_add_sub, sub_le_sub_iff_right, ← add_div,
      ← sub_le_iff_le_add, le_div_iff₀' (by exact_mod_cast hn)]
    linarith [(mul_le_mul_of_nonneg_right (le_max_right _ _) h_step_17229).trans hm]
  · rw [div_eq_mul_one_div]
    linarith [(mul_le_mul_of_nonneg_right (le_max_left _ _) h_step_17229).trans hm]

structure AuxNs2069 (v : Matrix ρ κ ℤ) (τ : finsetDef_450 E → κ ⊕ ρ → ℕ) (π : ρ → κ → ℕ) : Prop where
  supp : ∀ r i, v r i = 0 → π r i = 0
  row : ∀ r, ∑ i, π r i = auxDef_1875 τ r
  col : ∀ i, ∑ r, π r i = auxDef_4518 τ i

theorem aux_exists_lem_52 {s : aux_sym_10109 auxDef_9505 ρ κ} {j n : ℕ} {τ : finsetDef_450 E → κ ⊕ ρ → ℕ}
    (h : aux_sym_1848 s I E j n τ ≠ 0) : ∃ π, AuxNs2069 s.v τ π := by
  obtain ⟨r, i, -, ho⟩ := AuxNs4959.aux_exists_lem_334 h
  exact ⟨AuxNs4959.aux_sym_9001 r i, fun a c h0 =>
    AuxNs4959.aux_iff_lem_435.2 fun k ha hc => ho.ne k (by rw [ha, hc, h0]),
    fun a => (AuxNs4959.sum_eq_lem_28 r i a).trans (congrFun ho.row a),
    fun c => (AuxNs4959.sum_eq_lem_30 r i c).trans (congrFun ho.aux_sym_139 c)⟩

def aux_sym_2922 (π : ρ → κ → ℕ) (n : ℕ) : ρ → κ → ℝ := fun r i => π r i / n

section aux_sym_2922
variable {s : aux_sym_10109 auxDef_9505 ρ κ} {j n : ℕ} {τ : finsetDef_450 E → κ ⊕ ρ → ℕ} {π : ρ → κ → ℕ}

omit [DecidableEq ρ] in
theorem AuxNs2069.sum_eq_lem_561 (h : AuxNs2069 s.v τ π) (r : ρ) :
    ∑ i, aux_sym_2922 π n r i = auxDef_1875 τ r / n := by
  simp only [aux_sym_2922, ← sum_div, ← Nat.cast_sum, h.row]

omit [DecidableEq ρ] in
theorem AuxNs2069.sum_eq_lem_820 (h : AuxNs2069 s.v τ π) (i : κ) :
    ∑ r, aux_sym_2922 π n r i = auxDef_4518 τ i / n := by
  simp only [aux_sym_2922, ← sum_div, ← Nat.cast_sum, h.col]

omit [DecidableEq ρ] in
theorem AuxNs2069.sum_eq_lem_758 (h : AuxNs2069 s.v τ π) :
    sumDef_23 (aux_sym_2922 π n) = ∑ r, Real.negMulLog (auxDef_1875 τ r / n) := by
  simp only [sumDef_23, h.sum_eq_lem_561]

theorem AuxNs2069.aux_lem_30149 (h : AuxNs2069 s.v τ π) (hn : 0 < n)
    (h0 : aux_sym_1848 s I E j n τ ≠ 0) : AuxNs1735 s.v (aux_sym_2922 π n) where
  nonneg r i := by unfold aux_sym_2922; positivity
  supp r i aux_sym_6589 := by simp [aux_sym_2922, h.supp r i aux_sym_6589]
  total := by
    classical
    simp only [h.sum_eq_lem_561, ← sum_div, ← Nat.cast_sum, (sum_eq_lem_726 h0).2]
    exact div_self (Nat.cast_pos.2 hn).ne'
end aux_sym_2922

end aux_sym_4249.AuxNs65.AuxNs4245
