module

public import Proofs.Measure.MeasureFilterLog

@[expose] public section

open Filter Topology Finset
noncomputable section
namespace aux_sym_4249.AuxNs1997
open aux_sym_10343

variable {Ω Ω' α β ι : Type*} [Fintype Ω] [Fintype Ω']

theorem aux_lem_780 (p : Ω → Prop) [DecidablePred p] : aux_sym_297 p = #(univ.filter p) / Fintype.card Ω := by
  unfold aux_sym_297; congr

theorem aux_eq_lem_4678 {p q : Ω → Prop} (h : ∀ ω, p ω ↔ q ω) : aux_sym_297 p = aux_sym_297 q :=
  congrArg aux_sym_297 (funext fun ω => propext (h ω))

theorem aux_le_lem_3747 {p q : Ω → Prop} (h : ∀ ω, p ω → q ω) : aux_sym_297 p ≤ aux_sym_297 q := by
  classical
  rw [aux_lem_780, aux_lem_780]
  gcongr
  exact h _

theorem sum_le_lem_240 (s : Finset ι) (p : ι → Ω → Prop) : aux_sym_297 (fun ω => ∃ i ∈ s, p i ω) ≤ ∑ i ∈ s, aux_sym_297 (p i) := by
  classical
  simp only [aux_lem_780, ← sum_div]
  have : (univ.filter fun ω => ∃ i ∈ s, p i ω) = s.biUnion fun i => univ.filter (p i) := by
    ext ω; simp
  rw [this]
  gcongr
  exact_mod_cast card_biUnion_le

theorem aux_eq_lem_11091 (e : Ω ≃ Ω') (p : Ω' → Prop) : aux_sym_297 (fun ω => p (e ω)) = aux_sym_297 p := by
  classical
  rw [aux_lem_780, aux_lem_780, Fintype.card_congr e]
  congr 2
  exact card_equiv e (by simp)

theorem sum_eq_lem_399 [Fintype β] (A : Ω → β) (p : β → Prop) [DecidablePred p] :
    aux_sym_297 (fun ω => p (A ω)) = ∑ b with p b, aux_sym_297 fun ω => A ω = b := by
  classical
  simp only [aux_lem_780, ← sum_div]
  congr 1
  rw [card_eq_sum_card_fiberwise (f := A) (t := univ.filter p) (fun ω hω => by simpa using hω), Nat.cast_sum]
  refine sum_congr rfl fun b hb => ?_
  congr 2
  ext ω
  simpa using fun h : A ω = b => h ▸ (mem_filter.1 hb).2

theorem card_eq_lem_54 (h_step_36316 : Ω) : aux_sym_297 (fun ω => ω = h_step_36316) = 1 / Fintype.card Ω := by
  classical
  have : (univ.filter fun ω => ω = h_step_36316) = {h_step_36316} := by ext ω; simp
  rw [aux_lem_780, this, card_singleton, Nat.cast_one]

theorem aux_eq_lem_6506 {G G' : Type*} [AddGroup G] [AddGroup G'] [Fintype G] [Fintype G'] (f : G →+ G')
    (hf : Function.Surjective f) (p : G' → Prop) : aux_sym_297 (fun a => p (f a)) = aux_sym_297 p := by
  classical
  have fib : ∀ b, aux_sym_297 (fun a => f a = b) = aux_sym_297 fun a => f a = 0 := fun b => by
    rw [aux_lem_780, aux_lem_780, AddMonoidHom.card_fiber_eq_of_mem_range f (hf b) (hf 0)]
  have one : (1 : ℝ) = Fintype.card G' * aux_sym_297 fun a => f a = 0 := by
    have := sum_eq_lem_399 f fun _ => True
    simp only [fib, filter_true, sum_const, card_univ, nsmul_eq_mul] at this
    rw [← this, aux_lem_780]
    simp
  have pos : (Fintype.card G' : ℝ) ≠ 0 := by simp
  rw [sum_eq_lem_399, aux_lem_780 p]
  simp only [fib, sum_const, nsmul_eq_mul]
  rw [eq_div_iff pos, mul_assoc, mul_comm _ (Fintype.card G' : ℝ), ← one, mul_one]

theorem prod_eq_lem_3 [Fintype ι] [DecidableEq ι] [Fintype α] (p : ι → α → Prop) :
    aux_sym_297 (fun a : ι → α => ∀ i, p i (a i)) = ∏ i, aux_sym_297 (p i) := by
  classical
  have : (univ.filter fun a : ι → α => ∀ i, p i (a i)) = Fintype.piFinset fun i => univ.filter (p i) := by
    ext a; simp
  simp only [aux_lem_780, this, Fintype.card_piFinset, prod_div_distrib]
  simp

theorem sum_eq_of_finset_lem_94 (Y : Ω → α) (s : Finset α) (hs : ∀ ω, Y ω ∈ s) :
    H Y = ∑ a ∈ s, Real.negMulLog (aux_sym_297 fun ω => Y ω = a) := by
  classical
  unfold H
  refine sum_subset (fun a ha => ?_) fun a _ ha => ?_
  · obtain ⟨ω, -, rfl⟩ := mem_image.1 (by convert ha)
    exact hs ω
  · have : (univ.filter fun ω => Y ω = a) = ∅ := filter_eq_empty_iff.2 fun ω _ e => ha (by simp [← e])
    simp [aux_lem_780, this]

theorem tendsto_nhds_lem_220 [Fintype β] {Θ : ℕ → Type*} [∀ k, Fintype (Θ k)] (A : ∀ k, Θ k → β)
    (h : ∀ b, Tendsto (fun k => aux_sym_297 fun ω => A k ω = b) atTop (𝓝 (1 / Fintype.card β))) (φ : β → α) :
    Tendsto (fun k => H fun ω => φ (A k ω)) atTop (𝓝 (H φ)) := by
  classical
  have mem : ∀ b, φ b ∈ univ.image φ := fun b => mem_image_of_mem _ (mem_univ b)
  simp only [sum_eq_of_finset_lem_94 φ _ mem, fun k => sum_eq_of_finset_lem_94 (fun ω => φ (A k ω)) _ fun ω => mem _]
  refine tendsto_finsetSum _ fun a _ => (Real.continuous_negMulLog.tendsto _).comp ?_
  simp only [fun k => sum_eq_lem_399 (A k) fun b => φ b = a]
  rw [sum_eq_lem_399 (fun b : β => b) fun b => φ b = a]
  simp only [card_eq_lem_54]
  exact tendsto_finsetSum _ fun b _ => h b

theorem sum_le_lem_97 [Fintype β] (f f' : Ω → β) : ∃ e : Equiv.Perm Ω,
    aux_sym_297 (fun ω => f' (e ω) ≠ f ω) ≤ ∑ b, |aux_sym_297 (fun ω => f ω = b) - aux_sym_297 fun ω => f' ω = b| := by
  classical
  have sub : ∀ (g : Ω → β) (b : β) (n : ℕ), n ≤ #(univ.filter fun ω => g ω = b) →
      ∃ s : Finset Ω, (∀ ω ∈ s, g ω = b) ∧ #s = n := fun g b n hn =>
    let ⟨s, hs, hc⟩ := exists_subset_card_eq hn
    ⟨s, fun ω hω => (mem_filter.1 (hs hω)).2, hc⟩
  set c : β → ℕ := fun b => #(univ.filter fun ω => f ω = b)
  set c' : β → ℕ := fun b => #(univ.filter fun ω => f' ω = b)
  choose s hs hc using fun b => sub f b (min (c b) (c' b)) (min_le_left _ _)
  choose s' hs' hc' using fun b => sub f' b (min (c b) (c' b)) (min_le_right _ _)
  have fib : ∀ (g : Ω → β) (s : β → Finset Ω), (∀ b, ∀ ω ∈ s b, g ω = b) → ∀ b,
      Fintype.card {x : {ω // ω ∈ s (g ω)} // g x = b} = #(s b) := fun g s hs b => by
    rw [← Fintype.card_coe]
    refine Fintype.card_congr ⟨fun x => ⟨x.1.1, by have := x.1.2; rwa [x.2] at this⟩,
      fun y => ⟨⟨y.1, by rw [hs b y.1 y.2]; exact y.2⟩, hs b y.1 y.2⟩, fun _ => rfl, fun _ => rfl⟩
  let e₀ : {ω // ω ∈ s (f ω)} ≃ {ω // ω ∈ s' (f' ω)} :=
    Equiv.ofFiberEquiv (f := fun x => f x) (g := fun x => f' x) fun b =>
      Fintype.equivOfCardEq (by rw [fib f s hs, fib f' s' hs', hc, hc'])
  refine ⟨e₀.extendSubtype, (aux_le_lem_3747 (q := fun ω => ∃ b ∈ univ, f ω = b ∧ ω ∉ s b) fun ω hω => ?_).trans
    ((sum_le_lem_240 _ _).trans (sum_le_sum fun b _ => ?_))⟩
  · refine ⟨f ω, mem_univ _, rfl, fun mem => hω ?_⟩
    rw [e₀.extendSubtype_apply_of_mem ω mem]
    exact Equiv.ofFiberEquiv_map (f := fun x : {ω // ω ∈ s (f ω)} => f x)
      (g := fun x : {ω // ω ∈ s' (f' ω)} => f' x) _ ⟨ω, mem⟩
  · have : (univ.filter fun ω => f ω = b ∧ ω ∉ s b) = (univ.filter fun ω => f ω = b) \ s b := by
      ext ω; simp
    rw [aux_lem_780, aux_lem_780, aux_lem_780, this, card_sdiff_of_subset fun ω hω => by simpa using hs b ω hω, hc, ← sub_div,
      abs_div, Nat.abs_cast, Nat.cast_sub (min_le_left _ _), Nat.cast_min]
    gcongr
    change (c b : ℝ) - min (c b : ℝ) (c' b) ≤ |(c b : ℝ) - c' b|
    rcases le_total (c b : ℝ) (c' b) with h | h
    · simp [h]
    · rw [min_eq_right h]; exact le_abs_self _

theorem finset_le_lem_23 (n : ℕ) {ε : ℝ} (hε : 0 < ε) : ∃ δ > 0, ∀ {Ω α : Type} [Fintype Ω] (Y Z : Ω → α)
    (s : Finset α), #s ≤ n → (∀ ω, Y ω ∈ s) → aux_sym_297 (fun ω => Y ω ≠ Z ω) ≤ δ → auxDef_8574 Y Z ≤ ε := by
  have cont : Continuous fun p : ℝ => Real.binEntropy p + p * Real.log n := by
    have := Real.binEntropy_continuous
    fun_prop
  obtain ⟨δ, hδ, h⟩ := Metric.continuous_iff.1 cont 0 ε hε
  refine ⟨δ / 2, half_pos hδ, fun Y Z s hn hs hp => (log_card_le_of_finset_lem_7 Y Z id s hs).trans ?_⟩
  have h₀ := aux_sym_9130 fun ω => Y ω ≠ Z ω
  have := h (aux_sym_297 fun ω => Y ω ≠ Z ω) (by rw [Real.dist_eq, sub_zero, abs_of_nonneg h₀]; linarith)
  simp only [Real.binEntropy_zero, zero_mul, add_zero, Real.dist_eq, sub_zero] at this
  refine le_trans (add_le_add le_rfl (mul_le_mul_of_nonneg_left ?_ h₀)) ((le_abs_self _).trans this.le)
  rcases (#s).eq_zero_or_pos with h0 | pos
  · simpa [h0] using Real.log_natCast_nonneg n
  · exact Real.log_le_log (by exact_mod_cast pos) (by exact_mod_cast hn)

end aux_sym_4249.AuxNs1997
