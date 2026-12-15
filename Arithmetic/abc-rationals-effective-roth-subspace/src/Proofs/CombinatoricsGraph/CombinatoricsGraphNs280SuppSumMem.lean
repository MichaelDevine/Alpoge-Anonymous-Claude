module

public import Proofs.ConvexMeasure.PlacedTensorLiouvilleCardAbsProd

@[expose] public section

open Filter Topology Finset
noncomputable section
namespace PlacedTensorLiouville.CombinatoricsGraphNs280
open ComplexAnalyticNs196

variable {Ω Ω' α β ι : Type*} [Fintype Ω] [Fintype Ω']

theorem supp_sum_mem_lem (p : Ω → Prop) [DecidablePred p] : card_abs_prod_le_lem p = #(univ.filter p) / Fintype.card Ω := by
  unfold card_abs_prod_le_lem; congr

theorem convex_measure_eq_zero_lem_322 {p q : Ω → Prop} (h : ∀ ω, p ω ↔ q ω) : card_abs_prod_le_lem p = card_abs_prod_le_lem q :=
  congrArg card_abs_prod_le_lem (funext fun ω => propext (h ω))

theorem convex_measure_iff_lem_124 {p q : Ω → Prop} (h : ∀ ω, p ω → q ω) : card_abs_prod_le_lem p ≤ card_abs_prod_le_lem q := by
  classical
  rw [supp_sum_mem_lem, supp_sum_mem_lem]
  gcongr
  exact h _

theorem sum_exists_lem_184 (s : Finset ι) (p : ι → Ω → Prop) : card_abs_prod_le_lem (fun ω => ∃ i ∈ s, p i ω) ≤ ∑ i ∈ s, card_abs_prod_le_lem (p i) := by
  classical
  simp only [supp_sum_mem_lem, ← sum_div]
  have : (univ.filter fun ω => ∃ i ∈ s, p i ω) = s.biUnion fun i => univ.filter (p i) := by
    ext ω; simp
  rw [this]
  gcongr
  exact_mod_cast card_biUnion_le

theorem card_sum_eq_lem_38 (e : Ω ≃ Ω') (p : Ω' → Prop) : card_abs_prod_le_lem (fun ω => p (e ω)) = card_abs_prod_le_lem p := by
  classical
  rw [supp_sum_mem_lem, supp_sum_mem_lem, Fintype.card_congr e]
  congr 2
  exact card_equiv e (by simp)

theorem sum_eq_lem_1160 [Fintype β] (A : Ω → β) (p : β → Prop) [DecidablePred p] :
    card_abs_prod_le_lem (fun ω => p (A ω)) = ∑ b with p b, card_abs_prod_le_lem fun ω => A ω = b := by
  classical
  simp only [supp_sum_mem_lem, ← sum_div]
  congr 1
  rw [card_eq_sum_card_fiberwise (f := A) (t := univ.filter p) (fun ω hω => by simpa using hω), Nat.cast_sum]
  refine sum_congr rfl fun b hb => ?_
  congr 2
  ext ω
  simpa using fun h : A ω = b => h ▸ (mem_filter.1 hb).2

theorem card_eq_lem_210 (h_step_hyp_41136 : Ω) : card_abs_prod_le_lem (fun ω => ω = h_step_hyp_41136) = 1 / Fintype.card Ω := by
  classical
  have : (univ.filter fun ω => ω = h_step_hyp_41136) = {h_step_hyp_41136} := by ext ω; simp
  rw [supp_sum_mem_lem, this, card_singleton, Nat.cast_one]

theorem combinatorics_graph_eq_of_surj_lem {G G' : Type*} [AddGroup G] [AddGroup G'] [Fintype G] [Fintype G'] (f : G →+ G')
    (hf : Function.Surjective f) (p : G' → Prop) : card_abs_prod_le_lem (fun a => p (f a)) = card_abs_prod_le_lem p := by
  classical
  have fib : ∀ b, card_abs_prod_le_lem (fun a => f a = b) = card_abs_prod_le_lem fun a => f a = 0 := fun b => by
    rw [supp_sum_mem_lem, supp_sum_mem_lem, AddMonoidHom.card_fiber_eq_of_mem_range f (hf b) (hf 0)]
  have one : (1 : ℝ) = Fintype.card G' * card_abs_prod_le_lem fun a => f a = 0 := by
    have := sum_eq_lem_1160 f fun _ => True
    simp only [fib, filter_true, sum_const, card_univ, nsmul_eq_mul] at this
    rw [← this, supp_sum_mem_lem]
    simp
  have pos : (Fintype.card G' : ℝ) ≠ 0 := by simp
  rw [sum_eq_lem_1160, supp_sum_mem_lem p]
  simp only [fib, sum_const, nsmul_eq_mul]
  rw [eq_div_iff pos, mul_assoc, mul_comm _ (Fintype.card G' : ℝ), ← one, mul_one]

theorem prod_eq_lem_18 [Fintype ι] [DecidableEq ι] [Fintype α] (p : ι → α → Prop) :
    card_abs_prod_le_lem (fun a : ι → α => ∀ i, p i (a i)) = ∏ i, card_abs_prod_le_lem (p i) := by
  classical
  have : (univ.filter fun a : ι → α => ∀ i, p i (a i)) = Fintype.piFinset fun i => univ.filter (p i) := by
    ext a; simp
  simp only [supp_sum_mem_lem, this, Fintype.card_piFinset, prod_div_distrib]
  simp

theorem sum_mem_lem_1128 (Y : Ω → α) (s : Finset α) (hs : ∀ ω, Y ω ∈ s) :
    H Y = ∑ a ∈ s, Real.negMulLog (card_abs_prod_le_lem fun ω => Y ω = a) := by
  classical
  unfold H
  refine sum_subset (fun a ha => ?_) fun a _ ha => ?_
  · obtain ⟨ω, -, rfl⟩ := mem_image.1 (by convert ha)
    exact hs ω
  · have : (univ.filter fun ω => Y ω = a) = ∅ := filter_eq_empty_iff.2 fun ω _ e => ha (by simp [← e])
    simp [supp_sum_mem_lem, this]

theorem tendsto_eq_of_prime_zmod_lem [Fintype β] {Θ : ℕ → Type*} [∀ k, Fintype (Θ k)] (A : ∀ k, Θ k → β)
    (h : ∀ b, Tendsto (fun k => card_abs_prod_le_lem fun ω => A k ω = b) atTop (𝓝 (1 / Fintype.card β))) (φ : β → α) :
    Tendsto (fun k => H fun ω => φ (A k ω)) atTop (𝓝 (H φ)) := by
  classical
  have mem : ∀ b, φ b ∈ univ.image φ := fun b => mem_image_of_mem _ (mem_univ b)
  simp only [sum_mem_lem_1128 φ _ mem, fun k => sum_mem_lem_1128 (fun ω => φ (A k ω)) _ fun ω => mem _]
  refine tendsto_finsetSum _ fun a _ => (Real.continuous_negMulLog.tendsto _).comp ?_
  simp only [fun k => sum_eq_lem_1160 (A k) fun b => φ b = a]
  rw [sum_eq_lem_1160 (fun b : β => b) fun b => φ b = a]
  simp only [card_eq_lem_210]
  exact tendsto_finsetSum _ fun b _ => h b

theorem abs_sum_ne_lem_2 [Fintype β] (f f' : Ω → β) : ∃ e : Equiv.Perm Ω,
    card_abs_prod_le_lem (fun ω => f' (e ω) ≠ f ω) ≤ ∑ b, |card_abs_prod_le_lem (fun ω => f ω = b) - card_abs_prod_le_lem fun ω => f' ω = b| := by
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
  refine ⟨e₀.extendSubtype, (convex_measure_iff_lem_124 (q := fun ω => ∃ b ∈ univ, f ω = b ∧ ω ∉ s b) fun ω hω => ?_).trans
    ((sum_exists_lem_184 _ _).trans (sum_le_sum fun b _ => ?_))⟩
  · refine ⟨f ω, mem_univ _, rfl, fun mem => hω ?_⟩
    rw [e₀.extendSubtype_apply_of_mem ω mem]
    exact Equiv.ofFiberEquiv_map (f := fun x : {ω // ω ∈ s (f ω)} => f x)
      (g := fun x : {ω // ω ∈ s' (f' ω)} => f' x) _ ⟨ω, mem⟩
  · have : (univ.filter fun ω => f ω = b ∧ ω ∉ s b) = (univ.filter fun ω => f ω = b) \ s b := by
      ext ω; simp
    rw [supp_sum_mem_lem, supp_sum_mem_lem, supp_sum_mem_lem, this, card_sdiff_of_subset fun ω hω => by simpa using hs b ω hω, hc, ← sub_div,
      abs_div, Nat.abs_cast, Nat.cast_sub (min_le_left _ _), Nat.cast_min]
    gcongr
    change (c b : ℝ) - min (c b : ℝ) (c' b) ≤ |(c b : ℝ) - c' b|
    rcases le_total (c b : ℝ) (c' b) with h | h
    · simp [h]
    · rw [min_eq_right h]; exact le_abs_self _

theorem CombinatoricsGraphStruct20 (n : ℕ) {ε : ℝ} (hε : 0 < ε) : ∃ δ > 0, ∀ {Ω α : Type} [Fintype Ω] (Y Z : Ω → α)
    (s : Finset α), #s ≤ n → (∀ ω, Y ω ∈ s) → card_abs_prod_le_lem (fun ω => Y ω ≠ Z ω) ≤ δ → IsConvexMeasureLePred86 Y Z ≤ ε := by
  have cont : Continuous fun p : ℝ => Real.binEntropy p + p * Real.log n := by
    have := Real.binEntropy_continuous
    fun_prop
  obtain ⟨δ, hδ, h⟩ := Metric.continuous_iff.1 cont 0 ε hε
  refine ⟨δ / 2, half_pos hδ, fun Y Z s hn hs hp => (log_card_ne_lem_4 Y Z id s hs).trans ?_⟩
  have h₀ := convex_measure_le_lem_3616 fun ω => Y ω ≠ Z ω
  have := h (card_abs_prod_le_lem fun ω => Y ω ≠ Z ω) (by rw [Real.dist_eq, sub_zero, abs_of_nonneg h₀]; linarith)
  simp only [Real.binEntropy_zero, zero_mul, add_zero, Real.dist_eq, sub_zero] at this
  refine le_trans (add_le_add le_rfl (mul_le_mul_of_nonneg_left ?_ h₀)) ((le_abs_self _).trans this.le)
  rcases (#s).eq_zero_or_pos with h0 | pos
  · simpa [h0] using Real.log_natCast_nonneg n
  · exact Real.log_le_log (by exact_mod_cast pos) (by exact_mod_cast hn)

end PlacedTensorLiouville.CombinatoricsGraphNs280
