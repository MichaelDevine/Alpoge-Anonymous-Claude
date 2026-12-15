module

public import Mathlib

@[expose] public section

noncomputable section
namespace PlacedTensorLiouville.LiouvilleMeasureExtraction.CoreArithmeticNs3410

variable {A ι : Type*} [AddCommGroup A]

def CombinatoricsGraphNs1100 (p : A → ℝ) : Prop := ∀ a b, p (a + b) ≤ p a + p b

theorem CombinatoricsGraphNs1100.combinatorics_graph_le_lem_2100 {p : A → ℝ} (hp : CombinatoricsGraphNs1100 p) : 0 ≤ p 0 := by
  simpa using hp 0 0

theorem CombinatoricsGraphNs1100.combinatorics_graph_le_lem_14 {p : A → ℝ} (hp : CombinatoricsGraphNs1100 p) (a : A) : -p (-a) ≤ p a := by
  have h := hp a (-a)
  rw [add_neg_cancel] at h
  linarith [hp.combinatorics_graph_le_lem_2100]

theorem CombinatoricsGraphNs1100.abs_le_lem_612 {p : A → ℝ} (hp : CombinatoricsGraphNs1100 p) (n : ℕ) (a : A) :
    p ((n + 1) • a) ≤ (n + 1) * p a := by
  induction n with
  | zero => simp
  | succ n ih =>
    rw [succ_nsmul]
    push_cast
    linarith [hp ((n + 1) • a) a]

theorem tensor_liouville_eventually_of_tendsto_lem_2 {p : A → ℝ} (hp : CombinatoricsGraphNs1100 p) (e : ι → A) (c : ι → ℝ)
    (hc : ∀ s : Multiset ι, (s.map c).sum ≤ p (s.map e).sum) :
    ∃ p' : A → ℝ, CombinatoricsGraphNs1100 p' ∧ p' ≤ p ∧ ∀ i, p' (-e i) ≤ p 0 - c i := by
  have bdd : ∀ a, BddBelow (Set.range fun s : Multiset ι =>
      p (a + (s.map e).sum) - (s.map c).sum) := fun a => ⟨-p (-a), by
    rintro _ ⟨s, rfl⟩
    have h := hp (a + (s.map e).sum) (-a)
    rw [show a + (s.map e).sum + -a = (s.map e).sum by abel] at h
    linarith [hc s]⟩
  refine ⟨fun a => ⨅ s : Multiset ι, p (a + (s.map e).sum) - (s.map c).sum,
    fun a b => ?_, fun a => (ciInf_le (bdd a) 0).trans (by simp),
    fun i => (ciInf_le (bdd _) {i}).trans (by simp)⟩
  refine le_ciInf_add_ciInf fun s t => (ciInf_le (bdd _) (s + t)).trans ?_
  simp only [Multiset.map_add, Multiset.sum_add, add_add_add_comm a b]
  linarith [hp (a + (s.map e).sum) (b + (t.map e).sum)]

theorem combinatorics_graph_le_lem_2416 {p : A → ℝ} (hp : CombinatoricsGraphNs1100 p) :
    ∃ p' : A → ℝ, CombinatoricsGraphNs1100 p' ∧ ∀ (n : ℕ) a, (n + 1) * p' a ≤ p ((n + 1) • a) := by
  have bdd : ∀ a : A, BddBelow (Set.range fun n : ℕ => p ((n + 1) • a) / (n + 1)) :=
    fun a => ⟨-p (-a), by
      rintro _ ⟨n, rfl⟩
      rw [le_div_iff₀ (by positivity)]
      have h := hp.combinatorics_graph_le_lem_14 ((n + 1) • a)
      rw [← smul_neg] at h
      linarith [hp.abs_le_lem_612 n (-a)]⟩
  refine ⟨fun a => ⨅ n : ℕ, p ((n + 1) • a) / (n + 1), fun a b => ?_, fun n a => ?_⟩
  · refine le_ciInf_add_ciInf fun n m => (ciInf_le (bdd _) (n * m + n + m)).trans ?_
    have e : ∀ x : A, (n * m + n + m + 1) • x = (m + 1) • (n + 1) • x := fun x => by
      rw [smul_smul]; congr 1; ring
    have hk : ((n * m + n + m : ℕ) : ℝ) + 1 = (n + 1) * (m + 1) := by push_cast; ring
    rw [smul_add, e, e, smul_comm (m + 1) (n + 1) b, hk,
      div_add_div _ _ (by positivity) (by positivity)]
    gcongr
    linarith [hp ((m + 1) • (n + 1) • a) ((n + 1) • (m + 1) • b),
      hp.abs_le_lem_612 m ((n + 1) • a), hp.abs_le_lem_612 n ((m + 1) • b)]
  · exact (le_div_iff₀' (by positivity)).1 (ciInf_le (bdd a) n)

theorem mvpoly_poly_deg_eq_zero_lem {p : A → ℝ} (hp : CombinatoricsGraphNs1100 p) : ∃ f, f ≤ p ∧ Minimal CombinatoricsGraphNs1100 f := by
  refine (zorn_ge_nonempty₀ {f | CombinatoricsGraphNs1100 f ∧ f ≤ p} (fun c hcs hc g hg => ?_) p
    ⟨hp, le_rfl⟩).imp fun f hf => ⟨hf.1, hf.2.1.1, fun g hg hgf => hf.2.2 ⟨hg, hgf.trans hf.1⟩ hgf⟩
  have : Nonempty c := ⟨⟨g, hg⟩⟩
  have bdd : ∀ x, BddBelow (Set.range fun f : c => f.1 x) := fun x =>
    ⟨-p (-x), by rintro _ ⟨⟨f, hf⟩, rfl⟩; linarith [(hcs hf).1.combinatorics_graph_le_lem_14 x, (hcs hf).2 (-x)]⟩
  refine ⟨fun x => ⨅ f : c, f.1 x, ⟨fun a b => ?_, fun x => (ciInf_le (bdd x) ⟨g, hg⟩).trans
    ((hcs hg).2 x)⟩, fun f hf x => ciInf_le (bdd x) ⟨f, hf⟩⟩
  dsimp only
  refine le_ciInf_add_ciInf fun u v => ?_
  rcases hc.total u.2 v.2 with h | h
  · linarith [ciInf_le (bdd (a + b)) v, (hcs v.2).1 a b, h a]
  · linarith [ciInf_le (bdd (a + b)) u, (hcs u.2).1 a b, h b]

theorem combinatorics_graph_eq_lem_5622 {f : A → ℝ} (hf : Minimal CombinatoricsGraphNs1100 f) (h0 : f 0 ≤ 0) (a : A) :
    f (-a) = -f a := by
  obtain ⟨q, hq, hqf⟩ := combinatorics_graph_le_lem_2416 hf.1
  have hfq := hf.2 hq fun x => by simpa using hqf 0 x
  have IsMvpolyPolySuppLePred16 : ∀ (k : ℕ) x, (k + 1) * f x ≤ f ((k + 1) • x) := fun k x =>
    (mul_le_mul_of_nonneg_left (hfq x) (by positivity)).trans (hqf k x)
  obtain ⟨q', hq', h_submodule_mem_hyp_50, h_submodule_mem_hyp_10⟩ := tensor_liouville_eventually_of_tendsto_lem_2 hf.1 (fun _ : Unit => a) (fun _ => f a) fun s => by
    simp only [Multiset.map_const', Multiset.sum_replicate, nsmul_eq_mul]
    cases Multiset.card s with
    | zero => simpa using hf.1.combinatorics_graph_le_lem_2100
    | succ k => push_cast; exact IsMvpolyPolySuppLePred16 k a
  linarith [hf.2 hq' h_submodule_mem_hyp_50 (-a), h_submodule_mem_hyp_10 (), hf.1.combinatorics_graph_le_lem_14 a]

theorem combinatorics_graph_le_lem_2462 {p : A → ℝ} (hp : CombinatoricsGraphNs1100 p) (h0 : p 0 ≤ 0) (e : ι → A) (c : ι → ℝ)
    (hc : ∀ s : Multiset ι, (s.map c).sum ≤ p (s.map e).sum) :
    ∃ f : A →+ ℝ, (∀ a, f a ≤ p a) ∧ ∀ i, c i ≤ f (e i) := by
  obtain ⟨q, hq, hqp, h_step_hyp_14030⟩ := tensor_liouville_eventually_of_tendsto_lem_2 hp e c hc
  obtain ⟨f, hfq, hf⟩ := mvpoly_poly_deg_eq_zero_lem hq
  have odd := combinatorics_graph_eq_lem_5622 hf ((hfq 0).trans ((hqp 0).trans h0))
  refine ⟨AddMonoidHom.mk' f fun a b => le_antisymm (hf.1 a b) ?_, fun a => (hfq a).trans (hqp a),
    fun i => ?_⟩
  · have h := hf.1 (-a) (-b)
    rw [← neg_add, odd, odd, odd] at h
    linarith
  · show c i ≤ f (e i)
    linarith [h_step_hyp_14030 i, hfq (-e i), odd (e i)]

end PlacedTensorLiouville.LiouvilleMeasureExtraction.CoreArithmeticNs3410
