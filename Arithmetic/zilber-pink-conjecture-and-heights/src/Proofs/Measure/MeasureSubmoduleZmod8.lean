module

public import Proofs.Measure.MeasureZmodPrime176

import Proofs.Topology.ZmodPrimeEventuallyIff3

import Proofs.ZMod.ZmodPrimeNnrealEq8

namespace aux_sym_4249.aux_sym_6157.aux_sym_4249.aux_sym_1256
export _root_.aux_sym_4249.aux_sym_1256 (AuxNs6015 dist_finset_le_lem_4 zmodDef_53 aux_lem_30523)
end aux_sym_4249.aux_sym_6157.aux_sym_4249.aux_sym_1256
namespace aux_sym_4249.aux_sym_6157.aux_sym_4249.aux_sym_1256.AuxNs6015
export _root_.aux_sym_4249.aux_sym_1256.AuxNs6015 (dist_eq_of_eventually_filter_lem)
end aux_sym_4249.aux_sym_6157.aux_sym_4249.aux_sym_1256.AuxNs6015
namespace aux_sym_4249.aux_sym_6157.aux_sym_4249.aux_sym_1256.AuxNs5943
export _root_.aux_sym_4249.aux_sym_1256.AuxNs5943 (aux_sym_354)
end aux_sym_4249.aux_sym_6157.aux_sym_4249.aux_sym_1256.AuxNs5943
namespace aux_sym_4249.aux_sym_6157
end aux_sym_4249.aux_sym_6157
open aux_sym_4249.aux_sym_6157

@[expose] public section

open Filter Topology MeasureTheory

open scoped NNReal BigOperators

set_option linter.unusedSectionVars false

noncomputable section

namespace aux_sym_4249.aux_sym_6157.aux_sym_4249.aux_sym_1256
open _root_.aux_sym_4249 _root_.aux_sym_4249.aux_sym_1256

open aux_sym_10020 AuxNs355 AuxNs1767

variable {p : ℕ} [Fact p.Prime] {W : zmodPrimeDef_17 p} {j : ℕ}

theorem aux_lem_14047 (g : aux_sym_2902 p j) {σ : Type} [Fintype σ] [DecidableEq σ] (i : σ ↪ ℕ) :
    AuxNs2909 fun ω α => aux_sym_9634 (aux_sym_53 g (i α)) ω :=
  aux_lem_1526 aux_sym_5913 g i

theorem aux_lem_1318 (g : aux_sym_2902 p j) (l : ℕ) : (auxDef_9214 aux_sym_5913 g l).Is (aux_sym_9634 (aux_sym_53 g l)) :=
  aux_lem_8596 aux_sym_5913 g l

theorem aux_lem_17204 {a : aux_sym_7019 p j} (h : zmodDef_53 a ≠ 0) : AuxNs2909 (aux_sym_9634 a) := by
  obtain ⟨g, hg⟩ := aux_lem_30523 (m := 1) (fun _ => a) (linearIndependent_unique_iff.2 h)
    ⟨fun _ => 0, fun x y _ => Subsingleton.elim x y⟩
  rw [← (hg 0 : aux_sym_53 g 0 = a)]
  exact aux_lem_3304 aux_sym_5913 g 0

variable [W.IsDense] {D : AuxNs413 W} {η l : ℝ} (h : aux_sym_5591 p η l) {G : aux_sym_6687 W j} (hG : aux_sym_8606 D η l j G)

include h hG

private theorem sum_eq_of_finset_lem_7 {g : aux_sym_2902 p j} {d : ℕ} {β : ℕ →₀ ℝ} (hg : AuxNs4788.AuxStruct101 g d) (hβ : β.support ⊆ Finset.range d) :
    aux_sym_6129 (aux_sym_1152 G d) (aux_sym_318 W aux_sym_5913 g β) = (β.sum fun _ b => b) * (j * aux_sym_197 η) := by
  have hN := aux_lem_13615 h hG
  show aux_sym_6129 (V aux_sym_5913 (aux_sym_6687.up (j + 1) G) 1 (Finset.range d)) _ = _
  rw [finset_eq_lem_96 hN hg]
  exact sum_eq_lem_106 hN hβ

private theorem sum_eq_of_finset_lem_22 {d : ℕ} {g : aux_sym_2902 p j} (hg : AuxNs4788.AuxStruct101 g d) {β : ℕ →₀ ℝ} (hβ : β.support ⊆ Finset.range d) :
    aux_sym_6129 (aux_sym_1152 G d) (aux_sym_318 W aux_sym_5913 g β) = (β.sum fun _ b => b) * (j * aux_sym_197 η) :=
  sum_eq_of_finset_lem_7 h hG hg hβ

private theorem sum_eq_of_finset_lem_78 {d : ℕ} {g : aux_sym_2902 p j} (hg : AuxNs4788.AuxStruct101 g d) {τ : Type} (C : Finset τ) (β : τ → ℕ →₀ ℝ) :
    aux_sym_6129 (aux_sym_1152 G d) (aux_sym_318 W aux_sym_5913 g (∑ v ∈ C, β v)) = ∑ v ∈ C, aux_sym_6129 (aux_sym_1152 G d) (aux_sym_318 W aux_sym_5913 g (β v)) := by
  have hn := aux_lem_13615 h hG
  have hk : aux_sym_1152 G d ∈ aux_sym_5188 W aux_sym_5913 g := Set.mem_of_eq_of_mem (finset_eq_lem_96 hn hg) (aux_mem_lem_2717 hn.aux_sym_2841.eqv)
  refine ((sum_mem_of_finset_lem_34 aux_sym_5913 g C β).aux_sym_4277 _ hk).trans (Finset.sum_congr rfl ?_)
  intro v _
  exact ((sum_lem_153 aux_sym_5913 g (β v)).aux_sym_4277 _ hk).symm

theorem eq_of_submodule_zmod_lem (g g' : aux_sym_2902 p j) (s s' : Finset ℕ)
    (e : Submodule.span (ZMod (p ^ (j + 1))) (aux_sym_53 g '' s) = Submodule.span (ZMod (p ^ (j + 1))) (aux_sym_53 g' '' s')) :
    aux_sym_2010 G g s = aux_sym_2010 G g' s' :=
  eq_of_submodule_zmod_lem_7 (ι := aux_sym_5913) (aux_lem_13615 h hG) e

theorem eventually_filter_eq_lem_27 (g : aux_sym_2902 p j) : ∀ᶠ d in atTop, (auxDef_8671 W j).aux_sym_4638 g (aux_sym_1152 G d) = aux_sym_1152 G d ∧ aux_sym_1152 G d = aux_sym_2010 G g (Finset.range d) := by
  have hN := aux_lem_13615 h hG
  filter_upwards [AuxNs4788.eventually_filter_lem_39 g] with d hd
  have hr := finset_eq_lem_96 (ι := aux_sym_5913) hN hd
  refine ⟨?_, hr⟩
  rw [aux_eq_lem_8247]
  show aux_sym_7793 _ aux_sym_5913 g • V aux_sym_5913 (aux_sym_6687.up (j + 1) G) 1 (Finset.range d) = V aux_sym_5913 (aux_sym_6687.up (j + 1) G) 1 (Finset.range d)
  rw [aux_eq_lem_12495 hN.aux_sym_2841.eqv, mul_one, hr]

theorem eventually_filter_eq_lem_21 (g : aux_sym_2902 p j) (β : ℕ →₀ ℝ) :
    ∀ᶠ d in atTop, aux_sym_6129 (aux_sym_1152 G d) (aux_sym_318 W aux_sym_5913 g β) = (β.sum fun _ b => b) * (j * aux_sym_197 η) := by
  filter_upwards [eventually_filter_subset_lem g β] with d hd
  exact sum_eq_of_finset_lem_7 h hG hd.1 hd.2

theorem le_of_finset_lem_29 {d : ℕ} {g : aux_sym_2902 p j} (hg : AuxNs4788.AuxStruct101 g d) {β : ℕ →₀ ℝ} (hβ : β.support ⊆ Finset.range d) {u : W.M.F}
    (hu : auxDef_25 d g β u) : aux_sym_6129 (aux_sym_1152 G d) u ≤ aux_sym_6129 (aux_sym_1152 G d) (aux_sym_318 W aux_sym_5913 g β) := by
  rw [sum_eq_of_finset_lem_7 h hG hg hβ]
  exact finset_sum_le_lem_76 (aux_lem_13615 h hG) hg hβ hu

theorem aux_lem_30103 {d : ℕ} {g : aux_sym_2902 p j} (hg : AuxNs4788.AuxStruct101 g d) {β β' : ℕ →₀ ℝ} (hβ : β.support ⊆ Finset.range d)
    (hβ' : β'.support ⊆ Finset.range d) {u u' : W.M.F} (hu : auxDef_25 d g β u) (hu' : auxDef_25 d g β' u')
    (e : aux_sym_6129 (aux_sym_1152 G d) u = aux_sym_6129 (aux_sym_1152 G d) (aux_sym_318 W aux_sym_5913 g β)) (e' : aux_sym_6129 (aux_sym_1152 G d) u' = aux_sym_6129 (aux_sym_1152 G d) (aux_sym_318 W aux_sym_5913 g β')) :
    auxDef_25 d g (β + β') (u ⊞₂ u') ∧ aux_sym_6129 (aux_sym_1152 G d) (u ⊞₂ u') = aux_sym_6129 (aux_sym_1152 G d) (aux_sym_318 W aux_sym_5913 g (β + β')) ∧
      aux_sym_6129 (aux_sym_1152 G d) (u ⊞₂ u') = aux_sym_6129 (aux_sym_1152 G d) u + aux_sym_6129 (aux_sym_1152 G d) u' := by
  have hs : (β + β').support ⊆ Finset.range d := Finsupp.support_add.trans (Finset.union_subset hβ hβ')
  have P := AuxNs1767.aux_lem_30103 hu hu'
  have up := le_of_finset_lem_29 h hG hg hs P
  have low : aux_sym_6129 (aux_sym_1152 G d) u + aux_sym_6129 (aux_sym_1152 G d) u' ≤ aux_sym_6129 (aux_sym_1152 G d) (u ⊞₂ u') := by
    exact aux_lem_27896 (aux_sym_1152 G d) u u'
  have t := sum_eq_of_finset_lem_7 h hG hg hs
  rw [sum_eq_of_finset_lem_7 h hG hg hβ] at e
  rw [sum_eq_of_finset_lem_7 h hG hg hβ'] at e'
  rw [t, Finsupp.sum_add_index' (fun _ => rfl) (fun _ _ _ => rfl)] at up ⊢
  exact ⟨P, by linarith, by linarith⟩

theorem aux_lem_17804 (g : aux_sym_2902 p j) (β : ℕ →₀ ℝ) : AuxNs1563 G g β (aux_sym_318 W aux_sym_5913 g β) :=
  (eventually_filter_subset_lem g β).mono fun _ hd => ⟨of_finset_lem_134 hd.1 hd.2, rfl⟩

theorem aux_lem_4319 (g : aux_sym_2902 p j) {y : W.M.F} (hy : AuxNs4587 p j y) : AuxNs1563 G g 0 y := by
  have hN := aux_lem_13615 h hG
  obtain ⟨I, hI, hO⟩ := hy
  filter_upwards [AuxNs4788.eventually_filter_lem_39 g] with d hd
  refine ⟨aux_lem_25376 ⟨I, hI, hO⟩, ?_⟩
  rw [aux_eq_zero_lem_489, aux_eq_zero_lem_235]
  show aux_sym_6129 (V aux_sym_5913 (aux_sym_6687.up (j + 1) G) 1 (Finset.range d)) y = 0
  rw [finset_eq_lem_96 hN hd]
  exact eq_zero_of_finset_lem_24 (aux_lem_23406 (fun l => hO _) d).symm (aux_lem_15733 hN.aux_sym_2841) (finset_lem_77 hN.aux_sym_2841.eqv hd) hI

theorem finsupp_of_nnreal_lem_3 (g : aux_sym_2902 p j) (i : ℕ) {x : aux_sym_6687 W (j + 1)} (hx : Eqv x) {ϱ : ℝ≥0} (hle : Le x fun E => ϱ • aux_sym_9505 W E)
    (hip : ∀ L, AuxNs2909 L → aux_sym_6129 (x L) (G.up (j + 1) L) = ϱ * (j * aux_sym_197 η)) :
    AuxNs1563 G g (Finsupp.single i ϱ) (x (aux_sym_9634 (aux_sym_53 g i))) := by
  have hN := aux_lem_13615 h hG
  filter_upwards [(AuxNs4788.eventually_filter_lem_39 g).and (eventually_gt_atTop i)] with d ⟨hd, hi⟩
  refine ⟨finsupp_lem_25 hd hi hx hle, ?_⟩
  have hs : (Finsupp.single i (ϱ : ℝ)).support ⊆ Finset.range d :=
    Finsupp.support_single_subset.trans (Finset.singleton_subset_iff.2 (Finset.mem_range.2 hi))
  have h_step_54936 := aux_lem_3304 aux_sym_5913 g i
  rw [sum_eq_of_finset_lem_7 h hG hd hs, Finsupp.sum_single_index rfl, ← hip _ h_step_54936, aux_sym_876 (x (aux_sym_7649 aux_sym_5913 g i))]
  show aux_sym_6129 (V aux_sym_5913 (aux_sym_6687.up (j + 1) G) 1 (Finset.range d)) _ = _
  rw [finset_eq_lem_96 hN hd]
  exact aux_eq_lem_14230 hN.aux_sym_2841 (Finset.mem_range.2 hi) fun σ hσ => by rw [hx σ _ h_step_54936, hσ]

theorem AuxNs1563.box {g : aux_sym_2902 p j} {β β'} {u u' : W.M.F} (hu : AuxNs1563 G g β u) (hu' : AuxNs1563 G g β' u') :
    AuxNs1563 G g (β + β') (u ⊞₂ u') := by
  filter_upwards [hu, hu', eventually_filter_subset_lem g β, eventually_filter_subset_lem g β'] with d ⟨p₁, e₁⟩ ⟨p₂, e₂⟩ ⟨hd, hβ⟩ ⟨_, hβ'⟩
  exact (aux_sym_4249.aux_sym_1256.aux_lem_30103 h hG hd hβ hβ' p₁ p₂ e₁ e₂).imp_right And.left

theorem AuxNs1563.smul {g : aux_sym_2902 p j} {β} {u : W.M.F} (hu : AuxNs1563 G g β u) (c : ℝ≥0) : AuxNs1563 G g ((c : ℝ) • β) (c • u) := by
  filter_upwards [hu] with d ⟨hp, e⟩
  exact ⟨of_nnreal_lem_196 hp c, by rw [aux_eq_lem_6660, eq_of_nnreal_lem_359, eq_of_nnreal_lem_359, e]⟩

theorem AuxNs1563.aux_sym_5596 {g : aux_sym_2902 p j} {β} {u : ℕ → W.M.F} (hu : ∀ i, AuxNs1563 G g β (u i)) (N : ℕ) : AuxNs1563 G g β (aux_sym_2528 u N) := by
  have off : ∀ i, auxDef_3612 p j (u i) := fun i => (hu i).exists.choose_spec.1.1
  have ev : ∀ᶠ d in atTop, ∀ i ∈ Finset.range (N + 1), auxDef_25 d g β (u i) ∧ aux_sym_6129 (aux_sym_1152 G d) (u i) = aux_sym_6129 (aux_sym_1152 G d) (aux_sym_318 W aux_sym_5913 g β) :=
    (eventually_all_finset _).2 fun i _ => hu i
  filter_upwards [ev, eventually_filter_subset_lem g β] with d hd ⟨hg, hβ⟩
  have P := aux_lem_16558 off fun i hi => (hd i (Finset.mem_range.2 (Nat.lt_succ_of_le hi))).1
  refine ⟨P, le_antisymm (le_of_finset_lem_29 h hG hg hβ P) ?_⟩
  have low := (dist_finset_le_lem_4 u N).1 (aux_sym_1152 G d)
  rw [Finset.sum_congr rfl fun i hi => by rw [aux_sym_876, (hd i hi).2], Finset.sum_const, Finset.card_range, nsmul_eq_mul] at low
  push_cast at low
  rw [mul_div_cancel_left₀ _ (by positivity)] at low
  linarith [aux_sym_876 (aux_sym_318 W aux_sym_5913 g β) (aux_sym_1152 G d), aux_sym_876 (aux_sym_2528 u N) (aux_sym_1152 G d)]

theorem AuxNs1563.aux_sym_347 {g : aux_sym_2902 p j} (C : Finset (OnePoint (ZMod p))) {β : OnePoint (ZMod p) → ℕ →₀ ℝ}
    {z : OnePoint (ZMod p) → W.M.F} (hz : ∀ v ∈ C, AuxNs1563 G g (β v) (z v)) (s) :
    AuxNs1563 G g (∑ v ∈ C, β v) (aux_sym_312 p C z s) := by
  have ev := (eventually_filter_subset_lem g (∑ v ∈ C, β v)).and ((eventually_all_finset C).2 fun v aux_sym_6589 =>
    (hz v aux_sym_6589).and (eventually_filter_subset_lem g (β v)))
  filter_upwards [ev] with d ⟨⟨hd, hs⟩, aux_sym_6589⟩
  have P := sum_mem_of_zmod_finset_lem (fun v hv' => (aux_sym_6589 v hv').1.1) s
  refine ⟨P, le_antisymm (le_of_finset_lem_29 h hG hd hs P) ?_⟩
  rw [sum_eq_of_finset_lem_7 h hG hd hs, ← Finsupp.sum_finsetSum_index (fun _ => rfl) (fun _ _ _ => rfl), Finset.sum_mul]
  refine le_of_eq_of_le (Finset.sum_congr rfl fun v hv' => ?_) (sum_le_lem_237 _)
  rw [(aux_sym_6589 v hv').1.2, sum_eq_of_finset_lem_7 h hG hd (aux_sym_6589 v hv').2.2]

theorem AuxNs1563.move {g : aux_sym_2902 p j} {β} {u : W.M.F} (hu : AuxNs1563 G g β u) (g' : aux_sym_2902 p j) :
    AuxNs1563 G (g' * g) β (aux_sym_7793 _ aux_sym_5913 g' • u) := by
  have hN := aux_lem_13615 h hG
  filter_upwards [hu, eventually_filter_subset_lem g β, AuxNs4788.eventually_filter_lem_39 g', AuxNs4788.eventually_filter_lem_39 (g' * g)] with d ⟨hp, e⟩ ⟨hd, hβ⟩ hd' h_step_47154
  refine ⟨of_finset_lem_48 hd hβ hd' hp, ?_⟩
  have fix : aux_sym_7793 (p ^ (j + 1)) aux_sym_5913 g' • aux_sym_1152 G d = aux_sym_1152 G d := by
    show aux_sym_7793 _ aux_sym_5913 g' • V aux_sym_5913 (aux_sym_6687.up (j + 1) G) 1 (Finset.range d) = V aux_sym_5913 (aux_sym_6687.up (j + 1) G) 1 (Finset.range d)
    rw [aux_eq_lem_12495 hN.aux_sym_2841.eqv, mul_one, ← finset_eq_lem_96 hN hd']
  rw [sum_eq_of_finset_lem_7 h hG h_step_47154 hβ, ← sum_eq_of_finset_lem_7 h hG hd hβ, ← e, ← aux_sym_5245 (aux_sym_7793 (p ^ (j + 1)) aux_sym_5913 g') (aux_sym_1152 G d) u, fix]

theorem AuxNs1563.congr {g g' : aux_sym_2902 p j} {β β'} {u : W.M.F} (hu : AuxNs1563 G g β u) (e : aux_sym_318 W aux_sym_5913 g β = aux_sym_318 W aux_sym_5913 g' β') :
    AuxNs1563 G g' β' u := by
  filter_upwards [hu, eventually_filter_subset_lem g β, eventually_filter_subset_lem g' β'] with d hd ⟨hg, hβ⟩ ⟨hg', hβ'⟩
  obtain ⟨τ, hτ⟩ := finset_eq_lem_15 W j d
  have hO : aux_sym_318 W auxDef_6369 g β = aux_sym_318 W auxDef_6369 g' β' := by rw [← hτ g β hg hβ, ← hτ g' β' hg' hβ', e]
  obtain ⟨⟨hoff, h_step_1592, hshift⟩, hip⟩ := hd
  exact ⟨⟨hoff, h_step_1592, fun σ hσ => hO ▸ hshift σ hσ⟩, e ▸ hip⟩

theorem eq_of_submodule_zmod_lem_3 (g g' : aux_sym_2902 p j) (s s' : Finset ℕ)
    (e : Submodule.span (ZMod (p ^ (j + 1))) (aux_sym_53 g '' s) = Submodule.span (ZMod (p ^ (j + 1))) (aux_sym_53 g' '' s'))
    (ϱ : ℝ≥0) (β : ℕ →₀ ℝ) (β' : ℕ →₀ ℝ) (hβ : ∀ i, β i = if i ∈ s then (ϱ : ℝ) else 0)
    (hβ' : ∀ i, β' i = if i ∈ s' then (ϱ : ℝ) else 0) : aux_sym_318 W aux_sym_5913 g β = aux_sym_318 W aux_sym_5913 g' β' := by
  have hind : ∀ (t : Finset ℕ) (γ : ℕ →₀ ℝ), (∀ i, γ i = if i ∈ t then (ϱ : ℝ) else 0) →
      γ = (ϱ : ℝ) • ∑ l ∈ t, Finsupp.single l 1 := by
    intro t γ hγ
    ext i
    rw [hγ, Finsupp.smul_apply, Finsupp.finsetSum_apply]
    simp [Finsupp.single_apply]
  have aux_sym_6762 : ∀ {g g' : aux_sym_2902 p j} {s s' : Finset ℕ}, Submodule.span (ZMod (p ^ (j + 1))) (aux_sym_53 g '' s) =
      Submodule.span (ZMod (p ^ (j + 1))) (aux_sym_53 g' '' s') → auxDef_10189 (fun ω (l : s) => aux_sym_7649 aux_sym_5913 g l ω) fun ω (l : s') => aux_sym_7649 aux_sym_5913 g' l ω :=
    fun e ω ω' hz => funext fun l => of_submodule_zmod_lem (by rw [← e]; exact Submodule.subset_span ⟨l, l.2, rfl⟩) ω ω' hz
  rw [hind s β hβ, hind s' β' hβ', aux_eq_lem_6660, aux_eq_lem_6660, finsupp_sum_eq_of_finset_lem_5, finsupp_sum_eq_of_finset_lem_5, aux_eq_lem_12077 (aux_sym_6762 e) (aux_sym_6762 e.symm)]

theorem aux_lem_18337 (g : aux_sym_2902 p j) : AuxNs5943 (auxDef_14229 G g) ∧ IsClosed (auxDef_14229 G g) := by
  refine ⟨AuxNs5943.aux_sym_354 ⟨⟨0, ?_⟩, fun c u ⟨β, hu⟩ => ⟨_, AuxNs1563.smul h hG hu c⟩,
    fun u ⟨β, hu⟩ u' ⟨β', hu'⟩ => ⟨_, AuxNs1563.box h hG hu hu'⟩⟩, isClosed_closure⟩
  simpa [aux_eq_zero_lem_489] using aux_lem_17804 h hG g 0

private theorem eventually_filter_eq_lem_10 {g : aux_sym_2902 p j} {β : ℕ →₀ ℝ} {u : W.M.F} (hu : AuxNs1563 G g β u) :
    ∀ᶠ d in atTop, aux_sym_6129 (aux_sym_1152 G d) u = (β.sum fun _ b => b) * (j * aux_sym_197 η) :=
  (hu.and (eventually_filter_eq_lem_21 h hG g β)).mono fun _ hd => hd.1.2.trans hd.2

variable (T : AuxNs6015 (auxDef_8671 W j) (aux_sym_1152 G))

theorem dist_eq_lem_82 {g : aux_sym_2902 p j} {u u' : W.M.F} (hu : u ∈ auxDef_14229 G g) (hu' : u' ∈ auxDef_14229 G g) :
    dist (T.aux_sym_8744.aux_sym_4638 u) (T.aux_sym_8744.aux_sym_4638 u') = dist u u' ∧ T.aux_sym_8744.aux_sym_4638 (u ⊞₂ u') = T.aux_sym_8744.aux_sym_4638 u ⊞₂ T.aux_sym_8744.aux_sym_4638 u' ∧
      aux_sym_6129 (T.aux_sym_8744.aux_sym_4638 u) (T.aux_sym_8744.aux_sym_4638 u') = aux_sym_6129 u u' := by
  set S : Set W.M.F := {u | ∃ β, AuxNs1563 G g β u}
  have hS : ∀ x ∈ S ×ˢ S, dist (T.aux_sym_8744.aux_sym_4638 x.1) (T.aux_sym_8744.aux_sym_4638 x.2) = dist x.1 x.2 := by
    rintro ⟨x, y⟩ ⟨⟨β, hx⟩, ⟨β', hy⟩⟩
    refine (AuxNs6015.dist_eq_of_eventually_filter_lem T ?_).1
    filter_upwards [eventually_filter_eq_lem_10 h hG hx, eventually_filter_eq_lem_10 h hG hy, eventually_filter_eq_lem_10 h hG (AuxNs1563.box h hG hx hy)] with d e e' e''
    rw [e, e', e'', Finsupp.sum_add_index' (fun _ => rfl) fun _ _ _ => rfl, add_mul]
  have hmem : (u, u') ∈ closure (S ×ˢ S) := by rw [closure_prod_eq]; exact ⟨hu, hu'⟩
  have hdist : dist (T.aux_sym_8744.aux_sym_4638 u) (T.aux_sym_8744.aux_sym_4638 u') = dist u u' :=
    Set.EqOn.closure (f := fun x : W.M.F × W.M.F => dist (T.aux_sym_8744.aux_sym_4638 x.1) (T.aux_sym_8744.aux_sym_4638 x.2)) (g := fun x => dist x.1 x.2) hS
      (by have := T.aux_sym_8744.aux_lem_6366.continuous; fun_prop) continuous_dist hmem
  have hip : aux_sym_6129 (T.aux_sym_8744.aux_sym_4638 u) (T.aux_sym_8744.aux_sym_4638 u') = aux_sym_6129 u u' := by
    have e := dist_lem (T.aux_sym_8744.aux_sym_4638 u) (T.aux_sym_8744.aux_sym_4638 u')
    have e' := dist_lem u u'
    rw [hdist, T.aux_sym_8744.aux_eq_lem_13179, T.aux_sym_8744.aux_eq_lem_13179] at e
    linarith
  exact ⟨hdist, T.aux_sym_8744.aux_eq_lem_15705 hip, hip⟩

theorem aux_eq_lem_7815 {g : aux_sym_2902 p j} {u : ℕ → W.M.F} (hu : ∀ i, u i ∈ auxDef_14229 G g) (N : ℕ) :
    T.aux_sym_8744.aux_sym_4638 (aux_sym_2528 u N) = aux_sym_2528 (fun i => T.aux_sym_8744.aux_sym_4638 (u i)) N :=
  eq_of_dist_lem_5 ((aux_lem_18337 h hG g).1.aux_sym_571 isClosed_closure) (fun _ hx _ hy => (dist_eq_lem_82 h hG T hx hy).1) hu N

theorem of_zmod_finset_lem_17 {g : aux_sym_2902 p j} (C : Finset (OnePoint (ZMod p))) {β : OnePoint (ZMod p) → ℕ →₀ ℝ}
    {z : OnePoint (ZMod p) → W.M.F} (hz : ∀ v ∈ C, AuxNs1563 G g (β v) (z v)) (s) :
    T.aux_sym_8744.aux_sym_4638 (aux_sym_312 p C z s) = aux_sym_312 p C (fun v => T.aux_sym_8744.aux_sym_4638 (z v)) s := by
  refine T.bot C z s ?_
  have aux_sym_3246 : ∀ᶠ d in atTop, ∀ v ∈ C, aux_sym_6129 (aux_sym_1152 G d) (z v) = ((β v).sum fun _ b => b) * (j * aux_sym_197 η) :=
    (eventually_all_finset C).2 fun v aux_sym_6589 => eventually_filter_eq_lem_10 h hG (hz v aux_sym_6589)
  filter_upwards [aux_sym_3246, eventually_filter_eq_lem_10 h hG (AuxNs1563.aux_sym_347 h hG C hz s)] with d e e'
  rw [e', Finset.sum_congr rfl e, ← Finset.sum_mul, Finsupp.sum_finsetSum_index (fun _ => rfl) fun _ _ _ => rfl]

end aux_sym_4249.aux_sym_6157.aux_sym_4249.aux_sym_1256
