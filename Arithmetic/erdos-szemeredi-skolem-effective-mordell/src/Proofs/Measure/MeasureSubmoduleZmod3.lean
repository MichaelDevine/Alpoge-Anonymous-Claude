module

public import Proofs.Measure.MeasureZmodPrime29
import Proofs.Topology.ZmodPrimeEventuallyIff
import Proofs.ZMod.ZmodPrimeNnrealEq2

@[expose] public section

open Filter Topology MeasureTheory
open scoped NNReal BigOperators
set_option linter.unusedSectionVars false
noncomputable section
namespace aux_sym_4249.aux_sym_1256
open aux_sym_10020 AuxNs355 AuxNs1767
variable {p : ℕ} [Fact p.Prime] {W : zmodPrimeDef_17 p} {j : ℕ}

theorem aux_lem_14047 (g : aux_sym_2902 p j) {σ : Type} [Fintype σ] [DecidableEq σ] (i : σ ↪ ℕ) :
    AuxNs2909 fun ω α => aux_sym_9634 (aux_sym_53 g (i α)) ω := aux_lem_1526 aux_sym_5913 g i
theorem aux_lem_1318 (g : aux_sym_2902 p j) (l : ℕ) : (auxDef_9214 aux_sym_5913 g l).Is (aux_sym_9634 (aux_sym_53 g l)) := aux_lem_8596 aux_sym_5913 g l
theorem aux_lem_17204 {a : aux_sym_7019 p j} (h : zmodDef_53 a ≠ 0) : AuxNs2909 (aux_sym_9634 a) :=
  (aux_iff_lem_1763.1 (of_lin_indep_zmod_lem_4 aux_sym_5913 (fun _ : Unit => a) (linearIndependent_unique_iff.2 h))).1 ()

variable [W.IsDense] {D : AuxNs413 W} {η l : ℝ} (h : aux_sym_5591 p η l) {G : aux_sym_6687 W j} (hG : aux_sym_8606 D η l j G)
include h hG
theorem eq_of_submodule_zmod_lem (g g' : aux_sym_2902 p j) (s s' : Finset ℕ)
    (e : Submodule.span (ZMod (p ^ (j + 1))) (aux_sym_53 g '' s) = Submodule.span (ZMod (p ^ (j + 1))) (aux_sym_53 g' '' s')) :
    aux_sym_2010 G g s = aux_sym_2010 G g' s' := eq_of_submodule_zmod_lem_7 (aux_lem_13615 h hG) e
theorem eventually_filter_eq_lem_27 (g : aux_sym_2902 p j) : ∀ᶠ d in atTop, (auxDef_8671 W j).aux_sym_4638 g (aux_sym_1152 G d) = aux_sym_1152 G d ∧ aux_sym_1152 G d = aux_sym_2010 G g (Finset.range d) :=
  (AuxNs4788.eventually_filter_lem_39 g).mono fun d hd => have range := finset_eq_lem_96 (ι := aux_sym_5913) (aux_lem_13615 h hG) hd
    ⟨(aux_eq_lem_8247 g _).trans ((aux_eq_lem_12495 (aux_lem_13615 h hG).aux_sym_2841.eqv g).trans (by rw [mul_one]; exact range.symm)), range⟩
private theorem sum_eq_of_finset_lem_22 {d : ℕ} {g : aux_sym_2902 p j} (hg : AuxNs4788.AuxStruct101 g d) {β : ℕ →₀ ℝ} (hβ : β.support ⊆ Finset.range d) :
    aux_sym_6129 (aux_sym_1152 G d) (aux_sym_318 W aux_sym_5913 g β) = (β.sum fun _ b => b) * (j * aux_sym_197 η) :=
  (congrArg (aux_sym_6129 · _) (finset_eq_lem_96 (aux_lem_13615 h hG) hg)).trans (sum_eq_lem_106 (aux_lem_13615 h hG) hβ)
theorem eventually_filter_eq_lem_21 (g : aux_sym_2902 p j) (β : ℕ →₀ ℝ) :
    ∀ᶠ d in atTop, aux_sym_6129 (aux_sym_1152 G d) (aux_sym_318 W aux_sym_5913 g β) = (β.sum fun _ b => b) * (j * aux_sym_197 η) :=
  (eventually_filter_subset_lem g β).mono fun _ hd => sum_eq_of_finset_lem_22 h hG hd.1 hd.2
theorem le_of_finset_lem_29 {d : ℕ} {g : aux_sym_2902 p j} (hg : AuxNs4788.AuxStruct101 g d) {β : ℕ →₀ ℝ} (hβ : β.support ⊆ Finset.range d) {u : W.M.F}
    (hu : auxDef_25 d g β u) : aux_sym_6129 (aux_sym_1152 G d) u ≤ aux_sym_6129 (aux_sym_1152 G d) (aux_sym_318 W aux_sym_5913 g β) :=
  (finset_sum_le_lem_76 (aux_lem_13615 h hG) hg hβ hu).trans_eq (sum_eq_of_finset_lem_22 h hG hg hβ).symm
private theorem sum_eq_of_finset_lem_78 {d : ℕ} {g : aux_sym_2902 p j} (hg : AuxNs4788.AuxStruct101 g d) {τ : Type} (C : Finset τ) (β : τ → ℕ →₀ ℝ) :
    aux_sym_6129 (aux_sym_1152 G d) (aux_sym_318 W aux_sym_5913 g (∑ v ∈ C, β v)) = ∑ v ∈ C, aux_sym_6129 (aux_sym_1152 G d) (aux_sym_318 W aux_sym_5913 g (β v)) := by
  have aux_sym_4773 : aux_sym_1152 G d ∈ aux_sym_5188 W aux_sym_5913 g :=
    Set.mem_of_eq_of_mem (finset_eq_lem_96 (aux_lem_13615 h hG) hg) (aux_mem_lem_2717 (aux_lem_13615 h hG).aux_sym_2841.eqv)
  rw [(sum_mem_of_finset_lem_34 aux_sym_5913 g C β).aux_sym_4277 _ aux_sym_4773]
  exact Finset.sum_congr rfl fun v _ => ((sum_lem_153 aux_sym_5913 g (β v)).aux_sym_4277 _ aux_sym_4773).symm
theorem aux_lem_30103 {d : ℕ} {g : aux_sym_2902 p j} (hg : AuxNs4788.AuxStruct101 g d) {β β' : ℕ →₀ ℝ} (hβ : β.support ⊆ Finset.range d)
    (hβ' : β'.support ⊆ Finset.range d) {u u' : W.M.F} (hu : auxDef_25 d g β u) (hu' : auxDef_25 d g β' u')
    (e : aux_sym_6129 (aux_sym_1152 G d) u = aux_sym_6129 (aux_sym_1152 G d) (aux_sym_318 W aux_sym_5913 g β)) (e' : aux_sym_6129 (aux_sym_1152 G d) u' = aux_sym_6129 (aux_sym_1152 G d) (aux_sym_318 W aux_sym_5913 g β')) :
    auxDef_25 d g (β + β') (u ⊞₂ u') ∧ aux_sym_6129 (aux_sym_1152 G d) (u ⊞₂ u') = aux_sym_6129 (aux_sym_1152 G d) (aux_sym_318 W aux_sym_5913 g (β + β')) ∧
      aux_sym_6129 (aux_sym_1152 G d) (u ⊞₂ u') = aux_sym_6129 (aux_sym_1152 G d) u + aux_sym_6129 (aux_sym_1152 G d) u' := by
  have supp : (β + β').support ⊆ Finset.range d := Finsupp.support_add.trans (Finset.union_subset hβ hβ')
  have upper := le_of_finset_lem_29 h hG hg supp (AuxNs1767.aux_lem_30103 hu hu')
  have lower := aux_lem_27896 (aux_sym_1152 G d) u u'
  have add : aux_sym_6129 (aux_sym_1152 G d) (aux_sym_318 W aux_sym_5913 g (β + β')) = aux_sym_6129 (aux_sym_1152 G d) u + aux_sym_6129 (aux_sym_1152 G d) u' := by
    rw [e, e', sum_eq_of_finset_lem_22 h hG hg supp, sum_eq_of_finset_lem_22 h hG hg hβ, sum_eq_of_finset_lem_22 h hG hg hβ',
      Finsupp.sum_add_index' (fun _ => rfl) fun _ _ _ => rfl, add_mul]
  exact ⟨AuxNs1767.aux_lem_30103 hu hu', by linarith, by linarith⟩
theorem aux_lem_17804 (g : aux_sym_2902 p j) (β : ℕ →₀ ℝ) : AuxNs1563 G g β (aux_sym_318 W aux_sym_5913 g β) :=
  (eventually_filter_subset_lem g β).mono fun _ hd => ⟨of_finset_lem_134 hd.1 hd.2, rfl⟩
theorem aux_lem_4319 (g : aux_sym_2902 p j) {y : W.M.F} (hy : AuxNs4587 p j y) : AuxNs1563 G g 0 y :=
  (AuxNs4788.eventually_filter_lem_39 g).mono fun d hd => ⟨aux_lem_25376 hy, by
    obtain ⟨I, on, off⟩ := hy
    have nice := aux_lem_13615 h hG
    rw [aux_eq_zero_lem_489, aux_eq_zero_lem_235]
    exact eq_zero_of_finset_lem_24 (aux_lem_23406 (fun l => off _) d).symm (aux_lem_15733 nice.aux_sym_2841)
      ((finset_eq_lem_96 nice hd).symm ▸ finset_lem_77 nice.aux_sym_2841.eqv hd) on⟩
theorem finsupp_of_nnreal_lem_3 (g : aux_sym_2902 p j) (i : ℕ) {x : aux_sym_6687 W (j + 1)} (hx : Eqv x) {ϱ : ℝ≥0} (hle : Le x fun E => ϱ • aux_sym_9505 W E)
    (hip : ∀ L, AuxNs2909 L → aux_sym_6129 (x L) (G.up (j + 1) L) = ϱ * (j * aux_sym_197 η)) :
    AuxNs1563 G g (Finsupp.single i ϱ) (x (aux_sym_9634 (aux_sym_53 g i))) := by
  filter_upwards [eventually_filter_subset_lem g (Finsupp.single i ϱ), eventually_gt_atTop i] with d hd hi
  refine ⟨finsupp_lem_25 hd.1 hi hx hle, ?_⟩
  have nice := aux_lem_13615 h hG
  rw [sum_eq_of_finset_lem_22 h hG hd.1 hd.2, Finsupp.sum_single_index rfl, ← hip _ (aux_lem_3304 aux_sym_5913 g i), aux_sym_876 (x _),
    ← aux_eq_lem_14230 nice.aux_sym_2841 (Finset.mem_range.2 hi) (hx.aux_sym_35 (aux_lem_3304 aux_sym_5913 g i)), ← finset_eq_lem_96 nice hd.1]
  rfl
theorem AuxNs1563.box {g : aux_sym_2902 p j} {β β'} {u u' : W.M.F} (hu : AuxNs1563 G g β u) (hu' : AuxNs1563 G g β' u') :
    AuxNs1563 G g (β + β') (u ⊞₂ u') := by
  filter_upwards [hu, hu', eventually_filter_subset_lem g β, eventually_filter_subset_lem g β'] with d a a' b b'
  exact (aux_lem_30103 h hG b.1 b.2 b'.2 a.1 a'.1 a.2 a'.2).imp_right And.left
theorem AuxNs1563.smul {g : aux_sym_2902 p j} {β} {u : W.M.F} (hu : AuxNs1563 G g β u) (c : ℝ≥0) : AuxNs1563 G g ((c : ℝ) • β) (c • u) :=
  hu.mono fun _ hd => ⟨of_nnreal_lem_196 hd.1 c, by rw [aux_eq_lem_6660, eq_of_nnreal_lem_359, eq_of_nnreal_lem_359, hd.2]⟩
theorem AuxNs1563.aux_sym_5596 {g : aux_sym_2902 p j} {β} {u : ℕ → W.M.F} (hu : ∀ i, AuxNs1563 G g β (u i)) (N : ℕ) : AuxNs1563 G g β (aux_sym_2528 u N) := by
  filter_upwards [(eventually_all_finset (Finset.range (N + 1))).2 fun i _ => hu i, eventually_filter_subset_lem g β] with d a b
  have prec := aux_lem_16558 (fun i => (hu i).exists.choose_spec.1.1)
    fun i hi => (a i (Finset.mem_range_succ_iff.2 hi)).1
  refine ⟨prec, le_antisymm (le_of_finset_lem_29 h hG b.1 b.2 prec) ?_⟩
  have lower := (dist_finset_le_lem_4 u N).1 (aux_sym_1152 G d)
  rw [Finset.sum_congr rfl fun i hi => (aux_sym_876 _ _).trans (a i hi).2, Finset.sum_const, Finset.card_range,
    nsmul_eq_mul, Nat.cast_succ, mul_div_cancel_left₀ _ (by positivity)] at lower
  exact lower.trans_eq (aux_sym_876 _ _)
theorem AuxNs1563.aux_sym_347 {g : aux_sym_2902 p j} (C : Finset (OnePoint (ZMod p))) {β : OnePoint (ZMod p) → ℕ →₀ ℝ}
    {z : OnePoint (ZMod p) → W.M.F} (hz : ∀ v ∈ C, AuxNs1563 G g (β v) (z v)) (s) :
    AuxNs1563 G g (∑ v ∈ C, β v) (aux_sym_312 p C z s) := by
  filter_upwards [(eventually_all_finset C).2 hz, eventually_filter_subset_lem g (∑ v ∈ C, β v)] with d a b
  have prec := sum_mem_of_zmod_finset_lem (fun v aux_sym_6589 => (a v aux_sym_6589).1) s
  refine ⟨prec, le_antisymm (le_of_finset_lem_29 h hG b.1 b.2 prec) ?_⟩
  rw [sum_eq_of_finset_lem_78 h hG b.1, ← Finset.sum_congr rfl fun v aux_sym_6589 => (a v aux_sym_6589).2]
  exact sum_le_lem_237 _
theorem AuxNs1563.move {g : aux_sym_2902 p j} {β} {u : W.M.F} (hu : AuxNs1563 G g β u) (g' : aux_sym_2902 p j) :
    AuxNs1563 G (g' * g) β (aux_sym_7793 _ aux_sym_5913 g' • u) := by
  filter_upwards [hu, eventually_filter_subset_lem g β, AuxNs4788.eventually_filter_lem_39 g', eventually_filter_eq_lem_27 h hG g'] with d a b hg' fix
  refine ⟨of_finset_lem_48 b.1 b.2 hg' a.1, ?_⟩
  rw [← aux_eq_lem_9631, ← fix.1, aux_eq_lem_8247, aux_sym_5245, aux_sym_5245, a.2]
theorem AuxNs1563.congr {g g' : aux_sym_2902 p j} {β β'} {u : W.M.F} (hu : AuxNs1563 G g β u) (e : aux_sym_318 W aux_sym_5913 g β = aux_sym_318 W aux_sym_5913 g' β') :
    AuxNs1563 G g' β' u := by
  obtain ⟨d, b, b'⟩ := ((eventually_filter_subset_lem g β).and (eventually_filter_subset_lem g' β')).exists
  obtain ⟨τ, flip⟩ := finset_eq_lem_15 W j d
  have e' : aux_sym_318 W auxDef_6369 g β = aux_sym_318 W auxDef_6369 g' β' := by rw [← flip g β b.1 b.2, e, flip g' β' b'.1 b'.2]
  simpa only [AuxNs1563, auxDef_25, e, e'] using hu
theorem eq_of_submodule_zmod_lem_3 (g g' : aux_sym_2902 p j) (s s' : Finset ℕ)
    (e : Submodule.span (ZMod (p ^ (j + 1))) (aux_sym_53 g '' s) = Submodule.span (ZMod (p ^ (j + 1))) (aux_sym_53 g' '' s'))
    (ϱ : ℝ≥0) (β : ℕ →₀ ℝ) (β' : ℕ →₀ ℝ) (hβ : ∀ i, β i = if i ∈ s then (ϱ : ℝ) else 0)
    (hβ' : ∀ i, β' i = if i ∈ s' then (ϱ : ℝ) else 0) : aux_sym_318 W aux_sym_5913 g β = aux_sym_318 W aux_sym_5913 g' β' := by
  have ones : ∀ {s : Finset ℕ} {β : ℕ →₀ ℝ}, (∀ i, β i = if i ∈ s then (ϱ : ℝ) else 0) →
      β = (ϱ : ℝ) • ∑ l ∈ s, Finsupp.single l 1 := fun hβ => Finsupp.ext fun i => by
    simp [hβ, Finsupp.single_apply]
  rw [ones hβ, ones hβ', aux_eq_lem_6660, aux_eq_lem_6660, finsupp_sum_eq_of_finset_lem_5, finsupp_sum_eq_of_finset_lem_5]
  refine congrArg _ (aux_eq_lem_12077 (fun _ _ aux_sym_1626 => funext fun i => of_submodule_zmod_lem ?_ _ _ aux_sym_1626)
    fun _ _ aux_sym_1626 => funext fun i => of_submodule_zmod_lem ?_ _ _ aux_sym_1626)
  exacts [e ▸ Submodule.subset_span ⟨i, i.2, rfl⟩, e ▸ Submodule.subset_span ⟨i, i.2, rfl⟩]
theorem aux_lem_18337 (g : aux_sym_2902 p j) : AuxNs5943 (auxDef_14229 G g) ∧ IsClosed (auxDef_14229 G g) :=
  ⟨AuxNs5943.aux_sym_354 ⟨⟨0, aux_eq_zero_lem_489 (W := W) ▸ aux_lem_17804 h hG g 0⟩, fun c _ ⟨_, hu⟩ => ⟨_, hu.smul h hG c⟩,
    fun _ ⟨_, hu⟩ _ ⟨_, hu'⟩ => ⟨_, hu.box h hG hu'⟩⟩, isClosed_closure⟩
variable (T : AuxNs6015 (auxDef_8671 W j) (aux_sym_1152 G))
theorem dist_eq_lem_82 {g : aux_sym_2902 p j} {u u' : W.M.F} (hu : u ∈ auxDef_14229 G g) (hu' : u' ∈ auxDef_14229 G g) :
    dist (T.aux_sym_8744.aux_sym_4638 u) (T.aux_sym_8744.aux_sym_4638 u') = dist u u' ∧ T.aux_sym_8744.aux_sym_4638 (u ⊞₂ u') = T.aux_sym_8744.aux_sym_4638 u ⊞₂ T.aux_sym_8744.aux_sym_4638 u' ∧
      aux_sym_6129 (T.aux_sym_8744.aux_sym_4638 u) (T.aux_sym_8744.aux_sym_4638 u') = aux_sym_6129 u u' := by
  have norm : ∀ x, aux_sym_2804 (T.aux_sym_8744.aux_sym_4638 x) = aux_sym_2804 x := fun x => (aux_sym_6440.aux_le_lem_396 _ _ _ x x).2
  have aux_sym_10973 : LipschitzWith 1 T.aux_sym_8744.aux_sym_4638 := LipschitzWith.mk_one fun x y =>
    (sq_le_sq₀ dist_nonneg dist_nonneg).1 (by
      have : aux_sym_6129 x y ≤ aux_sym_6129 (T.aux_sym_8744.aux_sym_4638 x) (T.aux_sym_8744.aux_sym_4638 y) := (aux_sym_6440.aux_le_lem_396 _ _ _ x y).1
      rw [dist_lem, dist_lem, norm, norm]
      linarith)
  have cont := aux_sym_10973.continuous
  have iso : dist (T.aux_sym_8744.aux_sym_4638 u) (T.aux_sym_8744.aux_sym_4638 u') = dist u u' := by
    have closed : IsClosed {q : W.M.F × W.M.F | dist (T.aux_sym_8744.aux_sym_4638 q.1) (T.aux_sym_8744.aux_sym_4638 q.2) = dist q.1 q.2} :=
      isClosed_eq (by fun_prop) (by fun_prop)
    refine closed.closure_subset_iff.2 ?_ (closure_prod_eq.ge (Set.mk_mem_prod hu hu'))
    rintro ⟨x, x'⟩ ⟨⟨β, hx⟩, β', hx'⟩
    refine (T.dist_eq_of_eventually_filter_lem ?_).1
    filter_upwards [hx, hx', eventually_filter_subset_lem g β, eventually_filter_subset_lem g β'] with d a a' b b'
    exact (aux_lem_30103 h hG b.1 b.2 b'.2 a.1 a'.1 a.2 a'.2).2.2
  exact ⟨iso, eq_of_dist_nnreal_lem_2 aux_sym_10973 T.eq_of_nnreal_lem_456 iso, by rw [aux_sym_6129, aux_sym_6129, norm, norm, iso]⟩
theorem aux_eq_lem_7815 {g : aux_sym_2902 p j} {u : ℕ → W.M.F} (hu : ∀ i, u i ∈ auxDef_14229 G g) (N : ℕ) :
    T.aux_sym_8744.aux_sym_4638 (aux_sym_2528 u N) = aux_sym_2528 (fun i => T.aux_sym_8744.aux_sym_4638 (u i)) N :=
  eq_of_dist_lem_5 ((aux_lem_18337 h hG g).1.aux_sym_571 isClosed_closure) (fun _ hx _ hy => (dist_eq_lem_82 h hG T hx hy).1) hu N
theorem of_zmod_finset_lem_17 {g : aux_sym_2902 p j} (C : Finset (OnePoint (ZMod p))) {β : OnePoint (ZMod p) → ℕ →₀ ℝ}
    {z : OnePoint (ZMod p) → W.M.F} (hz : ∀ v ∈ C, AuxNs1563 G g (β v) (z v)) (s) :
    T.aux_sym_8744.aux_sym_4638 (aux_sym_312 p C z s) = aux_sym_312 p C (fun v => T.aux_sym_8744.aux_sym_4638 (z v)) s := by
  refine T.bot C z s ?_
  filter_upwards [AuxNs1563.aux_sym_347 h hG C hz s, (eventually_all_finset C).2 hz, AuxNs4788.eventually_filter_lem_39 g] with d a b hg
  rw [a.2, sum_eq_of_finset_lem_78 h hG hg, Finset.sum_congr rfl fun v aux_sym_6589 => (b v aux_sym_6589).2]

end aux_sym_4249.aux_sym_1256
