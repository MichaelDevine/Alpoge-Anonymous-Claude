module

public import Proofs.Measure.MeasureFinrankSubmodule8

namespace aux_sym_4249.aux_sym_6157.aux_sym_4249.aux_sym_1256
export _root_.aux_sym_4249.aux_sym_1256 (aux_sym_7570 of_eventually_filter_lem_20 of_finset_lem_31 of_zmod_finset_lem_26 aux_eq_lem_11394)
end aux_sym_4249.aux_sym_6157.aux_sym_4249.aux_sym_1256
namespace aux_sym_4249.aux_sym_6157.aux_sym_4249.aux_sym_1256.aux_sym_7945
export _root_.aux_sym_4249.aux_sym_1256.aux_sym_7945 (aux_sym_8059 aux_eq_lem_1467)
end aux_sym_4249.aux_sym_6157.aux_sym_4249.aux_sym_1256.aux_sym_7945
namespace aux_sym_4249.aux_sym_6157
end aux_sym_4249.aux_sym_6157
open aux_sym_4249.aux_sym_6157

@[expose] public section

open Filter Topology MeasureTheory
open scoped NNReal BigOperators
noncomputable section
namespace aux_sym_4249.aux_sym_6157.aux_sym_4249.aux_sym_1256
open _root_.aux_sym_4249 _root_.aux_sym_4249.aux_sym_1256
open aux_sym_10020 AuxNs355
variable {p : ℕ} [Fact p.Prime] {W : zmodPrimeDef_17 p} {j d : ℕ}

namespace aux_sym_7945
open _root_.aux_sym_4249.aux_sym_1256.aux_sym_7945
theorem aux_ne_lem_65 (q l l' : ℕ) : aux_sym_225 q (aux_sym_5913 l) ≠ aux_sym_225 q (auxDef_6369 l') := by
  intro e
  have h : 2 * l = 2 * l' + 1 := congrArg Prod.snd e
  omega
theorem aux_lem_4441 {q : ℕ} (l : ℕ) : aux_sym_225 q (auxDef_6369 l) ∉ finsetDef_233 q aux_sym_5913 d := by
  intro hm
  obtain ⟨m, -, e⟩ := Finset.mem_image.1 hm
  exact aux_ne_lem_65 q m l e
omit [Fact p.Prime] in
theorem aux_eq_lem_12111 {σ : auxDef_4947} (hσ : aux_decl_715 p j d σ) {a : aux_sym_7019 p j} (ha : a.support ⊆ Finset.range d) :
    aux_decl_574 σ (aux_sym_9634 a) = (fun ω => aux_sym_9634 a ω + aux_sym_198 _ auxDef_6369 a ω) ∧ aux_decl_574 σ (aux_sym_198 _ auxDef_6369 a) = aux_sym_198 _ auxDef_6369 a := by
  refine ⟨funext fun ω => ?_, funext fun ω => ?_⟩ <;>
    simp only [aux_decl_574, aux_sym_198, Function.comp_apply, ← Finsupp.sum_add, ← mul_add] <;>
    refine Finsupp.sum_congr fun l hl => congrArg (a l * ·) ?_
  exacts [congrFun (hσ.2 l (Finset.mem_range.1 (ha hl))).1 ω,
    congrFun (hσ.2 l (Finset.mem_range.1 (ha hl))).2 ω]
omit [Fact p.Prime] in
theorem aux_lem_32902 {a : ℕ} {t : Finset ℕ} (ha : a ∉ t) :
    Indep (aux_sym_9634 (aux_sym_253 a : aux_sym_7019 p j)) (aux_sym_9859 (finsetDef_354 (p ^ (j + 1)) aux_sym_5913 t)) := by
  exact of_finset_lem_76 (of_zmod_finset_lem_24 aux_sym_5913 Finsupp.support_single_subset) (of_finset_lem_354 _)
    (of_finset_lem_106 (Finset.disjoint_singleton_left.2 ha))
theorem eq_of_finset_lem_238 (s : Finset ℕ) :
    ∃ β : ℕ →₀ ℝ, β.support ⊆ s ∧ ∀ i, β i = if i ∈ s then 1 else 0 := by
  exact ⟨Finsupp.indicator s fun _ _ => 1, Finsupp.support_indicator_subset _ _, fun i => by
    simp [Finsupp.indicator_apply]⟩
variable [W.IsDense] {D : AuxNs413 W} {η l : ℝ} (h : aux_sym_5591 p η l) {G : aux_sym_6687 W j} (hG : aux_sym_8606 D η l j G)
  {g : aux_sym_2902 p j}
omit h hG in
theorem aux_lem_9795 {β : ℕ →₀ ℝ} {u : W.M.F} (hu : AuxNs6681 (finsetDef_233 (p ^ (j + 1)) aux_sym_5913 d) u)
    (hσ : ∀ σ, aux_decl_715 p j d σ → σ • (u ⊞₂ aux_sym_318 W auxDef_6369 g β) = u ⊞₂ aux_sym_318 W auxDef_6369 g β) :
    auxDef_25 d g β u := by
  exact ⟨⟨_, hu, fun l => aux_lem_4441 l⟩, hu.aux_sym_10934, hσ⟩
include h hG
theorem finsupp_lem_25 (hg : AuxNs4788.AuxStruct101 g d) {i : ℕ} (hi : i < d) (c : Prop) [Decidable c] :
    auxDef_25 d g (Finsupp.single i 1) (aux_sym_283 G c (aux_sym_9634 (aux_sym_53 g i))) ∧
      aux_sym_6129 (aux_sym_1152 G d) (aux_sym_283 G c (aux_sym_9634 (aux_sym_53 g i))) = aux_sym_6129 (aux_sym_1152 G d) (aux_sym_318 W aux_sym_5913 g (Finsupp.single i 1)) := by
  have sup := hg.2 i hi
  have hL := aux_lem_9358 aux_sym_5913 g i
  have aux_sym_5344 (ι : ℕ ↪ ℕ) : aux_sym_318 W ι g (.single i 1) = aux_sym_9505 W (aux_sym_198 _ ι (aux_sym_53 g i)) := by
    rw [eq_of_finset_lem_140 ι g (s := {i}) fun k => by simp [Finsupp.single_apply, eq_comm],
      aux_sym_7945.aux_eq_lem_1467]
  have e (y) (hy : AuxNs2000 (aux_sym_9634 (aux_sym_53 g i)) (aux_sym_283 G (i ∈ (∅ : Finset ℕ)) (aux_sym_9634 (aux_sym_53 g i))) y) :
      aux_sym_6129 (aux_sym_1152 G d) y = aux_sym_6129 (aux_sym_283 G (i ∈ (∅ : Finset ℕ)) (aux_sym_9634 (aux_sym_53 g i))) y := by
    rw [aux_eq_lem_1017 h hG hg, finset_eq_lem_14]
    exact (aux_eq_lem_13131 (Z := fun l => aux_sym_9634 (aux_sym_53 g l)) (aux_lem_21082 g _)
      (fun l _ => aux_lem_10371 (c := l ∈ (∅ : Finset ℕ)) h hG (aux_lem_9358 aux_sym_5913 g l))
      (Finset.mem_range.2 hi) hy).1
  refine ⟨aux_lem_9795 ((aux_lem_10371 h hG hL).2.aux_sym_7447 (of_zmod_finset_lem_26 aux_sym_5913 sup)) fun σ hσ => ?_, ?_⟩
  · have := aux_eq_lem_12111 hσ sup
    rw [aux_sym_5344, aux_sym_5795, (aux_lem_14732 (c := c) h hG).eqv σ _ hL, aux_sym_7913 σ (aux_lem_9358 auxDef_6369 g i).1, this.1,
      this.2]
    exact aux_lem_1019 h hG _ _ (aux_sym_3104.2 ⟨hL, aux_lem_9358 auxDef_6369 g i, of_finset_lem_76
      (of_zmod_finset_lem_26 aux_sym_5913 sup) (of_zmod_finset_lem_26 auxDef_6369 sup) (Finset.disjoint_right.2 fun _ hn =>
        let ⟨l, _, e⟩ := Finset.mem_image.1 hn; e ▸ aux_lem_4441 l)⟩)
  · rw [aux_sym_5344, e _ (aux_lem_3000 h hG hL), e _ (aux_lem_11704 hL (aux_lem_10371 h hG hL))]
    simp [aux_lem_17077 h hG hL, log_eq_lem_64 h hG hL]
theorem eq_of_finset_lem_393 (hg : AuxNs4788.AuxStruct101 g d) (c : ℕ → Prop) [DecidablePred c] {s : Finset ℕ}
    (hs : s ⊆ Finset.range d) {β : ℕ →₀ ℝ} (hβ : ∀ i, β i = if i ∈ s then 1 else 0) :
    auxDef_25 d g β (aux_sym_4518 s fun i => aux_sym_283 G (c i) (aux_sym_9634 (aux_sym_53 g i))) ∧
      aux_sym_6129 (aux_sym_1152 G d) (aux_sym_4518 s fun i => aux_sym_283 G (c i) (aux_sym_9634 (aux_sym_53 g i))) = aux_sym_6129 (aux_sym_1152 G d) (aux_sym_318 W aux_sym_5913 g β) := by
  obtain rfl : β = ∑ i ∈ s, .single i 1 := by
    ext
    simp [hβ, Finsupp.single_apply]
  clear hβ
  induction s using Finset.induction_on with
  | empty =>
    have t0 (ι) : aux_sym_318 W ι g 0 = 0 := aux_sym_7945.aux_sym_8059 _
    rw [Finset.sum_empty, aux_sym_7945.aux_sym_8059, t0]
    exact ⟨aux_lem_9795 (of_finset_lem_31 _).1.zero fun σ _ => by rw [t0, aux_sym_3680, aux_sym_9332], rfl⟩
  | @insert a s ha ih =>
    obtain ⟨h₁, h₂⟩ := Finset.insert_subset_iff.1 hs
    obtain ⟨p₀, e₀⟩ := finsupp_lem_25 h hG hg (Finset.mem_range.1 h₁) (c a)
    obtain ⟨p₁, e₁⟩ := ih h₂
    rw [Finset.sum_insert ha, (of_finset_lem_392 h hG g _ c).aux_lem_218 ha]
    exact (aux_lem_30103 h hG hg (by simpa using h₁) (Finsupp.support_finsetSum.trans
      (Finset.biUnion_subset.2 fun i hi => by simpa using h₂ hi)) p₀ p₁ e₀ e₁).imp_right And.left
theorem eq_of_submodule_zmod_lem_4 {AuxStruct50 : Submodule (ZMod p) (auxDef_270 p)} (hB : AuxStruct50 ≤ aux_sym_7833 p d) (hg : AuxNs4788.AuxStruct101 g d) {β : ℕ →₀ ℝ}
    (hβ : ∀ i, β i = if i < d then 1 else 0) {d' : ℕ} (hd : d ≤ d') :
    auxDef_25 d' g β (aux_sym_3952 G AuxStruct50 d) ∧ aux_sym_6129 (aux_sym_1152 G d') (aux_sym_3952 G AuxStruct50 d) = aux_sym_6129 (aux_sym_1152 G d') (aux_sym_318 W aux_sym_5913 g β) := by
  obtain ⟨g', s, ha⟩ := aux_lem_4458 (j := j) hB
  have hβ' : ∀ i, β i = if i ∈ Finset.range d then 1 else 0 := fun i => by simpa using hβ i
  have aux_sym_5344 (ι) : aux_sym_318 W ι g' β = aux_sym_318 W ι g β := by
    rw [eq_of_finset_lem_140 ι g' hβ', eq_of_finset_lem_140 ι g hβ', ← finset_lem_60 ι ha.1, ← finset_lem_60 ι hg]
  obtain ⟨hp, e⟩ := eq_of_finset_lem_393 h hG (aux_lem_6645 ha.1 hd) (· ∈ s) (Finset.range_subset_range.2 hd) hβ'
  rw [aux_eq_lem_9755 h hG ha, finset_eq_lem_14]
  refine ⟨?_, e.trans (by rw [aux_sym_5344])⟩
  unfold auxDef_25 at hp ⊢
  rwa [← aux_sym_5344]
end aux_sym_7945
open aux_sym_7945

variable [W.IsDense] {D : AuxNs413 W} {η l : ℝ} (h : aux_sym_5591 p η l) {G : aux_sym_6687 W j} (hG : aux_sym_8606 D η l j G)
  {AuxStruct50 h_step_46006 : Submodule (ZMod p) (auxDef_270 p)}
include h hG
theorem aux_eq_lem_7488 (hB : AuxStruct50 ≤ aux_sym_7833 p d) {g : aux_sym_2902 p j} (hg : AuxNs4788.AuxStruct101 g d) (β : ℕ →₀ ℝ)
    (hβ : ∀ i, β i = if i < d then 1 else 0) :
    auxDef_25 d g β (aux_sym_3952 G AuxStruct50 d) ∧ aux_sym_6129 (aux_sym_1152 G d) (aux_sym_3952 G AuxStruct50 d) = aux_sym_6129 (aux_sym_1152 G d) (aux_sym_318 W aux_sym_5913 g β) := by
  exact eq_of_submodule_zmod_lem_4 h hG hB hg hβ le_rfl
theorem aux_eq_lem_3406 (hB : AuxStruct50 ≤ aux_sym_7833 p d) (hB' : h_step_46006 ≤ aux_sym_7833 p d) :
    aux_sym_6129 (aux_sym_1152 G d) (aux_sym_3952 G AuxStruct50 d ⊞₂ aux_sym_3952 G h_step_46006 d) = aux_sym_6129 (aux_sym_1152 G d) (aux_sym_3952 G AuxStruct50 d) + aux_sym_6129 (aux_sym_1152 G d) (aux_sym_3952 G h_step_46006 d) := by
  obtain ⟨β, hs, hβ⟩ := eq_of_finset_lem_238 (Finset.range d)
  have u (B) (hB : B ≤ aux_sym_7833 p d) := aux_eq_lem_7488 h hG hB (aux_lem_851 d) β fun i => by simpa using hβ i
  exact (aux_lem_30103 h hG (aux_lem_851 d) hs hs (u _ hB).1 (u _ hB').1 (u _ hB).2 (u _ hB').2).2.2
theorem aux_lem_10667 {d₀ : ℕ} (hB : AuxStruct50 ≤ aux_sym_7833 p d₀) : aux_sym_7570 (aux_sym_1152 G) (aux_sym_3952 G AuxStruct50) := by
  refine of_eventually_filter_lem_20 (y := aux_sym_3952 G AuxStruct50 d₀) (y' := aux_sym_1152 G d₀) ((eventually_ge_atTop d₀).mono fun d hd => ?_)
  induction d, hd using Nat.le_induction with
  | base => rfl
  | succ d hd ih =>
    have h_step_14542 := hB.trans (aux_le_lem_2622 hd)
    have hw := aux_lem_10371 (c := False) (L := aux_sym_9634 (aux_sym_253 d)) h hG (aux_lem_17204 (by simp [finsupp_eq_lem_118]))
    rw [aux_eq_lem_297 G not_false] at hw
    have aux_sym_4002 := (aux_le_lem_4179 h hG h_step_14542).2.1
    have h_step_11341 := (aux_le_lem_4179 h hG (bot_le (a := aux_sym_7833 p d))).2.1
    rw [aux_eq_lem_6756 h hG h_step_14542, ← aux_eq_lem_12005 h hG, aux_eq_lem_6756 h hG bot_le, aux_eq_lem_11394 _ _ _ (by
      rw [aux_eq_zero_lem_338 (aux_lem_32902 (by simp)) hw.1 hw.2 aux_sym_4002, aux_eq_zero_lem_338 (aux_lem_32902 (by simp)) hw.1 hw.2 h_step_11341,
        aux_eq_zero_lem_338 (aux_lem_32902 (by simp)) hw.1 hw.2 ((aux_lem_5172 _).1.box _ aux_sym_4002 _ h_step_11341), add_zero]),
      aux_eq_lem_12005 h hG, ih]
theorem finset_lem_35 (g : aux_sym_2902 p j) (i : ℕ) : aux_sym_7570 (aux_sym_1152 G) fun d => aux_sym_2010 G g ((Finset.range d).erase i) := by
  apply of_eventually_filter_lem_20
  filter_upwards [eventually_filter_eq_lem_27 h hG g, eventually_gt_atTop i] with d hd hi
  have fl : AuxNs3828 (Finset.range d) fun l => G.up (j + 1) (aux_sym_9634 (aux_sym_53 g l)) :=
    of_finset_lem_392 h hG g _ fun _ => False
  rw [hd.2, aux_sym_2010, aux_sym_2010, fl.erase (Finset.mem_range.2 hi)]
  simpa using aux_eq_lem_11394 _ 0 _ (by simp)
end aux_sym_4249.aux_sym_6157.aux_sym_4249.aux_sym_1256
