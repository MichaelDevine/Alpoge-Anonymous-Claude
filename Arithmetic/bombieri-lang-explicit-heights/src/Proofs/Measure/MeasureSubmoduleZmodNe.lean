module

public import Proofs.Measure.MeasureFinrankSubmodule

@[expose] public section

open Filter Topology MeasureTheory
open scoped NNReal BigOperators
noncomputable section
namespace aux_sym_4249.aux_sym_1256
open aux_sym_10020 AuxNs355
variable {p : ℕ} [Fact p.Prime] {W : zmodPrimeDef_17 p} {j d : ℕ}

namespace aux_sym_7945
theorem aux_ne_lem_65 (q l l' : ℕ) : aux_sym_225 q (aux_sym_5913 l) ≠ aux_sym_225 q (auxDef_6369 l') := fun e => by
  have : 2 * l = 2 * l' + 1 := congrArg Prod.snd e
  omega
theorem aux_lem_4441 {q : ℕ} (l : ℕ) : aux_sym_225 q (auxDef_6369 l) ∉ finsetDef_233 q aux_sym_5913 d := fun h =>
  let ⟨l', _, e⟩ := Finset.mem_image.1 h
  aux_ne_lem_65 q l' l e
omit [Fact p.Prime] in
theorem aux_eq_lem_12111 {σ : auxDef_4947} (hσ : aux_decl_715 p j d σ) {a : aux_sym_7019 p j} (ha : a.support ⊆ Finset.range d) :
    aux_decl_574 σ (aux_sym_9634 a) = (fun ω => aux_sym_9634 a ω + aux_sym_198 _ auxDef_6369 a ω) ∧ aux_decl_574 σ (aux_sym_198 _ auxDef_6369 a) = aux_sym_198 _ auxDef_6369 a := by
  have coords := fun l hl => hσ.2 l (Finset.mem_range.1 (ha hl))
  refine ⟨funext fun ω => Eq.trans ?_ Finset.sum_add_distrib, funext fun ω => ?_⟩
  · exact Finset.sum_congr rfl fun l hl => (congrArg (a l * ·) (congrFun (coords l hl).1 ω)).trans (mul_add _ _ _)
  · exact Finset.sum_congr rfl fun l hl => congrArg (a l * ·) (congrFun (coords l hl).2 ω)
omit [Fact p.Prime] in
theorem aux_lem_32902 {a : ℕ} {t : Finset ℕ} (ha : a ∉ t) : Indep (aux_sym_9634 (aux_sym_253 a : aux_sym_7019 p j)) (aux_sym_9859 (finsetDef_354 (p ^ (j + 1)) aux_sym_5913 t)) :=
  of_finset_lem_76 (of_zmod_finset_lem_24 aux_sym_5913 (s := {a}) Finsupp.support_single_subset) (of_finset_lem_354 _)
    (of_finset_lem_106 (by simpa using ha))
theorem eq_of_finset_lem_238 (s : Finset ℕ) : ∃ β : ℕ →₀ ℝ, β.support ⊆ s ∧ ∀ i, β i = if i ∈ s then 1 else 0 :=
  ⟨Finsupp.onFinset s (fun i => if i ∈ s then 1 else 0) fun i => by simp, Finsupp.support_onFinset_subset,
    fun _ => rfl⟩

variable [W.IsDense] {D : AuxNs413 W} {η l : ℝ} (h : aux_sym_5591 p η l) {G : aux_sym_6687 W j} (hG : aux_sym_8606 D η l j G) {g : aux_sym_2902 p j}
omit h hG in
theorem aux_lem_9795 {β : ℕ →₀ ℝ} {u : W.M.F} (hu : AuxNs6681 (finsetDef_233 (p ^ (j + 1)) aux_sym_5913 d) u)
    (hσ : ∀ σ, aux_decl_715 p j d σ → σ • (u ⊞₂ aux_sym_318 W auxDef_6369 g β) = u ⊞₂ aux_sym_318 W auxDef_6369 g β) : auxDef_25 d g β u :=
  ⟨⟨_, hu, aux_lem_4441⟩, hu.aux_sym_10934, hσ⟩
include h hG
theorem finsupp_lem_25 (hg : AuxNs4788.AuxStruct101 g d) {i : ℕ} (hi : i < d) (c : Prop) [Decidable c] :
    auxDef_25 d g (Finsupp.single i 1) (aux_sym_283 G c (aux_sym_9634 (aux_sym_53 g i))) ∧
      aux_sym_6129 (aux_sym_1152 G d) (aux_sym_283 G c (aux_sym_9634 (aux_sym_53 g i))) = aux_sym_6129 (aux_sym_1152 G d) (aux_sym_318 W aux_sym_5913 g (Finsupp.single i 1)) := by
  have theta : ∀ ι, aux_sym_318 W ι g (Finsupp.single i 1) = aux_sym_9505 W (aux_sym_198 _ ι (aux_sym_53 g i)) := fun ι => by
    rw [eq_of_finset_lem_140 ι g (s := {i}) fun i' => by simp [Finsupp.single_apply, eq_comm], aux_eq_lem_1467]
  have u := aux_lem_5230 g i
  have u' := aux_lem_9358 auxDef_6369 g i
  have dep := fun ι => of_zmod_finset_lem_26 ι (hg.2 i hi)
  refine ⟨aux_lem_9795 ((aux_lem_10371 h hG u).2.aux_sym_7447 (dep aux_sym_5913)) fun σ hσ => ?_, ?_⟩
  · have ind : Indep (aux_sym_9634 (aux_sym_53 g i)) (aux_sym_198 _ auxDef_6369 (aux_sym_53 g i)) := of_finset_lem_76 (dep aux_sym_5913) (dep auxDef_6369)
      (Finset.disjoint_right.2 fun n hn => by
        obtain ⟨l', -, rfl⟩ := Finset.mem_image.1 hn
        exact aux_lem_4441 l')
    rw [theta, aux_sym_5795, (aux_lem_14732 h hG).eqv σ _ u, aux_sym_7913 σ u'.1, (aux_eq_lem_12111 hσ (hg.2 i hi)).1,
      (aux_eq_lem_12111 hσ (hg.2 i hi)).2]
    exact aux_lem_1019 h hG _ _ (aux_sym_3104.2 ⟨u, u', ind⟩)
  · have prod := fun y => aux_eq_lem_13131 (Z := fun i => aux_sym_9634 (aux_sym_53 g i)) (aux_lem_21082 g (Finset.range d))
      (fun i _ => aux_lem_10371 (c := i ∈ (∅ : Finset ℕ)) h hG (aux_lem_5230 g i)) (Finset.mem_range.2 hi) (y := y)
    rw [theta, aux_eq_lem_1017 h hG hg, finset_eq_lem_14, (prod _ (aux_lem_3000 h hG u)).1, (prod _ (aux_lem_11704 u (aux_lem_10371 h hG u))).1,
      aux_lem_17077 h hG u, log_eq_lem_64 h hG u]
    simp
theorem eq_of_finset_lem_393 (hg : AuxNs4788.AuxStruct101 g d) (c : ℕ → Prop) [DecidablePred c] {s : Finset ℕ} (hs : s ⊆ Finset.range d)
    {β : ℕ →₀ ℝ} (hβ : ∀ i, β i = if i ∈ s then 1 else 0) : auxDef_25 d g β (aux_sym_4518 s fun i => aux_sym_283 G (c i) (aux_sym_9634 (aux_sym_53 g i))) ∧
      aux_sym_6129 (aux_sym_1152 G d) (aux_sym_4518 s fun i => aux_sym_283 G (c i) (aux_sym_9634 (aux_sym_53 g i))) = aux_sym_6129 (aux_sym_1152 G d) (aux_sym_318 W aux_sym_5913 g β) := by
  induction s using Finset.induction_on generalizing β with
  | empty =>
    rw [eq_of_finset_lem_140 aux_sym_5913 g hβ, aux_sym_8059, aux_sym_8059]
    refine ⟨aux_lem_9795 (of_finset_lem_31 _).1.zero fun σ _ => ?_, rfl⟩
    rw [eq_of_finset_lem_140 auxDef_6369 g hβ, aux_sym_8059, aux_sym_4274, aux_sym_9332]
  | insert a s ha ih =>
    obtain ⟨β', supp, hβ'⟩ := eq_of_finset_lem_238 s
    have hs' := (Finset.subset_insert a s).trans hs
    have aux_sym_5150 := hs (Finset.mem_insert_self a s)
    have e : β = Finsupp.single a 1 + β' := Finsupp.ext fun i => by
      rcases eq_or_ne i a with rfl | hi
      · simp [hβ, hβ', ha]
      · simp [hβ, hβ', hi]
    obtain ⟨p₁, i₁⟩ := finsupp_lem_25 h hG hg (Finset.mem_range.1 aux_sym_5150) (c a)
    obtain ⟨p₂, i₂⟩ := ih hs' hβ'
    have := aux_lem_30103 h hG hg (Finsupp.support_single_subset.trans (by simpa using aux_sym_5150)) (supp.trans hs') p₁ p₂ i₁ i₂
    rw [(of_finset_lem_392 h hG g _ c).aux_lem_218 ha, e]
    exact ⟨this.1, this.2.1⟩
theorem eq_of_submodule_zmod_lem_4 {AuxStruct50 : Submodule (ZMod p) (auxDef_270 p)} (hB : AuxStruct50 ≤ aux_sym_7833 p d) (hg : AuxNs4788.AuxStruct101 g d) {β : ℕ →₀ ℝ}
    (hβ : ∀ i, β i = if i < d then 1 else 0) {d' : ℕ} (hd : d ≤ d') :
    auxDef_25 d' g β (aux_sym_3952 G AuxStruct50 d) ∧ aux_sym_6129 (aux_sym_1152 G d') (aux_sym_3952 G AuxStruct50 d) = aux_sym_6129 (aux_sym_1152 G d') (aux_sym_318 W aux_sym_5913 g β) := by
  obtain ⟨k, s, ha⟩ := aux_lem_4458 (j := j) hB
  have hβ' : ∀ i, β i = if i ∈ Finset.range d then 1 else 0 := by simpa using hβ
  have theta : ∀ ι, aux_sym_318 W ι g β = aux_sym_318 W ι k β := fun ι => by
    rw [eq_of_finset_lem_140 ι g hβ', eq_of_finset_lem_140 ι k hβ', ← finset_lem_60 ι hg, ← finset_lem_60 ι ha.1]
  rw [aux_eq_lem_9755 h hG ha, auxDef_25, theta, theta]
  exact eq_of_finset_lem_393 h hG (aux_lem_6645 ha.1 hd) (· ∈ s) (Finset.range_mono hd) hβ'
end aux_sym_7945
open aux_sym_7945

variable [W.IsDense] {D : AuxNs413 W} {η l : ℝ} (h : aux_sym_5591 p η l) {G : aux_sym_6687 W j} (hG : aux_sym_8606 D η l j G)
  {AuxStruct50 h_step_46006 : Submodule (ZMod p) (auxDef_270 p)}
include h hG
theorem aux_eq_lem_7488 (hB : AuxStruct50 ≤ aux_sym_7833 p d) {g : aux_sym_2902 p j} (hg : AuxNs4788.AuxStruct101 g d) (β : ℕ →₀ ℝ)
    (hβ : ∀ i, β i = if i < d then 1 else 0) :
    auxDef_25 d g β (aux_sym_3952 G AuxStruct50 d) ∧ aux_sym_6129 (aux_sym_1152 G d) (aux_sym_3952 G AuxStruct50 d) = aux_sym_6129 (aux_sym_1152 G d) (aux_sym_318 W aux_sym_5913 g β) :=
  eq_of_submodule_zmod_lem_4 h hG hB hg hβ le_rfl
theorem aux_eq_lem_3406 (hB : AuxStruct50 ≤ aux_sym_7833 p d) (hB' : h_step_46006 ≤ aux_sym_7833 p d) :
    aux_sym_6129 (aux_sym_1152 G d) (aux_sym_3952 G AuxStruct50 d ⊞₂ aux_sym_3952 G h_step_46006 d) = aux_sym_6129 (aux_sym_1152 G d) (aux_sym_3952 G AuxStruct50 d) + aux_sym_6129 (aux_sym_1152 G d) (aux_sym_3952 G h_step_46006 d) := by
  obtain ⟨β, supp, hβ⟩ := eq_of_finset_lem_238 (Finset.range d)
  obtain ⟨p₁, i₁⟩ := aux_eq_lem_7488 h hG hB (aux_lem_851 d) β (by simpa using hβ)
  obtain ⟨p₂, i₂⟩ := aux_eq_lem_7488 h hG hB' (aux_lem_851 d) β (by simpa using hβ)
  exact (aux_lem_30103 h hG (aux_lem_851 d) supp supp p₁ p₂ i₁ i₂).2.2

theorem aux_lem_10667 {d₀ : ℕ} (hB : AuxStruct50 ≤ aux_sym_7833 p d₀) : aux_sym_7570 (aux_sym_1152 G) (aux_sym_3952 G AuxStruct50) := by
  refine of_eventually_filter_lem_20 (y := aux_sym_3952 G AuxStruct50 d₀) (y' := aux_sym_1152 G d₀) (eventually_atTop.2 ⟨d₀, fun d hd => ?_⟩)
  induction d, hd using Nat.le_induction with
  | base => rfl
  | succ d hd ih =>
    have hd' := hB.trans (aux_le_lem_2622 hd)
    have mem := aux_lem_10371 (c := False) h hG (aux_lem_5230 1 d)
    rw [aux_eq_lem_297 G not_false] at mem
    have zero : ∀ y : W.M.F, aux_sym_34 (aux_sym_9859 (finsetDef_233 (p ^ (j + 1)) aux_sym_5913 d)) y → aux_sym_6129 (G.up (j + 1) (aux_sym_9634 (aux_sym_253 d))) y = 0 :=
      fun y => aux_eq_zero_lem_338 (aux_lem_32902 Finset.notMem_range_self) mem.1 mem.2
    have f₁ := (aux_le_lem_4179 h hG hd').2.1
    have f₂ := (aux_le_lem_4179 h hG (bot_le (a := aux_sym_7833 p d))).2.1
    rw [← ih, ← aux_eq_lem_12005 h hG, ← aux_eq_lem_12005 h hG, aux_eq_lem_6756 h hG hd', aux_eq_lem_6756 h hG bot_le]
    refine aux_eq_lem_11394 _ _ _ ?_
    rw [zero _ f₁, zero _ f₂, zero _ ((aux_lem_5172 _).1.box _ f₁ _ f₂), add_zero]
theorem finset_lem_35 (g : aux_sym_2902 p j) (i : ℕ) : aux_sym_7570 (aux_sym_1152 G) fun d => aux_sym_2010 G g ((Finset.range d).erase i) := by
  refine of_eventually_filter_lem_20 (y := 0) (y' := G.up (j + 1) (aux_sym_9634 (aux_sym_53 g i))) ?_
  filter_upwards [AuxNs4788.eventually_filter_lem_39 g, eventually_gt_atTop i] with d hg hi
  rw [aux_eq_lem_1017 h hG hg, finset_eq_lem_14, (of_finset_lem_392 h hG g _ _).erase (Finset.mem_range.2 hi),
    ← aux_eq_lem_11394 (aux_sym_2010 G g ((Finset.range d).erase i)) 0 _ (by simp), aux_sym_3680]
  rfl

end aux_sym_4249.aux_sym_1256
