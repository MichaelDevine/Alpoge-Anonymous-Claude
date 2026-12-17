module

public import Proofs.General.AuxModule46
public import Proofs.Measure.MeasureSubgroupFilter3
import Proofs.Finset.LogFinsetCardLt
import Proofs.Topology.EventuallyNhdsFilterDefs

@[expose] public section

open MeasureTheory Filter Topology
open scoped NNReal ENNReal BigOperators
noncomputable section
namespace aux_sym_4249
set_option warn.classDefReducibility false
universe u

set_option linter.unusedSectionVars false
set_option linter.unusedVariables false
variable {N : Type} [AuxClass N] [DecidableEq N]

theorem of_finset_lem_19 (I : Finset N) (Y : aux_sym_384 N) :
    aux_sym_6188 I Y = aux_sym_10343.H fun a : (n : I) → Fin (AuxClass.size (n : N)) => Quotient.mk Y (aux_sym_383 I a) :=
  AuxNs2160.of_finset_lem_19 I Y
theorem le_of_finset_lem_73 (I : Finset N) (Y : aux_sym_384 N) : 0 ≤ aux_sym_6188 I Y :=
  (of_finset_lem_19 I Y).symm ▸ aux_sym_10343.aux_le_lem_8290 _
theorem eq_zero_of_finset_lem_53 (I : Finset N) : aux_sym_6188 I (⊤ : aux_sym_384 N) = 0 :=
  AuxNs2160.eq_zero_of_finset_lem_53 I
theorem le_of_finset_lem_111 (I : Finset N) {Y Y' : aux_sym_384 N} (h : Y ≤ Y') : aux_sym_6188 I Y' ≤ aux_sym_6188 I Y :=
  AuxNs2160.le_of_finset_lem_111 I h
theorem aux_eq_lem_3685 {I : Finset N} {Y Y' : aux_sym_384 N} (hY : Y.aux_sym_7508 I) (h : Y ≤ Y') (e : aux_sym_6188 I Y ≤ aux_sym_6188 I Y') :
    Y = Y' :=
  AuxNs2160.aux_eq_lem_3685 hY h e
theorem aux_eq_lem_13047 {I I' : Finset N} (h : I ⊆ I') {Y : aux_sym_384 N} (hY : Y.aux_sym_7508 I) : aux_sym_6188 I' Y = aux_sym_6188 I Y :=
  AuxNs2160.aux_eq_lem_13047 h hY
theorem aux_eq_lem_1216 {I I' : Finset N} (h : Disjoint I I') {Y Y' : aux_sym_384 N} (hY : Y.aux_sym_7508 I)
    (hY' : Y'.aux_sym_7508 I') : aux_sym_6188 (I ∪ I') (Y ⊓ Y') = aux_sym_6188 I Y + aux_sym_6188 I' Y' :=
  AuxNs2160.aux_eq_lem_1216 h hY hY'

namespace aux_sym_1917
variable {I I' : Finset N} {x x' y : aux_sym_1917 N}
theorem AuxNs6217.aux_lem_256 (h : x.AuxNs6217 I) (le : I ⊆ I') : x.AuxNs6217 I' :=
  AuxNs2836.aux_lem_14577 h le
theorem AuxNs6217.aux_lem_4 (h : x.AuxNs6217 I) (h' : x.AuxNs6217 I') : x.AuxNs6217 (I ∩ I') :=
  AuxNs2160.aux_lem_29409 h h'
theorem aux_lem_6477 {κ : Type} [Finite κ] (x : κ → aux_sym_1917 N) (h : ∀ i, (x i).AuxNs392) : ∃ I, ∀ i, (x i).AuxNs6217 I := by
  have := Fintype.ofFinite κ
  choose A hA using h
  exact ⟨Finset.univ.biUnion A, fun i => (hA i).aux_lem_256 (Finset.subset_biUnion_of_mem A (Finset.mem_univ i))⟩
theorem aux_lem_28911 {Y : aux_sym_384 N} (h : Y.aux_sym_7508 I) : (F Y).AuxNs6217 I :=
  AuxNs2160.aux_lem_25490 Y I ▸ (AuxNs2160.aux_le_lem_6504 h 0 1 zero_le_one).aux_lem_12663
theorem aux_lem_19386 {Y : aux_sym_384 N} (h : Y.aux_sym_7508 I) : (aux_sym_8411 Y I).AuxNs6217 I :=
  AuxNs2160.le_of_finset_lem_133 Y I ▸ (AuxNs2160.aux_le_lem_6504 h (-1) 0 neg_one_lt_zero.le).aux_lem_12663
theorem aux_lem_14245 : (aux_sym_256 : aux_sym_1917 N).AuxNs6217 I :=
  aux_lem_28911 le_top
theorem aux_lem_23342 {Y : aux_sym_384 N} (h : Y.aux_sym_7508 I) : (F Y).AuxNs423 :=
  ⟨⟨I, aux_lem_28911 h⟩, fun _ ht => ite_eq_left ht⟩
theorem AuxNs6217.aux_sym_226 (h : x.AuxNs6217 I) {ξ : ℝ} (hξ : 0 < ξ) : (x.aux_sym_226 ξ).AuxNs6217 I := by
  rw [← AuxNs2160.aux_eq_lem_650 h, AuxNs2160.aux_eq_lem_11150 hξ]
  exact ((AuxNs2160.aux_lem_1359 h).comp (continuous_id.div_const ξ) (fun _ _ st => div_le_div_of_nonneg_right st hξ.le)
    fun t => ⟨t * ξ, mul_div_cancel_right₀ t hξ.ne'⟩).aux_lem_12663
theorem AuxNs6217.add (h : x.AuxNs6217 I) (h' : x'.AuxNs6217 I') (hd : Disjoint I I') : (x.add x').AuxNs6217 (I ∪ I') :=
  AuxNs2160.aux_eq_lem_278 h h' hd ▸ ((AuxNs2160.aux_lem_1359 h).aux_decl_208 (AuxNs2160.aux_lem_1359 h')).aux_lem_12663
theorem AuxNs6217.move (h : x.AuxNs6217 I) {g : Equiv.Perm (auxDef_77 N)} (h₁ : (aux_sym_3124 I).move g = aux_sym_3124 I')
    (h₂ : (aux_sym_90 I).move g = aux_sym_90 I') : (x.move g).AuxNs6217 I' := by
  rw [← AuxNs2160.aux_eq_lem_650 h, AuxNs2160.aux_eq_lem_3052 h₂]
  exact ((AuxNs2160.aux_lem_1359 h).move h₁).aux_lem_12663
theorem AuxNs392.move (h : x.AuxNs392) {g : Equiv.Perm (auxDef_77 N)} (hg : AuxNs4763 g) : (x.move g).AuxNs392 :=
  AuxNs2836.aux_lem_28787 h hg (hg.imp fun _ => Renaming.aux_decl_130)
theorem AuxNs6217.aux_eq_lem_4608 (h : x.AuxNs6217 I') {g : Equiv.Perm (auxDef_77 N)} (hg : Renaming g I)
    (hd : Disjoint I I') : x.move g = x := by
  rw [← AuxNs2160.aux_eq_lem_650 h, AuxNs2160.aux_eq_lem_3052 (AuxNs2160.aux_eq_lem_9596 hg hd)]
  congr 1
  exact funext fun t => hg.aux_eq_lem_4608 hd (AuxNs2160.of_finset_lem_96 x I' t)
theorem AuxNs6217.lift (h : x.AuxNs6217 I) {ϱ : ℝ} (h_step_2350 : 0 ≤ ϱ) : (x.lift ϱ I).AuxNs6217 I :=
  ((AuxNs2160.aux_lem_1359 h).comp (continuous_sub_right ϱ) (fun _ _ st => sub_le_sub_right st ϱ)
    fun t => ⟨t + ϱ, add_sub_cancel_right t ϱ⟩).aux_lem_12663
theorem AuxNs6217.eventually_filter_lem_13 (h : x.AuxNs6217 I) : ∀ᶠ ϱ : ℝ in atTop, (x.lift ϱ I).AuxNs423 := by
  obtain ⟨t₀, ht₀⟩ := (AuxNs2160.aux_lem_1359 h).low
  filter_upwards [eventually_ge_atTop 0, eventually_ge_atTop (-t₀)] with ϱ h₀ h₁
  refine ⟨⟨I, h.lift h₀⟩, fun t ht => (ite_eq_left ht).trans (AuxNs2160.aux_eq_lem_12733 ?_)⟩
  exact ((AuxNs2160.aux_lem_1359 h).mono (by linarith)).trans ht₀
theorem add_comm' (x x' : aux_sym_1917 N) : x.add x' = x'.add x :=
  funext fun t => by rw [add, add, sup_comm, inf_comm]
theorem aux_sym_627 (x : aux_sym_1917 N) : x.add aux_sym_256 = x := by
  funext t
  simp only [add, AuxNs2836.aux_sym_24]
  split_ifs
  exacts [sup_bot_eq _, inf_top_eq _]
theorem aux_eq_lem_15952 (x : aux_sym_1917 N) : x.aux_sym_226 1 = x :=
  funext fun t => congrArg x (div_one t)
theorem aux_eq_lem_7332 (ξ aux_sym_444 : ℝ) (x : aux_sym_1917 N) : (x.aux_sym_226 aux_sym_444).aux_sym_226 ξ = x.aux_sym_226 (ξ * aux_sym_444) :=
  funext fun t => congrArg x (div_div t ξ aux_sym_444)
theorem aux_eq_lem_12311 {ξ : ℝ} (hξ : 0 < ξ) : (aux_sym_256 : aux_sym_1917 N).aux_sym_226 ξ = aux_sym_256 := by
  funext t
  simp only [aux_sym_226, AuxNs2836.aux_sym_24, AuxNs2160.aux_iff_lem_926 hξ]
theorem aux_eq_lem_4719 {ξ : ℝ} (hξ : 0 < ξ) (x x' : aux_sym_1917 N) : (x.add x').aux_sym_226 ξ = (x.aux_sym_226 ξ).add (x'.aux_sym_226 ξ) := by
  funext t
  simp only [aux_sym_226, add, AuxNs2160.aux_iff_lem_926 hξ]
theorem aux_lem_23914 (g : Equiv.Perm (auxDef_77 N)) (ξ : ℝ) (x : aux_sym_1917 N) :
    (x.aux_sym_226 ξ).move g = (x.move g).aux_sym_226 ξ := rfl
theorem move_add (g : Equiv.Perm (auxDef_77 N)) (x x' : aux_sym_1917 N) :
    (x.add x').move g = (x.move g).add (x'.move g) := by
  funext t
  simp only [move, add]
  split_ifs
  exacts [aux_sym_384.aux_eq_lem_11064 g _ _, aux_sym_384.aux_eq_lem_387 g _ _]
theorem aux_sym_10017 (g : Equiv.Perm (auxDef_77 N)) : (aux_sym_256 : aux_sym_1917 N).move g = aux_sym_256 := by
  funext t
  simp only [move, AuxNs2836.aux_sym_24]
  split_ifs
  exacts [AuxNs2160.aux_eq_lem_6696 g, AuxNs2160.aux_eq_lem_16312 g]
theorem aux_eq_lem_14042 (g : Equiv.Perm (auxDef_77 N)) (Y : aux_sym_384 N) : (F Y).move g = F (Y.move g) := by
  funext t
  simp only [move, F]
  split_ifs
  exacts [AuxNs2160.aux_eq_lem_6696 g, rfl, AuxNs2160.aux_eq_lem_16312 g]
theorem AuxNs6217.aux_sym_26 (h : x.AuxNs6217 I) : x.lift 0 I = x := by
  simp only [AuxNs2160.aux_lem_280, sub_zero]
  exact AuxNs2160.aux_eq_lem_650 h
theorem AuxNs6217.aux_eq_lem_207 (h : x.AuxNs6217 I) (ϱ h_step_25787 : ℝ) : (x.lift ϱ I).lift h_step_25787 I = x.lift (ϱ + h_step_25787) I := by
  rw [AuxNs2160.aux_lem_280 h_step_25787, AuxNs2160.aux_lem_280 ϱ, AuxNs2160.aux_lem_280, AuxNs2160.aux_eq_lem_11108 fun _ => AuxNs2160.of_finset_lem_96 x I _]
  simp only [sub_sub, add_comm h_step_25787 ϱ]
theorem aux_eq_lem_14916 : (aux_sym_8411 ⊤ I).lift 1 I = (aux_sym_256 : aux_sym_1917 N) := by
  rw [aux_sym_256, AuxNs2160.aux_lem_25490 ⊤ I, AuxNs2160.le_of_finset_lem_133, AuxNs2160.aux_lem_280,
    AuxNs2160.aux_eq_lem_11108 (AuxNs2160.aux_le_lem_6504 le_top (-1) 0 neg_one_lt_zero.le).on]
  simp only [ite_self, sub_le_iff_le_add, neg_add_cancel]
theorem aux_lem_11425 (h : x.AuxNs6217 I) (h' : x'.AuxNs6217 I') (hd : Disjoint I I') {ϱ : ℝ} (h_step_2350 : 0 ≤ ϱ) :
    (x.add x').lift ϱ (I ∪ I') = (x.lift ϱ I).add (x'.lift ϱ I') := by
  rw [AuxNs2160.aux_eq_lem_278 h h' hd, AuxNs2160.aux_lem_280, AuxNs2160.aux_lem_280, AuxNs2160.aux_lem_280,
    AuxNs2160.aux_eq_lem_11108 ((AuxNs2160.aux_lem_1359 h).aux_decl_208 (AuxNs2160.aux_lem_1359 h')).on,
    AuxNs2160.aux_eq_lem_14977 (fun _ => AuxNs2160.of_finset_lem_96 x I _) (fun _ => AuxNs2160.of_finset_lem_96 x' I' _) hd]
theorem aux_eq_lem_3215 {ξ : ℝ} (hξ : 0 < ξ) (ϱ : ℝ) (x : aux_sym_1917 N) :
    (x.lift ϱ I).aux_sym_226 ξ = (x.aux_sym_226 ξ).lift (ξ * ϱ) I := by
  rw [AuxNs2160.aux_lem_280, AuxNs2160.aux_lem_280, AuxNs2160.aux_eq_lem_11150 hξ]
  simp only [aux_decl_158, aux_sym_226, sub_div, mul_div_cancel_left₀ ϱ hξ.ne']
theorem aux_eq_lem_11179 {g : Equiv.Perm (auxDef_77 N)} (hg : Renaming g I) (ϱ : ℝ) (x : aux_sym_1917 N) :
    (x.lift ϱ I).move g = (x.move g).lift ϱ I := by
  rw [AuxNs2160.aux_lem_280, AuxNs2160.aux_lem_280, AuxNs2160.aux_eq_lem_3052 hg.eq_of_finset_lem_403.2]
  simp only [aux_decl_158, move, aux_sym_384.aux_eq_lem_11064, hg.eq_of_finset_lem_403.1]

def aux_sym_39 {J : Type} (s : Finset J) (x : J → aux_sym_1917 N) : aux_sym_1917 N :=
  fun t => if t ≤ 0 then s.sup fun j => x j t else s.inf fun j => x j t
theorem aux_eq_lem_8 {J : Type} (x : J → aux_sym_1917 N) : aux_sym_39 ∅ x = aux_sym_256 :=
  funext fun t => by rw [aux_sym_39, AuxNs2836.aux_sym_24, Finset.sup_empty, Finset.inf_empty]
theorem eq_of_finset_lem_8 {J : Type} [DecidableEq J] (s : Finset J) (j : J) (x : J → aux_sym_1917 N) :
    aux_sym_39 (insert j s) x = (x j).add (aux_sym_39 s x) := by
  funext t
  simp only [aux_sym_39, add, Finset.sup_insert, Finset.inf_insert]
  split_ifs <;> rfl
private theorem i_union_of_finset_lem_5 {J : Type} [DecidableEq J] {s : Finset J} {j : J} {A : J → Finset N}
    (hj : j ∉ s) (hd : ((insert j s : Finset J) : Set J).PairwiseDisjoint A) : Disjoint (A j) (s.biUnion A) :=
  (Finset.disjoint_biUnion_right _ _ _).2 fun _ hi =>
    hd (Finset.mem_insert_self j s) (Finset.mem_insert_of_mem hi) fun e => hj (e ▸ hi)
theorem i_union_of_finset_lem_4 {J : Type} (s : Finset J) (x : J → aux_sym_1917 N) (A : J → Finset N) (h : ∀ j ∈ s, (x j).AuxNs6217 (A j))
    (hd : (s : Set J).PairwiseDisjoint A) : (aux_sym_39 s x).AuxNs6217 (s.biUnion A) := by
  classical
  induction s using Finset.induction_on with
  | empty => exact aux_eq_lem_8 x ▸ aux_lem_14245
  | insert j s hj ih =>
    rw [eq_of_finset_lem_8, Finset.biUnion_insert]
    exact (h j (Finset.mem_insert_self j s)).add
      (ih (fun i hi => h i (Finset.mem_insert_of_mem hi)) (hd.subset (Finset.subset_insert j s)))
      (i_union_of_finset_lem_5 hj hd)
private theorem eq_of_finset_lem_6 {J : Type} {s : Finset J} {x y : J → aux_sym_1917 N} (h : ∀ j ∈ s, x j = y j) :
    aux_sym_39 s x = aux_sym_39 s y := by
  funext t
  rw [aux_sym_39, aux_sym_39, Finset.sup_congr rfl fun j hj => congrFun (h j hj) t,
    Finset.inf_congr rfl fun j hj => congrFun (h j hj) t]
private theorem aux_lem_480 {J : Type} (s : Finset J) : aux_sym_39 s (fun _ => (aux_sym_256 : aux_sym_1917 N)) = aux_sym_256 := by
  funext t
  simp only [aux_sym_39, AuxNs2836.aux_sym_24]
  split_ifs
  exacts [Finset.sup_bot s, Finset.inf_top s]
private theorem aux_lem_2109 {J : Type} (s : Finset J) (x : J → aux_sym_1917 N) {ξ : ℝ} (hξ : 0 < ξ) :
    aux_sym_39 s (fun j => (x j).aux_sym_226 ξ) = (aux_sym_39 s x).aux_sym_226 ξ := by
  funext t
  simp only [aux_sym_39, aux_sym_226, AuxNs2160.aux_iff_lem_926 hξ]
private theorem aux_lem_158 {J : Type} (s : Finset J) (x y : J → aux_sym_1917 N) :
    aux_sym_39 s (fun j => (x j).add (y j)) = (aux_sym_39 s x).add (aux_sym_39 s y) := by
  funext t
  simp only [aux_sym_39, add]
  split_ifs
  exacts [Finset.sup_sup, Finset.inf_inf]
private theorem aux_eq_lem_13532 (ξ aux_sym_444 : ℝ) (x : aux_sym_1917 N) : (x.aux_sym_226 aux_sym_444).aux_sym_226 ξ = (x.aux_sym_226 ξ).aux_sym_226 aux_sym_444 := by
  rw [aux_eq_lem_7332, aux_eq_lem_7332, mul_comm]
private theorem i_union_eq_of_finset_lem_2 {J : Type} (s : Finset J) (A : J → Finset N)
    (hd : (s : Set J).PairwiseDisjoint A) (g : J → Equiv.Perm (auxDef_77 N)) (hg : ∀ j ∈ s, Renaming (g j) (A j)) :
    ∃ g', Renaming g' (s.biUnion A) ∧ ∀ x : J → aux_sym_1917 N, (∀ j ∈ s, (x j).AuxNs6217 (A j)) →
      aux_sym_39 s (fun j => (x j).move (g j)) = (aux_sym_39 s x).move g' := by
  classical
  induction s using Finset.induction_on with
  | empty => exact ⟨1, Renaming.aux_sym_62 _, fun x _ => by rw [aux_eq_lem_8, aux_eq_lem_8, aux_eq_lem_3549]⟩
  | insert j s hj ih =>
    have hds := hd.subset (Finset.subset_insert j s)
    have hdj := i_union_of_finset_lem_5 hj hd
    have h_step_9107 := hg j (Finset.mem_insert_self j s)
    obtain ⟨g', hg', hx⟩ := ih hds fun i hi => hg i (Finset.mem_insert_of_mem hi)
    rw [Finset.biUnion_insert]
    refine ⟨g j * g', (h_step_9107.mono Finset.subset_union_left).mul (hg'.mono Finset.subset_union_right), fun x h => ?_⟩
    have hs : ∀ i ∈ s, (x i).AuxNs6217 (A i) := fun i hi => h i (Finset.mem_insert_of_mem hi)
    have h_step_12352 := (i_union_of_finset_lem_4 s x A hs hds).move hg'.eq_of_finset_lem_403.1 hg'.eq_of_finset_lem_403.2
    rw [eq_of_finset_lem_8, eq_of_finset_lem_8, hx x hs, move_mul, move_add, move_add,
      (h j (Finset.mem_insert_self j s)).aux_eq_lem_4608 hg' hdj.symm, h_step_12352.aux_eq_lem_4608 h_step_9107 hdj]

end aux_sym_1917

structure AuxNs3830 (Q : aux_sym_1917 N → Prop) : Prop where
  plus : ∀ {x}, Q x → x.AuxNs392
  zero : Q aux_sym_1917.aux_sym_256
  scale : ∀ {x} {ξ : ℝ}, Q x → 0 < ξ → Q (x.aux_sym_226 ξ)
  add : ∀ {x x' I I'}, Q x → Q x' → x.AuxNs6217 I → x'.AuxNs6217 I' → Disjoint I I' → Q (x.add x')
  move : ∀ {x g}, Q x → AuxNs4763 g → Q (x.move g)
theorem aux_lem_12115 : AuxNs3830 (aux_sym_1917.AuxNs423 : aux_sym_1917 N → Prop) := by
  refine ⟨And.left, aux_sym_1917.aux_lem_23342 (I := ∅) le_top, fun h hξ => ⟨h.1.imp fun _ h => h.aux_sym_226 hξ, fun t ht => ?_⟩,
    fun hx hx' h h' hd => ⟨⟨_, h.add h' hd⟩, fun t ht => ?_⟩, fun h hg => ⟨h.1.move hg, fun t ht => ?_⟩⟩
  · exact h.2 _ ((AuxNs2160.aux_iff_lem_926 hξ).2 ht)
  · rw [aux_sym_1917.add, ite_eq_left ht, hx.2 t ht, hx'.2 t ht, sup_idem]
  · rw [aux_sym_1917.move, h.2 t ht, AuxNs2160.aux_eq_lem_6696]
theorem aux_sym_10855 : AuxNs3830 (aux_sym_1917.AuxNs392 : aux_sym_1917 N → Prop) :=
  ⟨id, ⟨∅, aux_sym_1917.aux_lem_14245⟩, fun h hξ => h.imp fun _ h => h.aux_sym_226 hξ, fun _ _ h h' hd => ⟨_, h.add h' hd⟩,
    fun h hg => h.move hg⟩

namespace aux_sym_1917
variable {I : Finset aux_sym_247} {x x' : aux_sym_1917 aux_sym_247}
def listDef_84 (l : List (aux_sym_1917 aux_sym_247)) : aux_sym_1917 aux_sym_247 := l.foldr aux_sym_1917.add aux_sym_1917.aux_sym_256
theorem finset_list_eq_lem {n : ℕ} (x : Fin n → aux_sym_1917 aux_sym_247) : listDef_84 (List.ofFn x) = aux_sym_39 Finset.univ x := by
  induction n with
  | zero => exact (aux_eq_lem_8 x).symm
  | succ n ih =>
    rw [List.ofFn_succ, listDef_84, List.foldr_cons, ← listDef_84, ih, Fin.univ_succ]
    funext t
    simp only [aux_sym_39, add, Finset.sup_cons, Finset.inf_cons, Finset.sup_map, Finset.inf_map]
    split_ifs <;> rfl
theorem AuxNs6217.aux_decl_2 (h : x.AuxNs6217 I) (c : ℕ) : (x.aux_decl_2 c).AuxNs6217 (I.image (aux_sym_247.aux_sym_240 c)) := by
  obtain ⟨g, h₁, h₂, hg⟩ := eq_of_finset_lem_372 c I
  exact hg x h ▸ h.move h₁ h₂
theorem aux_lem_9532 (c : ℕ) : (aux_sym_256 : aux_sym_1917 aux_sym_247).aux_decl_2 c = aux_sym_256 := by
  obtain ⟨g, -, -, hg⟩ := eq_of_finset_lem_372 c ∅
  rw [hg _ aux_lem_14245, aux_sym_10017]
theorem aux_eq_lem_13860 (c : ℕ) {ξ : ℝ} (hξ : 0 < ξ) (x : aux_sym_1917 aux_sym_247) : (x.aux_sym_226 ξ).aux_decl_2 c = (x.aux_decl_2 c).aux_sym_226 ξ := by
  funext t
  simp only [aux_decl_2, aux_sym_226, AuxNs2160.aux_iff_lem_926 hξ]
theorem eq_of_finset_lem_265 (c : ℕ) {I' : Finset aux_sym_247} (h : x.AuxNs6217 I) (h' : x'.AuxNs6217 I') (hd : Disjoint I I') :
    (x.add x').aux_decl_2 c = (x.aux_decl_2 c).add (x'.aux_decl_2 c) := by
  obtain ⟨g, -, -, hg⟩ := eq_of_finset_lem_372 c (I ∪ I')
  rw [hg _ (h.add h' hd), hg _ (h.aux_lem_256 Finset.subset_union_left),
    hg _ (h'.aux_lem_256 Finset.subset_union_right), move_add]
end aux_sym_1917

structure AuxNs6246 (m : ℕ) where
  I : Fin m → Finset aux_sym_247
  aux_sym_9193 : Pairwise fun j j' => Disjoint (I j) (I j')
  q : Fin m → ℕ
  pos : ∀ j, 0 < q j
  g : ∀ j, Fin (q j) → aux_sym_4202 aux_sym_247
  I' : ∀ j, Fin (q j) → Finset aux_sym_247
  aux_sym_8187 : ∀ j k, aux_sym_384.move (g j k).1 (aux_sym_3124 (I j)) = aux_sym_3124 (I' j k)
  fld_771 : ∀ j k, aux_sym_384.move (g j k).1 (aux_sym_90 (I j)) = aux_sym_90 (I' j k)
  aux_sym_809 : Pairwise fun a b : Σ j, Fin (q j) => Disjoint (I' a.1 a.2) (I' b.1 b.2)

def AuxNs6246.pow {m : ℕ} (c : AuxNs6246 m) (x : Fin m → aux_sym_1917 aux_sym_247) : aux_sym_1917 aux_sym_247 :=
  aux_sym_1917.listDef_84 (List.ofFn fun j =>
    (aux_sym_1917.listDef_84 (List.ofFn fun k => (x j).move (c.g j k).1)).aux_sym_226 (1 / √(c.q j)))

namespace AuxNs6246
variable {m : ℕ} (c : AuxNs6246 m) {x : Fin m → aux_sym_1917 aux_sym_247}
private theorem aux_lt_lem_10 (j : Fin m) : 0 < 1 / √(c.q j : ℝ) :=
  one_div_pos.2 (Real.sqrt_pos.2 (Nat.cast_pos.2 (c.pos j)))
theorem list_lem_20 (h : ∀ j, (x j).AuxNs6217 (c.I j)) : (c.pow x).AuxNs392 ∧ (aux_sym_1917.listDef_84 (List.ofFn x)).AuxNs392 := by
  simp only [pow, aux_sym_1917.finset_list_eq_lem]
  refine ⟨⟨_, aux_sym_1917.i_union_of_finset_lem_4 _ _ (fun j => Finset.univ.biUnion (c.I' j)) (fun j _ => ?_) fun j _ j' _ ne => ?_⟩,
    ⟨_, aux_sym_1917.i_union_of_finset_lem_4 _ _ c.I (fun j _ => h j) fun _ _ _ _ ne => c.aux_sym_9193 ne⟩⟩
  · refine (aux_sym_1917.i_union_of_finset_lem_4 _ _ _ (fun k _ => (h j).move (c.aux_sym_8187 j k) (c.fld_771 j k)) fun k _ k' _ ne => ?_).aux_sym_226
      (c.aux_lt_lem_10 j)
    exact c.aux_sym_809 (i := ⟨j, k⟩) (j := ⟨j, k'⟩) fun e => ne (by simpa using e)
  · refine (Finset.disjoint_biUnion_left _ _ _).2 fun k _ => (Finset.disjoint_biUnion_right _ _ _).2 fun k' _ => ?_
    exact c.aux_sym_809 (i := ⟨j, k⟩) (j := ⟨j', k'⟩) fun e => ne (congrArg Sigma.fst e)
theorem aux_eq_lem_4740 {ξ : ℝ} (hξ : 0 < ξ) (x : Fin m → aux_sym_1917 aux_sym_247) :
    c.pow (fun j => (x j).aux_sym_226 ξ) = (c.pow x).aux_sym_226 ξ ∧
      aux_sym_1917.listDef_84 (List.ofFn fun j => (x j).aux_sym_226 ξ) = (aux_sym_1917.listDef_84 (List.ofFn x)).aux_sym_226 ξ := by
  simp only [pow, aux_sym_1917.finset_list_eq_lem, aux_sym_1917.aux_lem_23914, aux_sym_1917.aux_lem_2109 _ _ hξ, aux_sym_1917.aux_eq_lem_13532 _ ξ, and_self]
theorem list_eq_lem : c.pow (fun _ => aux_sym_1917.aux_sym_256) = aux_sym_1917.aux_sym_256 ∧
    aux_sym_1917.listDef_84 (List.ofFn fun _ : Fin m => aux_sym_1917.aux_sym_256) = aux_sym_1917.aux_sym_256 := by
  simp only [pow, aux_sym_1917.finset_list_eq_lem, aux_sym_1917.aux_sym_10017, aux_sym_1917.aux_lem_480, aux_sym_1917.aux_eq_lem_12311 (c.aux_lt_lem_10 _),
    and_self]
end AuxNs6246

structure AuxNs5728 where
  s : Finset ℕ
  w : ℕ → ℝ
  pos : ∀ c ∈ s, 0 < w c
  sq : ∑ c ∈ s, w c ^ 2 = 1

namespace AuxNs5728
variable (W : AuxNs5728) {I I' : Finset aux_sym_247} {x x' : aux_sym_1917 aux_sym_247}
def AuxNs283 (x : aux_sym_1917 aux_sym_247) : aux_sym_1917 aux_sym_247 := aux_sym_1917.aux_sym_39 W.s fun c => (x.aux_decl_2 c).aux_sym_226 (W.w c)
def aux_decl_51 (I : Finset aux_sym_247) : Finset aux_sym_247 := W.s.biUnion fun c => I.image (aux_sym_247.aux_sym_240 c)
private theorem of_finset_lem_342 (I : Finset aux_sym_247) :
    (W.s : Set ℕ).PairwiseDisjoint fun c => I.image (aux_sym_247.aux_sym_240 c) := fun c _ c' _ ne => by
  refine Finset.disjoint_left.2 fun n hn hn' => ?_
  obtain ⟨a, -, rfl⟩ := Finset.mem_image.1 hn
  obtain ⟨b, -, e⟩ := Finset.mem_image.1 hn'
  exact ne (aux_sym_247.aux_lem_20930 e).1.symm
theorem aux_lem_25177 (h : x.AuxNs6217 I) : (W.AuxNs283 x).AuxNs6217 (W.aux_decl_51 I) :=
  aux_sym_1917.i_union_of_finset_lem_4 _ _ _ (fun c hc => (h.aux_decl_2 c).aux_sym_226 (W.pos c hc)) (W.of_finset_lem_342 I)
theorem aux_lem_15025 (h : Disjoint I I') : Disjoint (W.aux_decl_51 I) (W.aux_decl_51 I') := by
  refine Finset.disjoint_left.2 fun n hn hn' => ?_
  simp only [aux_decl_51, Finset.mem_biUnion, Finset.mem_image] at hn hn'
  obtain ⟨c, -, a, ha, rfl⟩ := hn
  obtain ⟨c', -, b, hb, e⟩ := hn'
  exact Finset.disjoint_left.1 h ha ((aux_sym_247.aux_lem_20930 e).2 ▸ hb)
theorem aux_lem_28423 : W.AuxNs283 aux_sym_1917.aux_sym_256 = aux_sym_1917.aux_sym_256 :=
  (aux_sym_1917.eq_of_finset_lem_6 fun c hc => by rw [aux_sym_1917.aux_lem_9532, aux_sym_1917.aux_eq_lem_12311 (W.pos c hc)]).trans
    (aux_sym_1917.aux_lem_480 W.s)
theorem aux_eq_lem_10177 {ξ : ℝ} (hξ : 0 < ξ) (x : aux_sym_1917 aux_sym_247) : W.AuxNs283 (x.aux_sym_226 ξ) = (W.AuxNs283 x).aux_sym_226 ξ :=
  (aux_sym_1917.eq_of_finset_lem_6 fun c _ => by rw [aux_sym_1917.aux_eq_lem_13860 c hξ, aux_sym_1917.aux_eq_lem_13532]).trans (aux_sym_1917.aux_lem_2109 W.s _ hξ)
theorem aux_eq_lem_14549 (h : x.AuxNs6217 I) (h' : x'.AuxNs6217 I') (hd : Disjoint I I') :
    W.AuxNs283 (x.add x') = (W.AuxNs283 x).add (W.AuxNs283 x') :=
  (aux_sym_1917.eq_of_finset_lem_6 fun c hc => by rw [aux_sym_1917.eq_of_finset_lem_265 c h h' hd, aux_sym_1917.aux_eq_lem_4719 (W.pos c hc)]).trans
    (aux_sym_1917.aux_lem_158 W.s _ _)
theorem aux_lem_16621 {g : Equiv.Perm (auxDef_77 aux_sym_247)} (hg : Renaming g I) :
    ∃ g', AuxNs4763 g' ∧ ∀ x : aux_sym_1917 aux_sym_247, x.AuxNs6217 I → W.AuxNs283 (x.move g) = (W.AuxNs283 x).move g' := by
  choose r h₁ h₂ hr using fun c => eq_of_finset_lem_372 c I
  obtain ⟨g', hg', hsum⟩ := aux_sym_1917.i_union_eq_of_finset_lem_2 W.s _ (W.of_finset_lem_342 I)
    (fun c => (r c).1 * g * (r c).1⁻¹) fun c _ => AuxNs2160.aux_lem_32196 hg (h₁ c) (h₂ c)
  refine ⟨g', ⟨_, hg'⟩, fun x hx => ?_⟩
  rw [AuxNs283, AuxNs283, ← hsum _ fun c hc => (hx.aux_decl_2 c).aux_sym_226 (W.pos c hc)]
  refine aux_sym_1917.eq_of_finset_lem_6 fun c _ => ?_
  rw [aux_sym_1917.aux_lem_23914, hr c _ (hx.move hg.eq_of_finset_lem_403.1 hg.eq_of_finset_lem_403.2), hr c x hx, ← aux_sym_1917.move_mul,
    ← aux_sym_1917.move_mul, inv_mul_cancel_right]
end AuxNs5728

end aux_sym_4249
