module
public import Proofs.General.AuxModule46
public import Proofs.Measure.MeasureSubgroupFilter6
import Proofs.Finset.LogFinsetCardLt3
import Proofs.Topology.TendstoEventuallyNhdsDefs2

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
theorem eq_zero_of_finset_lem_53 (I : Finset N) : aux_sym_6188 I (⊤ : aux_sym_384 N) = 0 := AuxNs2160.eq_zero_of_finset_lem_53 I
theorem le_of_finset_lem_111 (I : Finset N) {Y Y' : aux_sym_384 N} (h : Y ≤ Y') : aux_sym_6188 I Y' ≤ aux_sym_6188 I Y := AuxNs2160.le_of_finset_lem_111 I h
theorem le_of_finset_lem_73 (I : Finset N) (Y : aux_sym_384 N) : 0 ≤ aux_sym_6188 I Y := (eq_zero_of_finset_lem_53 I).symm.le.trans (le_of_finset_lem_111 I le_top)
theorem aux_eq_lem_3685 {I : Finset N} {Y Y' : aux_sym_384 N} (hY : Y.aux_sym_7508 I) (h : Y ≤ Y') (e : aux_sym_6188 I Y ≤ aux_sym_6188 I Y') :
    Y = Y' := AuxNs2160.aux_eq_lem_3685 hY h e
theorem aux_eq_lem_13047 {I I' : Finset N} (h : I ⊆ I') {Y : aux_sym_384 N} (hY : Y.aux_sym_7508 I) : aux_sym_6188 I' Y = aux_sym_6188 I Y :=
  AuxNs2160.aux_eq_lem_13047 h hY
theorem aux_eq_lem_1216 {I I' : Finset N} (h : Disjoint I I') {Y Y' : aux_sym_384 N} (hY : Y.aux_sym_7508 I)
    (hY' : Y'.aux_sym_7508 I') : aux_sym_6188 (I ∪ I') (Y ⊓ Y') = aux_sym_6188 I Y + aux_sym_6188 I' Y' := AuxNs2160.aux_eq_lem_1216 h hY hY'

namespace aux_sym_1917
open AuxNs2160
variable {I I' : Finset N} {x x' y : aux_sym_1917 N}
theorem AuxNs6217.aux_lem_256 (h : x.AuxNs6217 I) (le : I ⊆ I') : x.AuxNs6217 I' := AuxNs2836.aux_lem_14577 h le
theorem AuxNs6217.aux_lem_4 (h : x.AuxNs6217 I) (h' : x.AuxNs6217 I') : x.AuxNs6217 (I ∩ I') := aux_lem_29409 h h'
theorem aux_lem_6477 {κ : Type} [Finite κ] (x : κ → aux_sym_1917 N) (h : ∀ i, (x i).AuxNs392) : ∃ I, ∀ i, (x i).AuxNs6217 I := by
  have := Fintype.ofFinite κ
  choose I hI using h
  exact ⟨Finset.univ.biUnion I, fun i => (hI i).aux_lem_256 (Finset.subset_biUnion_of_mem I (Finset.mem_univ i))⟩
theorem aux_lem_28911 {Y : aux_sym_384 N} (h : Y.aux_sym_7508 I) : (F Y).AuxNs6217 I := by
  rw [aux_lem_25490 Y I]; exact (aux_le_lem_6504 h 0 1 zero_le_one).aux_lem_12663
theorem aux_lem_19386 {Y : aux_sym_384 N} (h : Y.aux_sym_7508 I) : (aux_sym_8411 Y I).AuxNs6217 I := by
  rw [le_of_finset_lem_133 Y I]; exact (aux_le_lem_6504 h (-1) 0 (by norm_num)).aux_lem_12663
theorem aux_lem_14245 : (aux_sym_256 : aux_sym_1917 N).AuxNs6217 I := AuxNs2836.aux_lem_14245.aux_lem_256 (Finset.empty_subset I)
theorem aux_lem_23342 {Y : aux_sym_384 N} (h : Y.aux_sym_7508 I) : (F Y).AuxNs423 :=
  ⟨⟨I, aux_lem_28911 h⟩, fun t ht => by simp [F, ht]⟩
theorem AuxNs6217.aux_sym_226 (h : x.AuxNs6217 I) {ξ : ℝ} (hξ : 0 < ξ) : (x.aux_sym_226 ξ).AuxNs6217 I := by
  rw [← aux_eq_lem_650 h, aux_eq_lem_11150 hξ]
  exact ((aux_lem_1359 h).comp (continuous_id.div_const ξ) (fun a b hab => div_le_div_of_nonneg_right hab hξ.le)
    fun t => ⟨t * ξ, by simp [hξ.ne']⟩).aux_lem_12663
theorem AuxNs6217.add (h : x.AuxNs6217 I) (h' : x'.AuxNs6217 I') (hd : Disjoint I I') : (x.add x').AuxNs6217 (I ∪ I') := by
  rw [aux_eq_lem_278 h h' hd]; exact ((aux_lem_1359 h).aux_decl_208 (aux_lem_1359 h')).aux_lem_12663
theorem AuxNs6217.move (h : x.AuxNs6217 I) {g : Equiv.Perm (auxDef_77 N)} (h₁ : (aux_sym_3124 I).move g = aux_sym_3124 I')
    (h₂ : (aux_sym_90 I).move g = aux_sym_90 I') : (x.move g).AuxNs6217 I' := by
  rw [← aux_eq_lem_650 h, aux_eq_lem_3052 h₂]; exact ((aux_lem_1359 h).move h₁).aux_lem_12663
theorem AuxNs392.move (h : x.AuxNs392) {g : Equiv.Perm (auxDef_77 N)} (hg : AuxNs4763 g) : (x.move g).AuxNs392 := by
  obtain ⟨J, aux_sym_5952⟩ := hg
  exact AuxNs2836.aux_lem_28787 h ⟨J, aux_sym_5952⟩ ⟨J, aux_sym_5952.aux_decl_130⟩
theorem AuxNs6217.aux_eq_lem_4608 (h : x.AuxNs6217 I') {g : Equiv.Perm (auxDef_77 N)} (hg : Renaming g I)
    (hd : Disjoint I I') : x.move g = x := by
  funext t
  show aux_sym_384.move g (x t) = x t
  rcases lt_or_ge 0 t with ht | ht
  · exact Renaming.aux_eq_lem_4608 hg hd (h.pos t ht)
  · rw [h.neg t ht, aux_sym_384.aux_eq_lem_387, Renaming.aux_eq_lem_4608 hg hd (of_finset_lem_96 x I' t), aux_eq_lem_9596 hg hd]
theorem AuxNs6217.lift (h : x.AuxNs6217 I) {ϱ : ℝ} (h_step_2350 : 0 ≤ ϱ) : (x.lift ϱ I).AuxNs6217 I := by
  rw [aux_lem_280]
  exact ((aux_lem_1359 h).comp (continuous_id.sub continuous_const) (fun a b hab => sub_le_sub_right hab ϱ)
    fun t => ⟨t + ϱ, by simp⟩).aux_lem_12663
theorem AuxNs6217.eventually_filter_lem_13 (h : x.AuxNs6217 I) : ∀ᶠ ϱ : ℝ in atTop, (x.lift ϱ I).AuxNs423 := by
  obtain ⟨t₀, ht₀⟩ := h.low
  filter_upwards [eventually_ge_atTop (max 0 (-t₀))] with ϱ h_step_2350
  refine ⟨⟨I, h.lift (le_of_max_le_left h_step_2350)⟩, fun t ht => ?_⟩
  have hs : x (t - ϱ) = ⊥ := le_bot_iff.1 (ht₀ ▸ h.mono (by linarith [le_of_max_le_right h_step_2350]))
  simp only [aux_sym_1917.lift, ht, ↓reduceIte, aux_sym_1917.aux_decl_158, hs, bot_sup_eq, aux_eq_lem_15359]
theorem add_comm' (x x' : aux_sym_1917 N) : x.add x' = x'.add x := by
  funext t; simp only [aux_sym_1917.add]; rw [sup_comm, inf_comm]
theorem aux_sym_627 (x : aux_sym_1917 N) : x.add aux_sym_256 = x := by
  funext t; simp only [aux_sym_1917.add, AuxNs2836.aux_sym_24]; split_ifs <;> simp
theorem aux_eq_lem_15952 (x : aux_sym_1917 N) : x.aux_sym_226 1 = x := by funext t; simp [aux_sym_1917.aux_sym_226]
theorem aux_eq_lem_7332 (ξ aux_sym_444 : ℝ) (x : aux_sym_1917 N) : (x.aux_sym_226 aux_sym_444).aux_sym_226 ξ = x.aux_sym_226 (ξ * aux_sym_444) := by
  funext t; simp only [aux_sym_1917.aux_sym_226, div_div]
theorem aux_eq_lem_12311 {ξ : ℝ} (hξ : 0 < ξ) : (aux_sym_256 : aux_sym_1917 N).aux_sym_226 ξ = aux_sym_256 := by
  funext t; simp only [aux_sym_1917.aux_sym_226, AuxNs2836.aux_sym_24, aux_iff_lem_926 hξ]
theorem aux_eq_lem_4719 {ξ : ℝ} (hξ : 0 < ξ) (x x' : aux_sym_1917 N) : (x.add x').aux_sym_226 ξ = (x.aux_sym_226 ξ).add (x'.aux_sym_226 ξ) := by
  funext t; simp only [aux_sym_1917.aux_sym_226, aux_sym_1917.add, aux_iff_lem_926 hξ]
theorem aux_lem_23914 (g : Equiv.Perm (auxDef_77 N)) (ξ : ℝ) (x : aux_sym_1917 N) :
    (x.aux_sym_226 ξ).move g = (x.move g).aux_sym_226 ξ := rfl
theorem move_add (g : Equiv.Perm (auxDef_77 N)) (x x' : aux_sym_1917 N) :
    (x.add x').move g = (x.move g).add (x'.move g) := by
  funext t; simp only [aux_sym_1917.move, aux_sym_1917.add]; split_ifs <;> simp only [aux_sym_384.aux_eq_lem_11064, aux_sym_384.aux_eq_lem_387]
theorem aux_sym_10017 (g : Equiv.Perm (auxDef_77 N)) : (aux_sym_256 : aux_sym_1917 N).move g = aux_sym_256 := by
  funext t; simp only [aux_sym_1917.move, AuxNs2836.aux_sym_24]; split_ifs <;> simp only [aux_eq_lem_6696, aux_eq_lem_16312]
theorem aux_eq_lem_14042 (g : Equiv.Perm (auxDef_77 N)) (Y : aux_sym_384 N) : (F Y).move g = F (Y.move g) := by
  funext t; simp only [aux_sym_1917.move, aux_sym_1917.F]; split_ifs <;> simp only [aux_eq_lem_6696, aux_eq_lem_16312]
theorem AuxNs6217.aux_sym_26 (h : x.AuxNs6217 I) : x.lift 0 I = x := by
  rw [aux_lem_280]; simp only [sub_zero]; exact aux_eq_lem_650 h
theorem AuxNs6217.aux_eq_lem_207 (h : x.AuxNs6217 I) (ϱ h_step_25787 : ℝ) : (x.lift ϱ I).lift h_step_25787 I = x.lift (ϱ + h_step_25787) I := by
  rw [aux_lem_280 h_step_25787 I, aux_lem_280 ϱ I x, aux_lem_280 (ϱ + h_step_25787) I x, aux_eq_lem_11108 fun t => of_finset_lem_96 x I _]
  congr 1; funext t; simp only [sub_sub, add_comm h_step_25787 ϱ]
theorem aux_eq_lem_14916 : (aux_sym_8411 ⊤ I).lift 1 I = (aux_sym_256 : aux_sym_1917 N) := by
  funext t
  simp only [aux_sym_1917.lift, aux_sym_1917.aux_decl_158, aux_sym_1917.aux_sym_8411, AuxNs2836.aux_sym_24]
  split_ifs <;> first | (exfalso; linarith) | (simp [aux_eq_lem_15359]; done) |
    simpa using aux_eq_lem_6426 (I := I) (Y := (⊤ : aux_sym_384 N)) le_top
theorem aux_lem_11425 (h : x.AuxNs6217 I) (h' : x'.AuxNs6217 I') (hd : Disjoint I I') {ϱ : ℝ} (h_step_2350 : 0 ≤ ϱ) :
    (x.add x').lift ϱ (I ∪ I') = (x.lift ϱ I).add (x'.lift ϱ I') := by
  rw [aux_eq_lem_278 h h' hd, aux_lem_280 ϱ (I ∪ I'), aux_eq_lem_11108 fun t => aux_lem_26568 (of_finset_lem_96 x I t) (of_finset_lem_96 x' I' t),
    aux_lem_280 ϱ I x, aux_lem_280 ϱ I' x', aux_eq_lem_14977 (fun t => of_finset_lem_96 x I _) (fun t => of_finset_lem_96 x' I' _) hd]
theorem aux_eq_lem_3215 {ξ : ℝ} (hξ : 0 < ξ) (ϱ : ℝ) (x : aux_sym_1917 N) :
    (x.lift ϱ I).aux_sym_226 ξ = (x.aux_sym_226 ξ).lift (ξ * ϱ) I := by
  funext t
  have e : (t - ξ * ϱ) / ξ = t / ξ - ϱ := by field_simp
  simp only [aux_sym_1917.aux_sym_226, aux_sym_1917.lift, aux_sym_1917.aux_decl_158, aux_iff_lem_926 hξ, e]
theorem aux_eq_lem_11179 {g : Equiv.Perm (auxDef_77 N)} (hg : Renaming g I) (ϱ : ℝ) (x : aux_sym_1917 N) :
    (x.lift ϱ I).move g = (x.move g).lift ϱ I := by
  funext t
  simp only [aux_sym_1917.move, aux_sym_1917.lift, aux_sym_1917.aux_decl_158]
  split_ifs <;> simp only [aux_sym_384.aux_eq_lem_387, aux_sym_384.aux_eq_lem_11064, (Renaming.eq_of_finset_lem_403 hg).1, (Renaming.eq_of_finset_lem_403 hg).2]

def aux_sym_39 {J : Type} (s : Finset J) (x : J → aux_sym_1917 N) : aux_sym_1917 N :=
  fun t => if t ≤ 0 then s.sup fun j => x j t else s.inf fun j => x j t
theorem aux_eq_lem_8 {J : Type} (x : J → aux_sym_1917 N) : aux_sym_39 ∅ x = aux_sym_256 := by
  funext t; simp only [aux_sym_39, Finset.sup_empty, Finset.inf_empty, AuxNs2836.aux_sym_24]
theorem eq_of_finset_lem_8 {J : Type} [DecidableEq J] (s : Finset J) (j : J) (x : J → aux_sym_1917 N) :
    aux_sym_39 (insert j s) x = (x j).add (aux_sym_39 s x) := by
  funext t; simp only [aux_sym_39, aux_sym_1917.add, Finset.sup_insert, Finset.inf_insert]; split_ifs <;> rfl
private theorem i_union_of_finset_lem_5 {J : Type} [DecidableEq J] {s : Finset J} {j : J} {A : J → Finset N}
    (hj : j ∉ s) (hd : ((insert j s : Finset J) : Set J).PairwiseDisjoint A) : Disjoint (A j) (s.biUnion A) :=
  (Finset.disjoint_biUnion_right _ _ _).2 fun i hi =>
    hd (by simp) (by simp [hi]) fun e => hj (e ▸ hi)
theorem i_union_of_finset_lem_4 {J : Type} (s : Finset J) (x : J → aux_sym_1917 N) (A : J → Finset N) (h : ∀ j ∈ s, (x j).AuxNs6217 (A j))
    (hd : (s : Set J).PairwiseDisjoint A) : (aux_sym_39 s x).AuxNs6217 (s.biUnion A) := by
  classical
  induction s using Finset.induction_on with
  | empty => rw [aux_eq_lem_8]; exact aux_lem_14245
  | insert j s hj ih =>
    rw [eq_of_finset_lem_8, Finset.biUnion_insert]
    exact (h j (by simp)).add (ih (fun i hi => h i (by simp [hi]))
      (hd.subset (by simp))) (i_union_of_finset_lem_5 hj hd)
private theorem eq_of_finset_lem_6 {J : Type} {s : Finset J} {x y : J → aux_sym_1917 N} (h : ∀ j ∈ s, x j = y j) :
    aux_sym_39 s x = aux_sym_39 s y := by
  funext t; simp only [aux_sym_39]; rw [Finset.sup_congr rfl fun j hj => congrFun (h j hj) t,
    Finset.inf_congr rfl fun j hj => congrFun (h j hj) t]
private theorem aux_lem_480 {J : Type} (s : Finset J) : aux_sym_39 s (fun _ => (aux_sym_256 : aux_sym_1917 N)) = aux_sym_256 := by
  funext t; simp only [aux_sym_39, AuxNs2836.aux_sym_24]; split_ifs <;> simp
private theorem aux_lem_2109 {J : Type} (s : Finset J) (x : J → aux_sym_1917 N) {ξ : ℝ} (hξ : 0 < ξ) :
    aux_sym_39 s (fun j => (x j).aux_sym_226 ξ) = (aux_sym_39 s x).aux_sym_226 ξ := by
  funext t; simp only [aux_sym_39, aux_sym_1917.aux_sym_226, aux_iff_lem_926 hξ]
private theorem aux_lem_158 {J : Type} (s : Finset J) (x y : J → aux_sym_1917 N) :
    aux_sym_39 s (fun j => (x j).add (y j)) = (aux_sym_39 s x).add (aux_sym_39 s y) := by
  funext t; simp only [aux_sym_39, aux_sym_1917.add]
  split_ifs
  · exact Finset.sup_sup
  · exact Finset.inf_inf
private theorem aux_eq_lem_13532 (ξ aux_sym_444 : ℝ) (x : aux_sym_1917 N) : (x.aux_sym_226 aux_sym_444).aux_sym_226 ξ = (x.aux_sym_226 ξ).aux_sym_226 aux_sym_444 := by
  rw [aux_eq_lem_7332, aux_eq_lem_7332, mul_comm]
private theorem i_union_eq_of_finset_lem_2 {J : Type} (s : Finset J) (A : J → Finset N)
    (hd : (s : Set J).PairwiseDisjoint A) (g : J → Equiv.Perm (auxDef_77 N)) (hg : ∀ j ∈ s, Renaming (g j) (A j)) :
    ∃ g', Renaming g' (s.biUnion A) ∧ ∀ x : J → aux_sym_1917 N, (∀ j ∈ s, (x j).AuxNs6217 (A j)) →
      aux_sym_39 s (fun j => (x j).move (g j)) = (aux_sym_39 s x).move g' := by
  classical
  induction s using Finset.induction_on with
  | empty => exact ⟨1, Renaming.aux_sym_62 _, fun x _ => by rw [aux_eq_lem_8, aux_eq_lem_8, aux_sym_1917.aux_eq_lem_3549]⟩
  | insert j s hj ih =>
    obtain ⟨g'', h_step_55590, e⟩ := ih (hd.subset (by simp)) fun i hi => hg i (by simp [hi])
    have hdj := i_union_of_finset_lem_5 hj hd
    have h_step_9107 := hg j (by simp)
    rw [Finset.biUnion_insert]
    refine ⟨g j * g'', (h_step_9107.mono Finset.subset_union_left).mul (h_step_55590.mono Finset.subset_union_right),
      fun x hx => ?_⟩
    have hS := i_union_of_finset_lem_4 s x A (fun i hi => hx i (by simp [hi])) (hd.subset (by simp))
    have hxj := hx j (by simp)
    rw [eq_of_finset_lem_8, eq_of_finset_lem_8, e x fun i hi => hx i (by simp [hi]), aux_sym_1917.move_mul, move_add,
      hxj.aux_eq_lem_4608 h_step_55590 hdj.symm, move_add,
      (hS.move (Renaming.eq_of_finset_lem_403 h_step_55590).1 (Renaming.eq_of_finset_lem_403 h_step_55590).2).aux_eq_lem_4608 h_step_9107 hdj]

end aux_sym_1917

structure AuxNs3830 (Q : aux_sym_1917 N → Prop) : Prop where
  plus : ∀ {x}, Q x → x.AuxNs392
  zero : Q aux_sym_1917.aux_sym_256
  scale : ∀ {x} {ξ : ℝ}, Q x → 0 < ξ → Q (x.aux_sym_226 ξ)
  add : ∀ {x x' I I'}, Q x → Q x' → x.AuxNs6217 I → x'.AuxNs6217 I' → Disjoint I I' → Q (x.add x')
  move : ∀ {x g}, Q x → AuxNs4763 g → Q (x.move g)
theorem aux_lem_12115 : AuxNs3830 (aux_sym_1917.AuxNs423 : aux_sym_1917 N → Prop) where
  plus h := h.1
  zero := aux_sym_1917.aux_lem_23342 (I := ∅) le_top
  scale {x ξ} h hξ := ⟨h.1.elim fun I hI => ⟨I, hI.aux_sym_226 hξ⟩, fun t ht =>
    h.2 _ ((AuxNs2160.aux_iff_lem_926 hξ).2 ht)⟩
  add h h' hI hI' hd := ⟨⟨_, hI.add hI' hd⟩, fun t ht => by simp [aux_sym_1917.add, ht, h.2 t ht, h'.2 t ht]⟩
  move h hg := ⟨h.1.move hg, fun t ht => by simp [aux_sym_1917.move, h.2 t ht, AuxNs2160.aux_eq_lem_6696]⟩
theorem aux_sym_10855 : AuxNs3830 (aux_sym_1917.AuxNs392 : aux_sym_1917 N → Prop) where
  plus h := h
  zero := ⟨∅, aux_sym_1917.aux_lem_14245⟩
  scale h hξ := h.elim fun I hI => ⟨I, hI.aux_sym_226 hξ⟩
  add _ _ hI hI' hd := ⟨_, hI.add hI' hd⟩
  move h hg := h.move hg

namespace aux_sym_1917
variable {I : Finset aux_sym_247} {x x' : aux_sym_1917 aux_sym_247}
def listDef_84 (l : List (aux_sym_1917 aux_sym_247)) : aux_sym_1917 aux_sym_247 := l.foldr aux_sym_1917.add aux_sym_1917.aux_sym_256
theorem finset_list_eq_lem {n : ℕ} (x : Fin n → aux_sym_1917 aux_sym_247) : listDef_84 (List.ofFn x) = aux_sym_39 Finset.univ x := by
  induction n with
  | zero => simp [listDef_84, aux_eq_lem_8]
  | succ n ih =>
    rw [List.ofFn_succ]
    show (x 0).add (listDef_84 (List.ofFn fun i => x i.succ)) = _
    rw [ih, Fin.univ_succ, Finset.cons_eq_insert, eq_of_finset_lem_8]
    congr 1; funext t; simp only [aux_sym_39, Finset.sup_map, Finset.inf_map]; rfl
theorem AuxNs6217.aux_decl_2 (h : x.AuxNs6217 I) (c : ℕ) : (x.aux_decl_2 c).AuxNs6217 (I.image (aux_sym_247.aux_sym_240 c)) := by
  obtain ⟨g, h₁, h₂, h₃⟩ := eq_of_finset_lem_372 c I
  rw [h₃ x h]; exact h.move h₁ h₂
theorem aux_lem_9532 (c : ℕ) : (aux_sym_256 : aux_sym_1917 aux_sym_247).aux_decl_2 c = aux_sym_256 := by
  obtain ⟨g, -, -, h₃⟩ := eq_of_finset_lem_372 c ∅
  rw [h₃ _ AuxNs2836.aux_lem_14245, aux_sym_10017]
theorem aux_eq_lem_13860 (c : ℕ) {ξ : ℝ} (hξ : 0 < ξ) (x : aux_sym_1917 aux_sym_247) : (x.aux_sym_226 ξ).aux_decl_2 c = (x.aux_decl_2 c).aux_sym_226 ξ := by
  funext t; simp only [aux_sym_1917.aux_decl_2, aux_sym_1917.aux_sym_226, AuxNs2160.aux_iff_lem_926 hξ]
theorem eq_of_finset_lem_265 (c : ℕ) {I' : Finset aux_sym_247} (h : x.AuxNs6217 I) (h' : x'.AuxNs6217 I') (hd : Disjoint I I') :
    (x.add x').aux_decl_2 c = (x.aux_decl_2 c).add (x'.aux_decl_2 c) := by
  obtain ⟨g, -, -, h₃⟩ := eq_of_finset_lem_372 c (I ∪ I')
  rw [h₃ _ (h.add h' hd), h₃ _ (h.aux_lem_256 Finset.subset_union_left),
    h₃ _ (h'.aux_lem_256 Finset.subset_union_right), move_add]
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
open aux_sym_1917
variable {m : ℕ} (c : AuxNs6246 m) {x : Fin m → aux_sym_1917 aux_sym_247}
private theorem aux_lt_lem_10 (j : Fin m) : 0 < 1 / √(c.q j : ℝ) :=
  one_div_pos.2 (Real.sqrt_pos.2 (Nat.cast_pos.2 (c.pos j)))
theorem list_lem_20 (h : ∀ j, (x j).AuxNs6217 (c.I j)) : (c.pow x).AuxNs392 ∧ (aux_sym_1917.listDef_84 (List.ofFn x)).AuxNs392 := by
  refine ⟨⟨Finset.univ.biUnion fun j => Finset.univ.biUnion (c.I' j), ?_⟩, ⟨Finset.univ.biUnion c.I, ?_⟩⟩
  · rw [AuxNs6246.pow, finset_list_eq_lem]
    refine i_union_of_finset_lem_4 _ _ (fun j => Finset.univ.biUnion (c.I' j)) (fun j _ => ?_) ?_
    · rw [finset_list_eq_lem]
      exact (i_union_of_finset_lem_4 _ _ _ (fun k _ => (h j).move (c.aux_sym_8187 j k) (c.fld_771 j k))
        fun k _ k' _ hk => @c.aux_sym_809 ⟨j, k⟩ ⟨j, k'⟩ fun e => hk (eq_of_heq (Sigma.mk.inj_iff.1 e).2)).aux_sym_226
          (c.aux_lt_lem_10 j)
    · intro j _ j' _ hj
      simp only [Function.onFun, Finset.disjoint_biUnion_left, Finset.disjoint_biUnion_right]
      exact fun k _ k' _ => @c.aux_sym_809 ⟨j, k'⟩ ⟨j', k⟩ fun e => hj (congrArg Sigma.fst e)
  · rw [finset_list_eq_lem]; exact i_union_of_finset_lem_4 _ _ c.I (fun j _ => h j) fun j _ j' _ hj => c.aux_sym_9193 hj
theorem aux_eq_lem_4740 {ξ : ℝ} (hξ : 0 < ξ) (x : Fin m → aux_sym_1917 aux_sym_247) :
    c.pow (fun j => (x j).aux_sym_226 ξ) = (c.pow x).aux_sym_226 ξ ∧
      aux_sym_1917.listDef_84 (List.ofFn fun j => (x j).aux_sym_226 ξ) = (aux_sym_1917.listDef_84 (List.ofFn x)).aux_sym_226 ξ := by
  refine ⟨?_, by rw [finset_list_eq_lem, finset_list_eq_lem, aux_lem_2109 _ _ hξ]⟩
  simp only [AuxNs6246.pow, finset_list_eq_lem]
  rw [← aux_lem_2109 _ _ hξ]
  refine eq_of_finset_lem_6 fun j _ => ?_
  rw [aux_eq_lem_13532 ξ, ← aux_lem_2109 _ _ hξ]; rfl
theorem list_eq_lem : c.pow (fun _ => aux_sym_1917.aux_sym_256) = aux_sym_1917.aux_sym_256 ∧
    aux_sym_1917.listDef_84 (List.ofFn fun _ : Fin m => aux_sym_1917.aux_sym_256) = aux_sym_1917.aux_sym_256 := by
  refine ⟨?_, by rw [finset_list_eq_lem, aux_lem_480]⟩
  simp only [AuxNs6246.pow, finset_list_eq_lem, aux_sym_10017, aux_lem_480]
  rw [eq_of_finset_lem_6 fun j _ => aux_eq_lem_12311 (c.aux_lt_lem_10 j), aux_lem_480]
end AuxNs6246

structure AuxNs5728 where
  s : Finset ℕ
  w : ℕ → ℝ
  pos : ∀ c ∈ s, 0 < w c
  sq : ∑ c ∈ s, w c ^ 2 = 1

namespace AuxNs5728
open aux_sym_1917
variable (W : AuxNs5728) {I I' : Finset aux_sym_247} {x x' : aux_sym_1917 aux_sym_247}
def AuxNs283 (x : aux_sym_1917 aux_sym_247) : aux_sym_1917 aux_sym_247 := aux_sym_1917.aux_sym_39 W.s fun c => (x.aux_decl_2 c).aux_sym_226 (W.w c)
def aux_decl_51 (I : Finset aux_sym_247) : Finset aux_sym_247 := W.s.biUnion fun c => I.image (aux_sym_247.aux_sym_240 c)
private theorem of_finset_lem_342 (I : Finset aux_sym_247) :
    (W.s : Set ℕ).PairwiseDisjoint fun c => I.image (aux_sym_247.aux_sym_240 c) := by
  intro c _ c' _ hc
  simp only [Function.onFun, Finset.disjoint_left, Finset.mem_image]
  rintro _ ⟨n, -, rfl⟩ ⟨n', -, e⟩
  exact hc (aux_sym_247.aux_lem_20930 e).1.symm
theorem aux_lem_25177 (h : x.AuxNs6217 I) : (W.AuxNs283 x).AuxNs6217 (W.aux_decl_51 I) :=
  i_union_of_finset_lem_4 _ _ _ (fun c hc => (h.aux_decl_2 c).aux_sym_226 (W.pos c hc)) (W.of_finset_lem_342 I)
theorem aux_lem_15025 (h : Disjoint I I') : Disjoint (W.aux_decl_51 I) (W.aux_decl_51 I') := by
  simp only [aux_decl_51, Finset.disjoint_left, Finset.mem_biUnion, Finset.mem_image]
  rintro _ ⟨c, -, n, hn, rfl⟩ ⟨c', -, n', hn', e⟩
  exact Finset.disjoint_left.1 h hn ((aux_sym_247.aux_lem_20930 e).2 ▸ hn')
theorem aux_lem_28423 : W.AuxNs283 aux_sym_1917.aux_sym_256 = aux_sym_1917.aux_sym_256 := by
  rw [AuxNs283, eq_of_finset_lem_6 fun c hc => by rw [aux_lem_9532, aux_eq_lem_12311 (W.pos c hc)], aux_lem_480]
theorem aux_eq_lem_10177 {ξ : ℝ} (hξ : 0 < ξ) (x : aux_sym_1917 aux_sym_247) : W.AuxNs283 (x.aux_sym_226 ξ) = (W.AuxNs283 x).aux_sym_226 ξ := by
  rw [AuxNs283, AuxNs283, ← aux_lem_2109 _ _ hξ]
  exact eq_of_finset_lem_6 fun c _ => by rw [aux_eq_lem_13860 c hξ, aux_eq_lem_13532]
theorem aux_eq_lem_14549 (h : x.AuxNs6217 I) (h' : x'.AuxNs6217 I') (hd : Disjoint I I') :
    W.AuxNs283 (x.add x') = (W.AuxNs283 x).add (W.AuxNs283 x') := by
  rw [AuxNs283, AuxNs283, AuxNs283, ← aux_lem_158]
  exact eq_of_finset_lem_6 fun c hc => by rw [eq_of_finset_lem_265 c h h' hd, aux_eq_lem_4719 (W.pos c hc)]
theorem aux_lem_16621 {g : Equiv.Perm (auxDef_77 aux_sym_247)} (hg : Renaming g I) :
    ∃ g', AuxNs4763 g' ∧ ∀ x : aux_sym_1917 aux_sym_247, x.AuxNs6217 I → W.AuxNs283 (x.move g) = (W.AuxNs283 x).move g' := by
  choose e h₁ h₂ h₃ using fun c => eq_of_finset_lem_372 c I
  obtain ⟨g', hg', he⟩ := i_union_eq_of_finset_lem_2 W.s _ (W.of_finset_lem_342 I) (fun c => (e c).1 * g * (e c).1⁻¹)
    fun c _ => AuxNs2160.aux_lem_32196 hg (h₁ c) (h₂ c)
  refine ⟨g', ⟨_, hg'⟩, fun x hx => ?_⟩
  have hxg := hx.move (Renaming.eq_of_finset_lem_403 hg).1 (Renaming.eq_of_finset_lem_403 hg).2
  rw [AuxNs283, AuxNs283, ← he _ fun c hc => (hx.aux_decl_2 c).aux_sym_226 (W.pos c hc)]
  refine eq_of_finset_lem_6 fun c _ => ?_
  rw [h₃ c _ hxg, h₃ c _ hx, aux_lem_23914, ← aux_sym_1917.move_mul, ← aux_sym_1917.move_mul, inv_mul_cancel_right]
end AuxNs5728

end aux_sym_4249
