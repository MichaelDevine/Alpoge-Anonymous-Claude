module
public import Proofs.Measure.MeasureDistLogLe14
public import Proofs.Measure.MeasureNnrealFinset7
public import Proofs.Measure.MeasureDistNnreal16
public import Proofs.Measure.MeasureMatrixDet18
public import Proofs.Measure.MeasureZmodDistLe56

@[expose] public section

open MeasureTheory
open scoped NNReal BigOperators

noncomputable section

namespace aux_sym_10207.AuxNs3752

open aux_sym_9833 aux_sym_4249 aux_sym_4249.aux_sym_1256 aux_sym_10020 aux_sym_10207.aux_sym_5838 aux_sym_10207.AuxNs124 aux_sym_10207.AuxNs124.AuxNs4137

variable {w : aux_sym_9833.AuxNs1686}

def aux_sym_5526 {ι : Type} (l : List ι) (p : ι → w.A.M.F) : w.A.M.F := (l.map p).foldr (· ⊞₂ ·) 0

theorem aux_sym_8666 {ι : Type} (p : ι → w.A.M.F) : aux_sym_5526 [] p = 0 := rfl

theorem eq_of_list_lem_62 {ι : Type} (a : ι) (l : List ι) (p : ι → w.A.M.F) : aux_sym_5526 (a :: l) p = p a ⊞₂ aux_sym_5526 l p := rfl

theorem eq_zero_of_list_lem_10 {ι : Type} (l : List ι) (p : ι → w.A.M.F) (hp : ∀ i ∈ l, (p i).aux_sym_181 = 0) :
    (aux_sym_5526 l p).aux_sym_181 = 0 := by
  induction l with
  | nil => exact aux_sym_6440.aux_sym_8397
  | cons a l ih =>
    rw [eq_of_list_lem_62, aux_sym_6440.aux_eq_lem_2289, hp a List.mem_cons_self, ih fun i hi => hp i (List.mem_cons_of_mem a hi), add_zero]

theorem of_list_lem_8 {ι Γ : Type} (Z : aux_sym_1797 → Γ) (l : List ι) (p : ι → w.A.M.F) (hp : ∀ i ∈ l, aux_sym_34 Z (p i)) :
    aux_sym_34 Z (aux_sym_5526 l p) :=
  aux_sym_10207.AuxNs1981.aux_lem_2049 Z p l hp

theorem aux_eq_lem_12106 {Γ Δ : Type} {Z : aux_sym_1797 → Γ} {Z' : aux_sym_1797 → Δ} (h : Indep Z Z') {x x' y y' : w.A.M.F}
    (hx : x.aux_sym_181 = 0) (hx' : x'.aux_sym_181 = 0) (fx : aux_sym_34 Z x) (fx' : aux_sym_34 Z x') (aux_sym_10730 : aux_sym_34 Z' y) (h_step_11047 : aux_sym_34 Z' y') :
    (x ⊞₂ y) ⊞₂ (x' ⊞₂ y') = (x ⊞₂ x') ⊞₂ (y ⊞₂ y') :=
  (dist_eq_lem_155 (W := w.A.toAuxStruct53) h (aux_lem_17726 hx) (aux_lem_17726 hx')
    (aux_lem_17726 (by rw [aux_sym_6440.aux_eq_lem_2289, hx, hx', add_zero])) fx fx' aux_sym_10730 h_step_11047).2.2

theorem aux_eq_lem_3749 {Γ Δ : Type} {Z : aux_sym_1797 → Γ} {Z' : aux_sym_1797 → Δ} (h : Indep Z Z') {x y : w.A.M.F}
    (hx : x.aux_sym_181 = 0) (fx : aux_sym_34 Z x) (aux_sym_10730 : aux_sym_34 Z' y) : aux_sym_2804 (x ⊞₂ y) ^ 2 = aux_sym_2804 x ^ 2 + aux_sym_2804 y ^ 2 := by
  have h0 : (0 : w.A.M.F).aux_sym_181 = 0 := aux_sym_6440.aux_sym_8397
  have h1 := (dist_eq_lem_155 (W := w.A.toAuxStruct53) h (aux_lem_17726 hx) (aux_lem_17726 h0)
    (aux_lem_17726 (by rw [aux_sym_6440.aux_eq_lem_2289, hx, h0, add_zero])) fx (AuxNs423.aux_sym_10174 Z) aux_sym_10730 (AuxNs423.aux_sym_10174 Z')).1
  rw [aux_sym_4274] at h1
  simpa [aux_sym_2804] using h1

theorem eq_of_list_lem_47 {ι Γ Δ : Type} (l : List ι) (p : ι → w.A.M.F) (c : ι → Prop) [DecidablePred c]
    {Z : aux_sym_1797 → Γ} {Z' : aux_sym_1797 → Δ} (h : Indep Z Z') (hm : ∀ i ∈ l, (p i).aux_sym_181 = 0)
    (aux_sym_7472 : ∀ i ∈ l, c i → aux_sym_34 Z (p i)) (hout : ∀ i ∈ l, ¬ c i → aux_sym_34 Z' (p i)) :
    aux_sym_5526 l p = aux_sym_5526 (l.filter fun i => decide (c i)) p ⊞₂ aux_sym_5526 (l.filter fun i => !decide (c i)) p := by
  induction l with
  | nil => simp [aux_sym_8666, aux_sym_4274]
  | cons a l ih =>
    have hm' : ∀ i ∈ l, (p i).aux_sym_181 = 0 := fun i hi => hm i (List.mem_cons_of_mem a hi)
    have h_step_715 : ∀ i ∈ l, c i → aux_sym_34 Z (p i) := fun i hi => aux_sym_7472 i (List.mem_cons_of_mem a hi)
    have h_step_25638 : ∀ i ∈ l, ¬ c i → aux_sym_34 Z' (p i) := fun i hi => hout i (List.mem_cons_of_mem a hi)
    have aux_sym_2239 : (aux_sym_5526 (l.filter fun i => decide (c i)) p).aux_sym_181 = 0 :=
      eq_zero_of_list_lem_10 _ p fun i hi => hm' i (List.mem_of_mem_filter hi)
    have hfc : aux_sym_34 Z (aux_sym_5526 (l.filter fun i => decide (c i)) p) :=
      of_list_lem_8 Z _ p fun i hi => h_step_715 i (List.mem_of_mem_filter hi) (by simpa using (List.mem_filter.mp hi).2)
    have aux_sym_875 : aux_sym_34 Z' (aux_sym_5526 (l.filter fun i => !decide (c i)) p) :=
      of_list_lem_8 Z' _ p fun i hi => h_step_25638 i (List.mem_of_mem_filter hi) (by simpa using (List.mem_filter.mp hi).2)
    rw [eq_of_list_lem_62, ih hm' h_step_715 h_step_25638]
    by_cases hc : c a
    · simp only [List.filter_cons, hc, decide_true, Bool.not_true, Bool.false_eq_true, ite_true, ite_false, eq_of_list_lem_62]
      have e := aux_eq_lem_12106 h (hm a List.mem_cons_self) aux_sym_2239 (aux_sym_7472 a List.mem_cons_self hc) hfc
        (AuxNs423.aux_sym_10174 Z') aux_sym_875
      simpa only [aux_sym_4274, aux_sym_3680] using e
    · simp only [List.filter_cons, hc, decide_false, Bool.not_false, Bool.false_eq_true, ite_true, ite_false, eq_of_list_lem_62]
      have e := aux_eq_lem_12106 h aux_sym_6440.aux_sym_8397 aux_sym_2239 (AuxNs423.aux_sym_10174 Z) hfc
        (hout a List.mem_cons_self hc) aux_sym_875
      simpa only [aux_sym_4274, aux_sym_3680] using e

theorem list_eq_lem_7 {ι κ : Type} [DecidableEq κ] {A B : κ → Type} (p : ι → w.A.M.F) (b : ι → κ)
    (h_step_31423 : ∀ k, aux_sym_1797 → A k) (h_step_14196 : ∀ k, aux_sym_1797 → B k) (hind : ∀ k, Indep (h_step_31423 k) (h_step_14196 k))
    (hm : ∀ i, (p i).aux_sym_181 = 0) (aux_sym_7472 : ∀ k i, b i = k → aux_sym_34 (h_step_31423 k) (p i))
    (hout : ∀ k i, b i ≠ k → aux_sym_34 (h_step_14196 k) (p i)) :
    ∀ (K : List κ), K.Nodup → ∀ l : List ι, (∀ i ∈ l, b i ∈ K) →
      aux_sym_5526 l p = aux_sym_5526 K fun k => aux_sym_5526 (l.filter fun i => decide (b i = k)) p := by
  intro K
  induction K with
  | nil =>
    intro _ l hl
    have : l = [] := List.eq_nil_iff_forall_not_mem.mpr fun i hi => by simpa using hl i hi
    subst this
    rfl
  | cons k K ih =>
    intro hK l hl
    have h_step_54400 : k ∉ K := (List.nodup_cons.mp hK).1
    rw [eq_of_list_lem_47 l p (fun i => b i = k) (hind k) (fun i _ => hm i) (fun i _ hi => aux_sym_7472 k i hi)
      (fun i _ hi => hout k i hi), eq_of_list_lem_62]
    congr 1
    rw [ih (List.nodup_cons.mp hK).2 _ (fun i hi => by
      have h1 := List.mem_filter.mp hi
      have h2 := hl i h1.1
      have h3 : b i ≠ k := by simpa using h1.2
      simpa [h3] using h2)]
    unfold aux_sym_5526
    congr 1
    apply List.map_congr_left
    intro k' hk'
    have aux_sym_8036 : k' ≠ k := fun h => h_step_54400 (h ▸ hk')
    have hq : (List.filter (fun a => decide (b a = k') && !decide (b a = k)) l) =
        List.filter (fun i => decide (b i = k')) l := by
      apply List.filter_congr
      intro i _
      by_cases h : b i = k'
      · simp [h, aux_sym_8036]
      · simp [h]
    rw [List.filter_filter, hq]

theorem eq_of_list_lem_112 {ι : Type} [DecidableEq ι] {l : List ι} (hl : l.Nodup) {a c : ι} (hac : a ≠ c)
    (hmem : ∀ i, i ∈ l ↔ i = a ∨ i = c) (p : ι → w.A.M.F) : aux_sym_5526 l p = p a ⊞₂ p c := by
  have hf : l.toFinset = {a, c} := by
    ext i
    simp [hmem]
  have hlen : l.length = 2 := by
    rw [← List.toFinset_card_of_nodup hl, hf, Finset.card_pair hac]
  obtain ⟨x, y, rfl⟩ := List.length_eq_two.mp hlen
  have hxy : x ≠ y := by simpa using hl
  have hx := (hmem x).mp (by simp)
  have hy := (hmem y).mp (by simp)
  rw [eq_of_list_lem_62, eq_of_list_lem_62, aux_sym_8666, aux_sym_4274]
  rcases hx with rfl | rfl <;> rcases hy with rfl | rfl
  · exact absurd rfl hxy
  · rfl
  · exact aux_sym_7494 _ _
  · exact absurd rfl hxy

theorem eq_of_list_lem_16 {ι : Type} [DecidableEq ι] {l : List ι} (hl : l.Nodup) {a : ι} (hmem : ∀ i, i ∈ l ↔ i = a)
    (p : ι → w.A.M.F) : aux_sym_5526 l p = p a := by
  have hf : l.toFinset = {a} := by
    ext i
    simp [hmem]
  have hlen : l.length = 1 := by
    rw [← List.toFinset_card_of_nodup hl, hf, Finset.card_singleton]
  obtain ⟨x, rfl⟩ := List.length_eq_one_iff.mp hlen
  have hx := (hmem x).mp (by simp)
  subst hx
  rw [eq_of_list_lem_62, aux_sym_8666, aux_sym_4274]

theorem eq_of_list_lem_57 {ι : Type} (l : List ι) {p q : ι → w.A.M.F} (h : ∀ i ∈ l, p i = q i) : aux_sym_5526 l p = aux_sym_5526 l q := by
  unfold aux_sym_5526
  rw [List.map_congr_left h]

theorem list_sum_eq_lem_11 {κ : Type} [Fintype κ] [DecidableEq κ] {Γ : κ → Type} [∀ k, Fintype (Γ k)]
    {X : aux_sym_1797 → ∀ k, Γ k} (hX : AuxNs2909 X) (q : κ → w.A.M.F) (hm : ∀ k, (q k).aux_sym_181 = 0)
    (hf : ∀ k, aux_sym_34 (fun o => X o k) (q k)) :
    ∀ l : List κ, l.Nodup → aux_sym_2804 (aux_sym_5526 l q) ^ 2 = (l.map fun k => aux_sym_2804 (q k) ^ 2).sum := by
  intro l
  induction l with
  | nil => intro _; simp [aux_sym_8666, aux_sym_2804]
  | cons a l ih =>
    intro hl
    have aux_sym_8854 : a ∉ l := (List.nodup_cons.mp hl).1
    have hsplit : AuxNs2909 (aux_sym_352 (fun o => X o a) fun o (β : {β // β ≠ a}) => X o β) :=
      AuxNs207.aux_lem_24513 (AuxNs207.aux_lem_18682 (Equiv.piSplitAt a Γ)) X hX
    have hind := AuxNs2909.aux_lem_150 hsplit
    have hfl : aux_sym_34 (fun o (β : {β // β ≠ a}) => X o β) (aux_sym_5526 l q) := by
      apply of_list_lem_8
      intro k hk
      have hka : k ≠ a := fun h => aux_sym_8854 (h ▸ hk)
      refine aux_sym_34.mono (hf k) ?_
      intro ω ω' h
      exact congrFun h ⟨k, hka⟩
    rw [eq_of_list_lem_62, aux_eq_lem_3749 hind (hm a) (hf a) hfl, ih (List.nodup_cons.mp hl).2, List.map_cons,
      List.sum_cons]

end aux_sym_10207.AuxNs3752
