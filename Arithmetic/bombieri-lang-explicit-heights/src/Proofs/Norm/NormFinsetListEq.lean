module

public import Proofs.Norm.NormFinsetIUnionIff

@[expose] public section

open Finset
noncomputable section
namespace aux_sym_4249.AuxNs4106
set_option warn.classDefReducibility false

section Sum
variable {A A' : Type} (s : Finset A) (y : A → aux_sym_1917 aux_sym_247)

theorem aux_lem_2109 {ξ : ℝ} (hξ : 0 < ξ) : (aux_sym_1917.aux_sym_39 s y).aux_sym_226 ξ = aux_sym_1917.aux_sym_39 s fun a => (y a).aux_sym_226 ξ := by
  funext t
  simp only [aux_sym_1917.aux_sym_226, aux_sym_1917.aux_sym_39, div_le_iff₀ hξ, zero_mul]

theorem aux_eq_lem_12393 (g : Equiv.Perm (auxDef_77 aux_sym_247)) : (aux_sym_1917.aux_sym_39 s y).move g = aux_sym_1917.aux_sym_39 s fun a => (y a).move g := by
  classical
  induction s using Finset.induction_on with
  | empty => rw [aux_sym_1917.aux_eq_lem_8, aux_sym_1917.aux_eq_lem_8, aux_sym_1917.aux_sym_10017]
  | insert a s _ ih => rw [aux_sym_1917.eq_of_finset_lem_8, aux_sym_1917.eq_of_finset_lem_8, aux_sym_1917.move_add, ih]

theorem eq_of_finset_lem_6 {s : Finset A} {y y' : A → aux_sym_1917 aux_sym_247} (h : ∀ a ∈ s, y a = y' a) :
    aux_sym_1917.aux_sym_39 s y = aux_sym_1917.aux_sym_39 s y' := by
  funext t
  rw [aux_sym_1917.aux_sym_39, aux_sym_1917.aux_sym_39, sup_congr rfl fun a ha => congrFun (h a ha) t,
    inf_congr rfl fun a ha => congrFun (h a ha) t]

theorem eq_of_finset_lem_5 [DecidableEq A] (s' : Finset A) :
    aux_sym_1917.aux_sym_39 (s ∪ s') y = (aux_sym_1917.aux_sym_39 s y).add (aux_sym_1917.aux_sym_39 s' y) := by
  funext t
  by_cases ht : t ≤ 0 <;> simp only [aux_sym_1917.aux_sym_39, aux_sym_1917.add, ht, ite_true, ite_false, sup_union, inf_union]

theorem aux_eq_lem_190 [DecidableEq A'] (e : A → A') (y : A' → aux_sym_1917 aux_sym_247) :
    aux_sym_1917.aux_sym_39 (s.image e) y = aux_sym_1917.aux_sym_39 s fun a => y (e a) := by
  funext t
  simp only [aux_sym_1917.aux_sym_39, sup_image, inf_image, Function.comp_def]

theorem aux_lem_447 {T : A → Type} (t : ∀ a, Finset (T a)) (y : Sigma T → aux_sym_1917 aux_sym_247) :
    aux_sym_1917.aux_sym_39 (s.sigma t) y = aux_sym_1917.aux_sym_39 s fun a => aux_sym_1917.aux_sym_39 (t a) fun b => y ⟨a, b⟩ := by
  funext r
  by_cases hr : r ≤ 0 <;> simp only [aux_sym_1917.aux_sym_39, hr, ite_true, ite_false, sup_sigma, inf_sigma]

theorem eq_of_finset_lem_4 (t : Finset A') (y : A × A' → aux_sym_1917 aux_sym_247) :
    aux_sym_1917.aux_sym_39 (s ×ˢ t) y = aux_sym_1917.aux_sym_39 s fun a => aux_sym_1917.aux_sym_39 t fun b => y (a, b) := by
  funext r
  by_cases hr : r ≤ 0 <;> simp only [aux_sym_1917.aux_sym_39, hr, ite_true, ite_false, sup_product_left, inf_product_left]

variable {s y} {B : A → Finset aux_sym_247}

private theorem of_finset_lem_3 [DecidableEq A] (h : ∀ a ∈ s, (y a).AuxNs6217 (B a)) (hd : (s : Set A).PairwiseDisjoint B)
    {p : Finset A → Prop} (empty : p ∅) (step : ∀ a s I I', a ∉ s → (y a).AuxNs6217 I → (aux_sym_1917.aux_sym_39 s y).AuxNs6217 I' →
      Disjoint I I' → p s → p (insert a s)) : p s := by
  induction s using Finset.induction_on with
  | empty => exact empty
  | insert a s ha ih =>
    have h' := fun b hb => h b (mem_insert_of_mem hb)
    have hd' : (s : Set A).PairwiseDisjoint B := hd.subset (by simp)
    exact step a s _ _ ha (h a (mem_insert_self _ _)) (aux_sym_1917.i_union_of_finset_lem_4 s y B h' hd')
      ((disjoint_biUnion_right _ _ _).2 fun b hb => hd (by simp) (by simp [hb]) fun e => ha (e ▸ hb)) (ih h' hd')

theorem norm_sum_eq_lem (h : ∀ a ∈ s, (y a).AuxNs6217 (B a)) (hd : (s : Set A).PairwiseDisjoint B) :
    (aux_sym_1917.aux_sym_39 s y).norm ^ 2 = ∑ a ∈ s, (y a).norm ^ 2 := by
  classical
  refine of_finset_lem_3 h hd (p := fun s => (aux_sym_1917.aux_sym_39 s y).norm ^ 2 = ∑ a ∈ s, (y a).norm ^ 2) ?_ ?_
  · rw [aux_sym_1917.aux_eq_lem_8, (aux_sym_1917.AuxNs392.norm_iff_lem ⟨∅, aux_sym_1917.aux_lem_14245⟩).2 rfl]
    simp
  · intro a s I I' ha on aux_sym_10396 hd ih
    rw [aux_sym_1917.eq_of_finset_lem_8, aux_sym_1917.norm_eq_lem_2 on aux_sym_10396 hd, ih, sum_insert ha]

theorem aux_eq_lem_1497 (W : AuxNs5728) (h : ∀ a ∈ s, (y a).AuxNs6217 (B a)) (hd : (s : Set A).PairwiseDisjoint B) :
    W.AuxNs283 (aux_sym_1917.aux_sym_39 s y) = aux_sym_1917.aux_sym_39 s fun a => W.AuxNs283 (y a) := by
  classical
  refine of_finset_lem_3 h hd (p := fun s => W.AuxNs283 (aux_sym_1917.aux_sym_39 s y) = aux_sym_1917.aux_sym_39 s fun a => W.AuxNs283 (y a)) ?_ ?_
  · rw [aux_sym_1917.aux_eq_lem_8, aux_sym_1917.aux_eq_lem_8, W.aux_lem_28423]
  · intro a s I I' _ on aux_sym_10396 hd ih
    rw [aux_sym_1917.eq_of_finset_lem_8, aux_sym_1917.eq_of_finset_lem_8, W.aux_eq_lem_14549 on aux_sym_10396 hd, ih]
end Sum

variable {m : ℕ}

structure AuxNs409 (I : Fin m → Finset aux_sym_247) (A : Type) where
  s : Finset A
  j : A → Fin m
  w : A → ℝ
  φ : A → aux_sym_1917 aux_sym_247 → aux_sym_1917 aux_sym_247
  B : A → Finset aux_sym_247
  pos : ∀ a ∈ s, 0 < w a
  copy : ∀ a ∈ s, AuxNs2137 (φ a) (I (j a)) (B a)
  aux_sym_9193 : (s : Set A).PairwiseDisjoint B

namespace AuxNs409
variable {I : Fin m → Finset aux_sym_247} {A A' : Type} (𝓕 : AuxNs409 I A) {t : Finset A} {x : Fin m → aux_sym_1917 aux_sym_247}

def AuxNs283 (t : Finset A) (x : Fin m → aux_sym_1917 aux_sym_247) : aux_sym_1917 aux_sym_247 :=
  aux_sym_1917.aux_sym_39 t fun a => (𝓕.φ a (x (𝓕.j a))).aux_sym_226 (𝓕.w a)

private theorem aux_lem_26756 (hx : ∀ j, (x j).AuxNs6217 (I j)) {a : A} (ha : a ∈ 𝓕.s) :
    ((𝓕.φ a (x (𝓕.j a))).aux_sym_226 (𝓕.w a)).AuxNs6217 (𝓕.B a) := ((𝓕.copy a ha).aux_lem_12663 (hx _)).aux_sym_226 (𝓕.pos a ha)

theorem aux_lem_25177 (hx : ∀ j, (x j).AuxNs6217 (I j)) (ht : t ⊆ 𝓕.s) : (𝓕.AuxNs283 t x).AuxNs6217 (t.biUnion 𝓕.B) :=
  aux_sym_1917.i_union_of_finset_lem_4 t _ _ (fun _ ha => 𝓕.aux_lem_26756 hx (ht ha)) (𝓕.aux_sym_9193.subset ht)

theorem norm_sum_eq_lem_5 (hx : ∀ j, (x j).AuxNs6217 (I j)) (ht : t ⊆ 𝓕.s) :
    (𝓕.AuxNs283 t x).norm ^ 2 = ∑ a ∈ t, 𝓕.w a ^ 2 * (x (𝓕.j a)).norm ^ 2 := by
  rw [AuxNs283, norm_sum_eq_lem (fun _ ha => 𝓕.aux_lem_26756 hx (ht ha)) (𝓕.aux_sym_9193.subset ht)]
  refine Finset.sum_congr rfl fun a ha => ?_
  rw [aux_sym_1917.AuxNs392.norm_eq_lem_136 ⟨_, (𝓕.copy a (ht ha)).aux_lem_12663 (hx _)⟩ (𝓕.pos a (ht ha)), (𝓕.copy a (ht ha)).norm (hx _),
    mul_pow]

theorem aux_eq_lem_3583 [DecidableEq A] (ht : t ⊆ 𝓕.s) (x : Fin m → aux_sym_1917 aux_sym_247) :
    𝓕.AuxNs283 𝓕.s x = (𝓕.AuxNs283 t x).add (𝓕.AuxNs283 (𝓕.s \ t) x) := by
  rw [AuxNs283, AuxNs283, AuxNs283, ← eq_of_finset_lem_5, union_sdiff_of_subset ht]

theorem i_union_lem_8 [DecidableEq A] (ht : t ⊆ 𝓕.s) : Disjoint (t.biUnion 𝓕.B) ((𝓕.s \ t).biUnion 𝓕.B) :=
  (disjoint_biUnion_left _ _ _).2 fun _ ha => (disjoint_biUnion_right _ _ _).2 fun _ hb =>
    𝓕.aux_sym_9193 (ht ha) (mem_sdiff.1 hb).1 fun e => (mem_sdiff.1 hb).2 (e ▸ ha)

theorem aux_eq_lem_11958 [DecidableEq A'] (𝓖 : AuxNs409 I A') (ht : t ⊆ 𝓕.s) {e : A → A'} (inj : Function.Injective e)
    (mem : t.image e ⊆ 𝓖.s) (hj : ∀ a ∈ t, 𝓖.j (e a) = 𝓕.j a) (hw : ∀ a ∈ t, 𝓖.w (e a) = 𝓕.w a) :
    ∃ g, AuxNs4763 g ∧ ∀ x : Fin m → aux_sym_1917 aux_sym_247, (∀ j, (x j).AuxNs6217 (I j)) →
      (𝓕.AuxNs283 t x).move g = 𝓖.AuxNs283 (t.image e) x := by
  have mem' : ∀ a ∈ t, e a ∈ 𝓖.s := fun a ha => mem (mem_image_of_mem e ha)
  obtain ⟨g, aux_sym_9758, hg⟩ := eq_of_finset_lem_206 (I := fun a => I (𝓕.j a)) (φ' := fun a => 𝓖.φ (e a))
    (B' := fun a => 𝓖.B (e a)) (fun a ha => 𝓕.copy a (ht ha)) (fun a ha => hj a ha ▸ 𝓖.copy _ (mem' a ha))
    (𝓕.aux_sym_9193.subset ht) fun a ha b hb ne => 𝓖.aux_sym_9193 (mem' a ha) (mem' b hb) (inj.ne ne)
  refine ⟨g, aux_sym_9758, fun x hx => ?_⟩
  rw [AuxNs283, AuxNs283, aux_eq_lem_12393, aux_eq_lem_190]
  exact eq_of_finset_lem_6 fun a ha => by rw [aux_sym_1917.aux_lem_23914, hg a ha _ (hx _), hj a ha, hw a ha]
end AuxNs409

private theorem of_finset_lem_267 {I I' : Finset aux_sym_247} {c c' : ℕ} (h : Disjoint I I' ∨ c ≠ c') :
    Disjoint (I.image (aux_sym_247.aux_sym_240 c)) (I'.image (aux_sym_247.aux_sym_240 c')) := by
  simp only [disjoint_left, mem_image]
  rintro _ ⟨n, hn, rfl⟩ ⟨n', hn', e⟩
  obtain ⟨rfl, rfl⟩ := aux_sym_247.aux_lem_20930 e
  exact h.elim (fun h => disjoint_left.1 h hn hn') fun h => h rfl

variable (W : AuxNs5728) (c : AuxNs6246 m) {x : Fin m → aux_sym_1917 aux_sym_247}

theorem finset_lem_64 : ((univ ×ˢ W.s : Finset (Fin m × ℕ)) : Set (Fin m × ℕ)).PairwiseDisjoint
    fun a => (c.I a.1).image (aux_sym_247.aux_sym_240 a.2) := by
  rintro ⟨j, n⟩ - ⟨j', n'⟩ - ne
  exact of_finset_lem_267 (or_iff_not_imp_right.2 fun e => c.aux_sym_9193 fun e' => ne (Prod.ext e' (not_not.1 e)))

def aux_decl_189 : AuxNs409 c.I (Fin m × ℕ) where
  s := univ ×ˢ W.s
  j a := a.1
  w a := W.w a.2
  φ a := aux_sym_1917.aux_decl_2 a.2
  B a := (c.I a.1).image (aux_sym_247.aux_sym_240 a.2)
  pos _ ha := W.pos _ (mem_product.1 ha).2
  copy _ _ := of_finset_lem_113 _ _
  aux_sym_9193 := finset_lem_64 W c

theorem list_eq_lem_31 (hx : ∀ j, (x j).AuxNs6217 (c.I j)) :
    W.AuxNs283 (aux_sym_1917.listDef_84 (List.ofFn x)) = (aux_decl_189 W c).AuxNs283 (aux_decl_189 W c).s x := by
  rw [aux_sym_1917.finset_list_eq_lem, aux_eq_lem_1497 W (fun j _ => hx j) fun _ _ _ _ ne => c.aux_sym_9193 ne]
  exact (eq_of_finset_lem_4 univ W.s fun a => ((x a.1).aux_decl_2 a.2).aux_sym_226 (W.w a.2)).symm

theorem aux_lem_30870 (s : Set (Σ j, Fin (c.q j) × ℕ)) :
    s.PairwiseDisjoint fun a => (c.I' a.1 a.2.1).image (aux_sym_247.aux_sym_240 a.2.2) := by
  rintro ⟨j, k, n⟩ - ⟨j', k', n'⟩ - ne
  refine of_finset_lem_267 (or_iff_not_imp_right.2 fun e => c.aux_sym_809 (i := ⟨j, k⟩) (j := ⟨j', k'⟩) fun e' => ne ?_)
  cases e'
  cases not_not.1 e
  rfl

theorem aux_lt_lem_258 (j : Fin m) : 0 < 1 / √(c.q j) := one_div_pos.2 (Real.sqrt_pos.2 (Nat.cast_pos.2 (c.pos j)))

def aux_decl_196 : AuxNs409 c.I (Σ j, Fin (c.q j) × ℕ) where
  s := univ.sigma fun _ => univ ×ˢ W.s
  j a := a.1
  w a := W.w a.2.2 * (1 / √(c.q a.1))
  φ a x := (x.move (c.g a.1 a.2.1).1).aux_decl_2 a.2.2
  B a := (c.I' a.1 a.2.1).image (aux_sym_247.aux_sym_240 a.2.2)
  pos _ ha := mul_pos (W.pos _ (mem_product.1 (mem_sigma.1 ha).2).2) (aux_lt_lem_258 c _)
  copy _ _ := (of_finset_lem_113 _ _).comp (aux_lem_21204 c _ _)
  aux_sym_9193 := aux_lem_30870 c _

theorem aux_eq_lem_9339 (hx : ∀ j, (x j).AuxNs6217 (c.I j)) : W.AuxNs283 (c.pow x) = (aux_decl_196 W c).AuxNs283 (aux_decl_196 W c).s x := by
  have on : ∀ j k, ((x j).move (c.g j k).1).AuxNs6217 (c.I' j k) := fun j k => (aux_lem_21204 c j k).aux_lem_12663 (hx j)
  have aux_sym_9193 : ∀ j, ((univ : Finset (Fin (c.q j))) : Set (Fin (c.q j))).PairwiseDisjoint (c.I' j) :=
    fun j k _ k' _ ne => c.aux_sym_809 (i := ⟨j, k⟩) (j := ⟨j, k'⟩) fun e => ne (by cases e; rfl)
  have aux_sym_809 : ((univ : Finset (Fin m)) : Set (Fin m)).PairwiseDisjoint fun j => univ.biUnion (c.I' j) :=
    fun j _ j' _ ne => (disjoint_biUnion_left _ _ _).2 fun k _ => (disjoint_biUnion_right _ _ _).2 fun k' _ =>
      c.aux_sym_809 (i := ⟨j, k⟩) (j := ⟨j', k'⟩) fun e => ne (congrArg Sigma.fst e)
  simp only [AuxNs6246.pow, aux_sym_1917.finset_list_eq_lem]
  rw [aux_eq_lem_1497 W (fun j _ => (aux_sym_1917.i_union_of_finset_lem_4 _ _ _ (fun k _ => on j k) (aux_sym_9193 j)).aux_sym_226 (aux_lt_lem_258 c j)) aux_sym_809]
  refine Eq.trans (eq_of_finset_lem_6 fun j _ => ?_) (aux_lem_447 _ _ _).symm
  rw [W.aux_eq_lem_10177 (aux_lt_lem_258 c j), aux_eq_lem_1497 W (fun k _ => on j k) (aux_sym_9193 j), aux_lem_2109 _ _ (aux_lt_lem_258 c j),
    eq_of_finset_lem_4]
  refine eq_of_finset_lem_6 fun k _ => ?_
  rw [AuxNs5728.AuxNs283, aux_lem_2109 _ _ (aux_lt_lem_258 c j)]
  exact eq_of_finset_lem_6 fun n _ => by rw [aux_sym_1917.aux_eq_lem_7332, mul_comm]; rfl

end aux_sym_4249.AuxNs4106
