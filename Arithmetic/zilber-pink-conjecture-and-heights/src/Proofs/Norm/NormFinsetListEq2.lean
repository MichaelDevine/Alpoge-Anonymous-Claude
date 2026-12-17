module
public import Proofs.Norm.NormFinsetIUnionDefs

@[expose] public section

open Finset
noncomputable section
namespace aux_sym_4249.AuxNs4106
set_option warn.classDefReducibility false

section Sum
variable {A A' : Type} (s : Finset A) (y : A → aux_sym_1917 aux_sym_247)

theorem aux_lem_2109 {ξ : ℝ} (hξ : 0 < ξ) : (aux_sym_1917.aux_sym_39 s y).aux_sym_226 ξ = aux_sym_1917.aux_sym_39 s fun a => (y a).aux_sym_226 ξ := by
  classical
  induction s using Finset.induction_on with
  | empty => rw [aux_sym_1917.aux_eq_lem_8, aux_sym_1917.aux_eq_lem_8, aux_sym_1917.aux_eq_lem_12311 hξ]
  | @insert a s ha ih => rw [aux_sym_1917.eq_of_finset_lem_8, aux_sym_1917.eq_of_finset_lem_8, aux_sym_1917.aux_eq_lem_4719 hξ, ih]

theorem aux_eq_lem_12393 (g : Equiv.Perm (auxDef_77 aux_sym_247)) : (aux_sym_1917.aux_sym_39 s y).move g = aux_sym_1917.aux_sym_39 s fun a => (y a).move g := by
  classical
  induction s using Finset.induction_on with
  | empty => rw [aux_sym_1917.aux_eq_lem_8, aux_sym_1917.aux_eq_lem_8, aux_sym_1917.aux_sym_10017]
  | @insert a s ha ih => rw [aux_sym_1917.eq_of_finset_lem_8, aux_sym_1917.eq_of_finset_lem_8, aux_sym_1917.move_add, ih]

theorem eq_of_finset_lem_6 {s : Finset A} {y y' : A → aux_sym_1917 aux_sym_247} (h : ∀ a ∈ s, y a = y' a) :
    aux_sym_1917.aux_sym_39 s y = aux_sym_1917.aux_sym_39 s y' := by
  funext τ
  simp only [aux_sym_1917.aux_sym_39]
  rw [Finset.sup_congr rfl fun a ha => congrFun (h a ha) τ, Finset.inf_congr rfl fun a ha => congrFun (h a ha) τ]

theorem eq_of_finset_lem_5 [DecidableEq A] (s' : Finset A) :
    aux_sym_1917.aux_sym_39 (s ∪ s') y = (aux_sym_1917.aux_sym_39 s y).add (aux_sym_1917.aux_sym_39 s' y) := by
  funext τ
  by_cases hτ : τ ≤ 0 <;> simp [aux_sym_1917.aux_sym_39, aux_sym_1917.add, hτ, Finset.sup_union, Finset.inf_union]

theorem aux_eq_lem_190 [DecidableEq A'] (e : A → A') (y : A' → aux_sym_1917 aux_sym_247) :
    aux_sym_1917.aux_sym_39 (s.image e) y = aux_sym_1917.aux_sym_39 s fun a => y (e a) := by
  funext τ
  by_cases hτ : τ ≤ 0 <;> simp [aux_sym_1917.aux_sym_39, hτ, Finset.sup_image, Finset.inf_image, Function.comp_def]

theorem aux_lem_447 {T : A → Type} (t : ∀ a, Finset (T a)) (y : Sigma T → aux_sym_1917 aux_sym_247) :
    aux_sym_1917.aux_sym_39 (s.sigma t) y = aux_sym_1917.aux_sym_39 s fun a => aux_sym_1917.aux_sym_39 (t a) fun b => y ⟨a, b⟩ := by
  funext τ
  by_cases hτ : τ ≤ 0 <;> simp [aux_sym_1917.aux_sym_39, hτ, Finset.sup_sigma, Finset.inf_sigma]

theorem eq_of_finset_lem_4 (t : Finset A') (y : A × A' → aux_sym_1917 aux_sym_247) :
    aux_sym_1917.aux_sym_39 (s ×ˢ t) y = aux_sym_1917.aux_sym_39 s fun a => aux_sym_1917.aux_sym_39 t fun b => y (a, b) := by
  funext τ
  by_cases hτ : τ ≤ 0 <;> simp [aux_sym_1917.aux_sym_39, hτ, Finset.sup_product_left, Finset.inf_product_left]

variable {s y} {B : A → Finset aux_sym_247}

theorem norm_sum_eq_lem (h : ∀ a ∈ s, (y a).AuxNs6217 (B a)) (hd : (s : Set A).PairwiseDisjoint B) :
    (aux_sym_1917.aux_sym_39 s y).norm ^ 2 = ∑ a ∈ s, (y a).norm ^ 2 := aux_sym_1917.norm_sum_eq_lem s y B h hd

theorem aux_eq_lem_1497 (W : AuxNs5728) (h : ∀ a ∈ s, (y a).AuxNs6217 (B a)) (hd : (s : Set A).PairwiseDisjoint B) :
    W.AuxNs283 (aux_sym_1917.aux_sym_39 s y) = aux_sym_1917.aux_sym_39 s fun a => W.AuxNs283 (y a) := by
  classical
  induction s using Finset.induction_on with
  | empty => rw [aux_sym_1917.aux_eq_lem_8, aux_sym_1917.aux_eq_lem_8, W.aux_lem_28423]
  | @insert a s ha ih =>
    have h' : ∀ b ∈ s, (y b).AuxNs6217 (B b) := fun b hb => h b (mem_insert_of_mem hb)
    have hd' : (s : Set A).PairwiseDisjoint B := hd.subset (by simp)
    have hdis : Disjoint (B a) (s.biUnion B) := (disjoint_biUnion_right _ _ _).2 fun b hb =>
      hd (by simp) (by simp [hb]) fun hab => ha (hab ▸ hb)
    rw [aux_sym_1917.eq_of_finset_lem_8, aux_sym_1917.eq_of_finset_lem_8, W.aux_eq_lem_14549 (h a (mem_insert_self a s)) (aux_sym_1917.i_union_of_finset_lem_4 s y B h' hd') hdis,
      ih h' hd']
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
    ((𝓕.φ a (x (𝓕.j a))).aux_sym_226 (𝓕.w a)).AuxNs6217 (𝓕.B a) :=
  ((𝓕.copy a ha).aux_lem_12663 (hx _)).aux_sym_226 (𝓕.pos a ha)

theorem aux_lem_25177 (hx : ∀ j, (x j).AuxNs6217 (I j)) (ht : t ⊆ 𝓕.s) : (𝓕.AuxNs283 t x).AuxNs6217 (t.biUnion 𝓕.B) :=
  aux_sym_1917.i_union_of_finset_lem_4 t _ 𝓕.B (fun _ ha => 𝓕.aux_lem_26756 hx (ht ha)) (𝓕.aux_sym_9193.subset (coe_subset.2 ht))

theorem norm_sum_eq_lem_5 (hx : ∀ j, (x j).AuxNs6217 (I j)) (ht : t ⊆ 𝓕.s) :
    (𝓕.AuxNs283 t x).norm ^ 2 = ∑ a ∈ t, 𝓕.w a ^ 2 * (x (𝓕.j a)).norm ^ 2 := by
  unfold AuxNs283
  rw [norm_sum_eq_lem (fun _ ha => 𝓕.aux_lem_26756 hx (ht ha)) (𝓕.aux_sym_9193.subset (coe_subset.2 ht))]
  refine Finset.sum_congr rfl fun a ha => ?_
  have hc := 𝓕.copy a (ht ha)
  rw [aux_sym_1917.AuxNs392.norm_eq_lem_136 ⟨_, hc.aux_lem_12663 (hx _)⟩ (𝓕.pos a (ht ha)), hc.norm (hx _), mul_pow]

theorem aux_eq_lem_3583 [DecidableEq A] (ht : t ⊆ 𝓕.s) (x : Fin m → aux_sym_1917 aux_sym_247) :
    𝓕.AuxNs283 𝓕.s x = (𝓕.AuxNs283 t x).add (𝓕.AuxNs283 (𝓕.s \ t) x) := by
  unfold AuxNs283
  rw [← AuxNs4106.eq_of_finset_lem_5, union_sdiff_of_subset ht]

theorem i_union_lem_8 [DecidableEq A] (ht : t ⊆ 𝓕.s) : Disjoint (t.biUnion 𝓕.B) ((𝓕.s \ t).biUnion 𝓕.B) := by
  refine (disjoint_biUnion_left _ _ _).2 fun a ha => (disjoint_biUnion_right _ _ _).2 fun b hb => ?_
  have hb' := mem_sdiff.1 hb
  exact 𝓕.aux_sym_9193 (ht ha) hb'.1 fun hab => hb'.2 (hab ▸ ha)

theorem aux_eq_lem_11958 [DecidableEq A'] (𝓖 : AuxNs409 I A') (ht : t ⊆ 𝓕.s) {e : A → A'} (inj : Function.Injective e)
    (mem : t.image e ⊆ 𝓖.s) (hj : ∀ a ∈ t, 𝓖.j (e a) = 𝓕.j a) (hw : ∀ a ∈ t, 𝓖.w (e a) = 𝓕.w a) :
    ∃ g, AuxNs4763 g ∧ ∀ x : Fin m → aux_sym_1917 aux_sym_247, (∀ j, (x j).AuxNs6217 (I j)) →
      (𝓕.AuxNs283 t x).move g = 𝓖.AuxNs283 (t.image e) x := by
  have he : ∀ a ∈ t, e a ∈ 𝓖.s := fun a ha => mem (mem_image_of_mem e ha)
  obtain ⟨g, hg, hφ⟩ := eq_of_finset_lem_206 (s := t) (I := fun a => I (𝓕.j a)) (φ := 𝓕.φ)
    (φ' := fun a => 𝓖.φ (e a)) (B := 𝓕.B) (B' := fun a => 𝓖.B (e a))
    (fun a ha => 𝓕.copy a (ht ha))
    (fun a ha => by rw [← hj a ha]; exact 𝓖.copy (e a) (he a ha))
    (𝓕.aux_sym_9193.subset (coe_subset.2 ht))
    (fun a ha b hb hab => 𝓖.aux_sym_9193 (he a ha) (he b hb) (inj.ne hab))
  refine ⟨g, hg, fun x hx => ?_⟩
  unfold AuxNs283
  rw [aux_eq_lem_12393, AuxNs4106.aux_eq_lem_190]
  refine AuxNs4106.eq_of_finset_lem_6 fun a ha => ?_
  rw [aux_sym_1917.aux_lem_23914, hφ a ha _ (hx _), hj a ha, hw a ha]
end AuxNs409

private theorem of_finset_lem_267 {I I' : Finset aux_sym_247} {c c' : ℕ} (h : Disjoint I I' ∨ c ≠ c') :
    Disjoint (I.image (aux_sym_247.aux_sym_240 c)) (I'.image (aux_sym_247.aux_sym_240 c')) := by
  rw [disjoint_left]
  rintro _ hz hz'
  obtain ⟨n, hn, rfl⟩ := mem_image.1 hz
  obtain ⟨n', hn', he⟩ := mem_image.1 hz'
  have aux_sym_7719 : ((n'.1, Nat.pair c' n'.2) : ℕ × ℕ) = (n.1, Nat.pair c n.2) := he
  obtain ⟨h1, h2⟩ := Prod.mk.inj aux_sym_7719
  obtain ⟨rfl, h3⟩ := Nat.pair_eq_pair.1 h2
  obtain rfl : n' = n := @Prod.ext ℕ ℕ n' n h1 h3
  rcases h with h | h
  · exact disjoint_left.1 h hn hn'
  · exact h rfl

variable (W : AuxNs5728) (c : AuxNs6246 m) {x : Fin m → aux_sym_1917 aux_sym_247}

theorem finset_lem_64 : ((univ ×ˢ W.s : Finset (Fin m × ℕ)) : Set (Fin m × ℕ)).PairwiseDisjoint
    fun a => (c.I a.1).image (aux_sym_247.aux_sym_240 a.2) := by
  intro a _ b _ hab
  by_cases h : a.2 = b.2
  · exact of_finset_lem_267 (Or.inl (c.aux_sym_9193 fun h1 => hab (Prod.ext h1 h)))
  · exact of_finset_lem_267 (Or.inr h)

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
  rw [aux_sym_1917.finset_list_eq_lem, aux_eq_lem_1497 W (B := c.I) (fun j _ => hx j) (fun _ _ _ _ hab => c.aux_sym_9193 hab)]
  unfold AuxNs409.AuxNs283
  rw [show (aux_decl_189 W c).s = univ ×ˢ W.s from rfl, AuxNs4106.eq_of_finset_lem_4]
  rfl

theorem aux_lem_30870 (s : Set (Σ j, Fin (c.q j) × ℕ)) :
    s.PairwiseDisjoint fun a => (c.I' a.1 a.2.1).image (aux_sym_247.aux_sym_240 a.2.2) := by
  rintro ⟨j, k, n⟩ _ ⟨j', k', n'⟩ _ hab
  by_cases hn : n = n'
  · subst hn
    refine of_finset_lem_267 (Or.inl (@c.aux_sym_809 ⟨j, k⟩ ⟨j', k'⟩ ?_))
    rintro ⟨⟩
    exact hab rfl
  · exact of_finset_lem_267 (Or.inr hn)

theorem aux_lt_lem_258 (j : Fin m) : 0 < 1 / √(c.q j) :=
  one_div_pos.2 (Real.sqrt_pos.2 (Nat.cast_pos.2 (c.pos j)))

def aux_decl_196 : AuxNs409 c.I (Σ j, Fin (c.q j) × ℕ) where
  s := univ.sigma fun _ => univ ×ˢ W.s
  j a := a.1
  w a := W.w a.2.2 * (1 / √(c.q a.1))
  φ a x := (x.move (c.g a.1 a.2.1).1).aux_decl_2 a.2.2
  B a := (c.I' a.1 a.2.1).image (aux_sym_247.aux_sym_240 a.2.2)
  pos _ ha := mul_pos (W.pos _ (mem_product.1 (mem_sigma.1 ha).2).2) (aux_lt_lem_258 c _)
  copy a _ := (of_finset_lem_113 a.2.2 _).comp (aux_lem_21204 c a.1 a.2.1)
  aux_sym_9193 := aux_lem_30870 c _

theorem aux_eq_lem_9339 (hx : ∀ j, (x j).AuxNs6217 (c.I j)) : W.AuxNs283 (c.pow x) = (aux_decl_196 W c).AuxNs283 (aux_decl_196 W c).s x := by
  have hy : ∀ a ∈ (univ : Finset (Σ j, Fin (c.q j))),
      (((x a.1).move (c.g a.1 a.2).1).aux_sym_226 (1 / √(c.q a.1))).AuxNs6217 (c.I' a.1 a.2) :=
    fun a _ => ((aux_lem_21204 c a.1 a.2).aux_lem_12663 (hx a.1)).aux_sym_226 (aux_lt_lem_258 c a.1)
  have aux_sym_5406 : c.pow x = aux_sym_1917.aux_sym_39 univ fun a : Σ j, Fin (c.q j) =>
      ((x a.1).move (c.g a.1 a.2).1).aux_sym_226 (1 / √(c.q a.1)) := by
    unfold AuxNs6246.pow
    rw [aux_sym_1917.finset_list_eq_lem, ← univ_sigma_univ, AuxNs4106.aux_lem_447]
    refine AuxNs4106.eq_of_finset_lem_6 fun j _ => ?_
    rw [aux_sym_1917.finset_list_eq_lem, aux_lem_2109 _ _ (aux_lt_lem_258 c j)]
  rw [aux_sym_5406, aux_eq_lem_1497 W hy fun _ _ _ _ hab => c.aux_sym_809 hab]
  unfold AuxNs409.AuxNs283
  rw [show (aux_decl_196 W c).s = univ.sigma fun _ => univ ×ˢ W.s from rfl, AuxNs4106.aux_lem_447, ← univ_sigma_univ,
    AuxNs4106.aux_lem_447]
  refine AuxNs4106.eq_of_finset_lem_6 fun j _ => ?_
  rw [AuxNs4106.eq_of_finset_lem_4]
  refine AuxNs4106.eq_of_finset_lem_6 fun k _ => ?_
  rw [W.aux_eq_lem_10177 (aux_lt_lem_258 c j), AuxNs5728.AuxNs283, aux_lem_2109 _ _ (aux_lt_lem_258 c j)]
  refine AuxNs4106.eq_of_finset_lem_6 fun n _ => ?_
  rw [aux_sym_1917.aux_eq_lem_7332, mul_comm]
  rfl

end aux_sym_4249.AuxNs4106
