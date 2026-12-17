module

public import Proofs.Finset.FinsetCardOptionDefs4

@[expose] public section

namespace aux_sym_4249.AuxNs385.AuxNs228
open Finset aux_sym_10366 Classical
open aux_sym_6343 (zmodDef)
open W (F)
open Comp (aux_sym_9419 aux_sym_8261 aux_sym_7789 aux_sym_845 aux_lt_lem_699 aux_injective_lem_145 aux_sym_4844)
open Fintype (card)
set_option linter.unusedSectionVars false
set_option linter.unusedVariables false
noncomputable section
variable [Val]
variable {J ι α : Type}

lemma card_lem_34 {K : Type} [Fintype K] {A : ℕ} {φ : K → (ι → F) → α} (h : ∀ k, aux_sym_2032 A (φ k)) :
    aux_sym_2032 (card K * A) fun x k => φ k x := by
  unfold aux_sym_2032 at h ⊢
  choose s hs h using h
  exact ⟨univ.biUnion s, card_biUnion_le.trans ((sum_le_sum fun k _ => hs k).trans (by simp)),
    fun x y e => funext fun k => h k x y fun i hi => e i (mem_biUnion.2 ⟨k, mem_univ _, hi⟩)⟩

section
variable (g : ℕ → Equiv.Perm J) (ty : J → Bool → Prop)
def aux_sym_53 : ℕ → J → Prop
  | 0, _ => True
  | r + 1, j => aux_sym_53 r j ∧ ¬ (ty j false ∧ ty (g r j) true ∧ aux_sym_53 r (g r j)) ∧
      ¬ (ty j true ∧ ty ((g r)⁻¹ j) false ∧ aux_sym_53 r ((g r)⁻¹ j))
lemma aux_lem_25476 {r r' j} (h : r ≤ r') : aux_sym_53 g ty r' j → aux_sym_53 g ty r j := by
  induction h with
  | refl => exact id
  | step _ ih => exact fun k => ih k.1
lemma aux_lem_16218 {ty : (ι → F) → J → Bool → Prop} (h : ∀ j, aux_sym_2032 2 (ty · j)) (r j) :
    aux_sym_2032 (2 * 6 ^ r) fun x => (ty x j, aux_sym_53 g (ty x) r j) := by
  induction r generalizing j with
  | zero => exact ((h j).aux_sym_105 (aux_sym_2032.const (A := 0) True) fun a b => (a, b)).mono (by simp)
  | succ r ih =>
    exact ((ih j).aux_sym_105 ((ih (g r j)).aux_sym_105 (ih ((g r)⁻¹ j)) Prod.mk) fun a b =>
      (a.1, a.2 ∧ ¬(a.1 false ∧ b.1.1 true ∧ b.1.2) ∧ ¬(a.1 true ∧ b.2.1 false ∧ b.2.2))).mono
      (by rw [pow_succ]; omega)
variable (D : ℕ)
def aux_sym_192 (r : Fin (D + 1)) : Equiv.Perm J := if r.1 = D then 1 else g r
def aux_decl_295 (y : J) (r : Fin (D + 1)) : Prop := ty ((aux_sym_192 g D r)⁻¹ y) false ∧ aux_sym_53 g ty r ((aux_sym_192 g D r)⁻¹ y) ∧
    aux_sym_53 g ty r y ∧
  (r.1 ≠ D → ty y true)
variable {g ty D}
lemma aux_lem_21900 {y r r'} (h : aux_decl_295 g ty D y r) (l : r.1 < r') (l' : r' ≤ D) :
    ¬ aux_sym_53 g ty r' y ∧ ¬ aux_sym_53 g ty r' ((aux_sym_192 g D r)⁻¹ y) := by
  have hr : r.1 ≠ D := by omega
  have e : aux_sym_192 g D r = g r := if_neg hr
  obtain ⟨h1, h2, h3, h4⟩ := h
  rw [e] at h1 h2 ⊢
  exact ⟨fun k => (aux_lem_25476 g ty (r := r.1 + 1) l k).2.2 ⟨h4 hr, h1, h2⟩,
    fun k => (aux_lem_25476 g ty (r := r.1 + 1) l k).2.1 ⟨h1, by simpa using h4 hr, by simpa using h3⟩⟩
lemma aux_eq_lem_1861 {y y' r r'} (h : aux_decl_295 g ty D y r) (h' : aux_decl_295 g ty D y' r')
    (e : y = y' ∨ (aux_sym_192 g D r)⁻¹ y = (aux_sym_192 g D r')⁻¹ y') : r = r' := by
  rcases lt_trichotomy r.1 r'.1 with l | l | l
  · have k := aux_lem_21900 h l (Nat.le_of_lt_succ r'.2)
    rcases e with rfl | e
    exacts [(k.1 h'.2.2.1).elim, (k.2 (e ▸ h'.2.1)).elim]
  · exact Fin.ext l
  · have k := aux_lem_21900 h' l (Nat.le_of_lt_succ r.2)
    rcases e with rfl | e
    exacts [(k.1 h.2.2.1).elim, (k.2 (e ▸ h.2.1)).elim]
lemma aux_exists_lem_127 {j r} (l : r ≤ D) (h : ¬ aux_sym_53 g ty r j) :
    ∃ s, ty j false ∧ aux_decl_295 g ty D (aux_sym_192 g D s j) s ∨ ty j true ∧ aux_decl_295 g ty D j s := by
  induction r with
  | zero => exact (h trivial).elim
  | succ r ih =>
    by_cases k : aux_sym_53 g ty r j
    · have hs : r < D + 1 := by omega
      have e : aux_sym_192 g D ⟨r, hs⟩ = g r := if_neg (show r ≠ D by omega)
      rcases not_and_or.1 (not_and.1 h k) with a | a <;> replace a := not_not.1 a
      · refine ⟨⟨r, hs⟩, .inl ⟨a.1, ?_⟩⟩
        unfold aux_decl_295; rw [e, Equiv.Perm.coe_inv, Equiv.symm_apply_apply]
        exact ⟨a.1, k, a.2.2, fun _ => a.2.1⟩
      · refine ⟨⟨r, hs⟩, .inr ⟨a.1, ?_⟩⟩
        unfold aux_decl_295; rw [e]
        exact ⟨a.2.1, a.2.2, k, fun _ => a.1⟩
    · exact ih (by omega) k
end
def aux_sym_10991 {K V : Type} [Zero V] (p : K → Prop) (v : K → V) : V := if h : ∃ k, p k then v h.choose
    else 0

variable [Fintype J] {AuxStruct224 : Type} [Fintype AuxStruct224] {t n : ℕ} (g : ℕ → Equiv.Perm J) (D : ℕ) (e₄ : AuxStruct224 ↪
    Fin t)
  (e₅ : Fin n ↪ Fin t) (c : J × (Bool ⊕ AuxStruct224) → F)

def aux_decl_309 (j : J) (b : Bool) : Prop := c (j, .inl true) = 1 ∧ (c (j, .inl false) = 1 ↔ b = true)
def aux_decl_381 (y : J) : Prop := ∃ s, aux_decl_295 g (aux_decl_309 c) D y s
def aux_sym_3947 (y : J) : J := if h : aux_decl_381 g D c y then (aux_sym_192 g D h.choose)⁻¹ y else y
def aux_sym_98 (b : Bool) (y : J) : Prop := cond b (aux_decl_295 g (aux_decl_309 c) D y (.last D)) (aux_decl_309 c y true ∧ ¬ ∃ s, aux_decl_295 g
    (aux_decl_309 c) D y s)
def aux_decl_35 (y : J) : Fin t → F := Function.extend e₄ (fun i => c (y, .inr i)) 0
def aux_decl_142 (v : J → F) (b : Bool) (y : J) : F :=
  cond b (aux_sym_294 (aux_decl_309 c y true) * v y) (aux_sym_10991 (aux_decl_295 g (aux_decl_309 c) D y) fun s => v ((aux_sym_192 g D s)⁻¹ y))
def aux_sym_135 (ν : Bool → J → Fin n → F) (y : J) (i : Option (Bool × Fin (t + 1))) : F :=
  i.elim (aux_sym_294 (aux_decl_309 c y true ∨ aux_sym_98 g D c true y)) fun i => Fin.cases (motive := fun _ => F) (aux_sym_294 (aux_sym_98 g
      D c i.1 y))
    (fun j => if aux_sym_98 g D c i.1 y then Function.extend e₅ (ν i.1 y) 0 j else aux_decl_142 g D c (aux_decl_35 e₄ c · j)
        i.1 y) i.2
def aux_sym_1009 (n : ℕ) (b : Bool) (y : J) : Fin n → F := aux_sym_7789 n (aux_sym_332 (aux_sym_98 g D c b) y)

variable {g D c}
lemma aux_lem_29075 {y} (a : aux_decl_309 c y false) : ¬ aux_decl_309 c y true :=
    fun b => Bool.false_ne_true (a.2.1 (b.2.2 rfl))
lemma aux_lem_31447 {y} (h : aux_decl_381 g D c y) : aux_decl_309 c (aux_sym_3947 g D c y) false := by
  unfold aux_sym_3947; rw [dif_pos h]; exact h.choose_spec.1
private lemma aux_eq_lem_1211 {y s} (k : aux_decl_295 g (aux_decl_309 c) D y s) : aux_decl_381 g D c y ∧ aux_sym_3947 g D c y = (aux_sym_192 g D s)⁻¹ y := by
  have a : aux_decl_381 g D c y := ⟨s, k⟩
  refine ⟨a, ?_⟩
  unfold aux_sym_3947; rw [dif_pos a, aux_eq_lem_1861 a.choose_spec k (.inl rfl)]
lemma aux_eq_lem_9243 {y z} (h : aux_decl_381 g D c y) (h' : aux_decl_381 g D c z) (e : aux_sym_3947 g D c y = aux_sym_3947 g D c z) : y = z := by
  rw [(aux_eq_lem_1211 h.choose_spec).2, (aux_eq_lem_1211 h'.choose_spec).2] at e
  have s := aux_eq_lem_1861 h.choose_spec h'.choose_spec (.inr e)
  rw [s] at e
  exact Equiv.injective _ e
lemma aux_eq_lem_2645 {x} (h : aux_decl_309 c x false) : ∃ y, aux_decl_381 g D c y ∧ aux_sym_3947 g D c y = x := by
  by_cases k : aux_sym_53 g (aux_decl_309 c) D x
  · have hx : aux_decl_295 g (aux_decl_309 c) D x (.last D) :=
      ⟨by simpa [aux_sym_192] using h, by simpa [aux_sym_192] using k, k, fun e => (e rfl).elim⟩
    exact ⟨x, (aux_eq_lem_1211 hx).1, (aux_eq_lem_1211 hx).2.trans (by simp [aux_sym_192])⟩
  · obtain ⟨s, ⟨-, t⟩ | ⟨t, -⟩⟩ := aux_exists_lem_127 le_rfl k
    · exact ⟨_, (aux_eq_lem_1211 t).1, (aux_eq_lem_1211 t).2.trans (by simp)⟩
    · exact (aux_lem_29075 h t).elim
lemma aux_eq_lem_4881 (v : J → F) (y) : aux_decl_142 g D c v false y = if aux_decl_381 g D c y then v (aux_sym_3947 g D c y) else 0 :=
    by
  by_cases k : ∃ s, aux_decl_295 g (aux_decl_309 c) D y s <;> simp [aux_decl_142, aux_sym_10991, aux_sym_3947, aux_decl_381, k]
lemma aux_eq_lem_16370 (v : J → F) (y) : aux_decl_142 g D c v true y = if aux_decl_309 c y true then v y else 0 := by
  by_cases k : aux_decl_309 c y true <;> simp [aux_decl_142, aux_sym_294, k]
lemma aux_iff_lem_1700 (y) : aux_sym_98 g D c true y ↔ aux_decl_381 g D c y ∧ ¬ aux_decl_309 c y true :=
    ⟨fun k => ⟨⟨.last D, k⟩, aux_lem_29075 (by simpa [aux_sym_192] using (k : aux_decl_295 g (aux_decl_309 c) D y (.last D)).1)⟩, fun
    ⟨⟨s, k⟩, t⟩ => by
  obtain rfl : s = .last D := Fin.ext (Classical.byContradiction fun e => t (k.2.2.2 e))
  exact k⟩
lemma aux_iff_lem_1087 (y) : aux_sym_98 g D c false y ↔ aux_decl_309 c y true ∧ ¬ aux_decl_381 g D c y := Iff.rfl
lemma aux_iff_lem_1527 (ν : Bool → J → Fin n → F) (y) : aux_sym_135 g D e₄ e₅ c ν y none = 1 ↔ aux_decl_309 c y true ∨ aux_decl_381 g D c
    y := by
  rw [show aux_sym_135 g D e₄ e₅ c ν y none = aux_sym_294 (aux_decl_309 c y true ∨ aux_sym_98 g D c true y) from rfl, aux_sym_9302,
    aux_iff_lem_1700]
  tauto

structure AuxNs3984 (c : J × (Bool ⊕ AuxStruct224) → F) (μ : J → J) : Prop where
  aux_sym_8561 : ∀ y, c (y, .inl true) = 1 → auxDef_73 (fun j k => c (j, k)) y (μ y)
  role : ∀ y, c (y, .inl true) = 1 → c (y, .inl false) ≠ c (μ y, .inl false)
  uniq : ∀ y, c (y, .inl true) = 1 → ∀ z, auxDef_73 (fun j k => c (j, k)) y z → z = y ∨ z = μ y

lemma aux_exists_lem_326 (h : aux_sym_1152 fun j k => c (j, k)) : ∃ μ, AuxNs3984 c μ := by
  unfold aux_sym_1152 at h
  choose! μ h using h
  exact ⟨μ, fun y k => (h y k).1, fun y k => (h y k).2.1, fun y k => (h y k).2.2⟩

namespace AuxNs3984
variable {μ : J → J} (h : AuxNs3984 c μ)
include h
lemma aux_lem_8787 {y b} (a : aux_decl_309 c y b) : aux_decl_309 c (μ y) !b := by
  have r := h.role y a.1
  refine ⟨(h.aux_sym_8561 y a.1).2.1, ?_⟩
  have a2 := a.2
  generalize c (y, .inl false) = u at r a2
  generalize c (μ y, .inl false) = w at r ⊢
  revert u w
  cases b <;> decide
lemma aux_iff_lem_1002 {y b} (z) (a : aux_decl_309 c y b) (a' : aux_decl_309 c z (!b)) : (∀ i, c (y, .inr i) = c (z, .inr i)) ↔
    z = μ y := ⟨fun e => (h.uniq y a.1 z ⟨a.1, a'.1, e⟩).resolve_left fun k => by
    subst k; have := a.2.symm.trans a'.2; cases b <;> simp at this,
  fun k => k ▸ (h.aux_sym_8561 y a.1).2.2⟩
lemma aux_decl_130 {y b} (a : aux_decl_309 c y b) : μ (μ y) = y :=
    ((h.aux_iff_lem_1002 y (h.aux_lem_8787 a) (by simpa using a)).1 fun i => ((h.aux_sym_8561 y a.1).2.2 i).symm).symm
lemma aux_lem_451 (b) : #{y | aux_decl_309 c y b} ≤ #{y | aux_decl_309 c y !b} :=
    card_le_card_of_injOn μ (fun y k => by simp at k ⊢; exact h.aux_lem_8787 k)
  fun y k z k' e => by simp at k k'; rw [← h.aux_decl_130 k, e, h.aux_decl_130 k']
lemma aux_eq_lem_5106 : #{y | aux_sym_98 g D c true y} = #{y | aux_sym_98 g D c false y} := by
  have e1 : #{y | aux_decl_381 g D c y} = #{y | aux_decl_309 c y false} :=
    card_bij (fun y _ => aux_sym_3947 g D c y)
      (fun y k => by simp only [mem_filter, mem_univ, true_and] at k ⊢; exact aux_lem_31447 k)
      (fun y k z k' e => aux_eq_lem_9243 (by simpa using k) (by simpa using k') e)
      (fun x k => by obtain ⟨y, a, e⟩ := aux_eq_lem_2645 (by simpa using k); exact ⟨y, by simpa using a,
          e⟩)
  have e2 := h.aux_lem_451 false
  have aux_sym_7858 := h.aux_lem_451 true
  have a1 := card_filter_add_card_filter_not (s := ({y | aux_decl_381 g D c y} : Finset J)) (aux_decl_309 c · true)
  have a2 := card_filter_add_card_filter_not (s := ({y | aux_decl_309 c y true} : Finset J)) (aux_decl_381 g D c)
  have a3 : #{y | aux_decl_309 c y true ∧ aux_decl_381 g D c y} = #{y | aux_decl_381 g D c y ∧ aux_decl_309 c y true} := by
    simp only [and_comm]
  simp only [filter_filter, Bool.not_false, Bool.not_true] at a1 a2 e2 aux_sym_7858
  simp only [aux_iff_lem_1700, aux_iff_lem_1087]
  omega
lemma aux_sym_3750 {Q : ℕ} (hg : ∀ A B : Finset J, card J < Q * #A → card J < Q * #B → ∃ r < D, ∃ a ∈ A, g r
    a ∈ B) :
    Q * #{y | aux_sym_98 g D c true y} ≤ card J := by
  by_contra! k
  have k' : card J < Q * #{y | aux_sym_98 g D c false y} := by rwa [← h.aux_eq_lem_5106]
  obtain ⟨r, hr, a, ha, hb⟩ := hg _ _ k k'
  simp only [mem_filter, mem_univ, true_and] at ha hb
  have ha' : aux_decl_295 g (aux_decl_309 c) D a (.last D) := ha
  have fa : aux_sym_53 g (aux_decl_309 c) D a := ha'.2.2.1
  have ta : aux_decl_309 c a false := by simpa [aux_sym_192] using ha'.1
  have fb : aux_sym_53 g (aux_decl_309 c) r (g r a) := by
    by_contra n
    obtain ⟨s, ⟨t, -⟩ | ⟨-, t⟩⟩ := aux_exists_lem_127 hr.le n
    · exact aux_lem_29075 t hb.1
    · exact hb.2 ⟨s, t⟩
  exact (aux_lem_25476 g (aux_decl_309 c) (r := r + 1) hr fa).2.1 ⟨ta, hb.1, fb⟩
lemma aux_le_lem_2845 (ν : Bool → J → Fin n → F) :
    2 * wt (aux_sym_135 g D e₄ e₅ c ν · none) ≤ wt (fun j => c (j, .inl true)) + 2 * #{y | aux_sym_98 g D c true y}
        := by
  have u : wt (aux_sym_135 g D e₄ e₅ c ν · none) ≤ #{y | aux_decl_309 c y true} + #{y | aux_sym_98 g D c true y} := by
    unfold wt; simp only [aux_iff_lem_1527]
    refine (card_le_card fun y k => ?_).trans (card_union_le _ _)
    simp only [mem_filter, mem_univ, true_and, mem_union, aux_iff_lem_1700] at k ⊢; tauto
  have d : #{y | aux_decl_309 c y true} + #{y | aux_decl_309 c y false} ≤ wt fun j => c (j, .inl true) := by
    rw [← card_union_of_disjoint (disjoint_filter.2 fun y _ a b => aux_lem_29075 b a)]
    unfold wt
    refine card_le_card fun y k => ?_
    simp only [mem_union, mem_filter, mem_univ, true_and] at k ⊢
    rcases k with k | k <;> exact k.1
  have := h.aux_lem_451 true
  simp only [Bool.not_true] at this
  omega

def auxDef_1627 (g : ℕ → Equiv.Perm J) (D : ℕ) (c : J × (Bool ⊕ AuxStruct224) → F) (μ : J → J) (y z : J) : Prop :=
  aux_decl_381 g D c y ∧ z = μ (aux_sym_3947 g D c y) ∨ ¬ aux_decl_381 g D c y ∧ ¬ aux_decl_309 c z true ∧ aux_sym_332 (aux_sym_98 g D c false) y = aux_sym_332 (aux_sym_98
      g D c true) z
lemma iff_of_card_lem_8 (hk : card J < 2 ^ n) {y z} (a : aux_decl_309 c y true ∨ aux_decl_381 g D c y) (b : aux_decl_309 c z true ∨ aux_decl_381 g D c
    z) :
    (∀ i, aux_sym_135 g D e₄ e₅ c (aux_sym_1009 g D c n) y (some (false, i)) = aux_sym_135 g D e₄ e₅ c (aux_sym_1009 g D c n) z (some
        (true, i))) ↔
      auxDef_1627 g D c μ y z := by
  have r2 : ∀ b' x, aux_sym_98 g D c b' x → aux_sym_332 (aux_sym_98 g D c b') x < 2 ^ n := fun b' x k =>
    (aux_lt_lem_1161 k).trans_le ((card_le_univ _).trans hk.le)
  rw [Fin.forall_fin_succ]
  simp only [aux_sym_135, Option.elim, Fin.cases_zero, Fin.cases_succ, aux_iff_lem_858, aux_sym_9302, aux_eq_lem_4881,
      aux_eq_lem_16370, aux_decl_35]
  by_cases hy : aux_decl_381 g D c y <;> by_cases hz : aux_decl_309 c z true
  · have n1 : ¬ aux_sym_98 g D c false y := fun k => k.2 hy
    have aux_sym_6544 : ¬ aux_sym_98 g D c true z := fun k => ((aux_iff_lem_1700 z).1 k).2 hz
    simpa [n1, aux_sym_6544, hy, hz, aux_lem_10008, auxDef_1627] using h.aux_iff_lem_1002 z (aux_lem_31447 hy) hz
  · have n1 : ¬ aux_sym_98 g D c false y := fun k => k.2 hy
    have hz' : aux_sym_98 g D c true z := (aux_iff_lem_1700 z).2 ⟨b.resolve_left hz, hz⟩
    refine iff_of_false (fun k => n1 (k.1.2 hz')) ?_
    rintro (⟨-, rfl⟩ | ⟨k, -⟩)
    exacts [hz (h.aux_lem_8787 (aux_lem_31447 hy)), k hy]
  · have hy1 : aux_sym_98 g D c false y := ⟨a.resolve_right hy, hy⟩
    have aux_sym_6544 : ¬ aux_sym_98 g D c true z := fun k => ((aux_iff_lem_1700 z).1 k).2 hz
    refine iff_of_false (fun k => aux_sym_6544 (k.1.1 hy1)) ?_
    rintro (⟨k, -⟩ | ⟨-, k, -⟩)
    exacts [hy k, k hz]
  · have hy1 : aux_sym_98 g D c false y := ⟨a.resolve_right hy, hy⟩
    have hz' : aux_sym_98 g D c true z := (aux_iff_lem_1700 z).2 ⟨b.resolve_left hz, hz⟩
    simp only [hy1, hz', ↓reduceIte, iff_true, true_and, aux_lem_10008, auxDef_1627, hy, hz, false_and, false_or,
      not_false_eq_true]
    constructor
    · intro e
      have e' := congrArg aux_sym_8261 (funext e : aux_sym_1009 g D c n false y = aux_sym_1009 g D c n true z)
      simpa only [aux_sym_1009, aux_sym_845 (r2 _ _ hy1), aux_sym_845 (r2 _ _ hz')] using e'
    · intro e i; simp only [aux_sym_1009, e]

theorem aux_decl_290 (hk : card J < 2 ^ n) : ∃ π : Equiv.Perm J, AuxNs5963 (aux_sym_135 g D e₄ e₅ c (aux_sym_1009 g D c n)) π ∧ ∀
    v : J → F,
    (∀ a b, auxDef_73 (fun j k => c (j, k)) a b → v a = v b) ↔ ∀ y, aux_decl_142 g D c v false y = aux_decl_142 g D c v true
        (π y) := by
  have tm : ∀ {x}, aux_decl_309 c x false → aux_decl_309 c (μ x) true := fun k => h.aux_lem_8787 k
  have ex : ∀ y, ∃ z, ((aux_decl_309 c y true ∨ aux_decl_381 g D c y) →
      auxDef_1627 g D c μ y z ∧ (aux_decl_309 c z true ∨ aux_decl_381 g D c z)) ∧ (¬(aux_decl_309 c y true ∨ aux_decl_381 g D c y) → z = y) := by
    intro y
    by_cases a : aux_decl_309 c y true ∨ aux_decl_381 g D c y
    · by_cases hy : aux_decl_381 g D c y
      · exact ⟨_, fun _ => ⟨.inl ⟨hy, rfl⟩, .inl (tm (aux_lem_31447 hy))⟩, fun k => (k a).elim⟩
      have k : aux_sym_98 g D c false y := ⟨a.resolve_right hy, hy⟩
      obtain ⟨z, hz, e⟩ := aux_eq_lem_9502 ((aux_lt_lem_1161 k).trans_eq h.aux_eq_lem_5106.symm)
      exact ⟨z, fun _ => ⟨.inr ⟨hy, ((aux_iff_lem_1700 z).1 hz).2, e.symm⟩, .inr ((aux_iff_lem_1700 z).1 hz).1⟩,
        fun k => (k a).elim⟩
    · exact ⟨y, fun k => (a k).elim, fun _ => rfl⟩
  choose f fa aux_sym_6762 using ex
  have aux_sym_10434 : ∀ {y}, aux_decl_381 g D c y → f y = μ (aux_sym_3947 g D c y) := fun hy =>
    ((fa _ (.inr hy)).1.resolve_right fun k => k.1 hy).2
  have nu : ∀ y z z', (aux_decl_309 c z true ∨ aux_decl_381 g D c z) → (aux_decl_309 c z' true ∨ aux_decl_381 g D c z') →
      auxDef_1627 g D c μ y z → auxDef_1627 g D c μ y z' → z = z' := by
    rintro y z z' b b' (⟨hy, rfl⟩ | ⟨hy, hz, e⟩) (⟨hy', rfl⟩ | ⟨hy', hz', e'⟩)
    exacts [rfl, (hy' hy).elim, (hy hy').elim, aux_sym_2180 ((aux_iff_lem_1700 z).2 ⟨b.resolve_left hz, hz⟩)
      ((aux_iff_lem_1700 z').2 ⟨b'.resolve_left hz', hz'⟩) (e.symm.trans e')]
  have aux_sym_4494 : Function.Injective f := by
    intro y y' e
    by_cases a : aux_decl_309 c y true ∨ aux_decl_381 g D c y <;> by_cases a' : aux_decl_309 c y' true ∨ aux_decl_381 g D c y'
    · obtain ⟨n1, -⟩ := fa y a
      obtain ⟨aux_sym_6544, -⟩ := fa y' a'
      rw [e] at n1
      rcases n1 with ⟨hy, e1⟩ | ⟨hy, hz, e1⟩ <;> rcases aux_sym_6544 with ⟨hy', e2⟩ | ⟨hy', hz', e2⟩
      · apply aux_eq_lem_9243 hy hy'
        rw [← h.aux_decl_130 (aux_lem_31447 hy), ← e1, e2, h.aux_decl_130 (aux_lem_31447 hy')]
      · exact (hz' (e1 ▸ tm (aux_lem_31447 hy))).elim
      · exact (hz (e2 ▸ tm (aux_lem_31447 hy'))).elim
      · exact aux_sym_2180 (⟨a.resolve_right hy, hy⟩ : aux_sym_98 g D c false y)
          (⟨a'.resolve_right hy', hy'⟩ : aux_sym_98 g D c false y') (e1.trans e2.symm)
    · exact (a' (e.trans (aux_sym_6762 y' a') ▸ (fa y a).2)).elim
    · exact (a (e.symm.trans (aux_sym_6762 y a) ▸ (fa y' a').2)).elim
    · exact (aux_sym_6762 y a).symm.trans (e.trans (aux_sym_6762 y' a'))
  refine ⟨Equiv.ofBijective f (Finite.injective_iff_bijective.1 aux_sym_4494),
    ⟨fun y k => aux_sym_6762 y (mt (aux_iff_lem_1527 e₄ e₅ _ y).2 k), fun y z a b => ?_⟩, fun v => ?_⟩
  · have a' := (aux_iff_lem_1527 e₄ e₅ _ y).1 a
    have b' := (aux_iff_lem_1527 e₄ e₅ _ z).1 b
    rw [h.iff_of_card_lem_8 e₄ e₅ hk a' b']
    exact ⟨fun k => nu y z (f y) b' (fa y a').2 k (fa y a').1, fun e => by rw [e]; exact (fa y
        a').1⟩
  simp only [aux_eq_lem_4881, aux_eq_lem_16370, Equiv.ofBijective_apply]
  constructor
  · intro aux_sym_6589 y
    by_cases hy : aux_decl_381 g D c y
    · rw [if_pos hy, aux_sym_10434 hy, if_pos (tm (aux_lem_31447 hy))]; exact aux_sym_6589 _ _ (h.aux_sym_8561 _ (aux_lem_31447 hy).1)
    · rw [if_neg hy, if_neg]
      by_cases a : aux_decl_309 c y true ∨ aux_decl_381 g D c y
      · exact ((fa y a).1.resolve_left fun k => hy k.1).2.1
      · rw [aux_sym_6762 y a]; exact fun k => a (.inl k)
  · intro aux_sym_6589
    have key : ∀ x, aux_decl_309 c x false → v x = v (μ x) := fun x k => by
      obtain ⟨y, hy, rfl⟩ := aux_eq_lem_2645 (g := g) (D := D) k
      have := aux_sym_6589 y
      rwa [if_pos hy, aux_sym_10434 hy, if_pos (tm (aux_lem_31447 hy))] at this
    intro a b m
    rcases h.uniq a m.1 b m with rfl | rfl
    · rfl
    · by_cases r : c (a, .inl false) = 1
      · have t : aux_decl_309 c a true := ⟨m.1, iff_of_true r rfl⟩
        rw [key _ (h.aux_lem_8787 t), h.aux_decl_130 t]
      · exact key a ⟨m.1, iff_of_false r (by simp)⟩
end AuxNs3984

end
end aux_sym_4249.AuxNs385.AuxNs228
