module

public import Proofs.Finset.FinsetCardOptionDefs3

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
  choose s a b using h
  exact ⟨univ.biUnion s, card_biUnion_le.trans (sum_le_card_nsmul _ _ _ fun k _ => a k), fun x y e =>
    funext fun k => b k x y fun i h => e i (mem_biUnion.2 ⟨k, mem_univ _, h⟩)⟩

section
variable (g : ℕ → Equiv.Perm J) (ty : J → Bool → Prop)
def aux_sym_53 : ℕ → J → Prop
  | 0, _ => True
  | r + 1, j => aux_sym_53 r j ∧ ¬ (ty j false ∧ ty (g r j) true ∧ aux_sym_53 r (g r j)) ∧
      ¬ (ty j true ∧ ty ((g r)⁻¹ j) false ∧ aux_sym_53 r ((g r)⁻¹ j))
lemma aux_lem_25476 {r r' j} (h : r ≤ r') : aux_sym_53 g ty r' j → aux_sym_53 g ty r j := by
  induction h with
  | refl => exact id
  | step _ i => exact fun h => i h.1
lemma aux_lem_16218 {ty : (ι → F) → J → Bool → Prop} (h : ∀ j, aux_sym_2032 2 (ty · j)) (r j) :
    aux_sym_2032 (2 * 6 ^ r) fun x => (ty x j, aux_sym_53 g (ty x) r j) := by
  induction r generalizing j with
  | zero => exact (h j).aux_sym_105 (aux_sym_2032.const (A := 0) ()) fun a _ => (a, True)
  | succ r i => exact ((i j).aux_sym_105 ((i (g r j)).aux_sym_105 (i ((g r)⁻¹ j)) Prod.mk) fun a b => (a.1, a.2 ∧
      ¬ (a.1 false ∧ b.1.1 true ∧ b.1.2) ∧ ¬ (a.1 true ∧ b.2.1 false ∧ b.2.2))).mono (by omega)
variable (D : ℕ)
def aux_sym_192 (r : Fin (D + 1)) : Equiv.Perm J := if r.1 = D then 1 else g r
def aux_decl_295 (y : J) (r : Fin (D + 1)) : Prop := ty ((aux_sym_192 g D r)⁻¹ y) false ∧ aux_sym_53 g ty r ((aux_sym_192 g D r)⁻¹ y) ∧ aux_sym_53 g ty r y ∧
  (r.1 ≠ D → ty y true)
variable {g ty D}
lemma aux_lem_21900 {y r r'} (h : aux_decl_295 g ty D y r) (l : r.1 < r') (l' : r' ≤ D) :
    ¬ aux_sym_53 g ty r' y ∧ ¬ aux_sym_53 g ty r' ((aux_sym_192 g D r)⁻¹ y) := by
  have n : r.1 ≠ D := by omega
  simp only [aux_decl_295, aux_sym_192, n, ite_false] at h ⊢
  exact ⟨fun f => (aux_lem_25476 _ _ l f).2.2 ⟨h.2.2.2 n, h.1, h.2.1⟩, fun f => (aux_lem_25476 _ _ l f).2.1
    ⟨h.1, by simpa using h.2.2.2 n, by simpa using h.2.2.1⟩⟩
lemma aux_eq_lem_1861 {y y' r r'} (h : aux_decl_295 g ty D y r) (h' : aux_decl_295 g ty D y' r')
    (e : y = y' ∨ (aux_sym_192 g D r)⁻¹ y = (aux_sym_192 g D r')⁻¹ y') : r = r' := by
  have := aux_lem_21900 h (r' := r') (l' := r'.is_le); have := aux_lem_21900 h' (r' := r) (l' := r.is_le)
  have := h.2; have := h'.2; grind
lemma aux_exists_lem_127 {j r} (l : r ≤ D) (h : ¬ aux_sym_53 g ty r j) :
    ∃ s, ty j false ∧ aux_decl_295 g ty D (aux_sym_192 g D s j) s ∨ ty j true ∧ aux_decl_295 g ty D j s := by
  induction r with
  | zero => exact absurd trivial h
  | succ r i =>
    by_cases q : aux_sym_53 g ty r j
    · exact ⟨⟨r, by omega⟩, by simp [aux_decl_295, aux_sym_192, (Nat.lt_of_succ_le l).ne, q, aux_sym_53] at h ⊢; grind⟩
    · exact i (by omega) q
end
def aux_sym_10991 {K V : Type} [Zero V] (p : K → Prop) (v : K → V) : V := if h : ∃ k, p k then v h.choose else 0

variable [Fintype J] {AuxStruct224 : Type} [Fintype AuxStruct224] {t n : ℕ} (g : ℕ → Equiv.Perm J) (D : ℕ) (e₄ : AuxStruct224 ↪ Fin t)
  (e₅ : Fin n ↪ Fin t) (c : J × (Bool ⊕ AuxStruct224) → F)

def aux_decl_309 (j : J) (b : Bool) : Prop := c (j, .inl true) = 1 ∧ (c (j, .inl false) = 1 ↔ b = true)
def aux_decl_381 (y : J) : Prop := ∃ s, aux_decl_295 g (aux_decl_309 c) D y s
def aux_sym_3947 (y : J) : J := if h : aux_decl_381 g D c y then (aux_sym_192 g D h.choose)⁻¹ y else y
def aux_sym_98 (b : Bool) (y : J) : Prop := cond b (aux_decl_295 g (aux_decl_309 c) D y (.last D)) (aux_decl_309 c y true ∧ ¬ ∃ s, aux_decl_295 g (aux_decl_309 c) D y s)
def aux_decl_35 (y : J) : Fin t → F := Function.extend e₄ (fun i => c (y, .inr i)) 0
def aux_decl_142 (v : J → F) (b : Bool) (y : J) : F :=
  cond b (aux_sym_294 (aux_decl_309 c y true) * v y) (aux_sym_10991 (aux_decl_295 g (aux_decl_309 c) D y) fun s => v ((aux_sym_192 g D s)⁻¹ y))
def aux_sym_135 (ν : Bool → J → Fin n → F) (y : J) (i : Option (Bool × Fin (t + 1))) : F :=
  i.elim (aux_sym_294 (aux_decl_309 c y true ∨ aux_sym_98 g D c true y)) fun i => Fin.cases (motive := fun _ => F) (aux_sym_294 (aux_sym_98 g D c i.1 y))
    (fun j => if aux_sym_98 g D c i.1 y then Function.extend e₅ (ν i.1 y) 0 j else aux_decl_142 g D c (aux_decl_35 e₄ c · j) i.1 y) i.2
def aux_sym_1009 (n : ℕ) (b : Bool) (y : J) : Fin n → F := aux_sym_7789 n (aux_sym_332 (aux_sym_98 g D c b) y)

variable {g D c}
lemma aux_lem_29075 {y} (a : aux_decl_309 c y false) : ¬ aux_decl_309 c y true := fun b => by simpa using a.2.symm.trans b.2
lemma aux_lem_31447 {y} (h : aux_decl_381 g D c y) : aux_decl_309 c (aux_sym_3947 g D c y) false := by
  simp only [aux_sym_3947, dif_pos h]; exact h.choose_spec.1
lemma aux_eq_lem_9243 {y z} (h : aux_decl_381 g D c y) (h' : aux_decl_381 g D c z) (e : aux_sym_3947 g D c y = aux_sym_3947 g D c z) : y = z := by
  simp only [aux_sym_3947, dif_pos h, dif_pos h'] at e
  rw [aux_eq_lem_1861 h.choose_spec h'.choose_spec (.inr e)] at e
  exact Equiv.injective _ e
lemma aux_eq_lem_2645 {x} (h : aux_decl_309 c x false) : ∃ y, aux_decl_381 g D c y ∧ aux_sym_3947 g D c y = x := by
  obtain ⟨s, k⟩ : ∃ s, aux_decl_295 g (aux_decl_309 c) D (aux_sym_192 g D s x) s := by
    by_cases f : aux_sym_53 g (aux_decl_309 c) D x
    · exact ⟨.last D, by simp [aux_decl_295, aux_sym_192, h, f]⟩
    · exact (aux_exists_lem_127 le_rfl f).imp fun s k => (k.resolve_right fun k => aux_lem_29075 h k.1).2
  have k' : aux_decl_381 g D c _ := ⟨s, k⟩
  exact ⟨_, k', by rw [aux_sym_3947, dif_pos k', aux_eq_lem_1861 k'.choose_spec k (.inl rfl)]; simp⟩
lemma aux_eq_lem_4881 (v : J → F) (y) : aux_decl_142 g D c v false y = if aux_decl_381 g D c y then v (aux_sym_3947 g D c y) else 0 := by
  by_cases h : aux_decl_381 g D c y
  · rw [if_pos h, aux_sym_3947, dif_pos h]; exact dif_pos h
  · rw [if_neg h]; exact dif_neg h
lemma aux_eq_lem_16370 (v : J → F) (y) : aux_decl_142 g D c v true y = if aux_decl_309 c y true then v y else 0 := by
  by_cases t : aux_decl_309 c y true <;> simp [aux_decl_142, t]
lemma aux_iff_lem_1700 (y) : aux_sym_98 g D c true y ↔ aux_decl_381 g D c y ∧ ¬ aux_decl_309 c y true := by
  refine ⟨fun h => ⟨⟨_, h⟩, aux_lem_29075 (by simpa [aux_sym_192] using h.1)⟩, fun ⟨⟨s, h⟩, n⟩ => ?_⟩
  obtain rfl : s = .last D := Fin.ext (not_not.1 fun e => n (h.2.2.2 e))
  exact h
lemma aux_iff_lem_1087 (y) : aux_sym_98 g D c false y ↔ aux_decl_309 c y true ∧ ¬ aux_decl_381 g D c y := .rfl
lemma aux_iff_lem_1527 (ν : Bool → J → Fin n → F) (y) : aux_sym_135 g D e₄ e₅ c ν y none = 1 ↔ aux_decl_309 c y true ∨ aux_decl_381 g D c y :=
  aux_sym_9302.trans (by rw [aux_iff_lem_1700]; tauto)

structure AuxNs3984 (c : J × (Bool ⊕ AuxStruct224) → F) (μ : J → J) : Prop where
  aux_sym_8561 : ∀ y, c (y, .inl true) = 1 → auxDef_73 (fun j k => c (j, k)) y (μ y)
  role : ∀ y, c (y, .inl true) = 1 → c (y, .inl false) ≠ c (μ y, .inl false)
  uniq : ∀ y, c (y, .inl true) = 1 → ∀ z, auxDef_73 (fun j k => c (j, k)) y z → z = y ∨ z = μ y

lemma aux_exists_lem_326 (h : aux_sym_1152 fun j k => c (j, k)) : ∃ μ, AuxNs3984 c μ := by
  choose! μ m1 aux_sym_1112 aux_sym_9946 using h
  exact ⟨μ, m1, aux_sym_1112, aux_sym_9946⟩

namespace AuxNs3984
variable {μ : J → J} (h : AuxNs3984 c μ)
include h
lemma aux_lem_8787 {y b} (a : aux_decl_309 c y b) : aux_decl_309 c (μ y) !b := by
  have two : ∀ a b : F, a ≠ b → (b = 1 ↔ ¬ a = 1) := by decide
  exact ⟨(h.aux_sym_8561 y a.1).2.1, by rw [two _ _ (h.role y a.1), a.2]; simp⟩
lemma aux_iff_lem_1002 {y b} (z) (a : aux_decl_309 c y b) (a' : aux_decl_309 c z (!b)) : (∀ i, c (y, .inr i) = c (z, .inr i)) ↔ z = μ y :=
  ⟨fun t => (h.uniq y a.1 z ⟨a.1, a'.1, t⟩).resolve_left (by rintro rfl; simpa using a.2.symm.trans a'.2),
    by rintro rfl; exact (h.aux_sym_8561 y a.1).2.2⟩
lemma aux_decl_130 {y b} (a : aux_decl_309 c y b) : μ (μ y) = y :=
  ((h.aux_iff_lem_1002 _ (h.aux_lem_8787 a) (by simpa)).1 fun j => ((h.aux_iff_lem_1002 _ a (h.aux_lem_8787 a)).2 rfl j).symm).symm
lemma aux_lem_451 (b) : #{y | aux_decl_309 c y b} ≤ #{y | aux_decl_309 c y !b} :=
  card_le_card_of_injOn μ (fun y a => by simpa using h.aux_lem_8787 (b := b) (by simpa using a)) fun y a z a' e => by
    rw [← h.aux_decl_130 (y := y) (b := b) (by simpa using a), e, h.aux_decl_130 (b := b) (by simpa using a')]
lemma aux_eq_lem_5106 : #{y | aux_sym_98 g D c true y} = #{y | aux_sym_98 g D c false y} := by
  have a : #{y | aux_decl_381 g D c y} = #{y | aux_decl_309 c y false} := card_bij (fun y _ => aux_sym_3947 g D c y)
    (by simpa using fun y => aux_lem_31447) (by simpa using fun y h z => aux_eq_lem_9243 h) (by simpa using fun y => aux_eq_lem_2645)
  have b := card_filter_add_card_filter_not (s := {y | aux_decl_381 g D c y}) (aux_decl_309 c · true)
  have b' := card_filter_add_card_filter_not (s := {y | aux_decl_309 c y true}) (aux_decl_381 g D c)
  have := h.aux_lem_451 true; have := h.aux_lem_451 false
  simp only [filter_filter, aux_iff_lem_1700, aux_iff_lem_1087, and_comm (a := aux_decl_381 g D c _) (b := aux_decl_309 c _ true), Bool.not_true,
    Bool.not_false] at *
  omega
lemma aux_sym_3750 {Q : ℕ} (hg : ∀ A B : Finset J, card J < Q * #A → card J < Q * #B → ∃ r < D, ∃ a ∈ A, g r a ∈ B) :
    Q * #{y | aux_sym_98 g D c true y} ≤ card J := by
  refine le_of_not_gt fun H => ?_
  obtain ⟨i, hi, x, a, b⟩ := hg _ _ H (h.aux_eq_lem_5106 ▸ H)
  have a : aux_decl_295 .. := (mem_filter.1 a).2
  have b := (mem_filter.1 b).2
  simp only [aux_decl_295, aux_sym_192, Fin.val_last, ite_true] at a
  refine (aux_lem_25476 _ _ hi a.2.1).2.1 ⟨a.1, b.1, aux_lem_25476 _ _ hi.le (by_contra fun f => ?_)⟩
  obtain ⟨s, f⟩ := aux_exists_lem_127 le_rfl f
  exact f.elim (fun f => aux_lem_29075 f.1 b.1) fun f => b.2 ⟨s, f.2⟩
lemma aux_le_lem_2845 (ν : Bool → J → Fin n → F) :
    2 * wt (aux_sym_135 g D e₄ e₅ c ν · none) ≤ wt (fun j => c (j, .inl true)) + 2 * #{y | aux_sym_98 g D c true y} := by
  have a : wt (aux_sym_135 g D e₄ e₅ c ν · none) ≤ _ := (card_le_card fun y h => mem_union.2
    ((aux_sym_9302.1 (mem_filter.1 h).2).imp (fun t => mem_filter.2 ⟨mem_univ y, t⟩)
      fun t => mem_filter.2 ⟨mem_univ y, t⟩)).trans (card_union_le {y | aux_decl_309 c y true} {y | aux_sym_98 g D c true y})
  have b : #{y | aux_decl_309 c y true} + #{y | aux_decl_309 c y false} ≤ wt fun j => c (j, .inl true) := by
    rw [← card_union_of_disjoint (disjoint_filter.2 fun y _ a b => aux_lem_29075 b a)]
    exact card_le_card fun y h => by
      simp only [mem_union, mem_filter, mem_univ, true_and] at h ⊢; exact h.elim (·.1) (·.1)
  have := h.aux_lem_451 true
  simp only [Bool.not_true] at this
  omega

def auxDef_1627 (g : ℕ → Equiv.Perm J) (D : ℕ) (c : J × (Bool ⊕ AuxStruct224) → F) (μ : J → J) (y z : J) : Prop :=
  aux_decl_381 g D c y ∧ z = μ (aux_sym_3947 g D c y) ∨ ¬ aux_decl_381 g D c y ∧ ¬ aux_decl_309 c z true ∧ aux_sym_332 (aux_sym_98 g D c false) y = aux_sym_332 (aux_sym_98 g D c true) z
lemma iff_of_card_lem_8 (hk : card J < 2 ^ n) {y z} (a : aux_decl_309 c y true ∨ aux_decl_381 g D c y) (b : aux_decl_309 c z true ∨ aux_decl_381 g D c z) :
    (∀ i, aux_sym_135 g D e₄ e₅ c (aux_sym_1009 g D c n) y (some (false, i)) = aux_sym_135 g D e₄ e₅ c (aux_sym_1009 g D c n) z (some (true, i))) ↔
      auxDef_1627 g D c μ y z := by
  have v : ∀ S j, aux_sym_8261 (aux_sym_7789 n (aux_sym_332 S j)) = aux_sym_332 (J := J) S j := fun S j => aux_sym_845 ((card_le_univ _).trans_lt hk)
  simp only [auxDef_1627, aux_sym_135, Option.elim, Fin.forall_fin_succ (n := t), Fin.cases_zero, Fin.cases_succ, aux_eq_lem_4881, aux_eq_lem_16370,
    aux_iff_lem_1700, aux_iff_lem_1087]
  have := fun k : aux_decl_381 g D c y => h.aux_lem_8787 (aux_lem_31447 k)
  have := fun k : aux_decl_381 g D c y => h.aux_iff_lem_1002 z (aux_lem_31447 k)
  by_cases p : aux_decl_381 g D c y <;> by_cases p' : aux_decl_309 c z true <;> simp only [p, p', or_false, false_or] at a b <;>
    simp [p, p', a, b, aux_decl_35, aux_lem_10008, aux_sym_1009, ← funext_iff (β := fun _ : Fin n => F), ← aux_injective_lem_145.eq_iff, v] <;> grind

theorem aux_decl_290 (hk : card J < 2 ^ n) : ∃ π : Equiv.Perm J, AuxNs5963 (aux_sym_135 g D e₄ e₅ c (aux_sym_1009 g D c n)) π ∧ ∀ v : J → F,
    (∀ a b, auxDef_73 (fun j k => c (j, k)) a b → v a = v b) ↔ ∀ y, aux_decl_142 g D c v false y = aux_decl_142 g D c v true (π y) := by
  choose! π p1 p2 using fun y (a : aux_decl_309 c y true ∨ aux_decl_381 g D c y) =>
    show ∃ z, (aux_decl_309 c z true ∨ aux_decl_381 g D c z) ∧ auxDef_1627 g D c μ y z from by
      by_cases p : aux_decl_381 g D c y
      · exact ⟨_, .inl (h.aux_lem_8787 (aux_lem_31447 p)), .inl ⟨p, rfl⟩⟩
      · obtain ⟨z, b, e⟩ := aux_eq_lem_9502 (S := aux_sym_98 g D c true)
          ((aux_lt_lem_1161 ((aux_iff_lem_1087 y).2 ⟨by tauto, p⟩)).trans_eq h.aux_eq_lem_5106.symm)
        exact ⟨z, .inr ((aux_iff_lem_1700 z).1 b).1, .inr ⟨p, ((aux_iff_lem_1700 z).1 b).2, e.symm⟩⟩
  have t1 := fun y (k : aux_decl_381 g D c y) => h.aux_lem_8787 (aux_lem_31447 k)
  have aux_sym_9222 := fun y (k : aux_decl_381 g D c y) => h.aux_decl_130 (aux_lem_31447 k)
  obtain ⟨π', hπ⟩ : ∃ π' : Equiv.Perm J, ∀ y, π' y = if aux_decl_309 c y true ∨ aux_decl_381 g D c y then π y else y :=
    ⟨.ofBijective (fun y => if aux_decl_309 c y true ∨ aux_decl_381 g D c y then π y else y)
      (Finite.injective_iff_bijective.1 fun y z h => by
        have := p1 y; have := p1 z; have := p2 y; have := p2 z
        have := aux_eq_lem_9243 (g := g) (D := D) (c := c) (y := y) (z := z)
        have := aux_iff_lem_1087 (g := g) (D := D) (c := c) y; have := aux_iff_lem_1087 (g := g) (D := D) (c := c) z
        have := aux_sym_9222 y; have := aux_sym_9222 z; have := aux_sym_2180 (S := aux_sym_98 g D c false) (i := y) (j := z)
        have := t1 y; have := t1 z
        unfold auxDef_1627 at *; grind), fun _ => rfl⟩
  refine ⟨π', ⟨fun y k => by rw [hπ, if_neg (mt (aux_iff_lem_1527 e₄ e₅ _ y).2 k)], fun y z a b => ?_⟩, fun v => ?_⟩
  · rw [aux_iff_lem_1527] at a b
    have := p1 y a; have := p2 y a; have := aux_sym_2180 (S := aux_sym_98 g D c true) (i := z) (j := π y)
    have := aux_iff_lem_1700 (g := g) (D := D) (c := c) z; have := aux_iff_lem_1700 (g := g) (D := D) (c := c) (π y)
    rw [h.iff_of_card_lem_8 e₄ e₅ hk a b, hπ, if_pos a]; unfold auxDef_1627 at *; grind
  simp only [aux_eq_lem_4881, aux_eq_lem_16370, hπ]
  refine ⟨fun H y => ?_, fun H y z t => ?_⟩
  · have := p2 y; have := t1 y; have := fun k : aux_decl_381 g D c y => H _ _ (h.aux_sym_8561 _ (aux_lem_31447 k).1)
    unfold auxDef_1627 at *; grind
  have k : ∀ y, aux_decl_309 c y false → v y = v (μ y) := fun y t => by
    obtain ⟨y, t', rfl⟩ := aux_eq_lem_2645 (g := g) (D := D) t
    have := p2 y; have := t1 y t'; have := H y
    unfold auxDef_1627 at *; grind
  rcases h.uniq y t.1 z t with rfl | rfl
  · rfl
  by_cases b : c (y, .inl false) = 1
  · rw [k _ (h.aux_lem_8787 (b := true) ⟨t.1, by simp [b]⟩), h.aux_decl_130 (b := true) ⟨t.1, by simp [b]⟩]
  · exact k y ⟨t.1, by simp [b]⟩
end AuxNs3984

end
end aux_sym_4249.AuxNs385.AuxNs228
