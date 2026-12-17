module

public import Proofs.Finset.LogFinsetCardEq
import Proofs.Topology.TendstoNhdsFilterLe4

@[expose] public section

open Finset
noncomputable section
namespace aux_sym_4249.AuxNs65.AuxNs1256
variable {V : Type} [Fintype V] [DecidableEq V]

set_option linter.unusedSectionVars false

theorem aux_le_lem_4214 (φ : AuxNs2581 V) {X Y : V → Type} [∀ v, Fintype (X v)] [∀ v, Fintype (Y v)] {S : (∀ v, X v) → ℚ}
    {T : (∀ v, Y v) → ℚ} (f : ∀ v, X v → Y v) (p : ∀ v, X v → Prop)
    (h1 : ∀ x, (∀ v, p v (x v)) → S x = T fun v => f v (x v)) (h2 : ∀ x, ¬(∀ v, p v (x v)) → S x = 0) (h0 : S ≠ 0)
    {ws : ∀ v, X v → ℝ} {wt : ∀ v, Y v → ℝ} (hw : ∀ v a, ws v a ≤ wt v (f v a)) : φ.auxDef_2674 S ws ≤ φ.auxDef_2674 T wt := by
  have h : AuxNs5760 S (fun x => ∑ v, ws v (x v)) T fun z => ∑ v, wt v (z v) :=
    (AuxNs5760.aux_sym_169 _ _).aux_sym_254 f p h1 h2 fun _ _ => sum_le_sum fun _ _ => hw _ _
  refine φ.aux_le_lem_2066 h0 fun n τ hp => φ.le_of_sum_lem_5 (AuxNs5760.aux_decl_365 (fun _ a => a) ws ?_) hp
  simpa only [sum_comm (γ := Fin n)] using h.aux_sym_9569 n

structure AuxNs160 (V : Type) : Type 1 where
  U : Type
  X : Type
  [h_step_50507 : Fintype U]
  [h_step_24426 : Fintype X]
  c : U → ℚ
  l : U → V → X
  inj : Function.Injective l

attribute [instance] AuxNs160.h_step_50507 AuxNs160.h_step_24426

namespace AuxNs160
variable (N : AuxNs160 V)

def aux_sym_4751 (z : V → N.X) : ℚ := open Classical in ∑ u, if z = N.l u then N.c u else 0

theorem aux_eq_lem_10733 (u : N.U) : N.aux_sym_4751 (N.l u) = N.c u := by
  rw [aux_sym_4751, sum_eq_single u (fun u' _ h => ite_eq_right fun h' => h (N.inj h').symm) (by simp), ite_eq_left rfl]

variable {N} in
theorem aux_eq_lem_11553 {z : V → N.X} (h : N.aux_sym_4751 z ≠ 0) : ∃ u, z = N.l u := by
  obtain ⟨u, -, hu⟩ := exists_ne_zero_of_sum_ne_zero h
  exact ⟨u, aux_lem_22188 hu⟩

variable {N} in
theorem aux_ne_zero_lem_1179 (h : ∃ u, N.c u ≠ 0) : N.aux_sym_4751 ≠ 0 :=
  let ⟨u, hu⟩ := h
  Function.ne_iff.2 ⟨N.l u, N.aux_eq_lem_10733 u ▸ hu⟩

def val (φ : AuxNs2581 V) (o : V) (w : N.X → ℝ) : ℝ := φ.auxDef_2674 N.aux_sym_4751 fun v a => if v = o then w a else 0

variable {N} {N' : AuxNs160 V} (φ : AuxNs2581 V) (o : V)

private theorem sum_lem_50 {A : Type} (w : A → ℝ) (x : V → A) : ∑ v, (if v = o then w (x v) else 0) = w (x o) := by
  simp

theorem aux_le_lem_2833 (h0 : ∃ u, N.c u ≠ 0) {w w' : N.X → ℝ} {c : ℝ} (h : ∀ u, w (N.l u o) ≤ w' (N.l u o) + c) :
    N.val φ o w ≤ N.val φ o w' + c := by
  refine φ.le_of_sum_lem_33 (aux_ne_zero_lem_1179 h0) fun x hx => ?_
  obtain ⟨u, rfl⟩ := aux_eq_lem_11553 hx
  rw [sum_lem_50, sum_lem_50]
  exact h u

theorem aux_lem_351 (e : N'.U → N.U) (hc : ∀ u, N.c (e u) = N'.c u)
    (hl : ∀ u u' v, N.l (e u) v = N.l (e u') v → N'.l u v = N'.l u' v)
    (hk : ∀ u, (∀ v, ∃ u', N.l (e u') v = N.l u v) → u ∈ Set.range e) (h0 : ∃ u, N'.c u ≠ 0)
    {w' : N'.X → ℝ} {w : N.X → ℝ} (hw : ∀ u, w' (N'.l u o) ≤ w (N.l (e u) o)) : N'.val φ o w' ≤ N.val φ o w := by
  classical
  have he : Function.Injective e := fun u u' h => N'.inj (funext fun v => hl u u' v (by rw [h]))
  set A : V → N'.X → N.X → ℤ := fun v a b => if ∃ u, N'.l u v = a ∧ N.l (e u) v = b then 1 else 0 with hA
  have h_step_2030 (x : V → N'.X) (u : N.U) : (∀ v, A v (x v) (N.l u v) ≠ 0) ↔ ∃ u', e u' = u ∧ x = N'.l u' := by
    simp only [hA, ne_eq, ite_eq_right_iff, one_ne_zero, imp_false, not_not]
    refine ⟨fun h => ?_, ?_⟩
    · obtain ⟨u', rfl⟩ := hk u fun v => (h v).imp fun _ h' => h'.2
      refine ⟨u', rfl, funext fun v => ?_⟩
      obtain ⟨u'', h1, h2⟩ := h v
      exact h1.symm.trans (hl _ _ v h2)
    · rintro ⟨u', rfl, rfl⟩ v
      exact ⟨u', rfl, rfl⟩
  have aux_sym_8200 (x : V → N'.X) (u : N.U) :
      ∏ v, (A v (x v) (N.l u v) : ℚ) = if ∃ u', e u' = u ∧ x = N'.l u' then 1 else 0 := by
    split_ifs with h
    · exact prod_eq_one fun v _ => by
        have := (h_step_2030 x u).2 h v
        simp only [hA] at this ⊢
        rw [ite_eq_left (ite_ne_right_iff.1 this).1, Int.cast_one]
    · obtain ⟨v, aux_sym_6589⟩ := not_forall.1 (mt (h_step_2030 x u).1 h)
      exact prod_eq_zero (mem_univ v) (by rw [not_not.1 aux_sym_6589, Int.cast_zero])
  refine φ.le_of_sum_lem_2 A (fun x => ?_) (aux_ne_zero_lem_1179 h0) fun x z hz hx => ?_
  · have h1 : aux_decl_727 (fun v a b => (A v a b : ℚ)) N.aux_sym_4751 x = ∑ u, (∏ v, (A v (x v) (N.l u v) : ℚ)) * N.c u := by
      simp only [aux_decl_727, aux_sym_4751, mul_sum, mul_ite, mul_zero]
      rw [sum_comm]
      simp only [sum_ite_eq', mem_univ, ite_true]
    rw [h1, aux_sym_4751]
    refine Fintype.sum_of_injective e he _ _ (fun u hu => ?_) fun u => ?_
    · rw [aux_sym_8200, ite_eq_right (fun ⟨u', h, _⟩ => hu ⟨u', h⟩), zero_mul]
    · simp only [aux_sym_8200, he.eq_iff, exists_eq_left, hc, ite_mul, one_mul, zero_mul]
  · obtain ⟨u, rfl⟩ := aux_eq_lem_11553 hz
    obtain ⟨u', rfl, rfl⟩ := (h_step_2030 x u).1 hx
    rw [sum_lem_50, sum_lem_50]
    exact hw u'

theorem aux_lem_611 (e : N'.U → N.U) (hs : Function.Surjective e) (hc : ∀ u, N.c (e u) = N'.c u)
    (hl : ∀ u u' v, N.l (e u) v = N.l (e u') v ↔ N'.l u v = N'.l u' v) (h0 : ∃ u, N'.c u ≠ 0)
    {w' : N'.X → ℝ} {w : N.X → ℝ} (hw : ∀ u, w' (N'.l u o) = w (N.l (e u) o)) : N'.val φ o w' = N.val φ o w := by
  have he : Function.Injective e := fun u u' h => N'.inj (funext fun v => (hl u u' v).1 (by rw [h]))
  have hinv := Function.surjInv_eq hs
  refine le_antisymm (aux_lem_351 φ o e hc (fun u u' v => (hl u u' v).1) (fun u _ => hs u) h0 fun u => (hw u).le)
    (aux_lem_351 φ o (Function.surjInv hs) (fun u => by rw [← hc, hinv]) (fun u u' v h => ?_)
      (fun u _ => ⟨e u, he (hinv _)⟩) (h0.elim fun u hu => ⟨e u, hc u ▸ hu⟩) fun u => by rw [hw, hinv])
  simpa only [hinv] using (hl _ _ v).2 h

theorem aux_eq_lem_5199 (e : N'.U → N.U) (hs : ∀ u ∉ Set.range e, N.c u = 0) (hc : ∀ u, N.c (e u) = N'.c u)
    (hl : ∀ u u' v, N.l (e u) v = N.l (e u') v ↔ N'.l u v = N'.l u' v) (h0 : ∃ u, N'.c u ≠ 0)
    {w' : N'.X → ℝ} {w : N.X → ℝ} (hw : ∀ u, w' (N'.l u o) = w (N.l (e u) o)) : N'.val φ o w' = N.val φ o w := by
  have he : Function.Injective e := fun u u' h => N'.inj (funext fun v => (hl u u' v).1 (by rw [h]))
  let N₀ : AuxNs160 V := ⟨N'.U, N.X, N'.c, fun u => N.l (e u), N.inj.comp he⟩
  have h_step_5714 : N₀.aux_sym_4751 = N.aux_sym_4751 := funext fun z =>
    Fintype.sum_of_injective e he _ _ (fun u hu => by rw [hs u hu, ite_self]) fun u => by rw [hc]
  exact (aux_lem_611 (N := N₀) (N' := N') φ o (fun u => u) Function.surjective_id (fun _ => rfl) hl h0 hw).trans
    (congrArg (φ.auxDef_2674 · _) h_step_5714)

section cat
variable {M : Type} [Fintype M] [DecidableEq M] (N) (b : N.X → Bool) {o} {S : Finset V} (ho : o ∈ S) (m₀ : M)

include ho in
theorem aux_eq_lem_917 : Function.Injective fun (p : {p : N.U × M // b (N.l p.1 o) ∨ p.2 = m₀}) (v : V) =>
    (N.l p.1.1 v, if v ∈ S then p.1.2 else m₀) := fun p q h => by
  refine Subtype.ext (Prod.ext (N.inj (funext fun v => congrArg Prod.fst (congrFun h v))) ?_)
  simpa [ho] using congrArg Prod.snd (congrFun h o)

def cat : AuxNs160 V where
  U := {p : N.U × M // b (N.l p.1 o) ∨ p.2 = m₀}
  X := N.X × M
  c p := N.c p.1.1
  l p v := (N.l p.1.1 v, if v ∈ S then p.1.2 else m₀)
  inj := N.aux_eq_lem_917 b ho m₀

variable {N b} (hb : ∀ u v, b (N.l u v) = b (N.l u o))

private theorem aux_eq_lem_10430 (p : (N.cat b ho m₀).U) :
    aux_sym_10226 (fun _ => b) o S m₀ N.aux_sym_4751 ((N.cat b ho m₀).l p) = N.c p.1.1 := by
  obtain ⟨⟨u, m⟩, hp⟩ := p
  change N.aux_sym_4751 (N.l u) * (if b (N.l u o) then finset_aux S fun v => if v ∈ S then m else m₀
    else if ∀ v, (if v ∈ S then m else m₀) = m₀ then 1 else 0) = N.c u
  rw [aux_eq_lem_10733]
  split_ifs with h1 h2
  · rw [finset_aux, ite_eq_left fun u hu v aux_sym_6589 => by simp [hu, aux_sym_6589], mul_one]
  · exact mul_one _
  · obtain rfl : m = m₀ := hp.resolve_left h1
    simp at h2

include hb in
private theorem aux_eq_lem_2592 (x : V → N.X × M) (hx : ∀ v, v ∉ S → b (x v).1 → (x v).2 = m₀) :
    (N.cat b ho m₀).aux_sym_4751 x = aux_sym_10226 (fun _ => b) o S m₀ N.aux_sym_4751 x := by
  by_cases h : ∃ p, x = (N.cat b ho m₀).l p
  · obtain ⟨p, rfl⟩ := h
    rw [aux_eq_lem_10430, aux_eq_lem_10733]
    rfl
  have h1 : (N.cat b ho m₀).aux_sym_4751 x = 0 := by_contra fun h' => h (aux_eq_lem_11553 h')
  refine h1.trans (Eq.symm (by_contra fun aux_sym_8036 => h ?_))
  obtain ⟨h2, h3⟩ := mul_ne_zero_iff.1 aux_sym_8036
  obtain ⟨u, hu⟩ := aux_eq_lem_11553 h2
  have hu' (v : V) : (x v).1 = N.l u v := congrFun hu v
  by_cases hm : b (x o).1
  · rw [ite_eq_left hm] at h3
    refine ⟨⟨(u, (x o).2), .inl (hu' o ▸ hm)⟩, funext fun v => Prod.ext (hu' v) ?_⟩
    change _ = if v ∈ S then (x o).2 else m₀
    split_ifs with aux_sym_6589
    · exact aux_lem_22188 h3 v aux_sym_6589 o ho
    · exact hx v aux_sym_6589 (by rw [hu', hb, ← hu', hm])
  · rw [ite_eq_right hm] at h3
    exact ⟨⟨(u, m₀), .inr rfl⟩, funext fun v => Prod.ext (hu' v) ((aux_lem_22188 h3 v).trans (ite_self _).symm)⟩

include hb in
theorem log_card_lem_6 (h0 : ∃ u, N.c u ≠ 0) (w : N.X → ℝ) :
    (N.cat b ho m₀).val φ o (fun a => w a.1) =
      N.val φ o fun a => w a + if b a then φ.g S * Real.log (Fintype.card M) else 0 := by
  have hb' (x : V → N.X) (hx : N.aux_sym_4751 x ≠ 0) (v : V) : b (x v) = b (x o) := by
    obtain ⟨u, rfl⟩ := aux_eq_lem_11553 hx
    exact hb u v
  have h1 := log_card_eq_lem_6 (b := fun _ => b) (o := o) (S := S) (m₀ := m₀) φ (aux_ne_zero_lem_1179 h0) hb'
    fun v a => if v = o then w a else 0
  refine Eq.trans (le_antisymm ?_ ?_) (h1.trans ?_)
  · obtain ⟨u, hu⟩ := h0
    refine aux_le_lem_4214 φ (fun _ a => a) (fun v (a : N.X × M) => v ∉ S → b a.1 → a.2 = m₀)
      (fun x hx => aux_eq_lem_2592 ho m₀ hb x hx) (fun x hx => by_contra fun aux_sym_8036 => hx ?_)
      (aux_ne_zero_lem_1179 ⟨⟨(u, m₀), .inr rfl⟩, hu⟩) fun _ _ => le_rfl
    obtain ⟨p, rfl⟩ := aux_eq_lem_11553 aux_sym_8036
    exact fun v aux_sym_6589 _ => ite_eq_right aux_sym_6589
  · refine φ.aux_le_lem_5154 (fun v a => (a.1, if v ∉ S ∧ b a.1 then m₀ else a.2)) (fun x => ?_)
      (aux_ne_zero_lem_773 (aux_ne_zero_lem_1179 h0)) fun _ _ => le_rfl
    rw [aux_eq_lem_2592 ho m₀ hb _ fun v aux_sym_6589 hm => ite_eq_left ⟨aux_sym_6589, hm⟩]
    refine mul_eq_mul_left_iff.2 (or_iff_not_imp_right.2 fun aux_sym_8036 => ?_)
    have h2 := hb' _ aux_sym_8036
    by_cases hm : b (x o).1
    · rw [ite_eq_left hm, ite_eq_left hm]
      exact aux_lem_8135 (forall₂_congr fun u hu => forall₂_congr fun v aux_sym_6589 => by simp [hu, aux_sym_6589])
    · rw [ite_eq_right hm, ite_eq_right hm]
      exact aux_lem_8135 (forall_congr' fun v => by simp [h2 v, hm])
  · congr 1
    funext v a
    by_cases aux_sym_6589 : v = o <;> simp [aux_sym_6589]

end cat
end AuxNs160
end aux_sym_4249.AuxNs65.AuxNs1256
