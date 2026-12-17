module

public import Proofs.Finset.FinsetComap
public import Proofs.Measure.MeasureFilterLog

@[expose] public section

open scoped BigOperators
noncomputable section
namespace aux_sym_4249.AuxNs2160
open AuxNs2836

section Finite
variable {A B α β : Type*} [Fintype A] [Fintype B]

private theorem aux_lt_lem_964 {p : A → Prop} {a : A} (h : p a) : 0 < aux_sym_10343.aux_sym_297 p := by
  unfold aux_sym_10343.aux_sym_297
  refine div_pos (Nat.cast_pos.2 (Finset.card_pos.2 ⟨a, by simpa using h⟩)) ?_
  exact Nat.cast_pos.2 (Fintype.card_pos_iff.2 ⟨a⟩)

private theorem aux_lt_lem_1348 (f : A → α) (a : A) : 0 < aux_sym_10343.aux_sym_297 fun u => f u = f a := aux_lt_lem_964 (a := a) rfl

private theorem aux_eq_lem_12663 (p : A → Prop) (q : B → Prop) :
    aux_sym_10343.aux_sym_297 (fun z : A × B => p z.1 ∧ q z.2) = aux_sym_10343.aux_sym_297 p * aux_sym_10343.aux_sym_297 q := by
  classical
  unfold aux_sym_10343.aux_sym_297
  rw [div_mul_div_comm, Fintype.card_prod, ← Nat.cast_mul, ← Nat.cast_mul, ← Finset.card_product]
  congr 3
  ext z
  simp

theorem aux_eq_lem_311 [Nonempty A] [Nonempty B] (f : A → α) (g : B → β) :
    aux_sym_10343.H (fun z : A × B => (f z.1, g z.2)) = aux_sym_10343.H f + aux_sym_10343.H g := by
  have hA : (Fintype.card A : ℝ) ≠ 0 := Nat.cast_ne_zero.2 Fintype.card_ne_zero
  have hB : (Fintype.card B : ℝ) ≠ 0 := Nat.cast_ne_zero.2 Fintype.card_ne_zero
  have aux_sym_2202 : ∀ z : A × B, -Real.log (aux_sym_10343.aux_sym_297 fun z' : A × B => (f z'.1, g z'.2) = (f z.1, g z.2)) =
      -Real.log (aux_sym_10343.aux_sym_297 fun a => f a = f z.1) + -Real.log (aux_sym_10343.aux_sym_297 fun b => g b = g z.2) := fun z => by
    simp only [Prod.mk.injEq]
    rw [aux_eq_lem_12663 (fun a => f a = f z.1) fun b => g b = g z.2,
      Real.log_mul (aux_lt_lem_1348 f _).ne' (aux_lt_lem_1348 g _).ne', neg_add]
  rw [aux_sym_10343.log_card_eq_lem_16, aux_sym_10343.log_card_eq_lem_16 f, aux_sym_10343.log_card_eq_lem_16 g]
  simp only [aux_sym_2202, Finset.sum_add_distrib, Fintype.sum_prod_type, Finset.sum_const, Finset.card_univ, nsmul_eq_mul,
    Fintype.card_prod, Nat.cast_mul, ← Finset.mul_sum]
  field_simp

theorem aux_eq_lem_9211 {f : A → α} {g : A → β} (h : ∀ a a', f a = f a' → g a = g a') (e : aux_sym_10343.H f ≤ aux_sym_10343.H g)
    {a a' : A} (hg : g a = g a') : f a = f a' := by
  classical
  have hA : (0 : ℝ) < Fintype.card A := Nat.cast_pos.2 (Fintype.card_pos_iff.2 ⟨a⟩)
  have hsub : ∀ b, (Finset.univ.filter fun u => f u = f b) ⊆ Finset.univ.filter fun u => g u = g b :=
    fun b u hu => by simpa using h u b (by simpa using hu)
  have hpr : ∀ b, (aux_sym_10343.aux_sym_297 fun u => f u = f b) ≤ aux_sym_10343.aux_sym_297 fun u => g u = g b := fun b => by
    unfold aux_sym_10343.aux_sym_297
    refine div_le_div_of_nonneg_right (Nat.cast_le.2 ?_) hA.le
    convert Finset.card_le_card (hsub b)
  have hle : ∀ b ∈ Finset.univ, -Real.log (aux_sym_10343.aux_sym_297 fun u => g u = g b) ≤ -Real.log (aux_sym_10343.aux_sym_297 fun u => f u = f b) :=
    fun b _ => neg_le_neg (Real.log_le_log (aux_lt_lem_1348 f b) (hpr b))
  rw [aux_sym_10343.log_card_eq_lem_16, aux_sym_10343.log_card_eq_lem_16, div_le_div_iff_of_pos_right hA] at e
  have heq := (Finset.sum_eq_sum_iff_of_le hle).1 (le_antisymm (Finset.sum_le_sum hle) e) a' (Finset.mem_univ _)
  have hcard := Real.log_injOn_pos (aux_lt_lem_1348 g a') (aux_lt_lem_1348 f a') (neg_injective heq)
  unfold aux_sym_10343.aux_sym_297 at hcard
  rw [div_left_inj' hA.ne', Nat.cast_inj] at hcard
  have h_step_10179 := Finset.eq_of_subset_of_card_le (hsub a') (by convert hcard.le)
  have : a ∈ Finset.univ.filter fun u => f u = f a' := by rw [h_step_10179]; simpa using hg
  simpa using this

end Finite

set_option linter.unusedSectionVars false
variable {N : Type} [AuxClass N] [DecidableEq N] {I I' : Finset N} {Y Y' : aux_sym_384 N}

theorem aux_lem_32711 (I : Finset N) (ω : auxDef_77 N) : aux_sym_3124 I (aux_sym_383 I fun n => ω n) ω :=
  aux_iff_lem_2007.2 fun n hn => by simp [aux_sym_383, hn]

theorem of_finset_lem_19 (I : Finset N) (Y : aux_sym_384 N) :
    aux_sym_6188 I Y = aux_sym_10343.H fun a : (n : I) → Fin (AuxClass.size (n : N)) => Quotient.mk Y (aux_sym_383 I a) := by
  rw [aux_sym_6188, aux_sym_10343.log_card_eq_lem_16, Finset.expect_eq_sum_div_card, Finset.card_univ]
  congr 1
  refine Finset.sum_congr rfl fun a _ => ?_
  rw [Finset.nnratCast_dens, aux_sym_10343.aux_sym_297]
  congr 5
  ext b
  simp only [Finset.mem_filter, Finset.mem_univ, true_and, Quotient.eq]
  exact ⟨Y.symm', Y.symm'⟩

theorem le_of_finset_lem_111 (I : Finset N) (h : Y ≤ Y') : aux_sym_6188 I Y' ≤ aux_sym_6188 I Y := by
  rw [of_finset_lem_19, of_finset_lem_19]
  exact aux_sym_10343.aux_le_lem_4505 fun _ _ e => Quotient.sound (h (Quotient.exact e))

theorem eq_zero_of_finset_lem_53 (I : Finset N) : aux_sym_6188 I (⊤ : aux_sym_384 N) = 0 := by
  rw [aux_sym_6188]
  exact Finset.expect_eq_zero fun a _ => by simp

theorem aux_eq_lem_3685 (hY : Y.aux_sym_7508 I) (h : Y ≤ Y') (e : aux_sym_6188 I Y ≤ aux_sym_6188 I Y') : Y = Y' := by
  rw [of_finset_lem_19, of_finset_lem_19] at e
  refine le_antisymm h fun a b hab => ?_
  have ha := hY (aux_lem_32711 I a)
  have hb := hY (aux_lem_32711 I b)
  have key := aux_eq_lem_9211 (fun _ _ e => Quotient.sound (h (Quotient.exact e))) e
    (a := fun n => a n) (a' := fun n => b n) (Quotient.sound (Y'.trans (h ha) (Y'.trans hab (Y'.symm (h hb)))))
  exact Y.trans (Y.symm ha) (Y.trans (Quotient.exact key) hb)

theorem aux_eq_lem_1216 (hd : Disjoint I I') (hY : Y.aux_sym_7508 I) (hY' : Y'.aux_sym_7508 I') :
    aux_sym_6188 (I ∪ I') (Y ⊓ Y') = aux_sym_6188 I Y + aux_sym_6188 I' Y' := by
  let e := Equiv.piFinsetUnion (fun n : N => Fin (AuxClass.size n)) hd
  have left : ∀ z, Y (aux_sym_383 (I ∪ I') (e z)) (aux_sym_383 I z.1) := fun z => hY (aux_iff_lem_2007.2 fun n hn => by
    have hn' : n ∈ I ∪ I' := Finset.mem_union_left _ hn
    rw [aux_sym_383, aux_sym_383, dite_eq_left hn, dite_eq_left hn']
    exact Equiv.piFinsetUnion_left _ hd hn hn')
  have right : ∀ z, Y' (aux_sym_383 (I ∪ I') (e z)) (aux_sym_383 I' z.2) := fun z => hY' (aux_iff_lem_2007.2 fun n hn => by
    have hn' : n ∈ I ∪ I' := Finset.mem_union_right _ hn
    rw [aux_sym_383, aux_sym_383, dite_eq_left hn, dite_eq_left hn']
    exact Equiv.piFinsetUnion_right _ hd hn hn')
  rw [of_finset_lem_19, of_finset_lem_19, of_finset_lem_19, ← aux_eq_lem_311, ← aux_sym_10343.aux_eq_lem_4749 e]
  refine aux_sym_10343.aux_eq_lem_11571 fun z z' => ?_
  simp only [Prod.mk.injEq, Function.comp_apply, Quotient.eq]
  exact ⟨fun h => ⟨Y.trans (left z) (Y.trans h.1 (Y.symm (left z'))),
      Y'.trans (right z) (Y'.trans h.2 (Y'.symm (right z')))⟩,
    fun h => ⟨Y.trans (Y.symm (left z)) (Y.trans h.1 (left z')),
      Y'.trans (Y'.symm (right z)) (Y'.trans h.2 (right z'))⟩⟩

theorem aux_eq_lem_13047 (h : I ⊆ I') (hY : Y.aux_sym_7508 I) : aux_sym_6188 I' Y = aux_sym_6188 I Y := by
  have := aux_eq_lem_1216 (I' := I' \ I) (Y' := ⊤) Finset.disjoint_sdiff hY le_top
  rwa [Finset.union_sdiff_of_subset h, inf_top_eq, eq_zero_of_finset_lem_53, add_zero] at this

end aux_sym_4249.AuxNs2160
