module
public import Proofs.Finset.FinsetComap2
public import Proofs.Measure.MeasureFilterLog10

@[expose] public section

open scoped BigOperators
noncomputable section
namespace aux_sym_4249.AuxNs2160
open AuxNs2836

section Finite
variable {A B α β : Type*} [Fintype A] [Fintype B]

private theorem aux_lt_lem_1348 (f : A → α) (a : A) : 0 < aux_sym_10343.aux_sym_297 fun u => f u = f a := by
  unfold aux_sym_10343.aux_sym_297
  exact div_pos (Nat.cast_pos.2 (Finset.card_pos.2 ⟨a, by simp⟩))
    (Nat.cast_pos.2 (Fintype.card_pos_iff.2 ⟨a⟩))

private theorem aux_eq_lem_12663 (p : A → Prop) (q : B → Prop) :
    aux_sym_10343.aux_sym_297 (fun z : A × B => p z.1 ∧ q z.2) = aux_sym_10343.aux_sym_297 p * aux_sym_10343.aux_sym_297 q := by
  classical
  unfold aux_sym_10343.aux_sym_297
  rw [div_mul_div_comm, ← Nat.cast_mul, ← Nat.cast_mul, ← Fintype.card_prod,
    ← Finset.card_product]
  congr 3
  ext z
  simp

theorem aux_eq_lem_311 [Nonempty A] [Nonempty B] (f : A → α) (g : B → β) :
    aux_sym_10343.H (fun z : A × B => (f z.1, g z.2)) = aux_sym_10343.H f + aux_sym_10343.H g := by
  classical
  have h_step_37086 : aux_sym_10343.aux_sym_297 (fun _ : A => True) = 1 := by unfold aux_sym_10343.aux_sym_297; simp
  have h_step_25589 : aux_sym_10343.aux_sym_297 (fun _ : B => True) = 1 := by unfold aux_sym_10343.aux_sym_297; simp
  have h1 : ∀ a, aux_sym_10343.aux_sym_297 (fun z : A × B => f z.1 = a) = aux_sym_10343.aux_sym_297 (f · = a) := fun a => by
    simpa [h_step_25589] using aux_eq_lem_12663 (f · = a) fun _ : B => True
  have h2 : ∀ b, aux_sym_10343.aux_sym_297 (fun z : A × B => g z.2 = b) = aux_sym_10343.aux_sym_297 (g · = b) := fun b => by
    simpa [h_step_37086] using aux_eq_lem_12663 (fun _ : A => True) (g · = b)
  rw [aux_sym_10343.aux_eq_lem_12080 fun a b => by rw [aux_eq_lem_12663 (f · = a) (g · = b), h1, h2]]
  unfold aux_sym_10343.H
  simp only [h1, h2]
  congr 2 <;> ext <;> simp

theorem aux_eq_lem_9211 {f : A → α} {g : A → β} (h : ∀ a a', f a = f a' → g a = g a')
    (e : aux_sym_10343.H f ≤ aux_sym_10343.H g) {a a' : A} (hg : g a = g a') : f a = f a' := by
  classical
  have hl : ∀ u ∈ Finset.univ,
      -Real.log (aux_sym_10343.aux_sym_297 fun v => g v = g u) ≤ -Real.log (aux_sym_10343.aux_sym_297 fun v => f v = f u) :=
    fun u _ => neg_le_neg (Real.log_le_log (aux_lt_lem_1348 f u) (by
      unfold aux_sym_10343.aux_sym_297
      refine div_le_div_of_nonneg_right
        (Nat.cast_le.2 (Finset.card_le_card fun v aux_sym_6589 => ?_)) (by simp)
      simp only [Finset.mem_filter, Finset.mem_univ, true_and] at aux_sym_6589 ⊢
      exact h v u aux_sym_6589))
  have hc : (0 : ℝ) < Fintype.card A := Nat.cast_pos.2 (Fintype.card_pos_iff.2 ⟨a⟩)
  rw [aux_sym_10343.log_card_eq_lem_16, aux_sym_10343.log_card_eq_lem_16, div_le_div_iff_of_pos_right hc] at e
  have hp := (Finset.sum_eq_sum_iff_of_le hl).1 (le_antisymm (Finset.sum_le_sum hl) e) a (by simp)
  have hq := Real.log_injOn_pos (aux_lt_lem_1348 g a) (aux_lt_lem_1348 f a) (neg_inj.1 hp)
  unfold aux_sym_10343.aux_sym_297 at hq
  rw [div_left_inj' hc.ne', Nat.cast_inj] at hq
  have hs := Finset.eq_of_subset_of_card_le (fun v aux_sym_6589 => by
    simp only [Finset.mem_filter, Finset.mem_univ, true_and] at aux_sym_6589 ⊢
    exact h v a aux_sym_6589) hq.le
  rw [Finset.ext_iff] at hs
  simpa [eq_comm] using (hs a').2 (by simpa using hg.symm)

end Finite

set_option linter.unusedSectionVars false
variable {N : Type} [AuxClass N] [DecidableEq N] {I I' : Finset N} {Y Y' : aux_sym_384 N}

private theorem aux_sym_7477 {Z : aux_sym_384 N} {J : Finset N} (aux_sym_5944 : Z.aux_sym_7508 J) {x x' y y' : auxDef_77 N}
    (hx : aux_sym_3124 J x x') (hy : aux_sym_3124 J y y') : Z x y ↔ Z x' y' :=
  ⟨fun q => Z.trans' (Z.symm' (aux_sym_5944 hx)) (Z.trans' q (aux_sym_5944 hy)),
    fun q => Z.trans' (aux_sym_5944 hx) (Z.trans' q (Z.symm' (aux_sym_5944 hy)))⟩

theorem aux_lem_32711 (I : Finset N) (ω : auxDef_77 N) : aux_sym_3124 I (aux_sym_383 I fun n => ω n) ω :=
  funext fun n => by simp [aux_sym_383]

theorem of_finset_lem_19 (I : Finset N) (Y : aux_sym_384 N) :
    aux_sym_6188 I Y =
      aux_sym_10343.H fun a : (n : I) → Fin (AuxClass.size (n : N)) => Quotient.mk Y (aux_sym_383 I a) := by
  classical
  rw [aux_sym_10343.log_card_eq_lem_16, aux_sym_6188, Finset.expect_eq_sum_div_card, Finset.card_univ]
  congr 1
  refine Finset.sum_congr rfl fun a _ => ?_
  rw [Finset.dens, aux_sym_10343.aux_sym_297]
  push_cast
  congr 5
  ext b
  simp [Quotient.eq, Setoid.comm' Y]

theorem le_of_finset_lem_111 (I : Finset N) (h : Y ≤ Y') : aux_sym_6188 I Y' ≤ aux_sym_6188 I Y := by
  rw [of_finset_lem_19, of_finset_lem_19]
  exact aux_sym_10343.aux_le_lem_4505 fun a b e => Quotient.eq.2 (h (Quotient.eq.1 e))

theorem eq_zero_of_finset_lem_53 (I : Finset N) : aux_sym_6188 I (⊤ : aux_sym_384 N) = 0 := by
  simp [aux_sym_6188]

theorem aux_eq_lem_3685 (hY : Y.aux_sym_7508 I) (h : Y ≤ Y') (e : aux_sym_6188 I Y ≤ aux_sym_6188 I Y') : Y = Y' := by
  rw [of_finset_lem_19, of_finset_lem_19] at e
  refine Setoid.ext fun x y => ⟨fun q => h q, fun q => ?_⟩
  have hx := hY (aux_lem_32711 I x)
  have hy := hY (aux_lem_32711 I y)
  have k := aux_eq_lem_9211 (fun a b q => Quotient.eq.2 (h (Quotient.eq.1 q))) e
    (Quotient.eq.2 (Y'.trans' (h hx) (Y'.trans' q (Y'.symm' (h hy)))))
  exact Y.trans' (Y.symm' hx) (Y.trans' (Quotient.eq.1 k) hy)

theorem aux_eq_lem_1216 (hd : Disjoint I I') (hY : Y.aux_sym_7508 I) (hY' : Y'.aux_sym_7508 I') :
    aux_sym_6188 (I ∪ I') (Y ⊓ Y') = aux_sym_6188 I Y + aux_sym_6188 I' Y' := by
  let e := Equiv.piFinsetUnion (fun n : N => Fin (AuxClass.size n)) hd
  rw [of_finset_lem_19, of_finset_lem_19, of_finset_lem_19, ← aux_eq_lem_311,
    ← aux_sym_10343.aux_eq_lem_4749 e fun c => Quotient.mk (Y ⊓ Y') (aux_sym_383 (I ∪ I') c)]
  refine aux_sym_10343.aux_eq_lem_11571 fun z z' => ?_
  have l : ∀ z, aux_sym_3124 I (aux_sym_383 I z.1) (aux_sym_383 (I ∪ I') (e z)) := fun ⟨a, b⟩ =>
    funext fun n => by simp [e, aux_sym_383, Equiv.piFinsetUnion_left]
  have r : ∀ z, aux_sym_3124 I' (aux_sym_383 I' z.2) (aux_sym_383 (I ∪ I') (e z)) := fun ⟨a, b⟩ =>
    funext fun n => by simp [e, aux_sym_383, Equiv.piFinsetUnion_right]
  simp only [Function.comp_apply, Prod.mk.injEq, Quotient.eq]
  exact and_congr (aux_sym_7477 hY (l z) (l z')) (aux_sym_7477 hY' (r z) (r z'))

theorem aux_eq_lem_13047 (h : I ⊆ I') (hY : Y.aux_sym_7508 I) : aux_sym_6188 I' Y = aux_sym_6188 I Y := by
  have := aux_eq_lem_1216 Finset.disjoint_sdiff hY (le_top : aux_sym_3124 (I' \ I) ≤ ⊤)
  rwa [Finset.union_sdiff_of_subset h, inf_top_eq, eq_zero_of_finset_lem_53, add_zero] at this

end aux_sym_4249.AuxNs2160
