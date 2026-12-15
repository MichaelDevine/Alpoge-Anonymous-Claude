module

public import Proofs.CoreArithmetic.CoreArithmeticUnitPart16

@[expose] public section

open Filter Topology
open scoped ENNReal
noncomputable section
namespace PlacedTensorLiouville
universe u

namespace CoreArithmeticNs3730
variable {R : Type} [CommRing R] (M : CoreArithmeticNs3730.{u} R) {ι : Type} [Fintype ι]

theorem core_arithmetic_le_lem_1324 (A A' B B' : M.toCoreArithmeticNs170.Sub ι) : M.rel (A ⊔ B) (A' ⊔ B') ≤ M.rel A A' + M.rel B B' := by
  refine (M.convex_measure_le_lem_2974 _ (A' ⊔ B) _).trans (add_le_add (M.convex_measure_le_lem_2880 _ _ _) ?_)
  rw [sup_comm A' B, sup_comm A' B']
  exact M.convex_measure_le_lem_2880 _ _ _

theorem core_arithmetic_le_lem_6790 (A A' B B' : M.toCoreArithmeticNs170.Sub ι) : M.rel (A ⊓ B) (A' ⊓ B') ≤ M.rel A A' + M.rel B B' := by
  refine (M.convex_measure_le_lem_2974 _ (A' ⊓ B) _).trans (add_le_add (M.convex_measure_le_lem_3536 _ _ _) ?_)
  rw [inf_comm A' B, inf_comm A' B']
  exact M.convex_measure_le_lem_3536 _ _ _

theorem core_arithmetic_le_lem_42 {A A' B B' : M.toCoreArithmeticNs170.Sub ι} (hA : A ≤ A') (hB : B' ≤ B) : M.rel A B ≤ M.rel A' B' :=
  (M.convex_measure_le_lem_2076 hA B).trans (M.convex_measure_le_lem_3936 A' hB)

theorem core_arithmetic_le_lem_5668 {P P' Q X : M.toCoreArithmeticNs170.Sub ι} (hX : X ≤ P ⊔ Q) (hP : P' ≤ P) :
    M.rel X P' ≤ M.rel P P' + M.rel ((X ⊔ P') ⊓ Q) P' := by
  have IsConvexMeasureExistsPred82 : X ⊔ P' ≤ P ⊔ Q := sup_le hX (hP.trans le_sup_left)
  refine (M.convex_measure_le_lem_2076 le_sup_left P').trans
    ((M.convex_measure_le_lem_2974 (X ⊔ P') ((X ⊔ P') ⊓ (P' ⊔ Q)) P').trans (add_le_add ?_ ?_))
  · rw [M.prop_fld_2318]
    exact (M.convex_measure_le_lem_2076 IsConvexMeasureExistsPred82 _).trans (M.convex_measure_le_lem_2880 _ _ _)
  · rw [inf_comm, sup_inf_assoc_of_le Q le_sup_right, M.core_arithmetic_eq_lem_5254, inf_comm]

theorem core_arithmetic_exists_lem_830 {P : ℝ → M.toCoreArithmeticNs170.Sub ι} (hP : Antitone P) {s t : ℝ} (hst : s < t)
    (hfin : M.rel (P s) (P t) ≠ ∞) {ε : ℝ≥0∞} (hε : 0 < ε) :
    ∃ u v, s ≤ u ∧ u < v ∧ v ≤ t ∧ M.rel (P u) (P v) ≤ ε := by
  by_contra! hcon
  set p : ℕ → ℝ := fun n => t - (t - s) / (n + 1) with hp
  have hmono : StrictMono p := strictMono_nat_of_lt_succ fun n => by
    simp only [hp]
    gcongr
    linarith
  have hp0 : p 0 = s := by simp [hp]
  have hs : ∀ n, s ≤ p n := fun n => hp0 ▸ hmono.monotone n.zero_le
  have ht : ∀ n, p n ≤ t := fun n => sub_le_self _ (div_nonneg (by linarith) (by positivity))
  have hsum : ∀ n : ℕ, n * ε ≤ M.rel (P s) (P (p n)) := fun n => by
    induction n with
    | zero => simp
    | succ n ih =>
      have hn := hmono n.lt_succ_self
      rw [M.rel_add (hP hn.le) (hP (hs n)), Nat.cast_succ, add_mul, one_mul]
      exact add_le_add ih (hcon _ _ (hs n) hn (ht _)).le
  obtain ⟨n, hn⟩ := ENNReal.exists_nat_mul_gt hε.ne' hfin
  exact hn.not_ge ((hsum n).trans (M.convex_measure_le_lem_3936 _ (hP (ht n))))

def MatrixLinearExpansionNs {α : Type} (l : Filter α) (A B : α → M.toCoreArithmeticNs170.Sub ι) : Prop :=
  Tendsto (fun x => M.rel (A x) (B x)) l (𝓝 0)

namespace MatrixLinearExpansionNs
variable {M} {α : Type} {l : Filter α} {A A' B B' C : α → M.toCoreArithmeticNs170.Sub ι}

theorem core_arithmetic_prop_of_tendsto_lem_26 {f : α → ℝ≥0∞} (hf : Tendsto f l (𝓝 0)) (h : ∀ᶠ x in l, M.rel (A x) (B x) ≤ f x) :
    M.MatrixLinearExpansionNs l A B :=
  tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds hf (.of_forall fun _ => zero_le) h

theorem core_arithmetic_le_lem_78 (h : ∀ᶠ x in l, A x ≤ B x) : M.MatrixLinearExpansionNs l A B :=
  core_arithmetic_prop_of_tendsto_lem_26 tendsto_const_nhds (h.mono fun _ hx => (M.convex_measure_eq_zero_lem_766 hx).le)

theorem trans (h : M.MatrixLinearExpansionNs l A B) (h' : M.MatrixLinearExpansionNs l B C) : M.MatrixLinearExpansionNs l A C :=
  core_arithmetic_prop_of_tendsto_lem_26 (by simpa using Tendsto.add h h') (.of_forall fun _ => M.convex_measure_le_lem_2974 _ _ _)

theorem mono (h : M.MatrixLinearExpansionNs l A' B') (hA : ∀ᶠ x in l, A x ≤ A' x) (hB : ∀ᶠ x in l, B' x ≤ B x) : M.MatrixLinearExpansionNs l A B :=
  ((core_arithmetic_le_lem_78 hA).trans h).trans (core_arithmetic_le_lem_78 hB)

theorem abs_eq_lem_14 (h : M.MatrixLinearExpansionNs l A A') (h' : M.MatrixLinearExpansionNs l B B') : M.MatrixLinearExpansionNs l (fun x => A x ⊔ B x) fun x => A' x ⊔ B' x :=
  core_arithmetic_prop_of_tendsto_lem_26 (by simpa using Tendsto.add h h') (.of_forall fun _ => M.core_arithmetic_le_lem_1324 _ _ _ _)

theorem convex_measure_prop_lem_8 (h : M.MatrixLinearExpansionNs l A A') (h' : M.MatrixLinearExpansionNs l B B') : M.MatrixLinearExpansionNs l (fun x => A x ⊓ B x) fun x => A' x ⊓ B' x :=
  core_arithmetic_prop_of_tendsto_lem_26 (by simpa using Tendsto.add h h') (.of_forall fun _ => M.core_arithmetic_le_lem_6790 _ _ _ _)

theorem matrix_card_le_lem_2 (h : M.MatrixLinearExpansionNs l A C) (h' : M.MatrixLinearExpansionNs l B C) : M.MatrixLinearExpansionNs l (fun x => A x ⊔ B x) C := by
  simpa only [sup_idem] using h.abs_eq_lem_14 h'

theorem core_arithmetic_mem_lem_20 (h : M.MatrixLinearExpansionNs l A B) (h' : M.MatrixLinearExpansionNs l A C) : M.MatrixLinearExpansionNs l A fun x => B x ⊓ C x := by
  simpa only [inf_idem] using h.convex_measure_prop_lem_8 h'

theorem core_arithmetic_eq_lem_14746 {J : Type*} {s : Finset J} {F : J → α → M.toCoreArithmeticNs170.Sub ι} (h : ∀ j ∈ s, M.MatrixLinearExpansionNs l (F j) C) :
    M.MatrixLinearExpansionNs l (fun x => s.sup fun j => F j x) C := by
  classical
  induction s using Finset.induction_on with
  | empty => exact core_arithmetic_le_lem_78 (.of_forall fun _ => bot_le)
  | insert j s _ ih =>
    simpa only [Finset.sup_insert] using
      (h j (Finset.mem_insert_self j s)).matrix_card_le_lem_2 (ih fun k hk => h k (Finset.mem_insert_of_mem hk))

theorem core_arithmetic_eq_lem_6416 {J : Type*} {s : Finset J} {F : J → α → M.toCoreArithmeticNs170.Sub ι} (h : ∀ j ∈ s, M.MatrixLinearExpansionNs l A (F j)) :
    M.MatrixLinearExpansionNs l A fun x => s.inf fun j => F j x := by
  classical
  induction s using Finset.induction_on with
  | empty => exact core_arithmetic_le_lem_78 (.of_forall fun _ => le_top)
  | insert j s _ ih =>
    simpa only [Finset.inf_insert] using
      (h j (Finset.mem_insert_self j s)).core_arithmetic_mem_lem_20 (ih fun k hk => h k (Finset.mem_insert_of_mem hk))

theorem core_arithmetic_eq_zero_lem_190 [l.NeBot] {X Y : M.toCoreArithmeticNs170.Sub ι} (h : M.MatrixLinearExpansionNs l (fun _ => X) fun _ => Y) : M.rel X Y = 0 :=
  tendsto_nhds_unique tendsto_const_nhds h
end MatrixLinearExpansionNs
end CoreArithmeticNs3730

namespace CoreArithmeticNs3872
variable {R : Type} [CommRing R] (M : CoreArithmeticNs3872.{u} R) {ι : Type} [Fintype ι] {A B : M.toCoreArithmeticNs170.Sub ι}

theorem core_arithmetic_le_lem_1474 (h : ∀ ε > (0 : ℝ≥0∞), M.rel A B ≤ ε) : A ≤ B :=
  M.strict (le_zero_iff.1 (le_of_forall_gt_imp_ge_of_dense h))

theorem core_arithmetic_le_lem_884 {α : Type} {l : Filter α} [l.NeBot] (h : M.toCoreArithmeticNs3730.MatrixLinearExpansionNs l (fun _ => A) fun _ => B) : A ≤ B :=
  M.strict h.core_arithmetic_eq_zero_lem_190
end CoreArithmeticNs3872

end PlacedTensorLiouville
