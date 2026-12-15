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

theorem core_arithmetic_le_lem_1324 (A A' B B' : M.toCoreArithmeticNs170.Sub ι) :
    M.rel (A ⊔ B) (A' ⊔ B') ≤ M.rel A A' + M.rel B B' :=
  (M.convex_measure_le_lem_2974 _ (A' ⊔ B) _).trans <| add_le_add (M.convex_measure_le_lem_2880 A A' B) <| by
    simpa only [sup_comm A'] using M.convex_measure_le_lem_2880 B B' A'

theorem core_arithmetic_le_lem_6790 (A A' B B' : M.toCoreArithmeticNs170.Sub ι) :
    M.rel (A ⊓ B) (A' ⊓ B') ≤ M.rel A A' + M.rel B B' :=
  (M.convex_measure_le_lem_2974 _ (A' ⊓ B) _).trans <| add_le_add (M.convex_measure_le_lem_3536 A A' B) <| by
    simpa only [inf_comm A'] using M.convex_measure_le_lem_3536 B B' A'

theorem core_arithmetic_le_lem_42 {A A' B B' : M.toCoreArithmeticNs170.Sub ι} (hA : A ≤ A') (hB : B' ≤ B) : M.rel A B ≤ M.rel A' B' :=
  (M.convex_measure_le_lem_2076 hA B).trans (M.convex_measure_le_lem_3936 A' hB)

theorem core_arithmetic_le_lem_5668 {P P' Q X : M.toCoreArithmeticNs170.Sub ι} (hX : X ≤ P ⊔ Q) (hP : P' ≤ P) :
    M.rel X P' ≤ M.rel P P' + M.rel ((X ⊔ P') ⊓ Q) P' := by
  have h : X ⊓ ((X ⊔ P') ⊓ Q ⊔ P') = X ⊓ (P' ⊔ Q) := by
    rw [inf_sup_assoc_of_le _ le_sup_right, ← inf_assoc, inf_sup_self, sup_comm]
  rw [← M.matrix_linear_eq_lem_12718 ((X ⊔ P') ⊓ Q) P']
  exact (M.convex_measure_le_lem_2974 _ _ _).trans <| add_le_add ((M.matrix_linear_le_lem_34 h).trans_le <|
    (M.convex_measure_le_lem_2076 hX _).trans (M.convex_measure_le_lem_2880 P P' Q)) le_rfl

theorem core_arithmetic_exists_lem_830 {P : ℝ → M.toCoreArithmeticNs170.Sub ι} (hP : Antitone P) {s t : ℝ} (hst : s < t)
    (hfin : M.rel (P s) (P t) ≠ ∞) {ε : ℝ≥0∞} (hε : 0 < ε) :
    ∃ u v, s ≤ u ∧ u < v ∧ v ≤ t ∧ M.rel (P u) (P v) ≤ ε := by
  obtain ⟨n, hn⟩ := ENNReal.exists_nat_mul_gt hε.ne' hfin
  by_contra! hcon
  have core_arithmetic_le_lem_1142 : (0 : ℝ) < n := Nat.cast_pos.2 (Nat.pos_of_ne_zero (by rintro rfl; simp at hn))
  set d := (t - s) / n
  have hd : 0 < d := div_pos (sub_pos.2 hst) core_arithmetic_le_lem_1142
  have hnd : n * d = t - s := mul_div_cancel₀ _ core_arithmetic_le_lem_1142.ne'
  have key : ∀ k : ℕ, k ≤ n → k * ε ≤ M.rel (P s) (P (s + k * d)) := by
    intro k hk
    induction k with
    | zero => simp
    | succ k ih =>
      have h1 : ((k : ℝ) + 1) * d ≤ n * d := by gcongr; exact_mod_cast hk
      have h2 : s ≤ s + k * d := le_add_of_nonneg_right (by positivity)
      push_cast
      rw [M.rel_add (hP (by linarith)) (hP h2), add_mul, one_mul]
      exact add_le_add (ih (by omega)) (hcon _ _ h2 (by linarith) (by linarith)).le
  exact not_le.2 hn (by simpa [hnd] using key n le_rfl)

def MatrixLinearExpansionNs {α : Type} (l : Filter α) (A B : α → M.toCoreArithmeticNs170.Sub ι) : Prop :=
  Tendsto (fun x => M.rel (A x) (B x)) l (𝓝 0)

namespace MatrixLinearExpansionNs
variable {M} {α : Type} {l : Filter α} {A A' B B' C : α → M.toCoreArithmeticNs170.Sub ι}

theorem core_arithmetic_prop_of_tendsto_lem_26 {f : α → ℝ≥0∞} (hf : Tendsto f l (𝓝 0))
    (h : ∀ᶠ x in l, M.rel (A x) (B x) ≤ f x) : M.MatrixLinearExpansionNs l A B :=
  tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds hf
    (.of_forall fun _ => zero_le) h

theorem core_arithmetic_le_lem_78 (h : ∀ᶠ x in l, A x ≤ B x) : M.MatrixLinearExpansionNs l A B :=
  core_arithmetic_prop_of_tendsto_lem_26 tendsto_const_nhds (h.mono fun _ hx => (M.convex_measure_eq_zero_lem_766 hx).le)

theorem trans (h : M.MatrixLinearExpansionNs l A B) (h' : M.MatrixLinearExpansionNs l B C) : M.MatrixLinearExpansionNs l A C :=
  core_arithmetic_prop_of_tendsto_lem_26 (by simpa using h.add h') (.of_forall fun _ => M.convex_measure_le_lem_2974 _ _ _)

theorem mono (h : M.MatrixLinearExpansionNs l A' B') (hA : ∀ᶠ x in l, A x ≤ A' x) (hB : ∀ᶠ x in l, B' x ≤ B x) :
    M.MatrixLinearExpansionNs l A B :=
  core_arithmetic_prop_of_tendsto_lem_26 h ((hA.and hB).mono fun _ hx => M.core_arithmetic_le_lem_42 hx.1 hx.2)

theorem abs_eq_lem_14 (h : M.MatrixLinearExpansionNs l A A') (h' : M.MatrixLinearExpansionNs l B B') :
    M.MatrixLinearExpansionNs l (fun x => A x ⊔ B x) fun x => A' x ⊔ B' x :=
  core_arithmetic_prop_of_tendsto_lem_26 (by simpa using h.add h') (.of_forall fun _ => M.core_arithmetic_le_lem_1324 _ _ _ _)

theorem convex_measure_prop_lem_8 (h : M.MatrixLinearExpansionNs l A A') (h' : M.MatrixLinearExpansionNs l B B') :
    M.MatrixLinearExpansionNs l (fun x => A x ⊓ B x) fun x => A' x ⊓ B' x :=
  core_arithmetic_prop_of_tendsto_lem_26 (by simpa using h.add h') (.of_forall fun _ => M.core_arithmetic_le_lem_6790 _ _ _ _)

theorem matrix_card_le_lem_2 (h : M.MatrixLinearExpansionNs l A C) (h' : M.MatrixLinearExpansionNs l B C) : M.MatrixLinearExpansionNs l (fun x => A x ⊔ B x) C := by
  simpa only [sup_idem] using MatrixLinearExpansionNs.abs_eq_lem_14 h h'

theorem core_arithmetic_mem_lem_20 (h : M.MatrixLinearExpansionNs l A B) (h' : M.MatrixLinearExpansionNs l A C) : M.MatrixLinearExpansionNs l A fun x => B x ⊓ C x := by
  simpa only [inf_idem] using MatrixLinearExpansionNs.convex_measure_prop_lem_8 h h'

theorem core_arithmetic_eq_lem_14746 {J : Type*} {s : Finset J} {F : J → α → M.toCoreArithmeticNs170.Sub ι}
    (h : ∀ j ∈ s, M.MatrixLinearExpansionNs l (F j) C) : M.MatrixLinearExpansionNs l (fun x => s.sup fun j => F j x) C := by
  classical
  induction s using Finset.induction_on with
  | empty => exact core_arithmetic_le_lem_78 (.of_forall fun _ => by simp)
  | insert j s hj ih => simpa using (h j (by simp)).matrix_card_le_lem_2 (ih fun i hi => h i (by simp [hi]))

theorem core_arithmetic_eq_lem_6416 {J : Type*} {s : Finset J} {F : J → α → M.toCoreArithmeticNs170.Sub ι}
    (h : ∀ j ∈ s, M.MatrixLinearExpansionNs l A (F j)) : M.MatrixLinearExpansionNs l A fun x => s.inf fun j => F j x := by
  classical
  induction s using Finset.induction_on with
  | empty => exact core_arithmetic_le_lem_78 (.of_forall fun _ => by simp)
  | insert j s hj ih => simpa using (h j (by simp)).core_arithmetic_mem_lem_20 (ih fun i hi => h i (by simp [hi]))

theorem core_arithmetic_eq_zero_lem_190 [l.NeBot] {X Y : M.toCoreArithmeticNs170.Sub ι} (h : M.MatrixLinearExpansionNs l (fun _ => X) fun _ => Y) :
    M.rel X Y = 0 :=
  tendsto_const_nhds_iff.mp h
end MatrixLinearExpansionNs
end CoreArithmeticNs3730

namespace CoreArithmeticNs3872
variable {R : Type} [CommRing R] (M : CoreArithmeticNs3872.{u} R) {ι : Type} [Fintype ι] {A B : M.toCoreArithmeticNs170.Sub ι}

theorem core_arithmetic_le_lem_1474 (h : ∀ ε > (0 : ℝ≥0∞), M.rel A B ≤ ε) : A ≤ B :=
  M.strict (nonpos_iff_eq_zero.1 (le_of_forall_gt_imp_ge_of_dense h))

theorem core_arithmetic_le_lem_884 {α : Type} {l : Filter α} [l.NeBot]
    (h : M.toCoreArithmeticNs3730.MatrixLinearExpansionNs l (fun _ => A) fun _ => B) : A ≤ B :=
  M.strict (CoreArithmeticNs3730.MatrixLinearExpansionNs.core_arithmetic_eq_zero_lem_190 h)
end CoreArithmeticNs3872

end PlacedTensorLiouville
