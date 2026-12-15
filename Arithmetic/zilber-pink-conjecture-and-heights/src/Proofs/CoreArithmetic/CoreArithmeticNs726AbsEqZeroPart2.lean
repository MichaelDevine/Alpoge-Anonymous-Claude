module

public import Proofs.TensorLiouville.LiouvilleMeasureExtractiExtProdEq446Part2

@[expose] public section

open Finset Filter Topology
noncomputable section
namespace PlacedTensorLiouville.LiouvilleMeasureExtraction.CoreArithmeticNs726
variable {B A A' : Type} [Fintype B] [DecidableEq B] [Fintype A] [DecidableEq A] [Fintype A']
  [DecidableEq A'] {R : Set EuclideanPlaneR2} {G : ℝ} {F : Flat} {ψ : TensorLiouvilleExtNs R B G}

theorem abs_eq_zero_lem_252 (F : Flat) (y : A → EuclideanPlaneR2) : F.g y = integralDef_36 (Set.range y) := by
  cases isEmpty_or_nonempty A
  · rw [LogPlacedTensorCost.g, F.matrix_linear_prop_lem_2592 _ y isEmptyElim, zero_div, ← convex_measure_eq_lem_5086,
      Subsingleton.elim y fun _ => 0, convex_measure_eq_zero_lem_996]
  · rw [F.convex_measure_eq_lem_3028, convex_measure_eq_lem_5086]

theorem core_arithmetic_le_lem_5852 (ψ : TensorLiouvilleExtNs R B G) (b : B) {pos : A → R} {pos' : A' → R}
    (h : Set.range pos ⊆ Set.range pos') :
    ψ.I b pos ≤ ψ.I b pos' := by
  obtain ⟨f, rfl⟩ := Set.range_subset_range_iff_exists_comp.1 h
  exact ψ.tensor_liouville_le_lem_266 b pos' f

section
variable (hG : 0 < G) (h : ψ.SchemesCurvesNs66 F.toLogPlacedTensorCost Subtype.val id)
include hG h

private theorem core_arithmetic_le_lem_4524 [Nonempty A] (b : B) (pos : A → R) (q : R) {pos' : A' → R}
    (hp : Set.range pos' ⊆ insert q (Set.range pos)) :
    ψ.I b pos' ≤ ψ.I b pos +
      (integralDef_36 (Subtype.val '' insert q (Set.range pos)) - integralDef_36 (Subtype.val '' Set.range pos)) := by
  have e : Set.range (fun o : Option A => o.elim q pos) = insert q (Set.range pos) :=
    Option.range_eq _
  have h1 := ψ.tensor_liouville_le_lem_28 hG (F := F.toLogPlacedTensorCost.tensorLiouvilleDef_10 Subtype.val) (fun T y => h T y) b pos q
  simp only [LogPlacedTensorCost.tensor_liouville_eq_lem_168, abs_eq_zero_lem_252, Set.range_comp, e] at h1
  linarith [core_arithmetic_le_lem_5852 ψ b (pos' := fun o : Option A => o.elim q pos) (e ▸ hp)]

private theorem CoreArithmeticStruct460 [Nonempty A'] (b : B) (pos' : A' → R) (Z : Finset R) :
    ∀ (A : Type) [Fintype A] [DecidableEq A] (pos : A → R), Set.range pos ⊆ Set.range pos' ∪ Z →
      ψ.I b pos ≤ ψ.I b pos' +
        (integralDef_36 (Subtype.val '' (Set.range pos' ∪ Z)) - integralDef_36 (Subtype.val '' Set.range pos')) := by
  classical
  induction Z using Finset.induction_on with
  | empty =>
    intro A _ _ pos hp
    simpa using core_arithmetic_le_lem_5852 ψ b (pos' := pos') (hp.trans (by simp))
  | insert q Z _ ih =>
    intro A _ _ pos hp
    rw [Finset.coe_insert, Set.union_insert] at hp ⊢
    have e0 : Set.range (Sum.elim pos' (Subtype.val : Z → R)) = Set.range pos' ∪ ↑Z := by
      simp [Set.Sum.elim_range]
    have h2 := core_arithmetic_le_lem_4524 hG h b (Sum.elim pos' (Subtype.val : Z → R)) q (pos' := pos) (e0 ▸ hp)
    rw [e0] at h2
    linarith [ih _ _ e0.le]

theorem core_arithmetic_le_lem_3802 [Nonempty A'] (b : B) {K : Set EuclideanPlaneR2} (hK : Bornology.IsBounded K)
    (pos : A → R) (hp : ∀ a, (pos a : EuclideanPlaneR2) ∈ K) (pos' : A' → R) (hp' : ∀ a, (pos' a : EuclideanPlaneR2) ∈ K) :
    ψ.I b pos ≤ integralDef_36 K + (ψ.I b pos' - integralDef_36 (Set.range (Subtype.val ∘ pos'))) := by
  classical
  have h2 : integralDef_36 (Subtype.val '' (Set.range pos' ∪ ↑(univ.image pos))) ≤ integralDef_36 K :=
    abs_le_lem_514 (Set.image_subset_iff.2 (Set.union_subset (Set.range_subset_iff.2 hp')
      fun x hx => by obtain ⟨a, -, rfl⟩ := Finset.mem_image.1 hx; exact hp a)) hK
  rw [Set.range_comp]
  linarith [CoreArithmeticStruct460 hG h b pos' (univ.image pos) A pos
    fun x hx => Or.inr (by simpa using hx)]

theorem card_le_lem_1020 (b : B) (pos pos' : A → R) {δ : ℝ}
    (hd : ∀ a, dist (pos a : EuclideanPlaneR2) (pos' a) ≤ δ) :
    ψ.I b pos ≤ ψ.I b pos' + Fintype.card A * δ := by
  have h1 := ψ.sum_le_lem_890 hG (F := F.toLogPlacedTensorCost.tensorLiouvilleDef_10 Subtype.val) (fun T y => h T y) b pos' pos
  simp [F.prop_fld_1792] at h1
  have h2 := Finset.sum_le_card_nsmul univ (fun a => dist (pos' a : EuclideanPlaneR2) (pos a)) δ
    fun a _ => by rw [dist_comm]; exact hd a
  simp at h2
  linarith
end

end PlacedTensorLiouville.LiouvilleMeasureExtraction.CoreArithmeticNs726
