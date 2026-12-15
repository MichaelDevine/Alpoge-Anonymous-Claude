module

public import Proofs.TensorLiouville.LiouvilleMeasureExtractiExtProdEq446

@[expose] public section

open Finset Filter Topology
noncomputable section
namespace PlacedTensorLiouville.LiouvilleMeasureExtraction.CoreArithmeticNs726
variable {B A A' : Type} [Fintype B] [DecidableEq B] [Fintype A] [DecidableEq A] [Fintype A'] [DecidableEq A']
  {R : Set EuclideanPlaneR2} {G : ℝ} {F : Flat} {ψ : TensorLiouvilleExtNs R B G}

theorem abs_eq_zero_lem_252 (F : Flat) (y : A → EuclideanPlaneR2) : F.g y = integralDef_36 (Set.range y) := by
  rw [← convex_measure_eq_lem_5086]
  rcases isEmpty_or_nonempty A with hA | hA
  · rw [LogPlacedTensorCost.g, F.matrix_linear_prop_lem_2592 _ _ fun u => hA.elim u, zero_div, Subsingleton.elim y fun _ => 0, convex_measure_eq_zero_lem_996]
  · exact F.convex_measure_eq_lem_3028 y

theorem core_arithmetic_le_lem_5852 (ψ : TensorLiouvilleExtNs R B G) (b : B) {pos : A → R} {pos' : A' → R} (h : Set.range pos ⊆ Set.range pos') :
    ψ.I b pos ≤ ψ.I b pos' := by
  choose f hf using fun a => h ⟨a, rfl⟩
  have := ψ.tensor_liouville_le_lem_266 b pos' f
  rwa [show pos' ∘ f = pos from funext hf] at this

section
variable (hG : 0 < G) (h : ψ.SchemesCurvesNs66 F.toLogPlacedTensorCost Subtype.val id)
include hG h

private theorem core_arithmetic_le_lem_4524 [Nonempty A] (b : B) (pos : A → R) (q : R) {pos' : A' → R}
    (hp : Set.range pos' ⊆ insert q (Set.range pos)) :
    ψ.I b pos' ≤ ψ.I b pos +
      (integralDef_36 (Subtype.val '' insert q (Set.range pos)) - integralDef_36 (Subtype.val '' Set.range pos)) := by
  have ht := ψ.tensor_liouville_le_lem_28 hG (F := F.toLogPlacedTensorCost.tensorLiouvilleDef_10 Subtype.val) (fun T y => h T y) b pos q
  have hr : Set.range (fun o : Option A => o.elim q pos) = insert q (Set.range pos) := by
    ext p
    simp [Option.exists, eq_comm]
  rw [LogPlacedTensorCost.tensor_liouville_eq_lem_168, LogPlacedTensorCost.tensor_liouville_eq_lem_168, abs_eq_zero_lem_252, abs_eq_zero_lem_252, Set.range_comp, Set.range_comp, hr] at ht
  exact (core_arithmetic_le_lem_5852 ψ b (hp.trans hr.ge)).trans ht

private theorem CoreArithmeticStruct460 [Nonempty A'] (b : B) (pos' : A' → R) (Z : Finset R) :
    ∀ (A : Type) [Fintype A] [DecidableEq A] (pos : A → R), Set.range pos ⊆ Set.range pos' ∪ Z →
      ψ.I b pos ≤ ψ.I b pos' + (integralDef_36 (Subtype.val '' (Set.range pos' ∪ Z)) - integralDef_36 (Subtype.val '' Set.range pos')) := by
  classical
  induction Z using Finset.induction_on with
  | empty =>
    intro A _ _ pos hp
    simpa using core_arithmetic_le_lem_5852 ψ b (by simpa using hp)
  | insert q Z _ ih =>
    intro A _ _ pos hp
    let h_step_hyp_53390 : A' ⊕ Z → R := Sum.elim pos' Subtype.val
    have hr : Set.range h_step_hyp_53390 = Set.range pos' ∪ Z := by
      rw [Set.Sum.elim_range, Subtype.range_val]
    rw [coe_insert, Set.union_insert] at hp ⊢
    have h1 := core_arithmetic_le_lem_4524 hG h b h_step_hyp_53390 q (hr ▸ hp)
    have h2 := ih _ h_step_hyp_53390 hr.le
    rw [hr] at h1
    linarith

theorem core_arithmetic_le_lem_3802 [Nonempty A'] (b : B) {K : Set EuclideanPlaneR2} (hK : Bornology.IsBounded K) (pos : A → R)
    (hp : ∀ a, (pos a : EuclideanPlaneR2) ∈ K) (pos' : A' → R) (hp' : ∀ a, (pos' a : EuclideanPlaneR2) ∈ K) :
    ψ.I b pos ≤ integralDef_36 K + (ψ.I b pos' - integralDef_36 (Set.range (Subtype.val ∘ pos'))) := by
  classical
  have h1 := CoreArithmeticStruct460 hG h b pos' (univ.image pos) A pos (by simp)
  have h2 : integralDef_36 (Subtype.val '' (Set.range pos' ∪ (univ.image pos : Finset R))) ≤ integralDef_36 K := by
    refine abs_le_lem_514 ?_ hK
    rintro _ ⟨p, ⟨a, rfl⟩ | hp₀, rfl⟩
    · exact hp' a
    · obtain ⟨a, -, rfl⟩ := mem_image.1 hp₀
      exact hp a
  rw [Set.range_comp]
  linarith

theorem card_le_lem_1020 (b : B) (pos pos' : A → R) {δ : ℝ} (hd : ∀ a, dist (pos a : EuclideanPlaneR2) (pos' a) ≤ δ) :
    ψ.I b pos ≤ ψ.I b pos' + Fintype.card A * δ := by
  have hm := ψ.sum_le_lem_890 hG (F := F.toLogPlacedTensorCost.tensorLiouvilleDef_10 Subtype.val) (fun T y => h T y) b pos' pos
  refine hm.trans (add_le_add le_rfl ?_)
  rw [← nsmul_eq_mul, ← card_univ]
  refine sum_le_card_nsmul _ _ _ fun a _ => ?_
  rw [LogPlacedTensorCost.tensor_liouville_eq_lem_166, F.prop_fld_1792, dist_comm]
  exact hd a
end

end PlacedTensorLiouville.LiouvilleMeasureExtraction.CoreArithmeticNs726
