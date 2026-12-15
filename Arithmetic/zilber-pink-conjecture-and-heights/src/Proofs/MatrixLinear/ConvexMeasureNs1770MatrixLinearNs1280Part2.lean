module

public import Proofs.CoreArithmetic.CoreArithmeticUnitPart34
import Proofs.MatrixLinear.MatrixLinearSystemNs4FramePart2
import Proofs.MatrixLinear.MatrixLinearSystemNs4SystemMatrixLinearIffPart2

@[expose] public section

open Filter Topology MeasureTheory ProbabilityTheory
open scoped NNReal BigOperators
noncomputable section
namespace PlacedTensorLiouville.MatrixLinearNs1650.ConvexMeasureNs1770
open ConvexMeasureNs826 CoreArithmeticNs170

variable {K : Type} [Field K] {M : ConvexMeasureNs826.{0} K}

structure MatrixLinearNs1280 (M : ConvexMeasureNs826.{0} K) (ι : Type) where
  π : ι →₀ M.toCoreArithmeticNs170.matrixLinearDef_1282
  idem : ∀ i, π i * π i = π i
  matrix_linear_eq_zero_lem_1342 : ∀ i i', i ≠ i' → π i * π i' = 0
  total : π.sum (fun _ f => f) = 1

namespace MatrixLinearNs1280
variable {ι : Type} (G : MatrixLinearNs1280 M ι)
open Classical in
def card_abs_prod_le_lem (s : Set ι) : M.toCoreArithmeticNs170.matrixLinearDef_1282 := G.π.sum fun i f => if i ∈ s then f else 0
def core_arithmetic_prop_lem_12 (s : Set ι) : M.Sub Unit := Sub.matrixLinearDef_58 (G.card_abs_prod_le_lem s) ⊤
def MatrixLinearNs130 (S : M.Sub Unit) : Prop := ∀ i, S.matrixLinearDef_58 (G.π i) ≤ S

open Classical in
private theorem supp_sum_mem_lem (s : Set ι) : G.card_abs_prod_le_lem s = ∑ i ∈ G.π.support, if i ∈ s then G.π i else 0 := rfl
open Classical in
private theorem supp_mem_lem_88 (s : Set ι) (i : ι) : G.card_abs_prod_le_lem s * G.π i = if i ∈ s then G.π i else 0 := by
  rw [supp_sum_mem_lem, Finset.sum_mul]
  by_cases hi : i ∈ G.π.support
  · rw [Finset.sum_eq_single i (fun j _ hj => by simp [G.matrix_linear_eq_zero_lem_1342 j i hj]) (absurd hi)]
    simp [G.idem]
  · simp [Finsupp.notMem_support_iff.1 hi]
theorem supp_eq_lem_60 (i : ι) : G.card_abs_prod_le_lem {i} = G.π i := by
  classical
  simp [MatrixLinearNs1280.card_abs_prod_le_lem, Finsupp.sum, eq_comm]
theorem matrix_linear_lt_lem_34 (s s' : Set ι) : G.card_abs_prod_le_lem s * G.card_abs_prod_le_lem s' = G.card_abs_prod_le_lem (s ∩ s') := by
  classical
  rw [supp_sum_mem_lem G s', Finset.mul_sum, supp_sum_mem_lem G (s ∩ s')]
  refine Finset.sum_congr rfl fun j _ => ?_
  rw [mul_ite, mul_zero, supp_mem_lem_88]
  split_ifs <;> simp_all
theorem disjoint_eq_lem_24 : G.card_abs_prod_le_lem Set.univ = 1 := by
  simpa [card_abs_prod_le_lem] using G.total
theorem matrix_linear_lt_of_disjoint_lem {s s' : Set ι} (h : Disjoint s s') : G.card_abs_prod_le_lem (s ∪ s') = G.card_abs_prod_le_lem s + G.card_abs_prod_le_lem s' := by
  classical
  simp only [supp_sum_mem_lem, ← Finset.sum_add_distrib]
  refine Finset.sum_congr rfl fun i _ => ?_
  by_cases hs : i ∈ s <;> simp [hs, Set.disjoint_left.1 h]
private theorem matrix_linear_iff_lem_554 (s s' : Set ι) (w : M.toCoreArithmeticNs170.W) :
    (G.card_abs_prod_le_lem s).1 ((G.card_abs_prod_le_lem s').1 w) = (G.card_abs_prod_le_lem (s ∩ s')).1 w := by
  rw [← G.matrix_linear_lt_lem_34]; rfl
private theorem convex_measure_iff_lem_6 {s : Set ι} {x : Unit → M.toCoreArithmeticNs170.W} :
    x ∈ (G.core_arithmetic_prop_lem_12 s).1 ↔ (G.card_abs_prod_le_lem s).1 (x ()) = x () := by
  refine ⟨?_, fun h => ⟨x, trivial, funext fun _ => h⟩⟩
  rintro ⟨y, -, rfl⟩
  exact (G.matrix_linear_iff_lem_554 s s _).trans (by rw [Set.inter_self]; rfl)
private theorem matrix_linear_le_lem_2380 {s : Set ι} {A S : M.Sub Unit} (h : ∀ i ∈ s, A.matrixLinearDef_58 (G.π i) ≤ S) :
    A.matrixLinearDef_58 (G.card_abs_prod_le_lem s) ≤ S := by
  classical
  rw [supp_sum_mem_lem]
  refine Finset.sum_induction _ (fun f => A.matrixLinearDef_58 f ≤ S)
    (fun f g hf hg => (Sub.submodule_matrix_le_lem_6 f g A).trans (sup_le hf hg))
    (by simp [Sub.matrix_linear_le_lem_1668]) fun i _ => ?_
  split_ifs <;> simp_all [Sub.matrix_linear_le_lem_1668]
private theorem matrix_linear_le_lem_22 (i : ι) : G.core_arithmetic_prop_lem_12 {i} = Sub.matrixLinearDef_58 (G.π i) ⊤ := by
  rw [core_arithmetic_prop_lem_12, G.supp_eq_lem_60]
private theorem matrix_linear_le_lem_2460 (s : Set ι) (f : M.toCoreArithmeticNs170.matrixLinearDef_1282) (A : M.Sub Unit) :
    A.matrixLinearDef_58 (G.card_abs_prod_le_lem s * f) ≤ G.core_arithmetic_prop_lem_12 s := by
  exact (Sub.matrix_linear_eq_lem_2128 _ _ _).trans_le ((Sub.submodule_eq_lem_330 _).monotone_l le_top)
theorem matrix_linear_eq_zero_lem_30 {s s' : Set ι} (h : ∀ i ∈ s, G.π i ≠ 0 → i ∈ s') : G.core_arithmetic_prop_lem_12 s ≤ G.core_arithmetic_prop_lem_12 s' := by
  refine G.matrix_linear_le_lem_2380 fun i hi => ?_
  by_cases h0 : G.π i = 0
  · simp [h0, Sub.matrix_linear_le_lem_1668]
  · simpa [G.supp_mem_lem_88, h i hi h0] using G.matrix_linear_le_lem_2460 s' (G.π i) ⊤
theorem matrix_linear_eq_lem_8198 : G.core_arithmetic_prop_lem_12 Set.univ = ⊤ := by
  rw [core_arithmetic_prop_lem_12, disjoint_eq_lem_24, Sub.matrix_linear_eq_lem_11784]
theorem matrix_linear_eq_lem_134 : G.core_arithmetic_prop_lem_12 ∅ = ⊥ := by
  simp [core_arithmetic_prop_lem_12, card_abs_prod_le_lem, Finsupp.sum, Sub.matrix_linear_le_lem_1668]
theorem matrix_linear_le_lem_44 (s s' : Set ι) : G.core_arithmetic_prop_lem_12 (s ∩ s') = G.core_arithmetic_prop_lem_12 s ⊓ G.core_arithmetic_prop_lem_12 s' := by
  refine le_antisymm (le_inf (G.matrix_linear_eq_zero_lem_30 fun i hi _ => hi.1) (G.matrix_linear_eq_zero_lem_30 fun i hi _ => hi.2))
    fun x ⟨h₁, h₂⟩ => G.convex_measure_iff_lem_6.2 ?_
  rw [← G.matrix_linear_iff_lem_554, G.convex_measure_iff_lem_6.1 h₂, G.convex_measure_iff_lem_6.1 h₁]
theorem combinatorics_graph_le_lem_32 {s : Set ι} {S : M.Sub Unit} (h : ∀ i ∈ s, G.core_arithmetic_prop_lem_12 {i} ≤ S) : G.core_arithmetic_prop_lem_12 s ≤ S := by
  exact G.matrix_linear_le_lem_2380 fun i hi => (G.matrix_linear_le_lem_22 i).symm.trans_le (h i hi)
theorem matrix_linear_le_lem_1798 {s : Set ι} {S : M.Sub Unit} {f : M.toCoreArithmeticNs170.matrixLinearDef_1282}
    (h : ∀ i ∈ s, (G.core_arithmetic_prop_lem_12 {i}).matrixLinearDef_58 f ≤ S) :
    (G.core_arithmetic_prop_lem_12 s).matrixLinearDef_58 f ≤ S := by
  exact (Sub.submodule_eq_lem_330 f).l_le (G.combinatorics_graph_le_lem_32 fun i hi => (Sub.submodule_eq_lem_330 f).le_u (h i hi))
theorem matrix_linear_le_lem_1646 {f : M.toCoreArithmeticNs170.matrixLinearDef_1282} {φ : ι → ι}
    (h : ∀ i, f * G.π i = G.π (φ i) * f * G.π i)
    (s : Set ι) : (G.core_arithmetic_prop_lem_12 s).matrixLinearDef_58 f ≤ G.core_arithmetic_prop_lem_12 (φ '' s) := by
  refine G.matrix_linear_le_lem_1798 fun i hi => ?_
  rw [G.matrix_linear_le_lem_22, ← Sub.matrix_linear_eq_lem_2128, h, ← G.supp_eq_lem_60 (φ i), mul_assoc]
  exact (G.matrix_linear_le_lem_2460 _ _ _).trans (G.matrix_linear_eq_zero_lem_30 fun j hj _ => ⟨i, hi, hj.symm⟩)
theorem convex_measure_eq_lem_4630 {f : M.toCoreArithmeticNs170.matrixLinearDef_1282} {φ : ι → ι} (h : ∀ i, f * G.π i = G.π (φ i) * f) :
    G.MatrixLinearNs130 (Sub.IsMatrixLinearIffPred130 f ⊥) := by
  refine fun i => (Sub.submodule_eq_lem_330 f).le_u ?_
  rw [← Sub.matrix_linear_eq_lem_2128, h, Sub.matrix_linear_eq_lem_2128, le_bot_iff.1 ((Sub.submodule_eq_lem_330 f).l_u_le ⊥)]
  exact (Sub.submodule_eq_lem_330 _).l_bot.le
private theorem MatrixLinearNs130.matrix_linear_eq_of_disjoint_lem_6 {G : MatrixLinearNs1280 M ι} {S : M.Sub Unit} (h : G.MatrixLinearNs130 S) {s s' : Set ι}
    (hs : Disjoint s s') : S ⊓ G.core_arithmetic_prop_lem_12 (s ∪ s') = S ⊓ G.core_arithmetic_prop_lem_12 s ⊔ S ⊓ G.core_arithmetic_prop_lem_12 s' := by
  refine le_antisymm (fun x ⟨hS, hu⟩ => ?_)
    (sup_le (inf_le_inf_left _ (G.matrix_linear_eq_zero_lem_30 fun i hi _ => .inl hi))
    (inf_le_inf_left _ (G.matrix_linear_eq_zero_lem_30 fun i hi _ => .inr hi)))
  have part t : (fun _ => (G.card_abs_prod_le_lem t).1 (x ())) ∈ (S ⊓ G.core_arithmetic_prop_lem_12 t).1 :=
    ⟨G.matrix_linear_le_lem_2380 (fun i _ => h i) ⟨x, hS, rfl⟩, (Sub.submodule_eq_lem_330 _).monotone_l le_top ⟨x, hS, rfl⟩⟩
  convert Submodule.add_mem_sup (part s) (part s') using 1
  exact funext fun _ => (G.convex_measure_iff_lem_6.1 hu).symm.trans (congrArg (fun f => f.1 (x ())) (G.matrix_linear_lt_of_disjoint_lem hs))
private theorem MatrixLinearNs130.matrix_linear_eq_of_disjoint_lem_8 {G : MatrixLinearNs1280 M ι} {S : M.Sub Unit} (h : G.MatrixLinearNs130 S) {s s' : Set ι}
    (hs : Disjoint s s') : matrixLinearDef_900 (S ⊓ G.core_arithmetic_prop_lem_12 (s ∪ s')) = matrixLinearDef_900 (S ⊓ G.core_arithmetic_prop_lem_12 s) + matrixLinearDef_900 (S ⊓ G.core_arithmetic_prop_lem_12 s') := by
  have e : G.core_arithmetic_prop_lem_12 s ⊓ G.core_arithmetic_prop_lem_12 s' = ⊥ := by rw [← G.matrix_linear_le_lem_44, hs.inter_eq, G.matrix_linear_eq_lem_134]
  rw [h.matrix_linear_eq_of_disjoint_lem_6 hs, ← convex_measure_eq_lem_6674,
    le_bot_iff.1 ((inf_le_inf inf_le_right inf_le_right).trans e.le), convex_measure_eq_zero_lem_754, add_zero]
theorem MatrixLinearNs130.sum_mem_of_disjoint_lem_2 {G : MatrixLinearNs1280 M ι} {S : M.Sub Unit} (h : G.MatrixLinearNs130 S) {κ : Type} (t : Finset κ)
    (s : κ → Set ι) (hs : (t : Set κ).PairwiseDisjoint s) :
    matrixLinearDef_900 (S ⊓ G.core_arithmetic_prop_lem_12 (⋃ k ∈ t, s k)) = ∑ k ∈ t, matrixLinearDef_900 (S ⊓ G.core_arithmetic_prop_lem_12 (s k)) := by
  classical
  induction t using Finset.induction_on with
  | empty => simp [G.matrix_linear_eq_lem_134, convex_measure_eq_zero_lem_754]
  | insert k t hk ih =>
    rw [Finset.sum_insert hk, Finset.set_biUnion_insert, h.matrix_linear_eq_of_disjoint_lem_8, ih (hs.subset (by simp))]
    exact Set.disjoint_iUnion₂_right.2 fun j hj => hs (by simp) (by simp [hj])
      fun e => hk (e ▸ hj)
end MatrixLinearNs1280

section h_step_hyp_9000
variable {ι : Type} [Fintype ι]
theorem submodule_abs_exists_lem_40 (b : Submodule K (ι → K)) (U : M.Sub Unit) : ∃ S : M.Sub ι,
    S.1 = Submodule.span K
      {x | ∃ v ∈ b, ∃ w : M.toCoreArithmeticNs170.W, (fun _ : Unit => w) ∈ U.1 ∧ x = fun i => v i • w} := by
  obtain ⟨t, s, h⟩ := MatrixLinearSystemNs4.finrank_matrix_exists_of_submodule_lem b
  exact ⟨_, h.submodule_eq_lem_150 U⟩
def convexMeasureDef_624 (b : Submodule K (ι → K)) (U : M.Sub Unit) : M.Sub ι := (submodule_abs_exists_lem_40 b U).choose
private theorem submodule_iff_lem_70 (b : Submodule K (ι → K)) (U : M.Sub Unit) :
    (convexMeasureDef_624 b U).1 = MatrixLinearSystemNs4.IsSubmoduleAbsSubmoduleExistsPred b U := by
  exact (submodule_abs_exists_lem_40 b U).choose_spec
theorem matrix_linear_iff_of_submodule_lem_38 {b : Submodule K (ι → K)} {U : M.Sub Unit} {S : M.Sub ι} :
    convexMeasureDef_624 b U ≤ S ↔ ∀ v ∈ b, U.suppSumDef v ≤ S := by
  show (convexMeasureDef_624 b U).1 ≤ S.1 ↔ _
  rw [submodule_iff_lem_70, Submodule.span_le]
  constructor
  · intro hS v core_arithmetic_eq_lem_15176 x hx
    obtain ⟨w, hw, rfl⟩ := Sub.matrix_linear_iff_lem_1240.1 hx
    exact hS ⟨v, core_arithmetic_eq_lem_15176, w, hw, rfl⟩
  · rintro hS _ ⟨v, core_arithmetic_eq_lem_15176, w, hw, rfl⟩
    exact hS v core_arithmetic_eq_lem_15176 (Sub.matrix_linear_iff_lem_1240.2 ⟨w, hw, rfl⟩)
theorem submodule_eq_lem_180 (b b' : Submodule K (ι → K)) (U : M.Sub Unit) :
    convexMeasureDef_624 (b ⊔ b') U = convexMeasureDef_624 b U ⊔ convexMeasureDef_624 b' U := by
  refine le_antisymm (matrix_linear_iff_of_submodule_lem_38.2 fun v core_arithmetic_eq_lem_15176 x hx => ?_)
    (sup_le (matrix_linear_iff_of_submodule_lem_38.2 fun v core_arithmetic_eq_lem_15176 => matrix_linear_iff_of_submodule_lem_38.1 le_rfl v (Submodule.mem_sup_left core_arithmetic_eq_lem_15176))
      (matrix_linear_iff_of_submodule_lem_38.2 fun v core_arithmetic_eq_lem_15176 => matrix_linear_iff_of_submodule_lem_38.1 le_rfl v (Submodule.mem_sup_right core_arithmetic_eq_lem_15176)))
  obtain ⟨c, hc, c', hc', rfl⟩ := Submodule.mem_sup.1 core_arithmetic_eq_lem_15176
  obtain ⟨w, hw, rfl⟩ := Sub.matrix_linear_iff_lem_1240.1 hx
  simp only [Pi.add_apply, add_smul]
  exact Submodule.add_mem_sup (matrix_linear_iff_of_submodule_lem_38.1 le_rfl c hc (Sub.matrix_linear_iff_lem_1240.2 ⟨w, hw, rfl⟩))
    (matrix_linear_iff_of_submodule_lem_38.1 le_rfl c' hc' (Sub.matrix_linear_iff_lem_1240.2 ⟨w, hw, rfl⟩))
theorem finrank_submodule_eq_lem_6 (b b' : Submodule K (ι → K)) (U : M.Sub Unit) :
    convexMeasureDef_624 (b ⊓ b') U = convexMeasureDef_624 b U ⊓ convexMeasureDef_624 b' U := by
  ext x
  simp [submodule_iff_lem_70, MatrixLinearSystemNs4.matrix_linear_mem_lem_2388, forall_and] <;> tauto
theorem finrank_eq_of_submodule_lem_26 (b : Submodule K (ι → K)) (U : M.Sub Unit) :
    matrixLinearDef_900 (convexMeasureDef_624 b U) = Module.finrank K b * matrixLinearDef_900 U := by
  obtain ⟨t, s, h⟩ := MatrixLinearSystemNs4.finrank_matrix_exists_of_submodule_lem b
  exact (congrArg matrixLinearDef_900 (Subtype.ext ((submodule_iff_lem_70 b U).trans (h.submodule_eq_lem_150 U).symm))).trans
    (h.matrix_linear_eq_lem_6102 U)
end h_step_hyp_9000

section MatrixLinearNs1734
variable {κ : Type} [Fintype κ] {A B : M.Sub κ}
theorem submodule_eq_of_matrix_lem_2 (hBA : B ≤ A) (t : Matrix κ κ M.toCoreArithmeticNs170.matrixLinearDef_1282) (hA : A.matrixMatrixDef_174 t ≤ A)
    (hB : B.matrixMatrixDef_174 t ≤ B) :
    ∃ g : (M.toCoreArithmeticNs3872.cont_measurable_norm_eq_lem A B hBA (core_arithmetic_ne_of_matrix_lem _ _)).toCoreArithmeticNs170.matrixLinearDef_1282, ∀ x : A.1,
      g.1 (Submodule.Quotient.mk x) = Submodule.Quotient.mk ⟨matrixSumMatrixDef_36 t x.1, hA ⟨x.1, x.2, rfl⟩⟩ := by
  exact MatrixLinearSystemNs4.submodule_eq_of_matrix_lem_2 hBA t hA hB
def matrixLinearDef_1238 (b a : M.Sub Unit) : Subalgebra K M.toCoreArithmeticNs170.matrixLinearDef_1282 where
  carrier := {f | a.matrixLinearDef_58 f ≤ a ∧ b.matrixLinearDef_58 f ≤ b}
  mul_mem' {f g} hf hg :=
    ⟨(Sub.matrix_linear_eq_lem_2128 f g a).trans_le (((Sub.submodule_eq_lem_330 f).monotone_l hg.1).trans hf.1),
    (Sub.matrix_linear_eq_lem_2128 f g b).trans_le (((Sub.submodule_eq_lem_330 f).monotone_l hg.2).trans hf.2)⟩
  add_mem' {f g} hf hg := ⟨(Sub.submodule_matrix_le_lem_6 f g a).trans (sup_le hf.1 hg.1),
    (Sub.submodule_matrix_le_lem_6 f g b).trans (sup_le hf.2 hg.2)⟩
  algebraMap_mem' r := by
    constructor <;> rintro _ ⟨x, hx, rfl⟩ <;> exact Submodule.smul_mem _ r hx
theorem matrix_linear_iff_lem_624 {b a : M.Sub Unit} (h : b ≤ a) :
    ∃ ψ : matrixLinearDef_1238 b a →ₐ[K] (M.sumDef_48 b a h).toCoreArithmeticNs170.matrixLinearDef_1282,
      (∀ f (S : M.Sub Unit), S ≤ a →
        (convexMeasureDef_906 h Unit S).matrixLinearDef_58 (ψ f) = convexMeasureDef_906 h Unit (S.matrixLinearDef_58 f.1)) ∧
    ∀ f, ψ f = 0 ↔ a.matrixLinearDef_58 f.1 ≤ b := by
  have ha (f : matrixLinearDef_1238 b a) : a.matrixLinearDef_58 f.1 ≤ a := f.2.1
  choose g hg using fun f : matrixLinearDef_1238 b a => MatrixLinearSystemNs4.matrix_exists_lem_200 h f.1 f.2.1 f.2.2
  have e := MatrixLinearSystemNs4.matrix_linear_eq_lem_5230 h (R := K)
  refine ⟨{
      toFun := g
      map_one' := (hg 1).convex_measure_mem_lem_14 (by simpa using e 1) (ha 1)
      map_mul' := fun f f' => (hg _).convex_measure_mem_lem_14 ((hg f).mul (hg f') f'.2.1) (ha _)
      map_zero' := (hg 0).convex_measure_mem_lem_14 (by simpa using e 0) (ha 0)
      map_add' := fun f f' => (hg _).convex_measure_mem_lem_14 ((hg f).add (hg f') f.2.1 f'.2.1) (ha _)
      commutes' := fun r => (hg _).convex_measure_mem_lem_14 (e r) (ha _) },
    fun f S hS => (hg f).matrix_linear_eq_lem_10026 f.2.1 hS, fun f => (hg f).matrix_linear_iff_lem_8 f.2.1⟩
end MatrixLinearNs1734

end PlacedTensorLiouville.MatrixLinearNs1650.ConvexMeasureNs1770
