module

public import Proofs.CoreArithmetic.CoreArithmeticUnitPart34
import Proofs.MatrixLinear.MatrixLinearSystemNs4Frame
import Proofs.MatrixLinear.MatrixLinearSystemNs4SystemMatrixLinearIff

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
  rw [supp_sum_mem_lem, Finset.sum_mul, Finset.sum_eq_single i]
  · rw [ite_mul, G.idem, zero_mul]
  · intro j _ hj
    rw [ite_mul, G.matrix_linear_eq_zero_lem_1342 j i hj, zero_mul, ite_self]
  · intro hi
    simp [Finsupp.notMem_support_iff.1 hi]
theorem supp_eq_lem_60 (i : ι) : G.card_abs_prod_le_lem {i} = G.π i := by
  rw [supp_sum_mem_lem, Finset.sum_eq_single i]
  · simp
  · exact fun j _ hj => by simp [hj]
  · exact fun hi => by simp [Finsupp.notMem_support_iff.1 hi]
theorem matrix_linear_lt_lem_34 (s s' : Set ι) : G.card_abs_prod_le_lem s * G.card_abs_prod_le_lem s' = G.card_abs_prod_le_lem (s ∩ s') := by
  rw [G.supp_sum_mem_lem s', supp_sum_mem_lem G (s ∩ s'), Finset.mul_sum]
  refine Finset.sum_congr rfl fun i _ => ?_
  by_cases h : i ∈ s <;> by_cases h' : i ∈ s' <;> simp [h, h', supp_mem_lem_88]
theorem disjoint_eq_lem_24 : G.card_abs_prod_le_lem Set.univ = 1 := by
  simpa [card_abs_prod_le_lem] using G.total
theorem matrix_linear_lt_of_disjoint_lem {s s' : Set ι} (h : Disjoint s s') : G.card_abs_prod_le_lem (s ∪ s') = G.card_abs_prod_le_lem s + G.card_abs_prod_le_lem s' := by
  rw [supp_sum_mem_lem, supp_sum_mem_lem, supp_sum_mem_lem, ← Finset.sum_add_distrib]
  refine Finset.sum_congr rfl fun i _ => ?_
  by_cases hi : i ∈ s
  · simp [hi, Set.disjoint_left.1 h hi]
  · by_cases hi' : i ∈ s' <;> simp [hi, hi']
private theorem matrix_linear_iff_lem_554 (s s' : Set ι) (w : M.toCoreArithmeticNs170.W) : (G.card_abs_prod_le_lem s).1 ((G.card_abs_prod_le_lem s').1 w) = (G.card_abs_prod_le_lem (s ∩ s')).1 w :=
  LinearMap.congr_fun (congrArg Subtype.val (G.matrix_linear_lt_lem_34 s s')) w
private theorem convex_measure_iff_lem_6 {s : Set ι} {x : Unit → M.toCoreArithmeticNs170.W} : x ∈ (G.core_arithmetic_prop_lem_12 s).1 ↔ (G.card_abs_prod_le_lem s).1 (x ()) = x () := by
  refine ⟨?_, fun h => ⟨x, trivial, funext fun _ => h⟩⟩
  rintro ⟨y, -, rfl⟩
  exact (G.matrix_linear_iff_lem_554 s s _).trans (by rw [Set.inter_self]; rfl)
private theorem matrix_linear_le_lem_2380 {s : Set ι} {A S : M.Sub Unit} (h : ∀ i ∈ s, A.matrixLinearDef_58 (G.π i) ≤ S) :
    A.matrixLinearDef_58 (G.card_abs_prod_le_lem s) ≤ S := by
  classical
  rw [supp_sum_mem_lem]
  refine Finset.sum_induction _ (fun f => A.matrixLinearDef_58 f ≤ S)
    (fun f g hf hg => (Sub.submodule_matrix_le_lem_6 f g A).trans (sup_le hf hg)) ((Sub.matrix_linear_le_lem_1668 A).trans_le bot_le)
    fun i _ => ?_
  split_ifs with hi
  · exact h i hi
  · exact (Sub.matrix_linear_le_lem_1668 A).trans_le bot_le
private theorem matrix_linear_le_lem_22 (i : ι) : G.core_arithmetic_prop_lem_12 {i} = Sub.matrixLinearDef_58 (G.π i) ⊤ := by rw [core_arithmetic_prop_lem_12, supp_eq_lem_60]
private theorem matrix_linear_le_lem_2460 (s : Set ι) (f : M.toCoreArithmeticNs170.matrixLinearDef_1282) (A : M.Sub Unit) :
    A.matrixLinearDef_58 (G.card_abs_prod_le_lem s * f) ≤ G.core_arithmetic_prop_lem_12 s := (Sub.matrix_linear_eq_lem_2128 _ _ A).trans_le ((Sub.submodule_eq_lem_330 _).monotone_l le_top)
theorem matrix_linear_eq_zero_lem_30 {s s' : Set ι} (h : ∀ i ∈ s, G.π i ≠ 0 → i ∈ s') : G.core_arithmetic_prop_lem_12 s ≤ G.core_arithmetic_prop_lem_12 s' := by
  refine G.matrix_linear_le_lem_2380 fun i hi => ?_
  by_cases h₀ : G.π i = 0
  · rw [h₀, Sub.matrix_linear_le_lem_1668]
    exact bot_le
  · have := G.matrix_linear_le_lem_2460 s' (G.π i) ⊤
    rwa [supp_mem_lem_88, ite_eq_left (h i hi h₀)] at this
theorem matrix_linear_eq_lem_8198 : G.core_arithmetic_prop_lem_12 Set.univ = ⊤ := by rw [core_arithmetic_prop_lem_12, disjoint_eq_lem_24, Sub.matrix_linear_eq_lem_11784]
theorem matrix_linear_eq_lem_134 : G.core_arithmetic_prop_lem_12 ∅ = ⊥ := bot_unique (G.matrix_linear_le_lem_2380 fun _ hi => hi.elim)
theorem matrix_linear_le_lem_44 (s s' : Set ι) : G.core_arithmetic_prop_lem_12 (s ∩ s') = G.core_arithmetic_prop_lem_12 s ⊓ G.core_arithmetic_prop_lem_12 s' := by
  refine le_antisymm (le_inf (G.matrix_linear_eq_zero_lem_30 fun _ hi _ => hi.1) (G.matrix_linear_eq_zero_lem_30 fun _ hi _ => hi.2)) fun x hx => ?_
  rw [convex_measure_iff_lem_6, ← matrix_linear_iff_lem_554, G.convex_measure_iff_lem_6.1 hx.2, G.convex_measure_iff_lem_6.1 hx.1]
theorem combinatorics_graph_le_lem_32 {s : Set ι} {S : M.Sub Unit} (h : ∀ i ∈ s, G.core_arithmetic_prop_lem_12 {i} ≤ S) : G.core_arithmetic_prop_lem_12 s ≤ S :=
  G.matrix_linear_le_lem_2380 fun i hi => G.matrix_linear_le_lem_22 i ▸ h i hi
theorem matrix_linear_le_lem_1798 {s : Set ι} {S : M.Sub Unit} {f : M.toCoreArithmeticNs170.matrixLinearDef_1282} (h : ∀ i ∈ s, (G.core_arithmetic_prop_lem_12 {i}).matrixLinearDef_58 f ≤ S) :
    (G.core_arithmetic_prop_lem_12 s).matrixLinearDef_58 f ≤ S :=
  (Sub.submodule_eq_lem_330 f _ _).2 (G.combinatorics_graph_le_lem_32 fun i hi => (Sub.submodule_eq_lem_330 f _ _).1 (h i hi))
theorem matrix_linear_le_lem_1646 {f : M.toCoreArithmeticNs170.matrixLinearDef_1282} {φ : ι → ι} (h : ∀ i, f * G.π i = G.π (φ i) * f * G.π i)
    (s : Set ι) : (G.core_arithmetic_prop_lem_12 s).matrixLinearDef_58 f ≤ G.core_arithmetic_prop_lem_12 (φ '' s) := by
  refine G.matrix_linear_le_lem_1798 fun i hi => ?_
  rw [matrix_linear_le_lem_22, ← Sub.matrix_linear_eq_lem_2128, h i, mul_assoc, ← G.supp_eq_lem_60 (φ i)]
  exact (G.matrix_linear_le_lem_2460 _ _ ⊤).trans (G.matrix_linear_eq_zero_lem_30 fun _ e _ => ⟨i, hi, e.symm⟩)
theorem convex_measure_eq_lem_4630 {f : M.toCoreArithmeticNs170.matrixLinearDef_1282} {φ : ι → ι} (h : ∀ i, f * G.π i = G.π (φ i) * f) :
    G.MatrixLinearNs130 (Sub.IsMatrixLinearIffPred130 f ⊥) := fun i => by
  rw [← Sub.submodule_eq_lem_330 f, ← Sub.matrix_linear_eq_lem_2128, h i, Sub.matrix_linear_eq_lem_2128]
  exact ((Sub.submodule_eq_lem_330 _).monotone_l ((Sub.submodule_eq_lem_330 f).l_u_le ⊥)).trans (Sub.submodule_eq_lem_330 _).l_bot.le
private theorem MatrixLinearNs130.matrix_linear_eq_of_disjoint_lem_6 {G : MatrixLinearNs1280 M ι} {S : M.Sub Unit} (h : G.MatrixLinearNs130 S) {s s' : Set ι}
    (hs : Disjoint s s') : S ⊓ G.core_arithmetic_prop_lem_12 (s ∪ s') = S ⊓ G.core_arithmetic_prop_lem_12 s ⊔ S ⊓ G.core_arithmetic_prop_lem_12 s' := by
  refine le_antisymm (fun x hx => ?_) (sup_le (inf_le_inf_left _ (G.matrix_linear_eq_zero_lem_30 fun _ hi _ => .inl hi))
    (inf_le_inf_left _ (G.matrix_linear_eq_zero_lem_30 fun _ hi _ => .inr hi)))
  have part : ∀ u, (fun k => (G.card_abs_prod_le_lem u).1 (x k)) ∈ (S ⊓ G.core_arithmetic_prop_lem_12 u).1 := fun u =>
    ⟨G.matrix_linear_le_lem_2380 (fun i _ => h i) ⟨x, hx.1, rfl⟩, x, trivial, rfl⟩
  have e := G.convex_measure_iff_lem_6.1 hx.2
  rw [G.matrix_linear_lt_of_disjoint_lem hs] at e
  exact Submodule.mem_sup.2 ⟨_, part s, _, part s', funext fun _ => e⟩
private theorem MatrixLinearNs130.matrix_linear_eq_of_disjoint_lem_8 {G : MatrixLinearNs1280 M ι} {S : M.Sub Unit} (h : G.MatrixLinearNs130 S) {s s' : Set ι}
    (hs : Disjoint s s') : matrixLinearDef_900 (S ⊓ G.core_arithmetic_prop_lem_12 (s ∪ s')) = matrixLinearDef_900 (S ⊓ G.core_arithmetic_prop_lem_12 s) + matrixLinearDef_900 (S ⊓ G.core_arithmetic_prop_lem_12 s') := by
  rw [← convex_measure_eq_lem_6674, ← h.matrix_linear_eq_of_disjoint_lem_6 hs, ← inf_inf_distrib_left, ← matrix_linear_le_lem_44, hs.inter_eq, matrix_linear_eq_lem_134, inf_bot_eq,
    convex_measure_eq_zero_lem_754, add_zero]
theorem MatrixLinearNs130.sum_mem_of_disjoint_lem_2 {G : MatrixLinearNs1280 M ι} {S : M.Sub Unit} (h : G.MatrixLinearNs130 S) {κ : Type} (t : Finset κ) (s : κ → Set ι)
    (hs : (t : Set κ).PairwiseDisjoint s) : matrixLinearDef_900 (S ⊓ G.core_arithmetic_prop_lem_12 (⋃ k ∈ t, s k)) = ∑ k ∈ t, matrixLinearDef_900 (S ⊓ G.core_arithmetic_prop_lem_12 (s k)) := by
  classical
  induction t using Finset.induction_on with
  | empty => simp [matrix_linear_eq_lem_134, convex_measure_eq_zero_lem_754]
  | insert k t hk ih =>
    have lin_indep_submodule_disjoint_exists_lem : Disjoint (s k) (⋃ j ∈ t, s j) := Set.disjoint_iUnion₂_right.2 fun j hj =>
      hs (by simp) (by simp [hj]) (ne_of_mem_of_not_mem hj hk).symm
    rw [Finset.set_biUnion_insert, h.matrix_linear_eq_of_disjoint_lem_8 lin_indep_submodule_disjoint_exists_lem, Finset.sum_insert hk, ih (hs.subset (by simp))]
end MatrixLinearNs1280

section h_step_hyp_9000
variable {ι : Type} [Fintype ι]
theorem submodule_abs_exists_lem_40 (b : Submodule K (ι → K)) (U : M.Sub Unit) : ∃ S : M.Sub ι,
    S.1 = Submodule.span K {x | ∃ v ∈ b, ∃ w : M.toCoreArithmeticNs170.W, (fun _ : Unit => w) ∈ U.1 ∧ x = fun i => v i • w} :=
  let ⟨_, _, h⟩ := MatrixLinearSystemNs4.finrank_matrix_exists_of_submodule_lem b
  ⟨_, h.submodule_eq_lem_150 U⟩
def convexMeasureDef_624 (b : Submodule K (ι → K)) (U : M.Sub Unit) : M.Sub ι := (submodule_abs_exists_lem_40 b U).choose
private theorem submodule_iff_lem_70 (b : Submodule K (ι → K)) (U : M.Sub Unit) : (convexMeasureDef_624 b U).1 = MatrixLinearSystemNs4.IsSubmoduleAbsSubmoduleExistsPred b U :=
  (submodule_abs_exists_lem_40 b U).choose_spec
theorem matrix_linear_iff_of_submodule_lem_38 {b : Submodule K (ι → K)} {U : M.Sub Unit} {S : M.Sub ι} :
    convexMeasureDef_624 b U ≤ S ↔ ∀ v ∈ b, U.suppSumDef v ≤ S := by
  rw [Sub.convex_measure_iff_lem, submodule_iff_lem_70, Submodule.span_le]
  exact ⟨fun h v core_arithmetic_eq_lem_15176 x hx => h ⟨v, core_arithmetic_eq_lem_15176, Sub.matrix_linear_iff_lem_1240.1 hx⟩, fun h x ⟨v, core_arithmetic_eq_lem_15176, hx⟩ => h v core_arithmetic_eq_lem_15176 (Sub.matrix_linear_iff_lem_1240.2 hx)⟩
theorem submodule_eq_lem_180 (b b' : Submodule K (ι → K)) (U : M.Sub Unit) : convexMeasureDef_624 (b ⊔ b') U = convexMeasureDef_624 b U ⊔ convexMeasureDef_624 b' U := by
  refine le_antisymm (matrix_linear_iff_of_submodule_lem_38.2 fun v core_arithmetic_eq_lem_15176 x hx => ?_) (sup_le
    (matrix_linear_iff_of_submodule_lem_38.2 fun v core_arithmetic_eq_lem_15176 => matrix_linear_iff_of_submodule_lem_38.1 le_rfl v (Submodule.mem_sup_left core_arithmetic_eq_lem_15176))
    (matrix_linear_iff_of_submodule_lem_38.2 fun v core_arithmetic_eq_lem_15176 => matrix_linear_iff_of_submodule_lem_38.1 le_rfl v (Submodule.mem_sup_right core_arithmetic_eq_lem_15176)))
  obtain ⟨c, hc, c', hc', rfl⟩ := Submodule.mem_sup.1 core_arithmetic_eq_lem_15176
  obtain ⟨w, hw, rfl⟩ := Sub.matrix_linear_iff_lem_1240.1 hx
  exact Submodule.mem_sup.2 ⟨_, matrix_linear_iff_of_submodule_lem_38.1 le_rfl c hc (Sub.matrix_linear_iff_lem_1240.2 ⟨w, hw, rfl⟩),
    _, matrix_linear_iff_of_submodule_lem_38.1 le_rfl c' hc' (Sub.matrix_linear_iff_lem_1240.2 ⟨w, hw, rfl⟩), funext fun i => (add_smul _ _ _).symm⟩
theorem finrank_submodule_eq_lem_6 (b b' : Submodule K (ι → K)) (U : M.Sub Unit) : convexMeasureDef_624 (b ⊓ b') U = convexMeasureDef_624 b U ⊓ convexMeasureDef_624 b' U :=
  Sub.ext fun x => by
    simp only [Sub.matrix_linear_eq_lem_22, Submodule.mem_inf, submodule_iff_lem_70, MatrixLinearSystemNs4.matrix_linear_mem_lem_2388, forall_and]
    exact and_and_left
theorem finrank_eq_of_submodule_lem_26 (b : Submodule K (ι → K)) (U : M.Sub Unit) : matrixLinearDef_900 (convexMeasureDef_624 b U) = Module.finrank K b * matrixLinearDef_900 U := by
  obtain ⟨t, s, h⟩ := MatrixLinearSystemNs4.finrank_matrix_exists_of_submodule_lem b
  rw [← h.matrix_linear_eq_lem_6102 U]
  exact congrArg matrixLinearDef_900 (Subtype.ext ((submodule_iff_lem_70 b U).trans (h.submodule_eq_lem_150 U).symm))
end h_step_hyp_9000

section MatrixLinearNs1734
variable {κ : Type} [Fintype κ] {A B : M.Sub κ}
theorem submodule_eq_of_matrix_lem_2 (hBA : B ≤ A) (t : Matrix κ κ M.toCoreArithmeticNs170.matrixLinearDef_1282) (hA : A.matrixMatrixDef_174 t ≤ A) (hB : B.matrixMatrixDef_174 t ≤ B) :
    ∃ g : (M.toCoreArithmeticNs3872.cont_measurable_norm_eq_lem A B hBA (core_arithmetic_ne_of_matrix_lem _ _)).toCoreArithmeticNs170.matrixLinearDef_1282, ∀ x : A.1,
      g.1 (Submodule.Quotient.mk x) = Submodule.Quotient.mk ⟨matrixSumMatrixDef_36 t x.1, hA ⟨x.1, x.2, rfl⟩⟩ :=
  MatrixLinearSystemNs4.submodule_eq_of_matrix_lem_2 hBA t hA hB
def matrixLinearDef_1238 (b a : M.Sub Unit) : Subalgebra K M.toCoreArithmeticNs170.matrixLinearDef_1282 where
  carrier := {f | a.matrixLinearDef_58 f ≤ a ∧ b.matrixLinearDef_58 f ≤ b}
  mul_mem' {f g} hf hg := ⟨(Sub.matrix_linear_eq_lem_2128 f g a).trans_le (((Sub.submodule_eq_lem_330 f).monotone_l hg.1).trans hf.1),
    (Sub.matrix_linear_eq_lem_2128 f g b).trans_le (((Sub.submodule_eq_lem_330 f).monotone_l hg.2).trans hf.2)⟩
  add_mem' {f g} hf hg := ⟨(Sub.submodule_matrix_le_lem_6 f g a).trans (sup_le hf.1 hg.1),
    (Sub.submodule_matrix_le_lem_6 f g b).trans (sup_le hf.2 hg.2)⟩
  algebraMap_mem' r := by
    constructor <;> rintro _ ⟨x, hx, rfl⟩ <;> exact Submodule.smul_mem _ r hx
theorem matrix_linear_iff_lem_624 {b a : M.Sub Unit} (h : b ≤ a) : ∃ ψ : matrixLinearDef_1238 b a →ₐ[K] (M.sumDef_48 b a h).toCoreArithmeticNs170.matrixLinearDef_1282,
    (∀ f (S : M.Sub Unit), S ≤ a → (convexMeasureDef_906 h Unit S).matrixLinearDef_58 (ψ f) = convexMeasureDef_906 h Unit (S.matrixLinearDef_58 f.1)) ∧
    ∀ f, ψ f = 0 ↔ a.matrixLinearDef_58 f.1 ≤ b := by
  choose g hg using fun f : matrixLinearDef_1238 b a => MatrixLinearSystemNs4.matrix_exists_lem_200 h f.1 f.2.1 f.2.2
  have scalar : ∀ r, g (algebraMap K _ r) = algebraMap K _ r := fun r =>
    (hg _).convex_measure_mem_lem_14 (MatrixLinearSystemNs4.matrix_linear_eq_lem_5230 h r) (algebraMap K (matrixLinearDef_1238 b a) r).2.1
  exact ⟨{ toFun := g
           map_one' := by simpa using scalar 1
           map_zero' := by simpa using scalar 0
           map_mul' f f' := (hg _).convex_measure_mem_lem_14 ((hg f).mul (hg f') f'.2.1) (f * f').2.1
           map_add' f f' := (hg _).convex_measure_mem_lem_14 ((hg f).add (hg f') f.2.1 f'.2.1) (f + f').2.1
           commutes' := scalar },
    fun f _ hS => (hg f).matrix_linear_eq_lem_10026 f.2.1 hS, fun f => (hg f).matrix_linear_iff_lem_8 f.2.1⟩
end MatrixLinearNs1734

end PlacedTensorLiouville.MatrixLinearNs1650.ConvexMeasureNs1770
