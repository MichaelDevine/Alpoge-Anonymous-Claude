module

public import Proofs.ConvexMeasure.PlacedTensorLiouvilleCombinatoricsGraphNs2
public import Proofs.MatrixLinear.PlacedTensorLiouvilleCoreArithmeticLe
public import Proofs.MatrixLinear.PlacedTensorLiouvilleActMatrixLinearEq

@[expose] public section

open Filter Topology
open scoped NNReal BigOperators
noncomputable section
namespace PlacedTensorLiouville.MatrixLinearNs370.CoreArithmeticNs154
open CoreArithmeticNs3666 ConvexMeasureNs2026
variable {K : Type} [Field K] {M : ConvexMeasureNs826.{0} K} {I : Type} [Fintype I]

def linearRecurrenceDef (S : M.Sub Unit) : Submodule K M.W := S.1.comap (LinearMap.pi fun _ => LinearMap.id)
theorem matrix_linear_iff_lem_1232 {S : M.Sub Unit} {w : M.W} : w ∈ linearRecurrenceDef S ↔ (fun _ : Unit => w) ∈ S.1 := Iff.rfl
theorem matrix_linear_iff_lem_1138 {S T : M.Sub Unit} (h : ∀ w ∈ linearRecurrenceDef S, w ∈ linearRecurrenceDef T) : S ≤ T := fun x hx => h (x ()) hx
theorem matrix_linear_le_lem_818 {S T : M.Sub Unit} (h : S ≤ T) {w : M.W} (hw : w ∈ linearRecurrenceDef S) : w ∈ linearRecurrenceDef T := h hw
theorem matrix_linear_iff_lem_564 (w : M.W) : w ∈ linearRecurrenceDef (⊤ : M.Sub Unit) := trivial
theorem matrix_iff_lem_126 {w : M.W} : w ∈ linearRecurrenceDef (⊥ : M.Sub Unit) ↔ w = 0 :=
  ⟨fun h => congrFun (CoreArithmeticNs170.Sub.submodule_iff_lem_2.1 h) (), fun h => CoreArithmeticNs170.Sub.submodule_iff_lem_2.2 (funext fun _ => h)⟩
theorem matrix_linear_iff_lem_482 {S T : M.Sub Unit} {w : M.W} : w ∈ linearRecurrenceDef (S ⊓ T) ↔ w ∈ linearRecurrenceDef S ∧ w ∈ linearRecurrenceDef T := Iff.rfl
theorem matrix_linear_iff_lem_72 {S T : M.Sub Unit} {w : M.W} : w ∈ linearRecurrenceDef (S ⊔ T) ↔ ∃ u ∈ linearRecurrenceDef S, ∃ v ∈ linearRecurrenceDef T, u + v = w := by
  refine ⟨fun h => ?_, fun ⟨u, hu, v, core_arithmetic_eq_lem_15176, e⟩ => CoreArithmeticNs170.Sub.submodule_matrix_iff_lem.2 ⟨_, hu, _, core_arithmetic_eq_lem_15176, funext fun _ => e⟩⟩
  obtain ⟨u, hu, v, core_arithmetic_eq_lem_15176, e⟩ := CoreArithmeticNs170.Sub.submodule_matrix_iff_lem.1 h
  exact ⟨u (), hu, v (), core_arithmetic_eq_lem_15176, congrFun e ()⟩
theorem matrix_linear_le_of_submodule_lem_10 {J : Type} {s : Finset J} {A : J → M.Sub Unit} {T : Submodule K M.W}
    (h : ∀ j ∈ s, linearRecurrenceDef (A j) ≤ T) : linearRecurrenceDef (s.sup A) ≤ T := by
  refine Finset.sup_induction (p := fun S => linearRecurrenceDef S ≤ T) (fun w hw => ?_) (fun S hS S' hS' w hw => ?_) h
  · rw [matrix_iff_lem_126.1 hw]; exact T.zero_mem
  · obtain ⟨u, hu, v, core_arithmetic_eq_lem_15176, rfl⟩ := matrix_linear_iff_lem_72.1 hw
    exact T.add_mem (hS hu) (hS' core_arithmetic_eq_lem_15176)
theorem matrix_linear_eq_lem_11104 (S : M.Sub Unit) : sum_eq_of_has_deriv_lem (fun _ : Unit => S) = S :=
  CoreArithmeticNs170.Sub.ext fun x => (matrix_linear_iff_lem_502 _ x).trans ⟨fun h => h (), fun h _ => h⟩
theorem matrix_linear_iff_lem_1044 {u : M.toCoreArithmeticNs170.matrixLinearDef_1282} (hu : u * u = u) {w : M.W} :
    w ∈ linearRecurrenceDef (CoreArithmeticNs170.Sub.matrixLinearDef_58 u ⊤) ↔ u.1 w = w := by
  have idem : ∀ w, u.1 (u.1 w) = u.1 w := fun w => LinearMap.congr_fun (congrArg Subtype.val hu) w
  refine ⟨?_, fun h => ⟨fun _ => w, trivial, funext fun _ => h⟩⟩
  rintro ⟨x, -, e⟩
  rw [← show u.1 (x ()) = w from congrFun e (), idem]

macro "tiles" : tactic => `(tactic| (intros; simp only [Set.mem_ofPred_eq, Set.mem_inter_iff, Set.mem_compl_iff,
  Set.mem_univ, Pi.neg_apply, true_and] at *; omega))

structure ArtinGaloisNs1612 (M : ConvexMeasureNs826.{0} K) (I : Type) [Fintype I] where
  pr : I → M.toCoreArithmeticNs170.matrixLinearDef_1282
  idem : ∀ k, pr k * pr k = pr k
  matrix_linear_eq_zero_lem_1342 : ∀ k l, k ≠ l → pr k * pr l = 0
  sum : ∑ k, pr k = 1

namespace ArtinGaloisNs1612
variable (F : ArtinGaloisNs1612 M I) {A B : Set I} {w : M.W}
open Classical in
def P (A : Set I) : M.toCoreArithmeticNs170.matrixLinearDef_1282 := ∑ k, if k ∈ A then F.pr k else 0
def p (A : Set I) : M.W →ₗ[K] M.W := (F.P A).1
def E (A : Set I) : M.Sub Unit := CoreArithmeticNs170.Sub.matrixLinearDef_58 (F.P A) ⊤

theorem matrix_linear_lt_lem_252 (A B : Set I) : F.P A * F.P B = F.P (A ∩ B) := by
  classical
  simp only [P, Finset.sum_mul_sum]
  refine Finset.sum_congr rfl fun k _ => ?_
  rw [Finset.sum_eq_single k (fun l _ hl => by split_ifs <;> simp [F.matrix_linear_eq_zero_lem_1342 k l hl.symm]) (by simp)]
  by_cases hA : k ∈ A <;> by_cases hB : k ∈ B <;> simp [hA, hB, F.idem]
theorem matrix_linear_eq_zero_lem_554 : F.P Set.univ = 1 := by simp [P, F.sum]
theorem matrix_linear_eq_zero_lem_364 : F.P ∅ = 0 := by simp [P]
theorem abs_sum_lt_lem_10 (A B : Set I) : F.P (A ∩ B) + F.P (A ∩ Bᶜ) = F.P A := by
  simp only [P, ← Finset.sum_add_distrib]
  refine Finset.sum_congr rfl fun k _ => ?_
  by_cases hA : k ∈ A <;> by_cases hB : k ∈ B <;> simp [hA, hB]
theorem abs_sum_mem_lem_10 {J : Type} (h : I → J) (s : Finset J) (A : Set I) :
    ∑ m ∈ s, F.P (A ∩ {k | h k = m}) = F.P (A ∩ {k | h k ∈ s}) := by
  classical
  simp only [P]
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun k _ => ?_
  by_cases hA : k ∈ A <;> simp [hA]

theorem matrix_linear_eq_lem_7698 (A B : Set I) (w : M.W) : F.p A (F.p B w) = F.p (A ∩ B) w :=
  LinearMap.congr_fun (congrArg Subtype.val (F.matrix_linear_lt_lem_252 A B)) w
theorem matrix_linear_eq_zero_lem_878 (w : M.W) : F.p Set.univ w = w := by rw [p, matrix_linear_eq_zero_lem_554]; rfl
theorem matrix_linear_eq_zero_lem_1536 (w : M.W) : F.p ∅ w = 0 := by rw [p, matrix_linear_eq_zero_lem_364]; rfl
theorem abs_sum_mem_lem_16 (A B : Set I) (w : M.W) : F.p (A ∩ B) w + F.p (A ∩ Bᶜ) w = F.p A w :=
  LinearMap.congr_fun (congrArg Subtype.val (F.abs_sum_lt_lem_10 A B)) w
theorem abs_sum_mem_lem_42 {J : Type} [DecidableEq J] (h : I → J) (A : Set I) (w : M.W) :
    ∑ m ∈ Finset.univ.image h, F.p (A ∩ {k | h k = m}) w = F.p A w := by
  have := LinearMap.congr_fun (congrArg Subtype.val (F.abs_sum_mem_lem_10 h (Finset.univ.image h) A)) w
  simpa [p] using this
theorem combinatorics_graph_iff_lem_114 : w ∈ linearRecurrenceDef (F.E A) ↔ F.p A w = w := matrix_linear_iff_lem_1044 (by rw [matrix_linear_lt_lem_252, Set.inter_self])
theorem poly_ideal_prime_mem_lem_2 (A : Set I) (w : M.W) : F.p A w ∈ linearRecurrenceDef (F.E A) := by rw [combinatorics_graph_iff_lem_114, matrix_linear_eq_lem_7698, Set.inter_self]
variable {F}
theorem matrix_linear_eq_zero_lem_1206 (hw : w ∈ linearRecurrenceDef (F.E A)) {B B' : Set I} (h : ∀ k ∈ A, k ∈ B ↔ k ∈ B') : F.p B w = F.p B' w := by
  rw [← F.combinatorics_graph_iff_lem_114.1 hw, matrix_linear_eq_lem_7698, matrix_linear_eq_lem_7698]
  congr 2
  ext k
  exact and_congr_left (h k)
theorem prime_eq_zero_lem_26 (hw : w ∈ linearRecurrenceDef (F.E A)) (h : ∀ k ∈ A, k ∉ B) : F.p B w = 0 :=
  (matrix_linear_eq_zero_lem_1206 hw fun k hk => iff_of_false (h k hk) (Set.notMem_empty k)).trans (F.matrix_linear_eq_zero_lem_1536 w)
theorem matrix_linear_le_lem_2410 (hw : w ∈ linearRecurrenceDef (F.E A)) (h : ∀ k ∈ A, k ∈ B) : F.p B w = w :=
  (matrix_linear_eq_zero_lem_1206 hw fun k hk => iff_of_true (h k hk) hk).trans (F.combinatorics_graph_iff_lem_114.1 hw)
theorem matrix_linear_le_lem_1746 (h : A ⊆ B) : F.E A ≤ F.E B := matrix_linear_iff_lem_1138 fun _ hw => F.combinatorics_graph_iff_lem_114.2 (matrix_linear_le_lem_2410 hw h)
theorem matrix_linear_eq_zero_lem_328 (hw : w ∈ linearRecurrenceDef (F.E A)) {B C : Set I} (h : ∀ k ∈ A, k ∈ B → k ∈ C) : F.p B w ∈ linearRecurrenceDef (F.E C) := by
  rw [← F.combinatorics_graph_iff_lem_114.1 hw, matrix_linear_eq_lem_7698]
  exact matrix_linear_le_lem_818 (matrix_linear_le_lem_1746 fun _ hl => h _ hl.2 hl.1) (F.poly_ideal_prime_mem_lem_2 _ w)
theorem matrix_linear_mem_lem_448 (hw : w ∈ linearRecurrenceDef (F.E A)) (h0 : F.p B w = 0) {C : Set I} (h : ∀ k ∈ A, k ∉ B → k ∈ C) :
    w ∈ linearRecurrenceDef (F.E C) := by
  have e := F.abs_sum_mem_lem_16 Set.univ B w
  rw [Set.univ_inter, Set.univ_inter, h0, zero_add, matrix_linear_eq_zero_lem_878] at e
  exact e ▸ matrix_linear_eq_zero_lem_328 hw h
variable (F)
theorem matrix_linear_eq_lem_5764 : F.E Set.univ = ⊤ := top_unique (matrix_linear_iff_lem_1138 fun w _ => F.combinatorics_graph_iff_lem_114.2 (F.matrix_linear_eq_zero_lem_878 w))
theorem matrix_linear_eq_lem_5988 : F.E ∅ = ⊥ := bot_unique (matrix_linear_iff_lem_1138 fun w hw => matrix_iff_lem_126.2 ((F.combinatorics_graph_iff_lem_114.1 hw).symm.trans (F.matrix_linear_eq_zero_lem_1536 w)))
theorem matrix_linear_eq_lem_10636 (A B : Set I) : F.E (A ∩ B) = F.E A ⊓ F.E B :=
  le_antisymm (le_inf (matrix_linear_le_lem_1746 Set.inter_subset_left) (matrix_linear_le_lem_1746 Set.inter_subset_right))
    (matrix_linear_iff_lem_1138 fun w hw => by rw [combinatorics_graph_iff_lem_114, ← matrix_linear_eq_lem_7698, F.combinatorics_graph_iff_lem_114.1 hw.2, F.combinatorics_graph_iff_lem_114.1 hw.1])
theorem matrix_linear_eq_lem_4050 (A B : Set I) : F.E (A ∪ B) = F.E A ⊔ F.E B := by
  refine le_antisymm (matrix_linear_iff_lem_1138 fun w hw => ?_)
    (sup_le (matrix_linear_le_lem_1746 Set.subset_union_left) (matrix_linear_le_lem_1746 Set.subset_union_right))
  refine matrix_linear_iff_lem_72.2 ⟨_, matrix_linear_eq_zero_lem_328 hw (B := Set.univ ∩ A) fun k _ h => h.2,
    _, matrix_linear_eq_zero_lem_328 hw (B := Set.univ ∩ Aᶜ) fun k hk h => hk.resolve_left h.2, ?_⟩
  rw [abs_sum_mem_lem_16, matrix_linear_eq_zero_lem_878]
theorem matrix_linear_eq_lem_2566 (h : ∀ k, k ∈ A) : F.E A = ⊤ := by rw [Set.eq_univ_of_forall h, matrix_linear_eq_lem_5764]
theorem matrix_linear_eq_lem_12980 (h : ∀ k, k ∉ A) : F.E A = ⊥ := by rw [Set.eq_empty_of_forall_notMem h, matrix_linear_eq_lem_5988]
theorem matrix_linear_eq_lem_7096 (A : Set I) : IsCompl (F.E A) (F.E Aᶜ) :=
  ⟨disjoint_iff.2 (by rw [← matrix_linear_eq_lem_10636, Set.inter_compl_self, matrix_linear_eq_lem_5988]),
    codisjoint_iff.2 (by rw [← matrix_linear_eq_lem_4050, Set.union_compl_self, matrix_linear_eq_lem_5764])⟩
theorem matrix_linear_le_lem_888 (A B : Set I) : CombinatoricsGraphNs2 (F.E A) (F.E Aᶜ) (F.E B) := by
  rw [CombinatoricsGraphNs2, ← matrix_linear_eq_lem_10636, ← matrix_linear_eq_lem_10636, ← matrix_linear_eq_lem_4050, Set.inter_union_compl]
theorem matrix_linear_le_lem_1762 (A B : Set I) : val (F.E (A ∪ B)) ≤ val (F.E A) + val (F.E B) := by
  rw [matrix_linear_eq_lem_4050]
  linarith [ConvexMeasureNs2062.matrix_linear_exists_of_matrix_lem_30 (F.E A) (F.E B), CoreArithmeticExtendNs4.convex_measure_le_lem_4022 (F.E A ⊓ F.E B)]
theorem matrix_linear_eq_lem_4068 (h : B ⊆ A) : val (F.E (A ∩ Bᶜ)) = val (F.E A) - val (F.E B) := by
  have := ConvexMeasureNs2062.matrix_linear_exists_of_matrix_lem_30 (F.E (A ∩ Bᶜ)) (F.E B)
  rw [← matrix_linear_eq_lem_4050, ← matrix_linear_eq_lem_10636, F.matrix_linear_eq_lem_12980 (A := _ ∩ B) (fun k hk => hk.1.2 hk.2), CoreArithmeticExtendNs4.val_bot,
    show A ∩ Bᶜ ∪ B = A by ext k; have := @h k; simp; tauto] at this
  linarith
theorem submodule_le_lem_128 {S : M.Sub Unit} (h : ∀ k ∈ A, F.E {k} ≤ S) : F.E A ≤ S := by
  classical
  refine matrix_linear_iff_lem_1138 fun w hw => ?_
  rw [← F.combinatorics_graph_iff_lem_114.1 hw, ← F.abs_sum_mem_lem_42 id]
  refine Submodule.sum_mem _ fun k _ => ?_
  by_cases hk : k ∈ A
  · exact matrix_linear_le_lem_818 ((matrix_linear_le_lem_1746 fun l hl => hl.2).trans (h k hk)) (F.poly_ideal_prime_mem_lem_2 _ w)
  · rw [Set.eq_empty_of_forall_notMem (s := A ∩ {l | id l = k}) fun l hl => hk ((show l = k from hl.2) ▸ hl.1), matrix_linear_eq_zero_lem_1536]
    exact Submodule.zero_mem _

def CoreArithmeticNs42 (c : ConvexMeasureNs2026.ConvexMeasureNs20 M) (f : I → ℤ) : Prop :=
  ∀ a : ℝ, c.z.step a = F.E {k | a ≤ f k} ∧ c.z'.step a = F.E {k | a ≤ -f k}

theorem abs_le_lem_2014 {f : I → ℤ} {R : ℕ} (hf : ∀ k, |f k| ≤ R) : ConvexMeasureRingNs fun a : ℝ => F.E {k | a ≤ f k} := by
  refine ConvexMeasureRingNs.convex_measure_prop_lem_4 (fun a b h => matrix_linear_le_lem_1746 fun k hk => h.trans hk) (fun a => ?_) ⟨-R, F.matrix_linear_eq_lem_2566 fun k => ?_⟩
    ⟨R + 1, F.matrix_linear_eq_lem_12980 fun k hk => ?_⟩
  · refine ⟨a - (⌈a⌉ - 1), by linarith [Int.ceil_lt_add_one a], fun s hs => congrArg F.E (Set.ext fun k => ?_)⟩
    have : ⌈s⌉ = ⌈a⌉ := Int.ceil_eq_iff.2 ⟨by linarith [hs.1], hs.2.trans (Int.le_ceil a)⟩
    simp only [Set.mem_ofPred_eq, ← Int.ceil_le, this]
  · exact_mod_cast (abs_le.1 (hf k)).1
  · have : (R : ℤ) + 1 ≤ f k := by exact_mod_cast hk
    linarith [(abs_le.1 (hf k)).2]
theorem matrix_linear_le_of_abs_lem_10 {f : I → ℤ} {R : ℕ} (hf : ∀ k, |f k| ≤ R) : ConvexMeasureNs836 (F.abs_le_lem_2014 hf).convexMeasureDef_370 R := by
  refine ⟨fun a => congrArg F.E (Set.ext fun k => ?_), F.matrix_linear_eq_lem_2566 fun k => ?_, F.matrix_linear_eq_lem_12980 fun k hk => ?_⟩
  · simp only [Set.mem_ofPred_eq, Int.cast_le, Int.ceil_le]
  · exact_mod_cast (abs_le.1 (hf k)).1
  · have : (R : ℤ) + 1 ≤ f k := by exact_mod_cast hk
    linarith [(abs_le.1 (hf k)).2]
theorem core_arithmetic_exists_of_abs_lem {f : I → ℤ} {R : ℕ} (hf : ∀ k, |f k| ≤ R) : ∃ c : ConvexMeasureNs2026.ConvexMeasureNs20 M, c.R = R ∧ F.CoreArithmeticNs42 c f := by
  have hf' : ∀ k, |(-f) k| ≤ R := fun k => by simpa using hf k
  refine ⟨⟨_, (F.abs_le_lem_2014 hf').convexMeasureDef_370, R, ?_, F.matrix_linear_le_of_abs_lem_10 hf⟩, rfl, fun a => ⟨rfl, by simp⟩⟩
  refine FilteredRingGrading.ext (funext fun a => ?_)
  rw [((F.matrix_linear_le_of_abs_lem_10 hf).box (F.matrix_linear_le_of_abs_lem_10 hf')).1, (F.matrix_linear_le_of_abs_lem_10 hf).convex_measure_prop_lem_1492 (F.matrix_linear_le_of_abs_lem_10 hf'),
    FilteredRingGrading.convex_measure_ne_zero_lem_168]
  simp only [ConvexMeasureRingNs.convex_measure_eq_lem_1106, ← matrix_linear_eq_lem_10636]
  split_ifs with ha
  · refine top_unique (F.matrix_linear_eq_lem_5764 ▸ F.submodule_le_lem_128 fun k _ => le_iSup_of_le (f k) (matrix_linear_le_lem_1746 ?_))
    rintro l rfl
    have : ⌈a⌉ ≤ 0 := Int.ceil_le.2 (by simpa using ha)
    simp only [Set.mem_inter_iff, Set.mem_ofPred_eq, Int.cast_le, Pi.neg_apply]
    omega
  · refine bot_unique (iSup_le fun n => (F.matrix_linear_eq_lem_12980 fun k hk => ?_).le)
    have : 0 < ⌈a⌉ := Int.ceil_pos.2 (not_le.1 ha)
    simp only [Set.mem_inter_iff, Set.mem_ofPred_eq, Int.cast_le, Pi.neg_apply] at hk
    omega
theorem witt_subspace_exists_lem_6 (f : I → ℤ) : ∃ R : ℕ, ∀ k, |f k| ≤ R := by
  obtain ⟨b, hb⟩ := (Set.finite_range fun k => (f k).natAbs).bddAbove
  exact ⟨b, fun k => by rw [← Int.natCast_natAbs]; exact_mod_cast hb ⟨k, rfl⟩⟩
theorem matrix_linear_eq_lem_11694 (f : I → ℤ) : ∃ c : ConvexMeasureNs2026.ConvexMeasureNs20 M, F.CoreArithmeticNs42 c f :=
  (witt_subspace_exists_lem_6 f).elim fun _ h => (F.core_arithmetic_exists_of_abs_lem h).imp fun _ => And.right
end ArtinGaloisNs1612
end PlacedTensorLiouville.MatrixLinearNs370.CoreArithmeticNs154
