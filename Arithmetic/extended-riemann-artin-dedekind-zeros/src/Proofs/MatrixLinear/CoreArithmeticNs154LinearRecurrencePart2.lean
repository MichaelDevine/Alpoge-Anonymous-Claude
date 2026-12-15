module

public import Proofs.ConvexMeasure.PlacedTensorLiouvilleCombinatoricsGraphNs2Part2
public import Proofs.MatrixLinear.PlacedTensorLiouvilleCoreArithmeticLePart2
public import Proofs.MatrixLinear.PlacedTensorLiouvilleActMatrixLinearEqPart2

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
theorem matrix_linear_iff_lem_564 (w : M.W) : w ∈ linearRecurrenceDef (⊤ : M.Sub Unit) := Submodule.mem_top
theorem matrix_iff_lem_126 {w : M.W} : w ∈ linearRecurrenceDef (⊥ : M.Sub Unit) ↔ w = 0 :=
  (Submodule.mem_bot K).trans ⟨fun h => congrFun h (), fun h => h ▸ rfl⟩
theorem matrix_linear_iff_lem_482 {S T : M.Sub Unit} {w : M.W} : w ∈ linearRecurrenceDef (S ⊓ T) ↔ w ∈ linearRecurrenceDef S ∧ w ∈ linearRecurrenceDef T := Iff.rfl
theorem matrix_linear_iff_lem_72 {S T : M.Sub Unit} {w : M.W} :
    w ∈ linearRecurrenceDef (S ⊔ T) ↔ ∃ u ∈ linearRecurrenceDef S, ∃ v ∈ linearRecurrenceDef T, u + v = w := by
  refine ⟨fun hw => ?_, fun ⟨u, hu, v, core_arithmetic_eq_lem_15176, e⟩ => Submodule.mem_sup.2 ⟨_, hu, _, core_arithmetic_eq_lem_15176, e ▸ rfl⟩⟩
  obtain ⟨y, hy, z, hz, e⟩ := Submodule.mem_sup.1 hw
  exact ⟨y (), hy, z (), hz, congrFun e ()⟩
theorem matrix_linear_le_of_submodule_lem_10 {J : Type} {s : Finset J} {A : J → M.Sub Unit} {T : Submodule K M.W}
    (h : ∀ j ∈ s, linearRecurrenceDef (A j) ≤ T) : linearRecurrenceDef (s.sup A) ≤ T := by
  refine Finset.sup_induction (p := fun S : M.Sub Unit => linearRecurrenceDef S ≤ T) ?_ ?_ h
  · intro w hw; rw [matrix_iff_lem_126.1 hw]; exact T.zero_mem
  · intro S hS S' hS' w hw
    obtain ⟨u, hu, v, core_arithmetic_eq_lem_15176, rfl⟩ := matrix_linear_iff_lem_72.1 hw; exact T.add_mem (hS hu) (hS' core_arithmetic_eq_lem_15176)
theorem matrix_linear_eq_lem_11104 (S : M.Sub Unit) : sum_eq_of_has_deriv_lem (fun _ : Unit => S) = S :=
  CoreArithmeticNs170.Sub.ext fun x => (matrix_linear_iff_lem_502 _ x).trans ⟨fun h => h (), fun h _ => h⟩
theorem matrix_linear_iff_lem_1044 {u : M.toCoreArithmeticNs170.matrixLinearDef_1282} (hu : u * u = u) {w : M.W} :
    w ∈ linearRecurrenceDef (CoreArithmeticNs170.Sub.matrixLinearDef_58 u ⊤) ↔ u.1 w = w := by
  refine ⟨fun ⟨x, _, e⟩ => ?_, fun h => ⟨fun _ => w, Submodule.mem_top, funext fun _ => h⟩⟩
  obtain rfl : u.1 (x ()) = w := congrFun e ()
  exact LinearMap.congr_fun (congrArg Subtype.val hu) _
macro "tiles" : tactic => `(tactic| (intros; simp only [Set.mem_ofPred_eq, Set.mem_inter_iff,
  Set.mem_compl_iff, Set.mem_univ, Pi.neg_apply, true_and] at *; omega))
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
  simp only [P, Finset.sum_mul, Finset.mul_sum]
  refine Finset.sum_congr rfl fun k _ => ?_
  rw [Finset.sum_eq_single k (fun l _ hl => by split_ifs <;> simp [F.matrix_linear_eq_zero_lem_1342, hl]) (by simp)]
  split_ifs <;> simp_all [F.idem]
theorem matrix_linear_eq_zero_lem_554 : F.P Set.univ = 1 := by simp [P, F.sum]
theorem matrix_linear_eq_zero_lem_364 : F.P ∅ = 0 := by simp [P]
theorem abs_sum_lt_lem_10 (A B : Set I) : F.P (A ∩ B) + F.P (A ∩ Bᶜ) = F.P A := by
  classical
  simp only [P, ← Finset.sum_add_distrib]
  refine Finset.sum_congr rfl fun k _ => ?_
  split_ifs <;> simp_all
theorem abs_sum_mem_lem_10 {J : Type} (h : I → J) (s : Finset J) (A : Set I) :
    ∑ m ∈ s, F.P (A ∩ {k | h k = m}) = F.P (A ∩ {k | h k ∈ s}) := by
  classical
  simp only [P]; rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun k _ => ?_
  by_cases hk : k ∈ A <;> simp [hk, Finset.sum_ite_eq]
theorem matrix_linear_eq_lem_7698 (A B : Set I) (w : M.W) : F.p A (F.p B w) = F.p (A ∩ B) w := by
  rw [p, p, p, ← matrix_linear_lt_lem_252]; rfl
theorem matrix_linear_eq_zero_lem_878 (w : M.W) : F.p Set.univ w = w := by rw [p, matrix_linear_eq_zero_lem_554]; rfl
theorem matrix_linear_eq_zero_lem_1536 (w : M.W) : F.p ∅ w = 0 := by rw [p, matrix_linear_eq_zero_lem_364]; rfl
theorem abs_sum_mem_lem_16 (A B : Set I) (w : M.W) : F.p (A ∩ B) w + F.p (A ∩ Bᶜ) w = F.p A w := by
  rw [p, p, p, ← F.abs_sum_lt_lem_10 A B]; rfl
theorem abs_sum_mem_lem_42 {J : Type} [DecidableEq J] (h : I → J) (A : Set I) (w : M.W) :
    ∑ m ∈ Finset.univ.image h, F.p (A ∩ {k | h k = m}) w = F.p A w := by
  have e := F.abs_sum_mem_lem_10 h (Finset.univ.image h) A
  rw [show A ∩ {k | h k ∈ Finset.univ.image h} = A by ext; simp] at e
  simp only [p, ← e, AddSubmonoidClass.coe_finsetSum, LinearMap.sum_apply]
theorem combinatorics_graph_iff_lem_114 : w ∈ linearRecurrenceDef (F.E A) ↔ F.p A w = w :=
  matrix_linear_iff_lem_1044 (by rw [matrix_linear_lt_lem_252, Set.inter_self])
theorem poly_ideal_prime_mem_lem_2 (A : Set I) (w : M.W) : F.p A w ∈ linearRecurrenceDef (F.E A) :=
  F.combinatorics_graph_iff_lem_114.2 (by rw [matrix_linear_eq_lem_7698, Set.inter_self])
variable {F}
private theorem matrix_linear_iff_lem_818 (hw : w ∈ linearRecurrenceDef (F.E A)) : F.p B w = F.p (B ∩ A) w := by
  rw [← F.matrix_linear_eq_lem_7698, F.combinatorics_graph_iff_lem_114.1 hw]
theorem matrix_linear_eq_zero_lem_1206 (hw : w ∈ linearRecurrenceDef (F.E A)) {B B' : Set I} (h : ∀ k ∈ A, k ∈ B ↔ k ∈ B') :
    F.p B w = F.p B' w := by
  rw [matrix_linear_iff_lem_818 hw, matrix_linear_iff_lem_818 (B := B') hw, show B ∩ A = B' ∩ A from Set.ext fun k =>
    ⟨fun ⟨h1, h2⟩ => ⟨(h k h2).1 h1, h2⟩, fun ⟨h1, h2⟩ => ⟨(h k h2).2 h1, h2⟩⟩]
theorem prime_eq_zero_lem_26 (hw : w ∈ linearRecurrenceDef (F.E A)) (h : ∀ k ∈ A, k ∉ B) : F.p B w = 0 := by
  rw [matrix_linear_eq_zero_lem_1206 hw (B' := ∅) fun k hk => iff_false_intro (h k hk), F.matrix_linear_eq_zero_lem_1536]
theorem matrix_linear_le_lem_2410 (hw : w ∈ linearRecurrenceDef (F.E A)) (h : ∀ k ∈ A, k ∈ B) : F.p B w = w := by
  rw [matrix_linear_eq_zero_lem_1206 hw (B' := Set.univ) fun k hk => iff_true_intro (h k hk), F.matrix_linear_eq_zero_lem_878]
theorem matrix_linear_le_lem_1746 (h : A ⊆ B) : F.E A ≤ F.E B :=
  matrix_linear_iff_lem_1138 fun _ hw => F.combinatorics_graph_iff_lem_114.2 (matrix_linear_le_lem_2410 hw fun _ hk => h hk)
theorem matrix_linear_eq_zero_lem_328 (hw : w ∈ linearRecurrenceDef (F.E A)) {B C : Set I} (h : ∀ k ∈ A, k ∈ B → k ∈ C) :
    F.p B w ∈ linearRecurrenceDef (F.E C) := by
  rw [F.combinatorics_graph_iff_lem_114, F.matrix_linear_eq_lem_7698, matrix_linear_iff_lem_818 hw, matrix_linear_iff_lem_818 (B := B) hw, show C ∩ B ∩ A = B ∩ A from Set.ext fun k =>
    ⟨fun ⟨⟨_, h1⟩, h2⟩ => ⟨h1, h2⟩, fun ⟨h1, h2⟩ => ⟨⟨h k h2 h1, h1⟩, h2⟩⟩]
theorem matrix_linear_mem_lem_448 (hw : w ∈ linearRecurrenceDef (F.E A)) (h0 : F.p B w = 0) {C : Set I}
    (h : ∀ k ∈ A, k ∉ B → k ∈ C) : w ∈ linearRecurrenceDef (F.E C) := by
  have e : F.p Bᶜ w = w := by
    have := F.abs_sum_mem_lem_16 Set.univ B w
    rwa [Set.univ_inter, Set.univ_inter, h0, zero_add, F.matrix_linear_eq_zero_lem_878] at this
  rw [F.combinatorics_graph_iff_lem_114, ← e, F.matrix_linear_eq_lem_7698]
  exact matrix_linear_eq_zero_lem_1206 hw fun k hk => ⟨fun h' => h'.2, fun h' => ⟨h k hk h', h'⟩⟩
variable (F)
theorem matrix_linear_eq_lem_5764 : F.E Set.univ = ⊤ := by rw [E, matrix_linear_eq_zero_lem_554, CoreArithmeticNs170.Sub.matrix_linear_eq_lem_11784]
theorem matrix_linear_eq_lem_5988 : F.E ∅ = ⊥ := by rw [E, matrix_linear_eq_zero_lem_364, CoreArithmeticNs170.Sub.matrix_linear_le_lem_1668]
theorem matrix_linear_eq_lem_10636 (A B : Set I) : F.E (A ∩ B) = F.E A ⊓ F.E B := by
  refine le_antisymm (le_inf (matrix_linear_le_lem_1746 Set.inter_subset_left) (matrix_linear_le_lem_1746 Set.inter_subset_right)) ?_
  refine matrix_linear_iff_lem_1138 fun w hw => F.combinatorics_graph_iff_lem_114.2 ?_
  rw [← F.matrix_linear_eq_lem_7698, F.combinatorics_graph_iff_lem_114.1 (matrix_linear_iff_lem_482.1 hw).2, F.combinatorics_graph_iff_lem_114.1 (matrix_linear_iff_lem_482.1 hw).1]
theorem matrix_linear_eq_lem_4050 (A B : Set I) : F.E (A ∪ B) = F.E A ⊔ F.E B := by
  refine le_antisymm (matrix_linear_iff_lem_1138 fun w hw => matrix_linear_iff_lem_72.2 ⟨_, matrix_linear_eq_zero_lem_328 hw fun k _ h => h.2, _,
    matrix_linear_eq_zero_lem_328 hw fun k hk h => hk.resolve_left h.2, (F.abs_sum_mem_lem_16 _ A w).trans (F.combinatorics_graph_iff_lem_114.1 hw)⟩)
    (sup_le (matrix_linear_le_lem_1746 Set.subset_union_left) (matrix_linear_le_lem_1746 Set.subset_union_right))
theorem matrix_linear_eq_lem_2566 (h : ∀ k, k ∈ A) : F.E A = ⊤ := by rw [Set.eq_univ_of_forall h, matrix_linear_eq_lem_5764]
theorem matrix_linear_eq_lem_12980 (h : ∀ k, k ∉ A) : F.E A = ⊥ := by rw [Set.eq_empty_of_forall_notMem h, matrix_linear_eq_lem_5988]
theorem matrix_linear_eq_lem_7096 (A : Set I) : IsCompl (F.E A) (F.E Aᶜ) :=
  ⟨disjoint_iff.2 (by rw [← matrix_linear_eq_lem_10636, Set.inter_compl_self, matrix_linear_eq_lem_5988]),
    codisjoint_iff.2 (by rw [← matrix_linear_eq_lem_4050, Set.union_compl_self, matrix_linear_eq_lem_5764])⟩
theorem matrix_linear_le_lem_888 (A B : Set I) : CombinatoricsGraphNs2 (F.E A) (F.E Aᶜ) (F.E B) := by
  rw [CombinatoricsGraphNs2, ← matrix_linear_eq_lem_10636, ← matrix_linear_eq_lem_10636, ← matrix_linear_eq_lem_4050, Set.inter_union_compl]
theorem matrix_linear_le_lem_1762 (A B : Set I) : val (F.E (A ∪ B)) ≤ val (F.E A) + val (F.E B) := by
  rw [matrix_linear_eq_lem_4050, ← ConvexMeasureNs2062.matrix_linear_exists_of_matrix_lem_30]; linarith [CoreArithmeticExtendNs4.convex_measure_le_lem_4022 (F.E A ⊓ F.E B)]
theorem matrix_linear_eq_lem_4068 (h : B ⊆ A) : val (F.E (A ∩ Bᶜ)) = val (F.E A) - val (F.E B) := by
  have e := ConvexMeasureNs2062.matrix_linear_exists_of_matrix_lem_30 (F.E B) (F.E (A ∩ Bᶜ))
  have u : B ∪ A ∩ Bᶜ = A := Set.union_diff_cancel h
  rw [← matrix_linear_eq_lem_4050, ← matrix_linear_eq_lem_10636, F.matrix_linear_eq_lem_12980 (A := B ∩ (A ∩ Bᶜ)) fun k hk => hk.2.2 hk.1,
    CoreArithmeticExtendNs4.val_bot, u] at e
  linarith
theorem submodule_le_lem_128 {S : M.Sub Unit} (h : ∀ k ∈ A, F.E {k} ≤ S) : F.E A ≤ S := by
  classical
  refine matrix_linear_iff_lem_1138 fun w hw => ?_
  rw [← F.combinatorics_graph_iff_lem_114.1 hw, ← F.abs_sum_mem_lem_42 id A w]
  refine Submodule.sum_mem _ fun m _ => matrix_linear_le_lem_818 ?_ (F.poly_ideal_prime_mem_lem_2 _ w)
  by_cases hm : m ∈ A
  · exact (matrix_linear_le_lem_1746 fun k hk => hk.2).trans (h m hm)
  · exact (F.matrix_linear_eq_lem_12980 (A := A ∩ {k | id k = m}) fun k ⟨h1, h2⟩ => hm (h2 ▸ h1)).trans_le bot_le
private theorem matrix_linear_mem_lem_2476 (A : Set I) : F.E A = ⨆ k ∈ Finset.univ, ⨆ _ : k ∈ A, F.E {k} :=
  le_antisymm (F.submodule_le_lem_128 fun k hk => le_iSup₂_of_le k (Finset.mem_univ k) (le_iSup_of_le hk le_rfl))
    (iSup₂_le fun _ _ => iSup_le fun hk => matrix_linear_le_lem_1746 (Set.singleton_subset_iff.2 hk))

def CoreArithmeticNs42 (c : ConvexMeasureNs2026.ConvexMeasureNs20 M) (f : I → ℤ) : Prop :=
  ∀ a : ℝ, c.z.step a = F.E {k | a ≤ f k} ∧ c.z'.step a = F.E {k | a ≤ -f k}
theorem abs_le_lem_2014 {f : I → ℤ} {R : ℕ} (hf : ∀ k, |f k| ≤ R) :
    ConvexMeasureRingNs fun a : ℝ => F.E {k | a ≤ f k} := by
  rw [show (fun a : ℝ => F.E {k | a ≤ f k}) = _ from funext fun a => F.matrix_linear_mem_lem_2476 _]
  exact FilteredRingGrading.convex_measure_eq_lem_6104 _ _ _ (by simpa [matrix_linear_eq_lem_5764] using (F.matrix_linear_mem_lem_2476 Set.univ).symm)
theorem matrix_linear_le_of_abs_lem_10 {f : I → ℤ} {R : ℕ} (hf : ∀ k, |f k| ≤ R) :
    ConvexMeasureNs836 (F.abs_le_lem_2014 hf).convexMeasureDef_370 R := by
  refine ⟨fun a => ?_, F.matrix_linear_eq_lem_2566 fun k => ?_, F.matrix_linear_eq_lem_12980 fun k => ?_⟩
  · simp only [ConvexMeasureRingNs.convex_measure_eq_lem_1106, Int.cast_le, Int.ceil_le]
  · simp only [Set.mem_ofPred_eq]; exact_mod_cast (abs_le.1 (hf k)).1
  · simp only [Set.mem_ofPred_eq, not_le]
    exact_mod_cast Int.lt_add_one_of_le (abs_le.1 (hf k)).2
theorem core_arithmetic_exists_of_abs_lem {f : I → ℤ} {R : ℕ} (hf : ∀ k, |f k| ≤ R) :
    ∃ c : ConvexMeasureNs2026.ConvexMeasureNs20 M, c.R = R ∧ F.CoreArithmeticNs42 c f := by
  have hf' : ∀ k, |(-f) k| ≤ R := fun k => (abs_neg (f k)).trans_le (hf k)
  refine ⟨⟨(F.abs_le_lem_2014 hf).convexMeasureDef_370, (F.abs_le_lem_2014 hf').convexMeasureDef_370, R, ?_, F.matrix_linear_le_of_abs_lem_10 hf⟩, rfl,
    fun a => ⟨rfl, by simp⟩⟩
  refine FilteredRingGrading.convex_measure_prop_lem_1336 ((Set.countable_range (Int.cast : ℤ → ℝ)).dense_compl ℝ) fun a ha => ?_
  have e : {k | -a ≤ ((-f) k : ℝ)} = {k | a ≤ (f k : ℝ)}ᶜ := Set.ext fun k => by
    simp only [Pi.neg_apply, Int.cast_neg, neg_le_neg_iff, Set.mem_ofPred_eq, Set.mem_compl_iff,
      not_le]
    exact (le_iff_lt_or_eq).trans (or_iff_left fun e => ha ⟨f k, e⟩)
  show IsCompl (F.E {k | a ≤ (f k : ℝ)}) (F.E {k | -a ≤ ((-f) k : ℝ)})
  rw [e]; exact F.matrix_linear_eq_lem_7096 _
theorem witt_subspace_exists_lem_6 (f : I → ℤ) : ∃ R : ℕ, ∀ k, |f k| ≤ R := by
  refine ⟨∑ k, (f k).natAbs, fun k => ?_⟩
  rw [Int.abs_eq_natAbs]
  exact_mod_cast Finset.single_le_sum (f := fun k => (f k).natAbs) (fun _ _ => Nat.zero_le _)
    (Finset.mem_univ k)
theorem matrix_linear_eq_lem_11694 (f : I → ℤ) : ∃ c : ConvexMeasureNs2026.ConvexMeasureNs20 M, F.CoreArithmeticNs42 c f := by
  obtain ⟨R, hR⟩ := witt_subspace_exists_lem_6 f
  exact (F.core_arithmetic_exists_of_abs_lem hR).imp fun _ h => h.2
end ArtinGaloisNs1612
end PlacedTensorLiouville.MatrixLinearNs370.CoreArithmeticNs154
