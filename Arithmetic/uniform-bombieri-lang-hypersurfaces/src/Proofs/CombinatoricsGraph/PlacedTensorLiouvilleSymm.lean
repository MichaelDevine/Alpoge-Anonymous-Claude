module

public import Proofs.ConvexMeasure.PlacedTensorLiouvilleCombinatoricsGraphEq
import Proofs.CombinatoricsGraph.ConvexMeasureNs1990ConvexMeasureNe
import Proofs.ConvexMeasure.PlacedTensorLiouvilleConvexMeasureTypeclass

@[expose] public section

open MeasureTheory Filter Topology
open scoped NNReal ENNReal BigOperators
noncomputable section
namespace PlacedTensorLiouville
set_option warn.classDefReducibility false
universe u

set_option linter.unusedSectionVars false
variable {N : Type} [ConvexMeasureTypeclass N] [DecidableEq N]

namespace ConvexMeasureNs406
open ConvexMeasureNs1990
variable {I I' : Finset N} {x x' y : ConvexMeasureNs406 N}
theorem CombinatoricsGraphNs962.symm (h : CombinatoricsGraphNs962 I x x') : CombinatoricsGraphNs962 I x' x := disjoint_eq_lem_20 h
theorem ConvexMeasureNs1992.combinatorics_graph_prop_lem_1300 (h : x.ConvexMeasureNs1992 I) {ξ val_fld_48 : ℝ} (hξ : 0 < ξ) (h_step_hyp_30254 : 0 < val_fld_48) :
    CombinatoricsGraphNs962 I (x.tensorLiouvilleDef_6 ξ) (x.tensorLiouvilleDef_6 val_fld_48) :=
  ⟨h.tensorLiouvilleDef_6 hξ, h.tensorLiouvilleDef_6 h_step_hyp_30254, fun _ _ => (tendsto_eq_lem_276 h).2.2 _ _⟩
theorem ConvexMeasureNs1992.combinatorics_graph_eq_lem_4736 (h : x.ConvexMeasureNs1992 I) : CombinatoricsGraphNs962 I x mvpoly_poly_eq_lem_20 :=
  ⟨h, combinatorics_graph_prop_lem_654, fun s t => combinatorics_graph_le_lem_558 (I := I) t ▸ combinatorics_graph_le_lem_1768 (combinatorics_graph_eq_lem_1532 x I s) _⟩
theorem CombinatoricsGraphNs962.lift' (h : CombinatoricsGraphNs962 I x x') {ϱ h_step_hyp_29182 : ℝ} (h_lt_hyp_82 : 0 ≤ ϱ) (h_le_hyp_3258 : 0 ≤ h_step_hyp_29182) :
    CombinatoricsGraphNs962 I (x.lift ϱ I) (x'.lift h_step_hyp_29182 I) :=
  ⟨h.1.lift h_lt_hyp_82, h.2.1.lift h_le_hyp_3258, fun s t => by rw [combinatorics_graph_le_lem_1844, combinatorics_graph_le_lem_1844]; exact h.2.2 _ _⟩
theorem ConvexMeasureNs1992.combinatorics_graph_prop_lem_1030 (h : x.ConvexMeasureNs1992 I) {ϱ h_step_hyp_29182 : ℝ} (h_lt_hyp_82 : 0 ≤ ϱ) (h_le_hyp_3258 : 0 ≤ h_step_hyp_29182) :
    CombinatoricsGraphNs962 I (x.lift ϱ I) (x.lift h_step_hyp_29182 I) ∧ CombinatoricsGraphNs962 I (x.lift ϱ I) (F (coreArithmeticDef_826 I)) ∧
      CombinatoricsGraphNs962 I x (ArtinGaloisNs2422 ⊤ I) :=
  ⟨(tendsto_eq_lem_276 h).lift' h_lt_hyp_82 h_le_hyp_3258,
    ⟨h.lift h_lt_hyp_82, convex_measure_eq_lem_6660 le_rfl, fun s t => combinatorics_graph_le_lem_2618 (I := I) t ▸ combinatorics_graph_le_lem_1768 (combinatorics_graph_eq_lem_1532 _ I s) _⟩,
    ⟨h, convex_measure_eq_lem_4354 le_top, fun s t => combinatorics_graph_le_lem_58 (I := I) t ▸ combinatorics_graph_le_lem_1768 (combinatorics_graph_eq_lem_1532 x I s) _⟩⟩
theorem CombinatoricsGraphNs962.lift (h : CombinatoricsGraphNs962 I x x') {ϱ : ℝ} (h_lt_hyp_82 : 0 ≤ ϱ) :
    CombinatoricsGraphNs962 I (x.lift ϱ I) (x'.lift ϱ I) ∧ integralDef_16 I (x.lift ϱ I) (x'.lift ϱ I) = integralDef_16 I x x' := by
  refine ⟨h.lift' h_lt_hyp_82 h_lt_hyp_82, congrArg Real.sqrt (ConvexMeasureNs1990.integral_eq_lem_2 fun r hr => ?_)⟩
  rw [combinatorics_graph_eq_lem_6134 h.1 ϱ hr, combinatorics_graph_eq_lem_6134 h.2.1 ϱ hr, add_sub_add_left_eq_sub]
theorem combinatorics_graph_eq_lem_6022 (x x' : ConvexMeasureNs406 N) {ξ val_fld_48 : ℝ} (hξ : 0 < ξ) (h_step_hyp_30254 : 0 < val_fld_48) :
    integralDef_18 I (x.tensorLiouvilleDef_6 ξ) (x'.tensorLiouvilleDef_6 val_fld_48) = ξ * val_fld_48 * integralDef_18 I x x' := by
  simp only [integralDef_18, combinatorics_graph_mem_lem_116 _ hξ, combinatorics_graph_mem_lem_116 _ h_step_hyp_30254, mul_mul_mul_comm ξ _ val_fld_48,
    intervalIntegral.integral_const_mul]
theorem CombinatoricsGraphNs962.tensorLiouvilleDef_6 (h : CombinatoricsGraphNs962 I x x') {ξ val_fld_48 : ℝ} (hξ : 0 < ξ) (h_step_hyp_30254 : 0 < val_fld_48) :
    CombinatoricsGraphNs962 I (x.tensorLiouvilleDef_6 ξ) (x'.tensorLiouvilleDef_6 val_fld_48) ∧ integralDef_18 I (x.tensorLiouvilleDef_6 ξ) (x'.tensorLiouvilleDef_6 val_fld_48) = ξ * val_fld_48 * integralDef_18 I x x' :=
  ⟨⟨h.1.tensorLiouvilleDef_6 hξ, h.2.1.tensorLiouvilleDef_6 h_step_hyp_30254, fun _ _ => h.2.2 _ _⟩, combinatorics_graph_eq_lem_6022 x x' hξ h_step_hyp_30254⟩
theorem combinatorics_graph_eq_lem_3946 {Y Y' : ConvexMeasureNs106 N} (h : Y.ArtinGaloisNs2186 I) (le : Y ≤ Y') :
    CombinatoricsGraphNs962 I (F Y) (F Y') ∧ integralDef_18 I (F Y) (F Y') = artinGaloisDef_934 I Y' := by
  have h' : Y'.ArtinGaloisNs2186 I := h.trans le
  refine ⟨⟨convex_measure_eq_lem_6660 h, convex_measure_eq_lem_6660 h', fun s t => ?_⟩, combinatorics_graph_eq_lem_4840 h le⟩
  rw [combinatorics_graph_le_lem_1252 h, combinatorics_graph_le_lem_1252 h']
  split_ifs
  exacts [.inl le_rfl, .inl h', .inl le_top, .inr h, .inl le, .inl le_top, .inr le_top, .inr le_top, .inl le_rfl]
theorem combinatorics_graph_eq_lem_4726 (h : CombinatoricsGraphNs962 I x x') (h' : CombinatoricsGraphNs962 I' x x') : integralDef_18 I x x' = integralDef_18 I' x x' :=
  (combinatorics_graph_eq_lem_866 (h.1.convex_measure_eq_lem_2 h'.1) (h.2.1.convex_measure_eq_lem_2 h'.2.1) Finset.inter_subset_left h).trans
    (combinatorics_graph_eq_lem_866 (h.1.convex_measure_eq_lem_2 h'.1) (h.2.1.convex_measure_eq_lem_2 h'.2.1) Finset.inter_subset_right h').symm
theorem combinatorics_graph_eq_lem_2322 (I : Finset N) (x x' : ConvexMeasureNs406 N) : integralDef_18 I x x' = integralDef_18 I x' x := by
  simp only [integralDef_18, mul_comm]
theorem combinatorics_graph_eq_lem_4506 (h : x.ConvexMeasureNs1992 I) (h' : x'.ConvexMeasureNs1992 I) :
    integralDef_16 I x x' ^ 2 = integralDef_18 I x x + integralDef_18 I x' x' - 2 * integralDef_18 I x x' := by
  have := (combinatorics_graph_prop_lem_824 h).integral_eq_lem_212 (combinatorics_graph_prop_lem_824 h') 1
  simp only [one_mul, one_pow, mul_one] at this
  rw [integralDef_16, Real.sq_sqrt (intervalIntegral.integral_nonneg (log_le_lem_810 _ _) fun _ _ => sq_nonneg _)]
  exact this
theorem combinatorics_graph_le_lem_2886 (h : x.ConvexMeasureNs1992 I) (h' : x'.ConvexMeasureNs1992 I) :
    integralDef_18 I x x' ^ 2 ≤ integralDef_18 I x x * integralDef_18 I x' x' := (combinatorics_graph_prop_lem_824 h).integral_le_lem_34 (combinatorics_graph_prop_lem_824 h')
set_option linter.unusedVariables false in
theorem combinatorics_graph_eq_lem_6142 (h : x.ConvexMeasureNs1992 I) (h' : x'.ConvexMeasureNs1992 I) {ϱ : ℝ} (h_lt_hyp_82 : 0 ≤ ϱ) :
    integralDef_18 I (x.lift ϱ I) x' = ϱ * integralDef_18 I (F (coreArithmeticDef_826 I)) x' + integralDef_18 I x x' := by
  have top := ((combinatorics_graph_prop_lem_824 (convex_measure_eq_lem_6660 (I := I) le_rfl)).integrable_eq_lem_60 (combinatorics_graph_prop_lem_824 h')).const_mul ϱ
  have pair := (combinatorics_graph_prop_lem_824 h).integrable_eq_lem_60 (combinatorics_graph_prop_lem_824 h')
  simp only [← combinatorics_graph_eq_lem_4082] at top pair
  rw [integralDef_18, integralDef_18, integralDef_18, ← intervalIntegral.integral_const_mul, ← intervalIntegral.integral_add top pair]
  refine ConvexMeasureNs1990.integral_eq_lem_2 fun r hr => ?_
  rw [combinatorics_graph_eq_lem_6134 h ϱ hr, combinatorics_graph_eq_lem_5512 combinatorics_graph_le_lem_2618 hr, one_mul, add_mul]
set_option linter.unusedVariables false in
theorem combinatorics_graph_eq_lem_488 (h : x.ConvexMeasureNs1992 I) : integralDef_18 I (ArtinGaloisNs2422 ⊤ I) x = -integralDef_18 I (F (coreArithmeticDef_826 I)) x := by
  rw [integralDef_18, integralDef_18, ← intervalIntegral.integral_neg]
  refine ConvexMeasureNs1990.integral_eq_lem_2 fun r hr => ?_
  rw [combinatorics_graph_eq_lem_5512 combinatorics_graph_le_lem_58 hr, combinatorics_graph_eq_lem_5512 combinatorics_graph_le_lem_2618 hr, neg_mul]

open Classical in
def norm (x : ConvexMeasureNs406 N) : ℝ := if h : x.CombinatoricsGraphNs34 then √(integralDef_18 h.choose x x) else 0
theorem abs_iff_lem (x : ConvexMeasureNs406 N) : 0 ≤ x.norm := by
  rw [norm]
  split_ifs
  exacts [Real.sqrt_nonneg _, le_rfl]
theorem ConvexMeasureNs1992.combinatorics_graph_eq_lem (h : x.ConvexMeasureNs1992 I) : x.norm ^ 2 = integralDef_18 I x x := by
  have plus : x.CombinatoricsGraphNs34 := ⟨I, h⟩
  rw [norm, dite_eq_left plus, combinatorics_graph_eq_lem_4726 (tendsto_eq_lem_276 plus.choose_spec) (tendsto_eq_lem_276 h), Real.sq_sqrt]
  exact intervalIntegral.integral_nonneg (log_le_lem_810 _ _) fun _ _ => mul_self_nonneg _
theorem abs_eq_zero_lem_434 : (mvpoly_poly_eq_lem_20 : ConvexMeasureNs406 N).norm = 0 :=
  pow_eq_zero_iff two_ne_zero |>.1 ((combinatorics_graph_prop_lem_654 (I := ∅)).combinatorics_graph_eq_lem.trans (combinatorics_graph_eq_zero_lem_522 _))
theorem CombinatoricsGraphNs34.inf_place_abs_iff_lem (h : x.CombinatoricsGraphNs34) : x.norm = 0 ↔ x = mvpoly_poly_eq_lem_20 := by
  obtain ⟨I, h⟩ := h
  exact ⟨fun h₀ => combinatorics_graph_eq_lem_5532 h (by rw [← h.combinatorics_graph_eq_lem, h₀, zero_pow two_ne_zero]),
    fun h₀ => h₀ ▸ abs_eq_zero_lem_434⟩
theorem CombinatoricsGraphNs34.combinatorics_graph_eq_lem_6066 (h : x.CombinatoricsGraphNs34) {ξ : ℝ} (hξ : 0 < ξ) : (x.tensorLiouvilleDef_6 ξ).norm = ξ * x.norm := by
  obtain ⟨I, h⟩ := h
  rw [← pow_left_inj₀ (abs_iff_lem _) (mul_nonneg hξ.le (abs_iff_lem _)) two_ne_zero, (h.tensorLiouvilleDef_6 hξ).combinatorics_graph_eq_lem,
    combinatorics_graph_eq_lem_6022 x x hξ hξ, mul_pow, h.combinatorics_graph_eq_lem, sq]
theorem CombinatoricsGraphNs34.combinatorics_graph_eq_lem_2400 (h : x.CombinatoricsGraphNs34) {g : Equiv.Perm (ConvexMeasureStruct2 N)} (hg : ConvexMeasureNs1526 g) : (x.move g).norm = x.norm := by
  obtain ⟨I, h⟩ := h
  obtain ⟨J, hg⟩ := hg
  have on : x.ConvexMeasureNs1992 (I ∪ J) := h.convex_measure_eq_lem_60 Finset.subset_union_left
  have core_arithmetic_eq_lem_22754 : Renaming g (I ∪ J) := hg.mono Finset.subset_union_right
  rw [← pow_left_inj₀ (abs_iff_lem _) (abs_iff_lem _) two_ne_zero, on.combinatorics_graph_eq_lem,
    (on.move core_arithmetic_eq_lem_22754.convex_measure_eq_lem_6970.1 core_arithmetic_eq_lem_22754.convex_measure_eq_lem_6970.2).combinatorics_graph_eq_lem, integralDef_18, integralDef_18, combinatorics_graph_eq_zero_lem_258 core_arithmetic_eq_lem_22754]
theorem combinatorics_graph_eq_of_disjoint_lem (h : x.ConvexMeasureNs1992 I) (h' : x'.ConvexMeasureNs1992 I') (hd : Disjoint I I') :
    (x.add x').norm ^ 2 = x.norm ^ 2 + x'.norm ^ 2 := by
  rw [(h.add h' hd).combinatorics_graph_eq_lem, h.combinatorics_graph_eq_lem, h'.combinatorics_graph_eq_lem, combinatorics_graph_eq_of_disjoint_lem_44 h h' hd]
theorem ConvexMeasureNs1992.abs_eq_lem_1332 (h : x.ConvexMeasureNs1992 I) {ξ val_fld_48 : ℝ} (hξ : 0 < ξ) (h_step_hyp_30254 : 0 < val_fld_48) :
    integralDef_16 I (x.tensorLiouvilleDef_6 ξ) (x.tensorLiouvilleDef_6 val_fld_48) = |ξ - val_fld_48| * x.norm := by
  rw [← pow_left_inj₀ (show 0 ≤ integralDef_16 I _ _ from Real.sqrt_nonneg _) (mul_nonneg (abs_nonneg _) (abs_iff_lem _))
    two_ne_zero, combinatorics_graph_eq_lem_4506 (h.tensorLiouvilleDef_6 hξ) (h.tensorLiouvilleDef_6 h_step_hyp_30254), combinatorics_graph_eq_lem_6022 x x hξ hξ, combinatorics_graph_eq_lem_6022 x x h_step_hyp_30254 h_step_hyp_30254,
    combinatorics_graph_eq_lem_6022 x x hξ h_step_hyp_30254, mul_pow, sq_abs, h.combinatorics_graph_eq_lem]
  ring
theorem ConvexMeasureNs1992.sqrt_disjoint_sum_le_lem (h : x.ConvexMeasureNs1992 I) : integralDef_16 I x mvpoly_poly_eq_lem_20 = x.norm := by
  rw [← pow_left_inj₀ (show 0 ≤ integralDef_16 I _ _ from Real.sqrt_nonneg _) (abs_iff_lem _) two_ne_zero,
    combinatorics_graph_eq_lem_4506 h combinatorics_graph_prop_lem_654, combinatorics_graph_eq_zero_lem_522, combinatorics_graph_eq_zero_lem_522, h.combinatorics_graph_eq_lem]
  ring

theorem sum_mem_of_disjoint_lem {J : Type} (s : Finset J) (x : J → ConvexMeasureNs406 N) (A : J → Finset N) (h : ∀ j ∈ s, (x j).ConvexMeasureNs1992 (A j))
    (hd : (s : Set J).PairwiseDisjoint A) : (core_arithmetic_prop_lem_8 s x).norm ^ 2 = ∑ j ∈ s, (x j).norm ^ 2 := by
  classical
  induction s using Finset.induction_on with
  | empty => rw [convex_measure_eq_lem_6, abs_eq_zero_lem_434, Finset.sum_empty, zero_pow two_ne_zero]
  | insert j s hj ih =>
    have sub : (s : Set J) ⊆ (insert j s : Finset J) := Finset.coe_subset.2 (Finset.subset_insert j s)
    have on : ∀ k ∈ s, (x k).ConvexMeasureNs1992 (A k) := fun k hk => h k (sub hk)
    have lin_indep_submodule_disjoint_exists_lem : Disjoint (A j) (s.biUnion A) := (Finset.disjoint_biUnion_right _ _ _).2 fun k hk =>
      hd (Finset.mem_insert_self j s) (sub hk) fun e => hj (e ▸ hk)
    rw [convex_measure_eq_lem_114, combinatorics_graph_eq_of_disjoint_lem (h j (Finset.mem_insert_self j s)) (convex_measure_prop_of_disjoint_lem_14 s x A on (hd.subset sub)) lin_indep_submodule_disjoint_exists_lem,
      ih on (hd.subset sub), Finset.sum_insert hj]
end ConvexMeasureNs406

open ConvexMeasureNs406 in
theorem ConvexMeasureNs2000.core_arithmetic_eq_lem_204 {m : ℕ} (c : ConvexMeasureNs2000 m) {x : Fin m → ConvexMeasureNs406 CombinatoricsGraphNs16}
    (h : ∀ j, (x j).ConvexMeasureNs1992 (c.I j)) :
    (c.pow x).norm = (ConvexMeasureNs406.convexMeasureDef_762 (List.ofFn x)).norm := by
  have IsMatrixLePred24 : ∀ {j j'} (k : Fin (c.q j)) (k' : Fin (c.q j')), (⟨j, k⟩ : Σ j, Fin (c.q j)) ≠ ⟨j', k'⟩ →
      Disjoint (c.I' j k) (c.I' j' k') := fun _ _ ne => c.val_fld_254 ne
  have inner : ∀ j, ((Finset.univ : Finset (Fin (c.q j))) : Set _).PairwiseDisjoint (c.I' j) :=
    fun j k _ k' _ ne => IsMatrixLePred24 k k' fun e => ne (by simpa using e)
  have copy : ∀ j k, ((x j).move (c.g j k).1).ConvexMeasureNs1992 (c.I' j k) := fun j k => (h j).move (c.core_arithmetic_exists_lem_1016 j k) (c.prop_fld_552 j k)
  have block : ∀ j, (core_arithmetic_prop_lem_8 Finset.univ fun k => (x j).move (c.g j k).1).ConvexMeasureNs1992 (Finset.univ.biUnion (c.I' j)) :=
    fun j => convex_measure_prop_of_disjoint_lem_14 _ _ _ (fun k _ => copy j k) (inner j)
  have q_pos : ∀ j, (0 : ℝ) < c.q j := fun j => Nat.cast_pos.2 (c.pos j)
  have prop_fld_66 : ∀ j, 0 < 1 / √(c.q j) := fun j => one_div_pos.2 (Real.sqrt_pos.2 (q_pos j))
  have ncard_abs_lt_of_card_lem : ((Finset.univ : Finset (Fin m)) : Set _).PairwiseDisjoint fun j => Finset.univ.biUnion (c.I' j) :=
    fun j _ j' _ ne => (Finset.disjoint_biUnion_left _ _ _).2 fun k _ => (Finset.disjoint_biUnion_right _ _ _).2
      fun k' _ => IsMatrixLePred24 k k' fun e => ne (congrArg Sigma.fst e)
  simp only [ConvexMeasureNs2000.pow, abs_lt_lem_82]
  rw [← pow_left_inj₀ (ConvexMeasureNs406.abs_iff_lem _) (ConvexMeasureNs406.abs_iff_lem _) two_ne_zero,
    sum_mem_of_disjoint_lem _ _ _ (fun j _ => (block j).tensorLiouvilleDef_6 (prop_fld_66 j)) ncard_abs_lt_of_card_lem,
    sum_mem_of_disjoint_lem _ _ c.I (fun j _ => h j) fun j _ j' _ ne => c.lin_indep_submodule_disjoint_exists_lem ne]
  refine Finset.sum_congr rfl fun j _ => ?_
  rw [CombinatoricsGraphNs34.combinatorics_graph_eq_lem_6066 ⟨_, block j⟩ (prop_fld_66 j), mul_pow, sum_mem_of_disjoint_lem _ _ _ (fun k _ => copy j k) (inner j)]
  simp only [fun k => CombinatoricsGraphNs34.combinatorics_graph_eq_lem_2400 ⟨_, h j⟩ (c.g j k).2]
  rw [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul, div_pow, Real.sq_sqrt (q_pos j).le,
    one_pow, ← mul_assoc, one_div_mul_cancel (q_pos j).ne', one_mul]

open ConvexMeasureNs406 in
theorem ConvexMeasureNs1854.combinatorics_graph_eq_lem_434 (W : ConvexMeasureNs1854) {x : ConvexMeasureNs406 CombinatoricsGraphNs16} (h : x.CombinatoricsGraphNs34) : (W.MatrixLinearNs98 x).norm = x.norm := by
  obtain ⟨I, h⟩ := h
  have copy : ∀ c, (x.IsSumEqPred c).norm = x.norm := fun c => by
    obtain ⟨g, -, -, hg⟩ := convex_measure_eq_lem_6410 c I
    rw [hg x h, CombinatoricsGraphNs34.combinatorics_graph_eq_lem_2400 ⟨I, h⟩ g.2]
  have IsMatrixLePred24 : (W.s : Set ℕ).PairwiseDisjoint fun c => I.image (CombinatoricsGraphNs16.IsCoreArithmeticEqPred10 c) := fun c _ c' _ ne =>
    Finset.disjoint_left.2 fun n hn hn' => by
      obtain ⟨a, -, rfl⟩ := Finset.mem_image.1 hn
      obtain ⟨b, -, e⟩ := Finset.mem_image.1 hn'
      exact ne (CombinatoricsGraphNs16.matrix_linear_iff_lem_848 e).1.symm
  rw [← pow_left_inj₀ (ConvexMeasureNs406.abs_iff_lem _) (ConvexMeasureNs406.abs_iff_lem _) two_ne_zero, ConvexMeasureNs1854.MatrixLinearNs98,
    sum_mem_of_disjoint_lem _ _ _ (fun c hc => (h.IsSumEqPred c).tensorLiouvilleDef_6 (W.pos c hc)) IsMatrixLePred24,
    Finset.sum_congr rfl fun c hc => by rw [CombinatoricsGraphNs34.combinatorics_graph_eq_lem_6066 ⟨_, h.IsSumEqPred c⟩ (W.pos c hc), copy, mul_pow],
    ← Finset.sum_mul, W.sq, one_mul]

end PlacedTensorLiouville
