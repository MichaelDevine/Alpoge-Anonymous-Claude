module
public import Proofs.ConvexMeasure.PlacedTensorLiouvilleCombinatoricsGraphEqPart2
import Proofs.ConvexMeasure.ConvexMeasureNs1990ConvexMeasureNe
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

private lemma combinatorics_graph_eq_zero_lem_416 {r : ℝ} (hr : r ∈ Set.Ioc 0 (artinGaloisDef_934 I (coreArithmeticDef_826 I))) : (F (coreArithmeticDef_826 I)).artinGaloisDef_40 I r = 1 := by
  rw [combinatorics_graph_le_lem_3052 le_rfl hr]; simp [hr.2]

private lemma witt_subspace_eq_lem_3194 {r : ℝ} (hr : r ∈ Set.Ioc 0 (artinGaloisDef_934 I (coreArithmeticDef_826 I))) : (mvpoly_poly_eq_lem_20 : ConvexMeasureNs406 N).artinGaloisDef_40 I r = 0 := by
  rw [mvpoly_poly_eq_lem_20, combinatorics_graph_le_lem_3052 le_top hr, combinatorics_graph_eq_zero_lem_530]; simp [not_le.2 hr.1]

private lemma combinatorics_graph_eq_lem_4478 {r : ℝ} (hr : r ∈ Set.Ioc 0 (artinGaloisDef_934 I (coreArithmeticDef_826 I))) : (ArtinGaloisNs2422 ⊤ I).artinGaloisDef_40 I r = -1 := by
  have e := combinatorics_graph_eq_lem_6134 (convex_measure_eq_lem_4354 (I := I) le_top) 1 hr
  rw [disjoint_le_lem_20, witt_subspace_eq_lem_3194 hr] at e
  linarith

private lemma convex_measure_le_lem_1726 (I : Finset N) (x : ConvexMeasureNs406 N) : 0 ≤ integralDef_18 I x x :=
  intervalIntegral.integral_nonneg (log_le_lem_810 _ _) fun _ _ => mul_self_nonneg _

theorem CombinatoricsGraphNs962.symm (h : CombinatoricsGraphNs962 I x x') : CombinatoricsGraphNs962 I x' x := disjoint_eq_lem_20 h

theorem ConvexMeasureNs1992.combinatorics_graph_prop_lem_1300 (h : x.ConvexMeasureNs1992 I) {ξ val_fld_48 : ℝ} (hξ : 0 < ξ) (h_step_hyp_30254 : 0 < val_fld_48) :
    CombinatoricsGraphNs962 I (x.tensorLiouvilleDef_6 ξ) (x.tensorLiouvilleDef_6 val_fld_48) :=
  ⟨h.tensorLiouvilleDef_6 hξ, h.tensorLiouvilleDef_6 h_step_hyp_30254, fun s t =>
    (le_total (s / ξ) (t / val_fld_48)).imp (fun e => mono_lt_lem_2 h e) fun e => mono_lt_lem_2 h e⟩

theorem ConvexMeasureNs1992.combinatorics_graph_eq_lem_4736 (h : x.ConvexMeasureNs1992 I) : CombinatoricsGraphNs962 I x mvpoly_poly_eq_lem_20 :=
  ⟨h, combinatorics_graph_prop_lem_654, fun s t => by rw [combinatorics_graph_le_lem_558]; exact combinatorics_graph_le_lem_1768 (combinatorics_graph_eq_lem_1532 x I s) _⟩

theorem CombinatoricsGraphNs962.lift' (h : CombinatoricsGraphNs962 I x x') {ϱ h_step_hyp_29182 : ℝ} (h_lt_hyp_82 : 0 ≤ ϱ) (h_le_hyp_3258 : 0 ≤ h_step_hyp_29182) :
    CombinatoricsGraphNs962 I (x.lift ϱ I) (x'.lift h_step_hyp_29182 I) :=
  ⟨h.1.lift h_lt_hyp_82, h.2.1.lift h_le_hyp_3258, fun s t => by rw [combinatorics_graph_le_lem_1844, combinatorics_graph_le_lem_1844]; exact h.2.2 _ _⟩

theorem ConvexMeasureNs1992.combinatorics_graph_prop_lem_1030 (h : x.ConvexMeasureNs1992 I) {ϱ h_step_hyp_29182 : ℝ} (h_lt_hyp_82 : 0 ≤ ϱ) (h_le_hyp_3258 : 0 ≤ h_step_hyp_29182) :
    CombinatoricsGraphNs962 I (x.lift ϱ I) (x.lift h_step_hyp_29182 I) ∧ CombinatoricsGraphNs962 I (x.lift ϱ I) (F (coreArithmeticDef_826 I)) ∧
      CombinatoricsGraphNs962 I x (ArtinGaloisNs2422 ⊤ I) :=
  ⟨tendsto_eq_lem_276 h |>.lift' h_lt_hyp_82 h_le_hyp_3258,
    ⟨h.lift h_lt_hyp_82, convex_measure_eq_lem_6660 le_rfl, fun s t => by rw [combinatorics_graph_le_lem_2618]; exact combinatorics_graph_le_lem_1768 (combinatorics_graph_eq_lem_1532 _ I s) _⟩,
    ⟨h, convex_measure_eq_lem_4354 le_top, fun s t => by rw [combinatorics_graph_le_lem_58]; exact combinatorics_graph_le_lem_1768 (combinatorics_graph_eq_lem_1532 x I s) _⟩⟩

theorem CombinatoricsGraphNs962.lift (h : CombinatoricsGraphNs962 I x x') {ϱ : ℝ} (h_lt_hyp_82 : 0 ≤ ϱ) :
    CombinatoricsGraphNs962 I (x.lift ϱ I) (x'.lift ϱ I) ∧ integralDef_16 I (x.lift ϱ I) (x'.lift ϱ I) = integralDef_16 I x x' := by
  refine ⟨h.lift' h_lt_hyp_82 h_lt_hyp_82, ?_⟩
  unfold integralDef_16
  rw [integral_eq_lem_2 fun r hr => by rw [combinatorics_graph_eq_lem_6134 h.1 ϱ hr, combinatorics_graph_eq_lem_6134 h.2.1 ϱ hr, add_sub_add_left_eq_sub]]

theorem combinatorics_graph_eq_lem_6022 (x x' : ConvexMeasureNs406 N) {ξ val_fld_48 : ℝ} (hξ : 0 < ξ) (h_step_hyp_30254 : 0 < val_fld_48) :
    integralDef_18 I (x.tensorLiouvilleDef_6 ξ) (x'.tensorLiouvilleDef_6 val_fld_48) = ξ * val_fld_48 * integralDef_18 I x x' := by
  simp only [integralDef_18, combinatorics_graph_mem_lem_116 _ hξ, combinatorics_graph_mem_lem_116 _ h_step_hyp_30254, ← intervalIntegral.integral_const_mul]
  congr 1; ext r; ring

theorem CombinatoricsGraphNs962.tensorLiouvilleDef_6 (h : CombinatoricsGraphNs962 I x x') {ξ val_fld_48 : ℝ} (hξ : 0 < ξ) (h_step_hyp_30254 : 0 < val_fld_48) :
    CombinatoricsGraphNs962 I (x.tensorLiouvilleDef_6 ξ) (x'.tensorLiouvilleDef_6 val_fld_48) ∧ integralDef_18 I (x.tensorLiouvilleDef_6 ξ) (x'.tensorLiouvilleDef_6 val_fld_48) = ξ * val_fld_48 * integralDef_18 I x x' :=
  ⟨⟨h.1.tensorLiouvilleDef_6 hξ, h.2.1.tensorLiouvilleDef_6 h_step_hyp_30254, fun s t => h.2.2 (s / ξ) (t / val_fld_48)⟩, combinatorics_graph_eq_lem_6022 x x' hξ h_step_hyp_30254⟩

theorem combinatorics_graph_eq_lem_3946 {Y Y' : ConvexMeasureNs106 N} (h : Y.ArtinGaloisNs2186 I) (le : Y ≤ Y') :
    CombinatoricsGraphNs962 I (F Y) (F Y') ∧ integralDef_18 I (F Y) (F Y') = artinGaloisDef_934 I Y' := by
  have h' : Y'.ArtinGaloisNs2186 I := le_trans h le
  refine ⟨⟨convex_measure_eq_lem_6660 h, convex_measure_eq_lem_6660 h', fun s t => ?_⟩, combinatorics_graph_eq_lem_4840 h le⟩
  rw [combinatorics_graph_le_lem_1252 h, combinatorics_graph_le_lem_1252 h']
  split_ifs <;> first
    | exact Or.inl le_rfl | exact Or.inl le | exact Or.inl h | exact Or.inl h' | exact Or.inl le_top
    | exact Or.inr h | exact Or.inr h' | exact Or.inr le_top

theorem combinatorics_graph_eq_lem_4726 (h : CombinatoricsGraphNs962 I x x') (h' : CombinatoricsGraphNs962 I' x x') : integralDef_18 I x x' = integralDef_18 I' x x' := by
  have hx := h.1.convex_measure_eq_lem_2 h'.1
  have hx' := h.2.1.convex_measure_eq_lem_2 h'.2.1
  rw [combinatorics_graph_eq_lem_866 hx hx' Finset.inter_subset_left h, combinatorics_graph_eq_lem_866 hx hx' Finset.inter_subset_right h']

theorem combinatorics_graph_eq_lem_2322 (I : Finset N) (x x' : ConvexMeasureNs406 N) : integralDef_18 I x x' = integralDef_18 I x' x := by
  simp only [integralDef_18]; congr 1; ext r; ring

private lemma integral_eq_lem_76 (I : Finset N) (x x' : ConvexMeasureNs406 N) :
    integralDef_18 I x x' = ∫ r in (0 : ℝ)..artinGaloisDef_934 I (coreArithmeticDef_826 I), IsAbsIffPred46 (convex_measure_ne_zero_lem_166 I x) r * IsAbsIffPred46 (convex_measure_ne_zero_lem_166 I x') r := by
  simp only [integralDef_18, combinatorics_graph_eq_lem_4082]

theorem combinatorics_graph_eq_lem_4506 (h : x.ConvexMeasureNs1992 I) (h' : x'.ConvexMeasureNs1992 I) :
    integralDef_16 I x x' ^ 2 = integralDef_18 I x x + integralDef_18 I x' x' - 2 * integralDef_18 I x x' := by
  rw [integralDef_16, Real.sq_sqrt (intervalIntegral.integral_nonneg (log_le_lem_810 _ _) fun _ _ => sq_nonneg _)]
  simp only [integral_eq_lem_76, combinatorics_graph_eq_lem_4082]
  have := (combinatorics_graph_prop_lem_824 h).integral_eq_lem_212 (combinatorics_graph_prop_lem_824 h') 1
  simp only [one_mul, one_pow, mul_one] at this
  rw [this]

theorem combinatorics_graph_le_lem_2886 (h : x.ConvexMeasureNs1992 I) (h' : x'.ConvexMeasureNs1992 I) :
    integralDef_18 I x x' ^ 2 ≤ integralDef_18 I x x * integralDef_18 I x' x' := by
  simp only [integral_eq_lem_76]; exact (combinatorics_graph_prop_lem_824 h).integral_le_lem_34 (combinatorics_graph_prop_lem_824 h')

set_option linter.unusedVariables false in
theorem combinatorics_graph_eq_lem_6142 (h : x.ConvexMeasureNs1992 I) (h' : x'.ConvexMeasureNs1992 I) {ϱ : ℝ} (h_lt_hyp_82 : 0 ≤ ϱ) :
    integralDef_18 I (x.lift ϱ I) x' = ϱ * integralDef_18 I (F (coreArithmeticDef_826 I)) x' + integralDef_18 I x x' := by
  have e : integralDef_18 I (x.lift ϱ I) x' = ∫ r in (0 : ℝ)..artinGaloisDef_934 I (coreArithmeticDef_826 I),
      (ϱ * ((F (coreArithmeticDef_826 I)).artinGaloisDef_40 I r * x'.artinGaloisDef_40 I r) + x.artinGaloisDef_40 I r * x'.artinGaloisDef_40 I r) := by
    unfold integralDef_18
    exact integral_eq_lem_2 fun r hr => by rw [combinatorics_graph_eq_lem_6134 h ϱ hr, combinatorics_graph_eq_zero_lem_416 hr]; ring
  have i₁ := (combinatorics_graph_prop_lem_824 (convex_measure_eq_lem_6660 (I := I) le_rfl)).integrable_eq_lem_60 (combinatorics_graph_prop_lem_824 h')
  have i₂ := (combinatorics_graph_prop_lem_824 h).integrable_eq_lem_60 (combinatorics_graph_prop_lem_824 h')
  simp only [← combinatorics_graph_eq_lem_4082] at i₁ i₂
  rw [e, intervalIntegral.integral_add (i₁.const_mul ϱ) i₂, intervalIntegral.integral_const_mul]
  rfl

set_option linter.unusedVariables false in
theorem combinatorics_graph_eq_lem_488 (h : x.ConvexMeasureNs1992 I) : integralDef_18 I (ArtinGaloisNs2422 ⊤ I) x = -integralDef_18 I (F (coreArithmeticDef_826 I)) x := by
  unfold integralDef_18
  rw [← intervalIntegral.integral_neg]
  exact integral_eq_lem_2 fun r hr => by rw [combinatorics_graph_eq_lem_4478 hr, combinatorics_graph_eq_zero_lem_416 hr]; ring

open Classical in
def norm (x : ConvexMeasureNs406 N) : ℝ := if h : x.CombinatoricsGraphNs34 then √(integralDef_18 h.choose x x) else 0

theorem abs_iff_lem (x : ConvexMeasureNs406 N) : 0 ≤ x.norm := by
  unfold norm
  split_ifs
  exacts [Real.sqrt_nonneg _, le_rfl]

theorem ConvexMeasureNs1992.combinatorics_graph_eq_lem (h : x.ConvexMeasureNs1992 I) : x.norm ^ 2 = integralDef_18 I x x := by
  have hp : x.CombinatoricsGraphNs34 := ⟨I, h⟩
  simp only [norm, hp, ↓reduceDIte]
  rw [Real.sq_sqrt (convex_measure_le_lem_1726 _ _)]
  exact combinatorics_graph_eq_lem_4726 (tendsto_eq_lem_276 hp.choose_spec) (tendsto_eq_lem_276 h)

private lemma sqrt_eq_zero_lem_2 {b : ℝ} (hb : 0 ≤ b) (e : x.norm ^ 2 = b ^ 2) : x.norm = b := by
  rw [← Real.sqrt_sq (abs_iff_lem x), e, Real.sqrt_sq hb]

theorem abs_eq_zero_lem_434 : (mvpoly_poly_eq_lem_20 : ConvexMeasureNs406 N).norm = 0 :=
  sqrt_eq_zero_lem_2 le_rfl <| by rw [(combinatorics_graph_prop_lem_654 (I := (∅ : Finset N))).combinatorics_graph_eq_lem, combinatorics_graph_eq_zero_lem_522]; ring

theorem CombinatoricsGraphNs34.inf_place_abs_iff_lem (h : x.CombinatoricsGraphNs34) : x.norm = 0 ↔ x = mvpoly_poly_eq_lem_20 := by
  obtain ⟨I, hI⟩ := h
  refine ⟨fun h0 => combinatorics_graph_eq_lem_5532 hI ?_, fun e => e ▸ abs_eq_zero_lem_434⟩
  rw [← hI.combinatorics_graph_eq_lem, h0]; ring

theorem CombinatoricsGraphNs34.combinatorics_graph_eq_lem_6066 (h : x.CombinatoricsGraphNs34) {ξ : ℝ} (hξ : 0 < ξ) : (x.tensorLiouvilleDef_6 ξ).norm = ξ * x.norm := by
  obtain ⟨I, hI⟩ := h
  refine sqrt_eq_zero_lem_2 (mul_nonneg hξ.le (abs_iff_lem _)) ?_
  rw [(hI.tensorLiouvilleDef_6 hξ).combinatorics_graph_eq_lem, combinatorics_graph_eq_lem_6022 _ _ hξ hξ, mul_pow, hI.combinatorics_graph_eq_lem]; ring

theorem CombinatoricsGraphNs34.combinatorics_graph_eq_lem_2400 (h : x.CombinatoricsGraphNs34) {g : Equiv.Perm (ConvexMeasureStruct2 N)} (hg : ConvexMeasureNs1526 g) : (x.move g).norm = x.norm := by
  obtain ⟨I, hI⟩ := h
  obtain ⟨J, matrix_eq_zero_lem_168⟩ := hg
  have hK := matrix_eq_zero_lem_168.mono (Finset.subset_union_right (s₁ := I))
  have hx := hI.convex_measure_eq_lem_60 (Finset.subset_union_left (s₂ := J))
  refine sqrt_eq_zero_lem_2 (abs_iff_lem _) ?_
  rw [(hx.move hK.convex_measure_eq_lem_6970.1 hK.convex_measure_eq_lem_6970.2).combinatorics_graph_eq_lem, hx.combinatorics_graph_eq_lem]
  simp only [integralDef_18, combinatorics_graph_eq_zero_lem_258 hK]

theorem combinatorics_graph_eq_of_disjoint_lem (h : x.ConvexMeasureNs1992 I) (h' : x'.ConvexMeasureNs1992 I') (hd : Disjoint I I') :
    (x.add x').norm ^ 2 = x.norm ^ 2 + x'.norm ^ 2 := by
  rw [(h.add h' hd).combinatorics_graph_eq_lem, combinatorics_graph_eq_of_disjoint_lem_44 h h' hd, h.combinatorics_graph_eq_lem, h'.combinatorics_graph_eq_lem]

theorem ConvexMeasureNs1992.abs_eq_lem_1332 (h : x.ConvexMeasureNs1992 I) {ξ val_fld_48 : ℝ} (hξ : 0 < ξ) (h_step_hyp_30254 : 0 < val_fld_48) :
    integralDef_16 I (x.tensorLiouvilleDef_6 ξ) (x.tensorLiouvilleDef_6 val_fld_48) = |ξ - val_fld_48| * x.norm := by
  have e : integralDef_16 I (x.tensorLiouvilleDef_6 ξ) (x.tensorLiouvilleDef_6 val_fld_48) = √((ξ - val_fld_48) ^ 2 * integralDef_18 I x x) := by
    simp only [integralDef_16, integralDef_18, combinatorics_graph_mem_lem_116 _ hξ, combinatorics_graph_mem_lem_116 _ h_step_hyp_30254, ← intervalIntegral.integral_const_mul]
    congr 2; ext r; ring
  rw [e, Real.sqrt_mul (sq_nonneg _), Real.sqrt_sq_eq_abs, ← h.combinatorics_graph_eq_lem, Real.sqrt_sq (abs_iff_lem _)]

theorem ConvexMeasureNs1992.sqrt_disjoint_sum_le_lem (h : x.ConvexMeasureNs1992 I) : integralDef_16 I x mvpoly_poly_eq_lem_20 = x.norm := by
  rw [← Real.sqrt_sq (abs_iff_lem x), h.combinatorics_graph_eq_lem, integralDef_16, integralDef_18]
  congr 1
  exact integral_eq_lem_2 fun r hr => by rw [witt_subspace_eq_lem_3194 hr]; ring

theorem sum_mem_of_disjoint_lem {J : Type} (s : Finset J) (x : J → ConvexMeasureNs406 N) (A : J → Finset N)
    (h : ∀ j ∈ s, (x j).ConvexMeasureNs1992 (A j))
    (hd : (s : Set J).PairwiseDisjoint A) : (core_arithmetic_prop_lem_8 s x).norm ^ 2 = ∑ j ∈ s, (x j).norm ^ 2 := by
  classical
  induction s using Finset.induction_on with
  | empty => rw [convex_measure_eq_lem_6, abs_eq_zero_lem_434]; simp
  | insert j s hj ih =>
    have hs : ∀ i ∈ s, (x i).ConvexMeasureNs1992 (A i) := fun i hi => h i (Finset.mem_insert_of_mem hi)
    have hds : (s : Set J).PairwiseDisjoint A := hd.subset (by simp)
    have hdj : Disjoint (A j) (s.biUnion A) := (Finset.disjoint_biUnion_right _ _ _).2 fun i hi =>
      hd (by simp) (by simp [hi]) fun e => hj (e ▸ hi)
    rw [convex_measure_eq_lem_114, combinatorics_graph_eq_of_disjoint_lem (h j (Finset.mem_insert_self _ _)) (convex_measure_prop_of_disjoint_lem_14 s x A hs hds) hdj, ih hs hds,
      Finset.sum_insert hj]
end ConvexMeasureNs406

open ConvexMeasureNs406 in
theorem ConvexMeasureNs2000.core_arithmetic_eq_lem_204 {m : ℕ} (c : ConvexMeasureNs2000 m) {x : Fin m → ConvexMeasureNs406 CombinatoricsGraphNs16}
    (h : ∀ j, (x j).ConvexMeasureNs1992 (c.I j)) :
    (c.pow x).norm = (ConvexMeasureNs406.convexMeasureDef_762 (List.ofFn x)).norm := by
  classical
  have hm : ∀ j k, ((x j).move (c.g j k).1).ConvexMeasureNs1992 (c.I' j k) := fun j k => (h j).move (c.core_arithmetic_exists_lem_1016 j k) (c.prop_fld_552 j k)
  have hB : ∀ j, (core_arithmetic_prop_lem_8 Finset.univ fun k => (x j).move (c.g j k).1).ConvexMeasureNs1992 (Finset.univ.biUnion (c.I' j)) := fun j =>
    convex_measure_prop_of_disjoint_lem_14 _ _ _ (fun k _ => hm j k) fun k _ k' _ hk => c.val_fld_254 fun e => hk (eq_of_heq (Sigma.mk.inj_iff.1 e).2)
  have hq : ∀ j, (0 : ℝ) < 1 / √(c.q j) := fun j => by have := c.pos j; positivity
  refine sqrt_eq_zero_lem_2 (abs_iff_lem _) ?_
  simp only [ConvexMeasureNs2000.pow, abs_lt_lem_82]
  rw [sum_mem_of_disjoint_lem _ _ _ (fun j _ => (hB j).tensorLiouvilleDef_6 (hq j)) fun j _ j' _ hj =>
      (Finset.disjoint_biUnion_left _ _ _).2 fun k _ => (Finset.disjoint_biUnion_right _ _ _).2 fun k' _ =>
        c.val_fld_254 fun e => hj (Sigma.mk.inj_iff.1 e).1,
    sum_mem_of_disjoint_lem _ _ c.I (fun j _ => h j) fun j _ j' _ hj => c.lin_indep_submodule_disjoint_exists_lem hj]
  refine Finset.sum_congr rfl fun j _ => ?_
  have polynomial_rings_eq_lem_1442 : (c.q j : ℝ) ≠ 0 := by exact_mod_cast (c.pos j).ne'
  rw [CombinatoricsGraphNs34.combinatorics_graph_eq_lem_6066 ⟨_, hB j⟩ (hq j), mul_pow, sum_mem_of_disjoint_lem _ _ _ (fun k _ => hm j k)
      fun k _ k' _ hk => c.val_fld_254 fun e => hk (eq_of_heq (Sigma.mk.inj_iff.1 e).2)]
  simp only [CombinatoricsGraphNs34.combinatorics_graph_eq_lem_2400 ⟨_, h j⟩ (c.g _ _).2, Finset.sum_const, Finset.card_univ, Fintype.card_fin,
    nsmul_eq_mul, div_pow, one_pow, Real.sq_sqrt (Nat.cast_nonneg _)]
  field_simp

open ConvexMeasureNs406 in
theorem ConvexMeasureNs1854.combinatorics_graph_eq_lem_434 (W : ConvexMeasureNs1854) {x : ConvexMeasureNs406 CombinatoricsGraphNs16} (h : x.CombinatoricsGraphNs34) : (W.MatrixLinearNs98 x).norm = x.norm := by
  obtain ⟨I, hI⟩ := h
  have hcp : ∀ c, (x.IsSumEqPred c).norm = x.norm := fun c => by
    obtain ⟨g, -, -, hg⟩ := convex_measure_eq_lem_6410 c I
    rw [hg x hI]; exact CombinatoricsGraphNs34.combinatorics_graph_eq_lem_2400 ⟨I, hI⟩ g.2
  refine sqrt_eq_zero_lem_2 (abs_iff_lem _) ?_
  rw [ConvexMeasureNs1854.MatrixLinearNs98, sum_mem_of_disjoint_lem _ _ (fun c => I.image (CombinatoricsGraphNs16.IsCoreArithmeticEqPred10 c)) (fun c hc => (hI.IsSumEqPred c).tensorLiouvilleDef_6 (W.pos c hc))
    fun c _ c' _ hcc => Finset.disjoint_left.2 fun n hn hn' => by
      obtain ⟨a, -, rfl⟩ := Finset.mem_image.1 hn
      obtain ⟨b, -, e⟩ := Finset.mem_image.1 hn'
      exact hcc (CombinatoricsGraphNs16.matrix_linear_iff_lem_848 e).1.symm]
  calc ∑ c ∈ W.s, ((x.IsSumEqPred c).tensorLiouvilleDef_6 (W.w c)).norm ^ 2 = ∑ c ∈ W.s, W.w c ^ 2 * x.norm ^ 2 :=
        Finset.sum_congr rfl fun c hc => by rw [CombinatoricsGraphNs34.combinatorics_graph_eq_lem_6066 ⟨_, hI.IsSumEqPred c⟩ (W.pos c hc), mul_pow, hcp]
    _ = x.norm ^ 2 := by rw [← Finset.sum_mul, W.sq, one_mul]
end PlacedTensorLiouville
