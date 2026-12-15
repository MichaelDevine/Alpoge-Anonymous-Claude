module

public import Proofs.ConvexMeasure.MatrixLinearNs370DiscrMeasurableEqPart2

import Proofs.CombinatoricsGraph.PlacedTensorLiouvilleCombinatoricsGraphIffPart2
import Proofs.ConvexMeasure.MatrixLinearNs370ConvexMeasureEqPart42

@[expose] public section

open MeasureTheory

open scoped BigOperators

noncomputable section

namespace PlacedTensorLiouville.MatrixLinearNs370

variable {Γ Δ Θ : Type}

theorem conj {Z Z' : towerBound → Γ} {I : Finset CombinatoricsGraphNs16} (h : DependsOn Z (I : Set CombinatoricsGraphNs16))
    (h' : DependsOn Z' (I : Set CombinatoricsGraphNs16))
    (hl : ConvexMeasureNs752 Z Z') : ∃ g : convexMeasureDef_312, Renaming g.1 I ∧ convex_measure_eq_lem_1760 g Z = Z' := by
  classical
  obtain ⟨g, hg, h_lt_hyp_1028⟩ :=
    convex_measure_eq_lem_6604 I Z Z' (convex_measure_iff_lem_274.1 h) (convex_measure_iff_lem_274.1 h') fun c => by
    have h := (CombinatoricsGraphNs104.convex_measure_eq_lem_3052 h (· = c)).symm.trans
      ((hl c).trans (CombinatoricsGraphNs104.convex_measure_eq_lem_3052 h' (· = c)))
    rw [ComplexAnalyticNs196.card_abs_prod_le_lem, ComplexAnalyticNs196.card_abs_prod_le_lem, div_left_inj' (Nat.cast_ne_zero.2 Fintype.card_ne_zero),
      Nat.cast_inj] at h
    exact h
  exact ⟨⟨g, I, hg⟩, hg, funext fun ω => (h_lt_hyp_1028 _).symm.trans (congrArg Z' (g.apply_symm_apply ω))⟩

theorem conj' {Z Z' : towerBound → Γ} (h : Loc Z) (h' : Loc Z') (hl : ConvexMeasureNs752 Z Z') :
    ∃ g : convexMeasureDef_312, convex_measure_eq_lem_1760 g Z = Z' :=
  (CombinatoricsGraphNs104.convex_measure_prop_lem_604 h h').elim fun _ ⟨hI, hI'⟩ =>
    (conj hI hI' hl).imp fun _ => And.right

namespace CombinatoricsGraphNs104

theorem combinatorics_graph_eq_lem_380 {Z Y : towerBound → Γ} {Z' Y' : towerBound → Δ} (h : Loc (mvpoly_poly_eq_lem_28 Z Z')) (h' : Loc (mvpoly_poly_eq_lem_28 Y Y'))
    (hl : ConvexMeasureNs752 (mvpoly_poly_eq_lem_28 Z Z') (mvpoly_poly_eq_lem_28 Y Y')) : ∃ g : convexMeasureDef_312, convex_measure_eq_lem_1760 g Z = Y ∧ convex_measure_eq_lem_1760 g Z' = Y' :=
  (conj' h h' hl).imp fun _ hg => ⟨funext fun ω => congrArg Prod.fst (congrFun hg ω),
    funext fun ω => congrArg Prod.snd (congrFun hg ω)⟩

open Classical in
theorem combinatorics_graph_exists_lem_482 {X : Type} [Fintype X] (f f' : X → Γ) : ∃ (e : Equiv.Perm X) (A : Set Γ),
    ComplexAnalyticNs196.card_abs_prod_le_lem (fun x => f x ≠ f' (e x)) = ComplexAnalyticNs196.card_abs_prod_le_lem (fun x => f x ∈ A) - ComplexAnalyticNs196.card_abs_prod_le_lem fun x => f' x ∈ A := by
  classical
  obtain ⟨e, -, he⟩ := Finset.exists_min_image (Finset.univ : Finset (Equiv.Perm X))
    (fun e => (Finset.univ.filter fun x => f x ≠ f' (e x)).card) Finset.univ_nonempty
  have key : ∀ x y, f x ≠ f' (e x) → f y ≠ f' (e y) → f' (e x) ≠ f y := by
    intro x y hx hy hxy
    refine (he _ (Finset.mem_univ (e * Equiv.swap x y))).not_gt ((Finset.card_le_card
      (t := (Finset.univ.filter fun x => f x ≠ f' (e x)).erase y) fun z hz => ?_).trans_lt
      (Finset.card_erase_lt_of_mem (by simpa using hy)))
    simp only [Finset.mem_erase, Finset.mem_filter, Finset.mem_univ, true_and] at hz ⊢
    rw [Equiv.Perm.mul_apply] at hz
    rcases eq_or_ne z y with rfl | hzy
    · simp [hxy] at hz
    by_cases hzx : z = x
    · exact ⟨hzy, hzx ▸ hx⟩
    · exact ⟨hzy, by rwa [Equiv.swap_apply_of_ne_of_ne hzx hzy] at hz⟩
  refine ⟨e, f '' {x | f x ≠ f' (e x)}, ?_⟩
  rw [← convex_measure_eq_lem_6474 e (fun x => f' x ∈ f '' _)]
  simp only [ComplexAnalyticNs196.card_abs_prod_le_lem, ← sub_div, Finset.card_filter, Nat.cast_sum, ← Finset.sum_sub_distrib]
  refine congrArg (· / _) (Finset.sum_congr rfl fun x _ => ?_)
  by_cases hx : f x = f' (e x)
  · simp [hx]
  · have hA : f' (e x) ∉ f '' {x | f x ≠ f' (e x)} := fun ⟨y, hy, hyx⟩ => key x y hx hy hyx.symm
    simp [hx, hA]
    exact ⟨x, hx, rfl⟩

end CombinatoricsGraphNs104

theorem combinatorics_graph_ne_lem_72 {Z Z' : towerBound → Γ} {I : Finset CombinatoricsGraphNs16} (h : DependsOn Z (I : Set CombinatoricsGraphNs16))
    (h' : DependsOn Z' (I : Set CombinatoricsGraphNs16)) {ε : ℝ}
    (hl : ∀ A : Set Γ, card_abs_prod_le_lem (fun ω => Z ω ∈ A) - card_abs_prod_le_lem (fun ω => Z' ω ∈ A) ≤ ε) :
    ∃ g : convexMeasureDef_312, Renaming g.1 I ∧ card_abs_prod_le_lem (fun ω => convex_measure_eq_lem_1760 g Z ω ≠ Z' ω) ≤ ε := by
  obtain ⟨e, A, he⟩ := CombinatoricsGraphNs104.combinatorics_graph_exists_lem_482
    (fun b : CombinatoricsGraphNs104.ConvexMeasureStruct130 I => Z (extend_2 I b)) (fun b => Z' (extend_2 I b))
  obtain ⟨g, hg, IsSumExistsPred28⟩ := combinatorics_graph_eq_of_disjoint_lem_38 I e
  refine ⟨⟨g, I, hg⟩, hg, ?_⟩
  have h_step_hyp_51326 : ∀ ω, IsPrimeLePred116 I (g.symm ω) = e.symm (IsPrimeLePred116 I ω) := fun ω => e.eq_symm_apply.2 <|
    funext fun n => (IsSumExistsPred28 _ n).symm.trans (congrFun (g.apply_symm_apply ω) ↑n)
  have hpr : (card_abs_prod_le_lem fun ω => convex_measure_eq_lem_1760 ⟨g, I, hg⟩ Z ω ≠ Z' ω) =
      card_abs_prod_le_lem fun ω => Z (extend_2 I (e.symm (IsPrimeLePred116 I ω))) ≠ Z' (extend_2 I (IsPrimeLePred116 I ω)) :=
    CombinatoricsGraphNs104.convex_measure_eq_zero_lem_322 fun ω => by
      rw [← h_step_hyp_51326, CombinatoricsGraphNs104.convex_measure_eq_lem_7540 h, CombinatoricsGraphNs104.convex_measure_eq_lem_7540 h']
      exact Iff.rfl
  have hA := hl A
  rw [CombinatoricsGraphNs104.convex_measure_eq_lem_3052 h (· ∈ A), CombinatoricsGraphNs104.convex_measure_eq_lem_3052 h' (· ∈ A), ← he,
    ← CombinatoricsGraphNs104.convex_measure_eq_lem_6474 e.symm] at hA
  simp only [Equiv.apply_symm_apply] at hA
  rwa [hpr, CombinatoricsGraphNs104.convex_measure_eq_lem_1192 (discr_measurable_eq_lem I)
    (fun b => Z (extend_2 I (e.symm b)) ≠ Z' (extend_2 I b))]

theorem combinatorics_graph_eq_lem_4516 [Fintype Γ] {E : towerBound → Γ} {Z : towerBound → Δ} (hE : MatrixLinearNs1134 E) (h : Indep E Z)
    (e : Δ → Γ ≃ Γ) : ∃ g : convexMeasureDef_312, convex_measure_eq_lem_1760 g E = (fun ω => e (Z ω) (E ω)) ∧ convex_measure_eq_lem_1760 g Z = Z :=
  let ⟨h_exp_le_hyp_114, h_step_hyp_49296⟩ := Indep.wittSubspaceDef_454 hE h e
  CombinatoricsGraphNs104.combinatorics_graph_eq_lem_380 (Loc.mvpoly_poly_eq_lem_28 h.1 h.2.1) (Loc.mvpoly_poly_eq_lem_28 h_step_hyp_49296.1 h_step_hyp_49296.2.1)
    (CombinatoricsGraphNs104.convex_measure_prop_lem_172 h h_step_hyp_49296 (CombinatoricsGraphNs104.core_arithmetic_eq_lem_17486 hE h_exp_le_hyp_114) fun _ => rfl)

theorem Renaming.combinatorics_graph_eq_of_disjoint_lem_20 {g : convexMeasureDef_312} {I J : Finset CombinatoricsGraphNs16} (h : Renaming g.1 I) (hd : Disjoint I J)
    {Z : towerBound → Γ} (IsConvexMeasureExistsPred82 : DependsOn Z (J : Set CombinatoricsGraphNs16)) : convex_measure_eq_lem_1760 g Z = Z :=
  funext fun ω => IsConvexMeasureExistsPred82 fun n hn =>
    congrFun (show _ = _ from h.core_arithmetic_eq_lem_90.1 ω) ⟨n, Finset.disjoint_right.1 hd hn⟩

namespace CombinatoricsGraphNs104

theorem combinatorics_graph_eq_lem_5152 (τ : ℕ → Equiv.Perm ℕ) (ω : towerBound) (n : CombinatoricsGraphNs16) :
    (convexMeasureDef_264 τ).symm ω n = ω (convexMeasureDef_94 τ n) := rfl

theorem combinatorics_graph_eq_lem_2634 {τ : ℕ → Equiv.Perm ℕ} (inv : ∀ n, convexMeasureDef_94 τ (convexMeasureDef_94 τ n) = n) :
    (convexMeasureDef_264 τ).symm = convexMeasureDef_264 τ := by
  refine Equiv.ext fun ω => funext fun n => ?_
  rw [combinatorics_graph_eq_lem_5152]
  exact congrArg (fun m : ℕ => (show Fin (n.1 + 2) from ω (n.1, m)))
    ((Equiv.symm_apply_eq _).2 (congrArg Prod.snd (inv ((n.1, n.2) : CombinatoricsGraphNs16))).symm).symm

theorem combinatorics_graph_prop_lem_314 {τ : ℕ → Equiv.Perm ℕ} (inv : ∀ n, convexMeasureDef_94 τ (convexMeasureDef_94 τ n) = n)
    {S : Finset CombinatoricsGraphNs16} (fix : ∀ n ∉ S, convexMeasureDef_94 τ n = n) : Renaming (convexMeasureDef_264 τ) S := by
  rw [← combinatorics_graph_eq_lem_2634 inv]
  refine ⟨fun ω => ?_, fun ω ω' h => ?_⟩
  · unfold PlacedTensorLiouville.IsTensorLiouvilleLtPred
    rw [Setoid.ker_def]
    funext n
    rw [combinatorics_graph_eq_lem_5152]
    exact eq_of_heq (congr_arg_heq ω (fix n n.2))
  · unfold PlacedTensorLiouville.coreArithmeticDef_826 at h ⊢
    rw [Setoid.ker_def] at h ⊢
    funext n
    have hmem : convexMeasureDef_94 τ n ∈ S := by_contra fun hm => hm ((inv n).symm.trans (fix _ hm) ▸ n.2)
    rw [combinatorics_graph_eq_lem_5152, combinatorics_graph_eq_lem_5152]
    exact congrFun h ⟨_, hmem⟩

end CombinatoricsGraphNs104

private theorem witt_subspace_exists_lem_6 (I : Finset CombinatoricsGraphNs16) : ∃ N, 0 < N ∧ ∀ n ∈ I, n.2 < N :=
  ⟨I.sup (fun n : CombinatoricsGraphNs16 => n.2) + 1, Nat.succ_pos _,
    fun _ hn => Nat.lt_succ_of_le (Finset.le_sup (f := fun n : CombinatoricsGraphNs16 => n.2) hn)⟩

private noncomputable def IsCombinatoricsGraphExistsPred8 (I : Finset CombinatoricsGraphNs16) (d k m : ℕ) : ℕ :=
  open Classical in if (k, m) ∈ I then m + d else if d ≤ m ∧ (k, m - d) ∈ I then m - d else m

private theorem combinatorics_graph_eq_lem_2586 (I : Finset CombinatoricsGraphNs16) {d : ℕ} (hI : ∀ n ∈ I, n.2 < d) :
    ∃ g : convexMeasureDef_312, CombinatoricsGraphNs702 g I (I.image (fun n : CombinatoricsGraphNs16 => (n.1, n.2 + d))) := by
  have inv : ∀ k, Function.Involutive (IsCombinatoricsGraphExistsPred8 I d k) := fun k m => by
    by_cases h1 : (k, m) ∈ I
    · have h2 : (k, m + d) ∉ I := fun h => absurd (hI _ h) (Nat.not_lt.2 (Nat.le_add_left d m))
      simp [IsCombinatoricsGraphExistsPred8, h1, h2]
    · by_cases h2 : d ≤ m ∧ (k, m - d) ∈ I <;> simp [IsCombinatoricsGraphExistsPred8, h1, h2]
  let τ : ℕ → Equiv.Perm ℕ := fun k => (inv k).toPerm _
  have hτ : ∀ n : CombinatoricsGraphNs16, convexMeasureDef_94 τ (convexMeasureDef_94 τ n) = n := fun n => Prod.ext rfl (inv n.1 n.2)
  have hoff : ∀ n, n ∉ I → n ∉ I.image (fun n : CombinatoricsGraphNs16 => (n.1, n.2 + d)) → convexMeasureDef_94 τ n = n :=
    fun n h1 h2 => Prod.ext rfl <| show IsCombinatoricsGraphExistsPred8 I d n.1 n.2 = n.2 by
    have h3 : ¬ (d ≤ n.2 ∧ (n.1, n.2 - d) ∈ I) := fun ⟨hle, hmem⟩ =>
      h2 (Finset.mem_image.2 ⟨_, hmem, Prod.ext rfl (Nat.sub_add_cancel hle)⟩)
    simp only [IsCombinatoricsGraphExistsPred8, show ((n.1, n.2) : CombinatoricsGraphNs16) ∉ I from h1, h3, ite_false]
  refine ⟨⟨convexMeasureDef_264 τ, ⟨_, CombinatoricsGraphNs104.combinatorics_graph_prop_lem_314 hτ fun n hn =>
    (Finset.notMem_union.1 hn).elim (hoff n)⟩⟩, τ, rfl, hτ,
    Finset.image_congr fun n hn => Prod.ext rfl ?_, hoff⟩
  show IsCombinatoricsGraphExistsPred8 I d n.1 n.2 = n.2 + d
  simp only [IsCombinatoricsGraphExistsPred8, show ((n.1, n.2) : CombinatoricsGraphNs16) ∈ I from hn, ite_true]

theorem CombinatoricsGraphNs702.renaming {g : convexMeasureDef_312} {I I' : Finset CombinatoricsGraphNs16} (h : CombinatoricsGraphNs702 g I I') :
    Renaming g.1 (I ∪ I') ∧ g * g = 1 := by
  obtain ⟨τ, hg, hτ, -, hoff⟩ := h
  refine ⟨hg ▸ CombinatoricsGraphNs104.combinatorics_graph_prop_lem_314 hτ fun n hn =>
    (Finset.notMem_union.1 hn).elim (hoff n), Subtype.ext ?_⟩
  rw [Subgroup.coe_mul, hg, OneMemClass.coe_one, mul_eq_one_iff_eq_inv, Equiv.Perm.inv_def,
    CombinatoricsGraphNs104.combinatorics_graph_eq_lem_2634 hτ]

theorem disjoint_exists_lem_6 (I J : Finset CombinatoricsGraphNs16) :
    ∃ (g : convexMeasureDef_312) (I' : Finset CombinatoricsGraphNs16), Disjoint I' (I ∪ J) ∧ CombinatoricsGraphNs702 g I I' := by
  obtain ⟨N, -, hlt⟩ := witt_subspace_exists_lem_6 (I ∪ J)
  obtain ⟨g, hg⟩ := combinatorics_graph_eq_lem_2586 I (d := N) fun n hn => hlt n (Finset.mem_union_left _ hn)
  refine ⟨g, _, Finset.disjoint_left.2 fun n hn hn' => ?_, hg⟩
  obtain ⟨m, -, rfl⟩ := Finset.mem_image.1 hn
  exact Nat.not_lt.2 (Nat.le_add_left N m.2) (hlt _ hn')

theorem CombinatoricsGraphNs702.combinatorics_graph_prop_of_disjoint_lem {g : convexMeasureDef_312} {I I' J : Finset CombinatoricsGraphNs16} (h : CombinatoricsGraphNs702 g I I') (matrix_eq_zero_lem_168 : Disjoint J (I ∪ I'))
    {Z : towerBound → Γ} (IsConvexMeasureExistsPred82 : DependsOn Z ((J ∪ I : Finset CombinatoricsGraphNs16) : Set CombinatoricsGraphNs16)) :
    DependsOn (convex_measure_eq_lem_1760 g Z) ((J ∪ I' : Finset CombinatoricsGraphNs16) : Set CombinatoricsGraphNs16) := by
  obtain ⟨τ, hg, -, h_step_hyp_6472, hoff⟩ := h
  intro ω ω' hω
  show Z (g.1.symm ω) = Z (g.1.symm ω')
  rw [hg]
  refine IsConvexMeasureExistsPred82 fun n hn => ?_
  rw [CombinatoricsGraphNs104.combinatorics_graph_eq_lem_5152, CombinatoricsGraphNs104.combinatorics_graph_eq_lem_5152]
  refine hω _ ?_
  rcases Finset.mem_union.1 hn with hn | hn
  · rw [(Finset.notMem_union.1 (Finset.disjoint_left.1 matrix_eq_zero_lem_168 hn)).elim (hoff n)]
    exact Finset.mem_union_left _ hn
  · exact Finset.mem_union_right _ (h_step_hyp_6472 ▸ Finset.mem_image_of_mem _ hn)

private theorem combinatorics_graph_prop_lem_390 {g : convexMeasureDef_312} {I I' : Finset CombinatoricsGraphNs16} (h : CombinatoricsGraphNs702 g I I')
    {Z : towerBound → Γ} (IsConvexMeasureExistsPred82 : DependsOn Z ↑I) : DependsOn (convex_measure_eq_lem_1760 g Z) ↑I' := by
  simpa using CombinatoricsGraphNs702.combinatorics_graph_prop_of_disjoint_lem h (J := ∅) (by simp) (by simpa using IsConvexMeasureExistsPred82)

theorem CombinatoricsGraphNs104.disjoint_exists_lem_28 {Z : towerBound → Γ} (h : Loc Z) (J : Finset CombinatoricsGraphNs16) :
    ∃ (g : convexMeasureDef_312) (I' : Finset CombinatoricsGraphNs16), Disjoint J I' ∧ DependsOn (convex_measure_eq_lem_1760 g Z) (I' : Set CombinatoricsGraphNs16) := by
  obtain ⟨I, hI⟩ := h
  obtain ⟨g, I', hd, hg⟩ := disjoint_exists_lem_6 I J
  exact ⟨g, I', (Disjoint.mono_right Finset.subset_union_right hd).symm,
    combinatorics_graph_prop_lem_390 hg hI⟩

theorem CombinatoricsGraphNs454.disjoint_exists_lem_48 {σ : Type} [Fintype σ] {Γ : σ → Type} {Z : ∀ α, towerBound → Γ α}
    (h : CombinatoricsGraphNs454 Z) : ∃ (g : convexMeasureDef_312) (I : σ → Finset CombinatoricsGraphNs16), Pairwise (fun α β => Disjoint (I α) (I β)) ∧
      ∀ α, DependsOn (convex_measure_eq_lem_1760 g (Z α)) (I α : Set CombinatoricsGraphNs16) := by
  classical
  choose K hK using h.1
  obtain ⟨N, hN, hlt⟩ := witt_subspace_exists_lem_6 (Finset.univ.biUnion K)
  let idx := Fintype.equivFin σ
  let I : σ → Finset CombinatoricsGraphNs16 := fun α =>
    (Finset.univ.biUnion K).image fun n : CombinatoricsGraphNs16 => (n.1, n.2 + ((idx α : ℕ) + 1) * N)
  choose g' hg' using fun α => combinatorics_graph_eq_lem_2586 (Finset.univ.biUnion K)
    (d := ((idx α : ℕ) + 1) * N) fun n hn =>
      (hlt n hn).trans_le (Nat.le_mul_of_pos_left N (by omega))
  have h_lin_indep_not_hyp : ∀ α, DependsOn (convex_measure_eq_lem_1760 (g' α) (Z α)) ↑(I α) := fun α => combinatorics_graph_prop_lem_390 (hg' α)
    ((hK α).mono (Finset.coe_subset.2 (Finset.subset_biUnion_of_mem K (Finset.mem_univ α))))
  have hdisj : Pairwise fun α β => Disjoint (I α) (I β) := fun α β coeff_ne_zero_of_val_lem =>
    Finset.disjoint_left.2 fun x hα hβ => coeff_ne_zero_of_val_lem (idx.injective (Fin.ext (by
      obtain ⟨n, hn, rfl⟩ := Finset.mem_image.1 hα
      obtain ⟨m, hm, he⟩ := Finset.mem_image.1 hβ
      have h2 := congrArg (· / N) (congrArg Prod.snd he)
      simp only [Nat.add_mul_div_right _ _ hN, Nat.div_eq_of_lt (hlt n hn),
        Nat.div_eq_of_lt (hlt m hm)] at h2
      omega)))
  have hindep := CombinatoricsGraphNs104.convex_measure_prop_of_disjoint_lem_26 h_lin_indep_not_hyp hdisj
  have h_step_hyp_50286 : ConvexMeasureNs752 (fun ω α => Z α ω) (fun ω α => convex_measure_eq_lem_1760 (g' α) (Z α) ω) := fun c => by
    simp only [funext_iff, h.2 c, hindep.2 c,
      fun α => CombinatoricsGraphNs104.convex_measure_eq_lem_6550 (h.1 α) (g' α) (c α)]
  obtain ⟨g, hg⟩ := conj' (Loc.coreArithmeticDef_34 h.1) (Loc.coreArithmeticDef_34 hindep.1) h_step_hyp_50286
  exact ⟨g, I, hdisj, fun α =>
    (funext fun ω => congrFun (congrFun hg ω) α : convex_measure_eq_lem_1760 g (Z α) = convex_measure_eq_lem_1760 (g' α) (Z α)) ▸ h_lin_indep_not_hyp α⟩

end PlacedTensorLiouville.MatrixLinearNs370
