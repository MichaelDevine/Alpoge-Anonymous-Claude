import Proofs.CoreArithmetic.CoreArithmeticNs48CoreArithmeticEqPart4

open scoped BigOperators
noncomputable section
namespace Arithmetic2.E.CoreArithmeticNs48.CombinatoricsGraphNs812.Indep
open PlacedTensorLiouville PlacedTensorLiouville.MatrixLinearNs370 Arithmetic2.E.CoreArithmeticNs48

def matrix_linear_mem_lem_1994 (I : Finset CombinatoricsGraphNs16) (t : (n : I) → Fin (ConvexMeasureTypeclass.size (n : CombinatoricsGraphNs16))) (ω : towerBound) : towerBound :=
  fun n => if h : n ∈ I then t ⟨n, h⟩ else ω n

theorem core_arithmetic_eq_lem_6584 (I : Finset CombinatoricsGraphNs16) (ω : towerBound) : matrix_linear_mem_lem_1994 I (IsPrimeLePred116 I ω) ω = ω :=
  funext fun n => by
    unfold matrix_linear_mem_lem_1994
    split_ifs with h
    · rfl
    · rfl

theorem core_arithmetic_eq_lem_2906 {I : Finset CombinatoricsGraphNs16} {t : (n : I) → Fin (ConvexMeasureTypeclass.size (n : CombinatoricsGraphNs16))} {ω : towerBound}
    (h : IsPrimeLePred116 I ω = t) :
    matrix_linear_mem_lem_1994 I t ω = ω := h ▸ core_arithmetic_eq_lem_6584 I ω

theorem core_arithmetic_eq_lem_10830 {Γ : Type} {E : towerBound → Γ} {I K : Finset CombinatoricsGraphNs16}
    (hE : DependsOn E ((I ∪ K : Finset CombinatoricsGraphNs16) : Set CombinatoricsGraphNs16))
    (t : (n : I) → Fin (ConvexMeasureTypeclass.size (n : CombinatoricsGraphNs16))) :
    DependsOn (fun ω => E (matrix_linear_mem_lem_1994 I t ω)) (K : Set CombinatoricsGraphNs16) := by
  intro ω ω' e
  apply hE
  intro n hn
  unfold matrix_linear_mem_lem_1994
  split_ifs with h
  · rfl
  · exact e n ((Finset.mem_union.1 (Finset.mem_coe.1 hn)).resolve_left h)

theorem core_arithmetic_lt_lem_742 (I : Finset CombinatoricsGraphNs16) (t : (n : I) → Fin (ConvexMeasureTypeclass.size (n : CombinatoricsGraphNs16))) :
    0 < card_abs_prod_le_lem (fun ω => IsPrimeLePred116 I ω = t) :=
  CombinatoricsGraphNs104.card_lt_lem_44 ((CombinatoricsGraphNs104.convex_measure_eq_lem_7544 I).comp (· = t)) (ω := extend_2 I t)
      (CombinatoricsGraphNs104.convex_measure_eq_lem_3582 I t)

theorem disjoint_eq_lem_28 : DisjointStruct8 := by
  intro Γ E I K K' g h_disjoint_hyp_6 h_subset_hyp_216 h_lin_indep_not_hyp hex hind
  classical
  have hIK : Disjoint I K := h_disjoint_hyp_6.mono_right Finset.subset_union_left
  have h_eq_hyp_3916 : convex_measure_eq_lem_1760 g (IsPrimeLePred116 I) = IsPrimeLePred116 I :=
    MatrixLinearNs370.Renaming.combinatorics_graph_eq_of_disjoint_lem_20 (MatrixLinearNs370.CombinatoricsGraphNs702.renaming hex).1 h_disjoint_hyp_6.symm
        (CombinatoricsGraphNs104.convex_measure_eq_lem_6710 I)
  have hB : ∀ (b : Γ) (t : (n : I) → Fin (ConvexMeasureTypeclass.size (n : CombinatoricsGraphNs16))),
      DependsOn (fun ω => E (matrix_linear_mem_lem_1994 I t ω) = b) (K : Set CombinatoricsGraphNs16) := fun b t =>
    CombinatoricsGraphNs104.convex_measure_prop_lem_664 (core_arithmetic_eq_lem_10830 h_lin_indep_not_hyp t) (CombinatoricsGraphNs104.convex_measure_exists_lem_434 _ (· = b))
  have h_step_hyp_54058 : ∀ (a : Γ) (t : (n : I) → Fin (ConvexMeasureTypeclass.size (n : CombinatoricsGraphNs16))),
      DependsOn (convex_measure_eq_lem_1760 g fun ω => E (matrix_linear_mem_lem_1994 I t ω) = a) (K' : Set CombinatoricsGraphNs16) := fun a t => by
    have := MatrixLinearNs370.CombinatoricsGraphNs702.combinatorics_graph_prop_of_disjoint_lem hex (J := ∅) (Finset.disjoint_empty_left _)
      (Z := fun ω => E (matrix_linear_mem_lem_1994 I t ω) = a) (by rw [Finset.empty_union]; exact hB a t)
    rw [Finset.empty_union] at this
    exact this
  have h_step_hyp_11428 : ∀ t : (n : I) → Fin (ConvexMeasureTypeclass.size (n : CombinatoricsGraphNs16)),
      DependsOn (fun ω => IsPrimeLePred116 I ω = t) (I : Set CombinatoricsGraphNs16) := fun t =>
    CombinatoricsGraphNs104.convex_measure_prop_lem_664 (CombinatoricsGraphNs104.convex_measure_eq_lem_6710 I)
        (CombinatoricsGraphNs104.convex_measure_exists_lem_434 _ (· = t))
  have pB : ∀ (b : Γ) (t : (n : I) → Fin (ConvexMeasureTypeclass.size (n : CombinatoricsGraphNs16))),
      card_abs_prod_le_lem (fun ω => E (matrix_linear_mem_lem_1994 I t ω) = b) = card_abs_prod_le_lem (fun ω => E ω = b) := fun b t => by
    have h1 : card_abs_prod_le_lem (fun ω => E ω = b ∧ IsPrimeLePred116 I ω = t) =
        card_abs_prod_le_lem (fun ω => E ω = b) * card_abs_prod_le_lem (fun ω => IsPrimeLePred116 I ω = t) :=
      hind.2.2 b t
    have h2 : card_abs_prod_le_lem (fun ω => E ω = b ∧ IsPrimeLePred116 I ω = t) =
        card_abs_prod_le_lem (fun ω => IsPrimeLePred116 I ω = t) * card_abs_prod_le_lem (fun ω => E (matrix_linear_mem_lem_1994 I t ω) = b) := by
      rw [← CombinatoricsGraphNs104.convex_measure_eq_of_disjoint_lem_32 (h_step_hyp_11428 t) (hB b t) hIK]
      exact CombinatoricsGraphNs104.convex_measure_eq_zero_lem_322 fun ω => ⟨fun ⟨e, x⟩ => ⟨x, by rw [core_arithmetic_eq_lem_2906 x]; exact e⟩,
        fun ⟨x, e⟩ => ⟨by rw [core_arithmetic_eq_lem_2906 x] at e; exact e, x⟩⟩
    exact mul_left_cancel₀ (core_arithmetic_lt_lem_742 I t).ne' (h2.symm.trans (h1.trans (mul_comm _ _)))
  have triple : ∀ (a b : Γ) (t : (n : I) → Fin (ConvexMeasureTypeclass.size (n : CombinatoricsGraphNs16))),
      card_abs_prod_le_lem (fun ω => IsPrimeLePred116 I ω = t ∧ (convex_measure_eq_lem_1760 g E ω = a ∧ E ω = b)) =
        card_abs_prod_le_lem (fun ω => IsPrimeLePred116 I ω = t) * (card_abs_prod_le_lem (fun ω => E ω = a) * card_abs_prod_le_lem (fun ω => E ω = b)) :=
                 fun a b t => by
    have h_step_hyp_27894 : DependsOn (fun ω => E (matrix_linear_mem_lem_1994 I t ω) = b ∧ convex_measure_eq_lem_1760 g (fun ω => E (matrix_linear_mem_lem_1994 I t ω) = a) ω)
        ((K ∪ K' : Finset CombinatoricsGraphNs16) : Set CombinatoricsGraphNs16) := fun ω ω' e =>
      congrArg₂ And (hB b t fun n hn => e n (Finset.mem_coe.2 (Finset.mem_union_left _ hn)))
        (h_step_hyp_54058 a t fun n hn => e n (Finset.mem_coe.2 (Finset.mem_union_right _ hn)))
    have e1 : card_abs_prod_le_lem (fun ω => IsPrimeLePred116 I ω = t ∧ (convex_measure_eq_lem_1760 g E ω = a ∧ E ω = b)) =
        card_abs_prod_le_lem (fun ω => IsPrimeLePred116 I ω = t ∧ (E (matrix_linear_mem_lem_1994 I t ω) = b ∧ convex_measure_eq_lem_1760 g (fun ω => E (matrix_linear_mem_lem_1994 I t ω) = a) ω)) := by
      refine CombinatoricsGraphNs104.convex_measure_eq_zero_lem_322 fun ω => and_congr_right fun x => ?_
      have x' : IsPrimeLePred116 I (g.1.symm ω) = t := (congrFun h_eq_hyp_3916 ω).trans x
      have s1 : (convex_measure_eq_lem_1760 g E ω = a) ↔ convex_measure_eq_lem_1760 g (fun ω => E (matrix_linear_mem_lem_1994 I t ω) = a) ω := by
        show E (g.1.symm ω) = a ↔ E (matrix_linear_mem_lem_1994 I t (g.1.symm ω)) = a
        rw [core_arithmetic_eq_lem_2906 x']
      rw [s1, core_arithmetic_eq_lem_2906 x, and_comm]
    rw [e1, CombinatoricsGraphNs104.convex_measure_eq_of_disjoint_lem_32 (h_step_hyp_11428 t) h_step_hyp_27894 h_disjoint_hyp_6,
      CombinatoricsGraphNs104.convex_measure_eq_of_disjoint_lem_32 (hB b t) (h_step_hyp_54058 a t) h_subset_hyp_216.symm,
      convex_measure_eq_lem_3330 g ⟨K, hB a t⟩, pB a t, pB b t, mul_comm (card_abs_prod_le_lem fun ω => E ω = b)]
  have h_step_hyp_52250 : ∀ a b : Γ, Loc (fun ω => convex_measure_eq_lem_1760 g E ω = a ∧ E ω = b) := fun a b =>
    ((hind.1.convex_measure_eq_lem_1760 g).mvpoly_poly_eq_lem_28 hind.1).comp fun x => x.1 = a ∧ x.2 = b
  have coreArithmeticDef_2378 : ∀ a b : Γ, card_abs_prod_le_lem (fun ω => convex_measure_eq_lem_1760 g E ω = a ∧ E ω = b) =
      card_abs_prod_le_lem (fun ω => E ω = a) * card_abs_prod_le_lem (fun ω => E ω = b) := fun a b => by
    rw [← CombinatoricsGraphNs104.sum_mem_lem_576 (CombinatoricsGraphNs104.convex_measure_eq_lem_7544 I) (h_step_hyp_52250 a b)
        (s := Finset.univ) fun _ _ => Finset.mem_univ _,
      Finset.sum_congr rfl fun t _ => triple a b t, ← Finset.sum_mul,
      CombinatoricsGraphNs104.sum_mem_lem_1544 (CombinatoricsGraphNs104.convex_measure_eq_lem_7544 I) fun _ => Finset.mem_univ _, one_mul]
  have logSuppCoeffDef : ∀ a : Γ, card_abs_prod_le_lem (fun ω => convex_measure_eq_lem_1760 g E ω = a) = card_abs_prod_le_lem (fun ω => E ω = a) := fun a =>
    convex_measure_eq_lem_3330 g (hind.1.comp (· = a))
  refine ⟨⟨hind.1.convex_measure_eq_lem_1760 g, hind.1, fun a b => by rw [coreArithmeticDef_2378, logSuppCoeffDef]⟩,
    (hind.1.convex_measure_eq_lem_1760 g).mvpoly_poly_eq_lem_28 hind.1, CombinatoricsGraphNs104.convex_measure_eq_lem_7544 I, fun c t => ?_⟩
  obtain ⟨a, b⟩ := c
  have e2 : card_abs_prod_le_lem (fun ω => MatrixLinearNs370.mvpoly_poly_eq_lem_28 (convex_measure_eq_lem_1760 g E) E ω = (a, b) ∧ IsPrimeLePred116 I ω = t) =
      card_abs_prod_le_lem (fun ω => IsPrimeLePred116 I ω = t ∧ (convex_measure_eq_lem_1760 g E ω = a ∧ E ω = b)) :=
    CombinatoricsGraphNs104.convex_measure_eq_zero_lem_322 fun ω => by rw [Prod.ext_iff, and_comm]
  have matrix_linear_eq_lem_9940 : card_abs_prod_le_lem (fun ω => MatrixLinearNs370.mvpoly_poly_eq_lem_28 (convex_measure_eq_lem_1760 g E) E ω = (a, b)) =
      card_abs_prod_le_lem (fun ω => convex_measure_eq_lem_1760 g E ω = a ∧ E ω = b) :=
    CombinatoricsGraphNs104.convex_measure_eq_zero_lem_322 fun ω => Prod.ext_iff
  rw [e2, matrix_linear_eq_lem_9940, triple, coreArithmeticDef_2378, mul_comm]

theorem core_arithmetic_eq_lem_8394 : CoreArithmeticStruct270 := by
  intro X _ _ _ Γ E w g g' hfix h1 h2
  have l : ConvexMeasureNs752 (convex_measure_eq_lem_1760 g E) (convex_measure_eq_lem_1760 g' E) := fun c =>
    (CombinatoricsGraphNs104.convex_measure_eq_lem_6550 h1.2.1 g c).trans (CombinatoricsGraphNs104.convex_measure_eq_lem_6550 h1.2.1 g' c).symm
  obtain ⟨γ, h_coeff_hyp_50, h_step_hyp_56298⟩ := CombinatoricsGraphNs104.combinatorics_graph_eq_lem_380 (h1.1.mvpoly_poly_eq_lem_28 h1.2.1) (h2.1.mvpoly_poly_eq_lem_28 h2.2.1)
    (CombinatoricsGraphNs104.convex_measure_prop_lem_172 h1 h2 l fun _ => rfl)
  have hw : γ • w = w := hfix γ h_step_hyp_56298
  have hk : convex_measure_eq_lem_1760 (g'⁻¹ * γ * g) E = E := by
    funext ω
    have := congrFun h_coeff_hyp_50 (g'.1 ω)
    show E (g.1.symm (γ.1.symm (g'.1 ω))) = E ω
    refine this.trans ?_
    show E (g'.1.symm (g'.1 ω)) = E ω
    rw [Equiv.symm_apply_apply]
  have hk' : (g'⁻¹ * γ * g) • w = w := hfix _ hk
  have h_step_hyp_10646 : γ • (g • w) = g' • w := by
    have := congrArg (g' • ·) hk'
    simpa [mul_smul] using this
  calc dist w (g • w) = dist (γ • w) (γ • (g • w)) := (dist_smul γ w (g • w)).symm
    _ = dist w (g' • w) := by rw [hw, h_step_hyp_10646]

theorem core_arithmetic_eq_lem_12848 : IsCoreArithmeticEqPred2278 := fun _ _ => disjoint_eq_lem_28

theorem core_arithmetic_eq_lem_23808 : IsCoreArithmeticEqPred2914 := fun _ _ => core_arithmetic_eq_lem_8394

end Arithmetic2.E.CoreArithmeticNs48.CombinatoricsGraphNs812.Indep
