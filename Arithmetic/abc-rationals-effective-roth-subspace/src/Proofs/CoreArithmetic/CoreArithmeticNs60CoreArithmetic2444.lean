import Proofs.CoreArithmetic.CoreArithmeticNs60DisjointExistsPred2

noncomputable section
namespace ExplicitBounds.CoreArithmeticNs60
open PlacedTensorLiouville PlacedTensorLiouville.MatrixLinearNs370

private def coreArithmeticDef_2444 (I : Finset CombinatoricsGraphNs16) (t : (n : I) → Fin (ConvexMeasureTypeclass.size (n : CombinatoricsGraphNs16))) (ω : towerBound) :
    towerBound :=
  fun n => if h : n ∈ I then t ⟨n, h⟩ else ω n

private theorem core_arithmetic_eq_lem_25614 {I : Finset CombinatoricsGraphNs16} {t : (n : I) → Fin (ConvexMeasureTypeclass.size (n : CombinatoricsGraphNs16))}
    {ω : towerBound} (h : IsPrimeLePred116 I ω = t) : coreArithmeticDef_2444 I t ω = ω := by
  subst h
  funext n
  unfold coreArithmeticDef_2444
  split_ifs <;> rfl

private theorem core_arithmetic_eq_lem_22826 {Γ : Type} {E : towerBound → Γ} {I K : Finset CombinatoricsGraphNs16}
    (hE : DependsOn E ((I ∪ K : Finset CombinatoricsGraphNs16) : Set CombinatoricsGraphNs16))
    (t : (n : I) → Fin (ConvexMeasureTypeclass.size (n : CombinatoricsGraphNs16))) :
    DependsOn (fun ω => E (coreArithmeticDef_2444 I t ω)) (K : Set CombinatoricsGraphNs16) := by
  intro ω ω' e
  apply hE
  intro n hn
  unfold coreArithmeticDef_2444
  split_ifs with h
  · rfl
  · exact e n ((Finset.mem_union.1 (Finset.mem_coe.1 hn)).resolve_left h)

private theorem core_arithmetic_lt_lem_404 (I : Finset CombinatoricsGraphNs16) (t : (n : I) → Fin (ConvexMeasureTypeclass.size (n : CombinatoricsGraphNs16))) :
    0 < card_abs_prod_le_lem (fun ω => IsPrimeLePred116 I ω = t) :=
  CombinatoricsGraphNs104.card_lt_lem_44 ((CombinatoricsGraphNs104.convex_measure_eq_lem_7544 I).comp (· = t)) (ω := extend_2 I t)
    (CombinatoricsGraphNs104.convex_measure_eq_lem_3582 I t)

theorem disjoint_eq_lem_6 : DisjointStruct := by
  intro Γ E I K K' g h_disjoint_hyp_6 h_subset_hyp_216 h_lin_indep_not_hyp hex hind
  classical
  have hIK : Disjoint I K := h_disjoint_hyp_6.mono_right Finset.subset_union_left
  have h_exists_hyp_126 : convex_measure_eq_lem_1760 g (IsPrimeLePred116 I) = IsPrimeLePred116 I :=
    Renaming.combinatorics_graph_eq_of_disjoint_lem_20 (CombinatoricsGraphNs702.renaming hex).1 h_disjoint_hyp_6.symm (CombinatoricsGraphNs104.convex_measure_eq_lem_6710 I)
  have hB : ∀ (b : Γ) (t : (n : I) → Fin (ConvexMeasureTypeclass.size (n : CombinatoricsGraphNs16))),
      DependsOn (fun ω => E (coreArithmeticDef_2444 I t ω) = b) (K : Set CombinatoricsGraphNs16) := fun b t =>
    CombinatoricsGraphNs104.convex_measure_prop_lem_664 (core_arithmetic_eq_lem_22826 h_lin_indep_not_hyp t)
      (CombinatoricsGraphNs104.convex_measure_exists_lem_434 _ (· = b))
  have hgB : ∀ (a : Γ) (t : (n : I) → Fin (ConvexMeasureTypeclass.size (n : CombinatoricsGraphNs16))),
      DependsOn (convex_measure_eq_lem_1760 g fun ω => E (coreArithmeticDef_2444 I t ω) = a) (K' : Set CombinatoricsGraphNs16) := fun a t => by
    simpa using CombinatoricsGraphNs702.combinatorics_graph_prop_of_disjoint_lem hex (J := ∅) (Finset.disjoint_empty_left _)
      (Z := fun ω => E (coreArithmeticDef_2444 I t ω) = a) (by simpa using hB a t)
  have hT : ∀ t : (n : I) → Fin (ConvexMeasureTypeclass.size (n : CombinatoricsGraphNs16)),
      DependsOn (fun ω => IsPrimeLePred116 I ω = t) (I : Set CombinatoricsGraphNs16) := fun t =>
    CombinatoricsGraphNs104.convex_measure_prop_lem_664 (CombinatoricsGraphNs104.convex_measure_eq_lem_6710 I)
      (CombinatoricsGraphNs104.convex_measure_exists_lem_434 _ (· = t))
  have pB : ∀ (b : Γ) (t : (n : I) → Fin (ConvexMeasureTypeclass.size (n : CombinatoricsGraphNs16))),
      card_abs_prod_le_lem (fun ω => E (coreArithmeticDef_2444 I t ω) = b) = card_abs_prod_le_lem (fun ω => E ω = b) := fun b t => by
    have h : card_abs_prod_le_lem (fun ω => E ω = b ∧ IsPrimeLePred116 I ω = t) =
        card_abs_prod_le_lem (fun ω => IsPrimeLePred116 I ω = t) * card_abs_prod_le_lem (fun ω => E (coreArithmeticDef_2444 I t ω) = b) := by
      rw [← CombinatoricsGraphNs104.convex_measure_eq_of_disjoint_lem_32 (hT t) (hB b t) hIK]
      exact CombinatoricsGraphNs104.convex_measure_eq_zero_lem_322 fun ω =>
        ⟨fun ⟨e, x⟩ => ⟨x, by rwa [core_arithmetic_eq_lem_25614 x]⟩,
          fun ⟨x, e⟩ => ⟨by rwa [core_arithmetic_eq_lem_25614 x] at e, x⟩⟩
    exact mul_left_cancel₀ (core_arithmetic_lt_lem_404 I t).ne'
      (h.symm.trans ((hind.2.2 b t).trans (mul_comm _ _)))
  have triple : ∀ (a b : Γ) (t : (n : I) → Fin (ConvexMeasureTypeclass.size (n : CombinatoricsGraphNs16))),
      card_abs_prod_le_lem (fun ω => IsPrimeLePred116 I ω = t ∧ (convex_measure_eq_lem_1760 g E ω = a ∧ E ω = b)) =
        card_abs_prod_le_lem (fun ω => IsPrimeLePred116 I ω = t) * (card_abs_prod_le_lem (fun ω => E ω = a) * card_abs_prod_le_lem (fun ω => E ω = b)) :=
      fun a b t => by
    have hKK' : DependsOn (fun ω => E (coreArithmeticDef_2444 I t ω) = b ∧
        convex_measure_eq_lem_1760 g (fun ω => E (coreArithmeticDef_2444 I t ω) = a) ω) ((K ∪ K' : Finset CombinatoricsGraphNs16) : Set CombinatoricsGraphNs16) :=
      fun ω ω' e =>
        congrArg₂ And (hB b t fun n hn => e n (Finset.mem_coe.2 (Finset.mem_union_left _ hn)))
          (hgB a t fun n hn => e n (Finset.mem_coe.2 (Finset.mem_union_right _ hn)))
    have mvpolyPolyDef_634 : card_abs_prod_le_lem (fun ω => IsPrimeLePred116 I ω = t ∧ (convex_measure_eq_lem_1760 g E ω = a ∧ E ω = b)) =
        card_abs_prod_le_lem (fun ω => IsPrimeLePred116 I ω = t ∧
          (E (coreArithmeticDef_2444 I t ω) = b ∧ convex_measure_eq_lem_1760 g (fun ω => E (coreArithmeticDef_2444 I t ω) = a) ω)) := by
      refine CombinatoricsGraphNs104.convex_measure_eq_zero_lem_322 fun ω => and_congr_right fun x => ?_
      have x' : IsPrimeLePred116 I (g.1.symm ω) = t := (congrFun h_exists_hyp_126 ω).trans x
      have hg : (convex_measure_eq_lem_1760 g E ω = a) ↔ convex_measure_eq_lem_1760 g (fun ω => E (coreArithmeticDef_2444 I t ω) = a) ω := by
        change E (g.1.symm ω) = a ↔ E (coreArithmeticDef_2444 I t (g.1.symm ω)) = a
        rw [core_arithmetic_eq_lem_25614 x']
      rw [hg, core_arithmetic_eq_lem_25614 x, and_comm]
    rw [mvpolyPolyDef_634, CombinatoricsGraphNs104.convex_measure_eq_of_disjoint_lem_32 (hT t) hKK' h_disjoint_hyp_6,
      CombinatoricsGraphNs104.convex_measure_eq_of_disjoint_lem_32 (hB b t) (hgB a t) h_subset_hyp_216.symm,
      convex_measure_eq_lem_3330 g ⟨K, hB a t⟩, pB a t, pB b t, mul_comm (card_abs_prod_le_lem fun ω => E ω = b)]
  have coreArithmeticDef_2378 : ∀ a b : Γ, card_abs_prod_le_lem (fun ω => convex_measure_eq_lem_1760 g E ω = a ∧ E ω = b) =
      card_abs_prod_le_lem (fun ω => E ω = a) * card_abs_prod_le_lem (fun ω => E ω = b) := fun a b => by
    have h_step_hyp_52250 : Loc (fun ω => convex_measure_eq_lem_1760 g E ω = a ∧ E ω = b) :=
      ((hind.1.convex_measure_eq_lem_1760 g).mvpoly_poly_eq_lem_28 hind.1).comp fun x => x.1 = a ∧ x.2 = b
    rw [← CombinatoricsGraphNs104.sum_mem_lem_576 (CombinatoricsGraphNs104.convex_measure_eq_lem_7544 I) h_step_hyp_52250 (s := Finset.univ)
        fun _ _ => Finset.mem_univ _,
      Finset.sum_congr rfl fun t _ => triple a b t, ← Finset.sum_mul,
      CombinatoricsGraphNs104.sum_mem_lem_1544 (CombinatoricsGraphNs104.convex_measure_eq_lem_7544 I) fun _ => Finset.mem_univ _, one_mul]
  have law : ∀ a : Γ, card_abs_prod_le_lem (fun ω => convex_measure_eq_lem_1760 g E ω = a) = card_abs_prod_le_lem (fun ω => E ω = a) := fun a =>
    convex_measure_eq_lem_3330 g (hind.1.comp (· = a))
  refine ⟨⟨hind.1.convex_measure_eq_lem_1760 g, hind.1, fun a b => by rw [coreArithmeticDef_2378, law]⟩,
    (hind.1.convex_measure_eq_lem_1760 g).mvpoly_poly_eq_lem_28 hind.1, CombinatoricsGraphNs104.convex_measure_eq_lem_7544 I, fun ⟨a, b⟩ t => ?_⟩
  have h_step_hyp_18170 : card_abs_prod_le_lem (fun ω => mvpoly_poly_eq_lem_28 (convex_measure_eq_lem_1760 g E) E ω = (a, b) ∧ IsPrimeLePred116 I ω = t) =
      card_abs_prod_le_lem (fun ω => IsPrimeLePred116 I ω = t ∧ (convex_measure_eq_lem_1760 g E ω = a ∧ E ω = b)) :=
    CombinatoricsGraphNs104.convex_measure_eq_zero_lem_322 fun ω => by rw [Prod.ext_iff, and_comm]
  have h_step_hyp_40216 : card_abs_prod_le_lem (fun ω => mvpoly_poly_eq_lem_28 (convex_measure_eq_lem_1760 g E) E ω = (a, b)) =
      card_abs_prod_le_lem (fun ω => convex_measure_eq_lem_1760 g E ω = a ∧ E ω = b) :=
    CombinatoricsGraphNs104.convex_measure_eq_zero_lem_322 fun ω => Prod.ext_iff
  rw [h_step_hyp_18170, h_step_hyp_40216, triple, coreArithmeticDef_2378, mul_comm]

theorem core_arithmetic_eq_lem_5278 : CoreArithmeticStruct416 := by
  intro X _ _ _ Γ E w g g' hfix h1 h2
  have law : ConvexMeasureNs752 (convex_measure_eq_lem_1760 g E) (convex_measure_eq_lem_1760 g' E) := fun c =>
    (CombinatoricsGraphNs104.convex_measure_eq_lem_6550 h1.2.1 g c).trans (CombinatoricsGraphNs104.convex_measure_eq_lem_6550 h1.2.1 g' c).symm
  obtain ⟨γ, hγ, h_eq_hyp_4532⟩ := CombinatoricsGraphNs104.combinatorics_graph_eq_lem_380 (h1.1.mvpoly_poly_eq_lem_28 h1.2.1) (h2.1.mvpoly_poly_eq_lem_28 h2.2.1)
    (CombinatoricsGraphNs104.convex_measure_prop_lem_172 h1 h2 law fun _ => rfl)
  have hk : convex_measure_eq_lem_1760 (g'⁻¹ * γ * g) E = E := by
    funext ω
    change E (g.1.symm (γ.1.symm (g'.1 ω))) = E ω
    refine (congrFun hγ (g'.1 ω)).trans ?_
    change E (g'.1.symm (g'.1 ω)) = E ω
    rw [Equiv.symm_apply_apply]
  have h_step_hyp_10646 : γ • g • w = g' • w := by
    simpa [mul_smul] using congrArg (g' • ·) (hfix _ hk)
  rw [← dist_smul γ w (g • w), hfix γ h_eq_hyp_4532, h_step_hyp_10646]

end ExplicitBounds.CoreArithmeticNs60
