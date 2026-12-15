module

public import Proofs.CoreArithmetic.AnalyticZeroFreeCoreArithmeticEqPart4
public import Proofs.CombinatoricsGraph.AnalyticZeroFreeSumLeLog
public import Proofs.ConvexMeasure.MatrixLinearNs370ConvexMeasureNs250Part2
public import Proofs.CombinatoricsGraph.AnalyticZeroFreeCombinatoricsGraphMem
public import Proofs.ConvexMeasure.ConvexMeasureNs878ConeAbelianHeightsMem
public import Proofs.CoreArithmetic.AnalyticZeroFreeArtinGalois182

@[expose] public section

noncomputable section
open scoped NNReal BigOperators
namespace AnalyticZeroFree
open PlacedTensorLiouville CoreArithmeticNs3666 PlacedTensorLiouville.MatrixLinearNs370

variable (w : CombinatoricsGraphNs232)

theorem artin_galois_prop_lem_2476 (hI : IsArtinGaloisEqPred1330 w.A) {Γ h_step_hyp_2262 : Type} [Fintype Γ] [Fintype h_step_hyp_2262] (Θ : Nat.Primes → Type)
    [∀ P, Fintype (Θ P)] [∀ P, Nonempty (Θ P)] (Ps : Finset Nat.Primes)
    (IsAbelianHeightsLtPred32 : (towerBound → Γ) → w.A.M.F) (h_coeff_hyp_82 : Eqv IsAbelianHeightsLtPred32) (h_ne_zero_hyp_1232 : ∀ X, MatrixLinearNs1134 X → (IsAbelianHeightsLtPred32 X).integrable_integral_eq_of_tendsto_lem = 0)
    {R D ε' ζ : ℝ}
    (hy₀ : ∀ X, MatrixLinearNs1134 X → ∃ y₀, IsRat w.d y₀ R D ∧ dist y₀ (IsAbelianHeightsLtPred32 X) ≤ ε') (hζ : ∀ X, MatrixLinearNs1134 X → norm_integral_eq_of_measurable_lem (IsAbelianHeightsLtPred32 X) ≤ ζ)
    (t : Nat.Primes → (towerBound → Γ × h_step_hyp_2262) → w.A.M.F) (ht : ∀ P, ConvexMeasureStruct116 (t P))
    (htp : ∀ P E, MatrixLinearNs1134 E → CoreArithmeticNs3832 w.A (t P E))
    (r : (P : Nat.Primes) → (towerBound → Θ P) → w.A.M.F) (hr : ∀ P, Eqv (r P))
    (hr0 : ∀ P G, MatrixLinearNs1134 G → (r P G).integrable_integral_eq_of_tendsto_lem = 0) (γ ϱ : Nat.Primes → ℝ)
    (hγ : ∀ P ∈ Ps, ∀ (X : towerBound → Γ) (Rx : towerBound → h_step_hyp_2262) (G : towerBound → Θ P), MatrixLinearNs1134 (mvpoly_poly_eq_lem_28 (mvpoly_poly_eq_lem_28 X Rx) G) →
      γ P ≤ (w.A.pl P).b (IsAbelianHeightsLtPred32 X) ((w.A.pl P).nu_2 (t P (mvpoly_poly_eq_lem_28 X Rx) ⊞₂ r P G)))
    (h_lt_hyp_82 : ∀ P ∈ Ps, ∀ (X : towerBound → Γ) (Rx : towerBound → h_step_hyp_2262) (G : towerBound → Θ P), MatrixLinearNs1134 (mvpoly_poly_eq_lem_28 (mvpoly_poly_eq_lem_28 X Rx) G) →
      norm_integral_eq_of_measurable_lem (t P (mvpoly_poly_eq_lem_28 X Rx) ⊞₂ r P G) ≤ ϱ P ∧ norm_integral_eq_of_measurable_lem (r P G) ≤ ϱ P)
    {N : ℕ} (hN : 1 ≤ N) (CombinatoricsGraphNs270 : Fin N → towerBound → Γ) (h_step_hyp_18274 : Fin N → towerBound → h_step_hyp_2262)
    (hU : MatrixLinearNs1134 fun ω i => (CombinatoricsGraphNs270 i ω, h_step_hyp_18274 i ω))
    (I : Fin N → Finset CombinatoricsGraphNs16) (hIn : ∀ i, DependsOn (mvpoly_poly_eq_lem_28 (CombinatoricsGraphNs270 i) (h_step_hyp_18274 i)) (I i : Set CombinatoricsGraphNs16))
    (hId : Pairwise fun i j => Disjoint (I i) (I j)) (ν : MatrixLinearNs110.ConvexMeasureNs w.A)
    (h_lt_hyp_1986 : ∀ P ∈ Ps, ν.n P = (w.A.pl P).nu_2 (core_arithmetic_prop_lem_1546 Finset.univ fun i => t P (mvpoly_poly_eq_lem_28 (CombinatoricsGraphNs270 i) (h_step_hyp_18274 i)))) :
    ∃ (y : Fin N → w.A.M.F) (x : Nat.Primes → w.A.M.F), (∀ P ∈ Ps, 0 ≤ ϱ P) ∧
      (∀ i, IsRat w.d (y i) R D) ∧
      dist (core_arithmetic_prop_lem_1546 Finset.univ y) (core_arithmetic_prop_lem_1546 Finset.univ fun i => IsAbelianHeightsLtPred32 (CombinatoricsGraphNs270 i)) ≤ √N * ε' ∧
      norm_integral_eq_of_measurable_lem (core_arithmetic_prop_lem_1546 Finset.univ fun i => IsAbelianHeightsLtPred32 (CombinatoricsGraphNs270 i)) ≤ √N * ζ ∧ (∀ P, (x P).integrable_integral_eq_of_tendsto_lem = 0) ∧
      (∀ P ∈ Ps, ∀ i, γ P - ε' * ϱ P ≤ (w.A.pl P).b (y i) ((w.A.pl P).nu_2 (x P))) ∧
      (∀ P ∈ Ps, norm_integral_eq_of_measurable_lem (x P) ≤ 3 * N * ϱ P) ∧
      (∀ P ∈ Ps, dist ((w.A.pl P).nu_2 (x P)) (ν.n P) ≤ ϱ P) := by
  obtain ⟨h_step_hyp_61630, h_finite_hyp_74⟩ := (convex_measure_iff_lem_316 (E := fun i => mvpoly_poly_eq_lem_28 (CombinatoricsGraphNs270 i) (h_step_hyp_18274 i))).mp hU
  obtain ⟨y, hyR, h_step_hyp_37684, hyb, hyo⟩ := combinatorics_graph_prop_lem_966 w IsAbelianHeightsLtPred32 h_coeff_hyp_82 h_ne_zero_hyp_1232 hy₀ hN CombinatoricsGraphNs270 h_step_hyp_18274 hU I hIn hId
  classical
  choose G J h_disjoint_hyp_26 h_det_hyp_70 h_mem_hyp_1874 using fun P => disjoint_exists_lem_62 (Θ P) (Finset.univ.biUnion I)
  have h_step_hyp_54284 : ∀ P, DependsOn (G P) (J P : Set CombinatoricsGraphNs16) := fun P => CombinatoricsGraphNs104.card_eq_lem_652 (h_mem_hyp_1874 P)
  have h_step_hyp_51326 : DependsOn (fun ω i => (CombinatoricsGraphNs270 i ω, h_step_hyp_18274 i ω)) ((Finset.univ.biUnion I : Finset CombinatoricsGraphNs16) : Set CombinatoricsGraphNs16) :=
    fun ω ω' h => funext fun i => hIn i fun n hn =>
      h n (Finset.mem_coe.mpr (Finset.mem_biUnion.mpr ⟨i, Finset.mem_univ _, Finset.mem_coe.mp hn⟩))
  have h_step_hyp_31806 : ∀ P, Indep (G P) fun ω i => (CombinatoricsGraphNs270 i ω, h_step_hyp_18274 i ω) := fun P =>
    convex_measure_prop_of_disjoint_lem_2 (h_step_hyp_54284 P) h_step_hyp_51326 (h_disjoint_hyp_26 P).symm
  have val_fld_4290 : ∀ P i, MatrixLinearNs1134 (mvpoly_poly_eq_lem_28 (mvpoly_poly_eq_lem_28 (CombinatoricsGraphNs270 i) (h_step_hyp_18274 i)) (G P)) := fun P i =>
    convex_measure_iff_lem_102.mpr ⟨h_step_hyp_61630 i, h_det_hyp_70 P, ((h_step_hyp_31806 P).symm.mono (fun ω ω' h => by
      have := congrFun h i; exact this) (fun ω ω' h => h))⟩
  have h_lt_hyp_1714 : ∀ P ∈ Ps, 0 ≤ ϱ P := by
    intro P hP
    have i0 : Fin N := ⟨0, hN⟩
    exact le_trans (convex_measure_eq_zero_lem_728 _) (h_lt_hyp_82 P hP (CombinatoricsGraphNs270 i0) (h_step_hyp_18274 i0) (G P) (val_fld_4290 P i0)).2
  have hZT : ∀ α, IsConvexMeasureEqPred184 (mvpoly_poly_eq_lem_28 (CombinatoricsGraphNs270 α) (h_step_hyp_18274 α)) (fun ω i => (CombinatoricsGraphNs270 i ω, h_step_hyp_18274 i ω)) := fun α ω ω' h => congrFun h α
  have h_step_hyp_47444 : ∀ P, Indep (fun ω α => mvpoly_poly_eq_lem_28 (CombinatoricsGraphNs270 α) (h_step_hyp_18274 α) ω) (G P) := fun P => (h_step_hyp_31806 P).symm
  let K : Fin N → Set w.A.M.F := fun α => {u | ConvexMeasureConeNs2 (mvpoly_poly_eq_lem_28 (CombinatoricsGraphNs270 α) (h_step_hyp_18274 α)) u ∧ u.integrable_integral_eq_of_tendsto_lem = 0}
  have hK : ∀ α, ConvexMeasureConeNs22 (K α) := fun α =>
    ⟨⟨(closed_abs_eq_lem_2 _).1.zero, FilteredRingGrading.convex_measure_eq_zero_lem_854⟩, fun c u hu => ⟨(closed_abs_eq_lem_2 _).1.smul c u hu.1, by
      rw [FilteredRingGrading.integral_le_lem_12, hu.2, mul_zero]⟩, fun u hu v core_arithmetic_eq_lem_15176 => ⟨(closed_abs_eq_lem_2 _).1.box u hu.1 v core_arithmetic_eq_lem_15176.1, by
      rw [FilteredRingGrading.convex_measure_eq_lem_1062, hu.2, core_arithmetic_eq_lem_15176.2, add_zero]⟩⟩
  have hKN : ∀ α, ∀ u ∈ K α, ConvexMeasureConeNs14 u ∧ ConvexMeasureConeNs2 (mvpoly_poly_eq_lem_28 (CombinatoricsGraphNs270 α) (h_step_hyp_18274 α)) u := fun α u hu => ⟨convex_measure_eq_lem_3976 hu.2, hu.1⟩
  have h0K : ∀ α, (0 : w.A.M.F) ∈ K α := fun α => (hK α).zero
  have cardSumDef_10 : ∀ P α, t P (mvpoly_poly_eq_lem_28 (CombinatoricsGraphNs270 α) (h_step_hyp_18274 α)) ∈ K α := fun P α =>
    ⟨(ht P).eqv.polynomial_rings_exists_lem (h_step_hyp_61630 α), ((ht P).coreArithmeticDef_824 _ (h_step_hyp_61630 α)).integrable_integral_eq_of_tendsto_lem⟩
  have h_step_hyp_50392 : ∀ α, IsAbelianHeightsLtPred32 (CombinatoricsGraphNs270 α) ∈ K α := fun α =>
    ⟨(h_coeff_hyp_82.polynomial_rings_exists_lem (convex_measure_iff_lem_102.mp (h_step_hyp_61630 α)).1).mono (fun ω ω' h => congrArg Prod.fst h), h_ne_zero_hyp_1232 _ (convex_measure_iff_lem_102.mp (h_step_hyp_61630 α)).1⟩
  have h_mem_hyp_1012 : core_arithmetic_prop_lem_1546 (Finset.univ : Finset (Fin N)) (fun _ => (0 : w.A.M.F)) = 0 := ConvexMeasureNs878.convex_measure_eq_zero_lem_176 fun _ _ => rfl
  have h_le_hyp_12014 : ∀ P, ConvexMeasureConeNs2 (G P) (r P (G P)) := fun P => (hr P).polynomial_rings_exists_lem (h_det_hyp_70 P)
  have h_poly_hyp_34 : ∀ P, (r P (G P)).integrable_integral_eq_of_tendsto_lem = 0 := fun P => hr0 P (G P) (h_det_hyp_70 P)
  have h_step_hyp_52886 : ∀ P, ConvexMeasureConeNs2 (G P) (0 : w.A.M.F) := fun P => (closed_abs_eq_lem_2 _).1.zero
  have i0 : Fin N := ⟨0, hN⟩
  have prop_fld_972 : 0 ≤ ζ := le_trans (convex_measure_eq_zero_lem_728 _) (hζ _ (convex_measure_iff_lem_102.mp (h_step_hyp_61630 i0)).1)
  have hb : norm_integral_eq_of_measurable_lem (core_arithmetic_prop_lem_1546 Finset.univ fun i => IsAbelianHeightsLtPred32 (CombinatoricsGraphNs270 i)) ≤ √N * ζ := by
    have BinaryPolynomial : Nat.Primes := ⟨2, Nat.prime_two⟩
    have h := (sum_eq_lem_2354 h_finite_hyp_74 (h_step_hyp_47444 BinaryPolynomial) hK hKN (x := fun i => IsAbelianHeightsLtPred32 (CombinatoricsGraphNs270 i)) (x' := fun _ => 0) h_step_hyp_50392 h0K (h_step_hyp_52886 BinaryPolynomial)
      (h_step_hyp_52886 BinaryPolynomial)).2.1
    simp only [h_mem_hyp_1012, convex_measure_eq_lem_2852, dist_self] at h
    have hs : ∑ i, dist (IsAbelianHeightsLtPred32 (CombinatoricsGraphNs270 i)) 0 ^ 2 ≤ N * ζ ^ 2 := by
      have := Finset.sum_le_sum (s := (Finset.univ : Finset (Fin N))) fun i _ =>
        pow_le_pow_left₀ (convex_measure_eq_zero_lem_728 _) (hζ _ (convex_measure_iff_lem_102.mp (h_step_hyp_61630 i)).1) 2
      simp only [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul] at this
      exact this
    have hsq : norm_integral_eq_of_measurable_lem (core_arithmetic_prop_lem_1546 Finset.univ fun i => IsAbelianHeightsLtPred32 (CombinatoricsGraphNs270 i)) ^ 2 ≤ (√N * ζ) ^ 2 := by
      rw [mul_pow, Real.sq_sqrt (Nat.cast_nonneg N)]
      show dist _ 0 ^ 2 ≤ _
      nlinarith
    exact abs_le_of_sq_le_sq' hsq (by positivity) |>.2
  refine ⟨y, fun P => (core_arithmetic_prop_lem_1546 Finset.univ fun i => t P (mvpoly_poly_eq_lem_28 (CombinatoricsGraphNs270 i) (h_step_hyp_18274 i))) ⊞₂ r P (G P), h_lt_hyp_1714, hyR, hyb, hb,
    ?_, ?_, ?_, ?_⟩
  · intro P
    have := (sum_eq_lem_2354 h_finite_hyp_74 (h_step_hyp_47444 P) hK hKN (x := fun i => t P (mvpoly_poly_eq_lem_28 (CombinatoricsGraphNs270 i) (h_step_hyp_18274 i))) (x' := fun _ => 0)
      (cardSumDef_10 P) h0K (h_le_hyp_12014 P) (h_step_hyp_52886 P)).1
    rw [FilteredRingGrading.convex_measure_eq_lem_1062, this.integrable_integral_eq_of_tendsto_lem, h_poly_hyp_34, add_zero]
  · intro P hP i
    have h_step_hyp_22812 : (y i).integrable_integral_eq_of_tendsto_lem = 0 := (hyR i).mean
    have h_eq_zero_hyp_28 : (IsAbelianHeightsLtPred32 (CombinatoricsGraphNs270 i)).integrable_integral_eq_of_tendsto_lem = 0 := h_ne_zero_hyp_1232 _ (convex_measure_iff_lem_102.mp (h_step_hyp_61630 i)).1
    have h_eq_zero_hyp_132 : (t P (mvpoly_poly_eq_lem_28 (CombinatoricsGraphNs270 i) (h_step_hyp_18274 i)) ⊞₂ r P (G P)).integrable_integral_eq_of_tendsto_lem = 0 := by
      rw [FilteredRingGrading.convex_measure_eq_lem_1062, (cardSumDef_10 P i).2, h_poly_hyp_34, add_zero]
    have hlip := abs_le_lem_404 (w.A.pl P) h_step_hyp_22812 h_eq_zero_hyp_28 (((w.A.pl P).abs_eq_zero_lem_218
      (t P (mvpoly_poly_eq_lem_28 (CombinatoricsGraphNs270 i) (h_step_hyp_18274 i)) ⊞₂ r P (G P)) 0).2.1)
    rw [(w.A.pl P).abs_eq_zero_lem_38, core_arithmetic_eq_zero_lem_808 h_eq_zero_hyp_132] at hlip
    have hn := (h_lt_hyp_82 P hP (CombinatoricsGraphNs270 i) (h_step_hyp_18274 i) (G P) (val_fld_4290 P i)).1
    have hε : 0 ≤ ε' := le_trans dist_nonneg (h_step_hyp_37684 i)
    have hm : dist (y i) (IsAbelianHeightsLtPred32 (CombinatoricsGraphNs270 i)) * norm_integral_eq_of_measurable_lem (t P (mvpoly_poly_eq_lem_28 (CombinatoricsGraphNs270 i) (h_step_hyp_18274 i)) ⊞₂ r P (G P)) ≤ ε' * ϱ P :=
      mul_le_mul (h_step_hyp_37684 i) hn (convex_measure_eq_zero_lem_728 _) hε
    have hg := hγ P hP (CombinatoricsGraphNs270 i) (h_step_hyp_18274 i) (G P) (val_fld_4290 P i)
    have h1 : γ P - ε' * ϱ P ≤ (w.A.pl P).b (y i) ((w.A.pl P).nu_2 (t P (mvpoly_poly_eq_lem_28 (CombinatoricsGraphNs270 i) (h_step_hyp_18274 i)) ⊞₂ r P (G P))) := by
      have := (abs_le.mp hlip).1
      linarith
    refine h1.trans ?_
    have huf : ∀ j, ConvexMeasureConeNs2 (IsPrimeLePred116 (I j)) (t P (mvpoly_poly_eq_lem_28 (CombinatoricsGraphNs270 j) (h_step_hyp_18274 j))) := fun j =>
      (cardSumDef_10 P j).1.mono (ConvexMeasureNs182.combinatorics_graph_eq_lem_6060 (hIn j))
    have hρ : ConvexMeasureConeNs2 (IsPrimeLePred116 (J P)) (r P (G P)) := (h_le_hyp_12014 P).mono (ConvexMeasureNs182.combinatorics_graph_eq_lem_6060 (h_step_hyp_54284 P))
    have hJI : ∀ j, Disjoint (J P) (I j) := fun j =>
      ((h_disjoint_hyp_26 P).symm).mono_right (Finset.subset_biUnion_of_mem I (Finset.mem_univ j))
    exact disjoint_mem_lem_8 hI P h_step_hyp_22812 (fun j => t P (mvpoly_poly_eq_lem_28 (CombinatoricsGraphNs270 j) (h_step_hyp_18274 j))) I (fun j => htp P _ (h_step_hyp_61630 j)) huf
      (fun j => (cardSumDef_10 P j).2) i (fun j hj => hyo i j (Ne.symm hj) _ (cardSumDef_10 P j).1) (J P) (r P (G P)) hρ (h_poly_hyp_34 P)
      Finset.univ.toList (Finset.mem_toList.mpr (Finset.mem_univ i)) (Finset.nodup_toList _)
      (fun j _ => hJI j) ((Finset.nodup_toList _).pairwise_of_forall_ne fun a _ b _ hab => hId hab)
  · intro P hP
    have hsum := (sum_eq_lem_2354 h_finite_hyp_74 (h_step_hyp_47444 P) hK hKN (x := fun i => t P (mvpoly_poly_eq_lem_28 (CombinatoricsGraphNs270 i) (h_step_hyp_18274 i))) (x' := fun _ => 0)
      (cardSumDef_10 P) h0K (h_le_hyp_12014 P) (h_step_hyp_52886 P)).2.1
    simp only [h_mem_hyp_1012, convex_measure_eq_lem_2852] at hsum
    have matrix_linear_le_lem_796 : ∀ i, dist (t P (mvpoly_poly_eq_lem_28 (CombinatoricsGraphNs270 i) (h_step_hyp_18274 i))) 0 ^ 2 ≤ ϱ P ^ 2 := by
      intro i
      have hi : Indep (mvpoly_poly_eq_lem_28 (CombinatoricsGraphNs270 i) (h_step_hyp_18274 i)) (G P) := (h_step_hyp_31806 P).symm.mono (hZT i) (fun ω ω' h => h)
      have h_le_hyp_7226 : ConvexMeasureConeNs14 (0 : w.A.M.F) := convex_measure_eq_lem_3976 FilteredRingGrading.convex_measure_eq_zero_lem_854
      have h2 := (convex_measure_eq_lem_7626 (x := t P (mvpoly_poly_eq_lem_28 (CombinatoricsGraphNs270 i) (h_step_hyp_18274 i))) (x' := 0)
        (y := r P (G P)) (y' := 0) hi (hKN i _ (cardSumDef_10 P i)).1 h_le_hyp_7226 (by rw [convex_measure_eq_lem_2852]; exact (hKN i _ (cardSumDef_10 P i)).1)
        (cardSumDef_10 P i).1 (closed_abs_eq_lem_2 _).1.zero (h_le_hyp_12014 P) (h_step_hyp_52886 P)).1
      simp only [convex_measure_eq_lem_2852] at h2
      have hn := (h_lt_hyp_82 P hP (CombinatoricsGraphNs270 i) (h_step_hyp_18274 i) (G P) (val_fld_4290 P i)).1
      have hn2 : dist (t P (mvpoly_poly_eq_lem_28 (CombinatoricsGraphNs270 i) (h_step_hyp_18274 i)) ⊞₂ r P (G P)) 0 ^ 2 ≤ ϱ P ^ 2 :=
        pow_le_pow_left₀ (convex_measure_eq_zero_lem_728 _) hn 2
      nlinarith [sq_nonneg (dist (r P (G P)) 0)]
    have norm_le_lem_480 : dist (r P (G P)) 0 ^ 2 ≤ ϱ P ^ 2 :=
      pow_le_pow_left₀ (convex_measure_eq_zero_lem_728 _) (h_lt_hyp_82 P hP (CombinatoricsGraphNs270 i0) (h_step_hyp_18274 i0) (G P) (val_fld_4290 P i0)).2 2
    have hs : ∑ i, dist (t P (mvpoly_poly_eq_lem_28 (CombinatoricsGraphNs270 i) (h_step_hyp_18274 i))) 0 ^ 2 ≤ N * ϱ P ^ 2 := by
      have := Finset.sum_le_sum (s := (Finset.univ : Finset (Fin N))) fun i _ => matrix_linear_le_lem_796 i
      simp only [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul] at this
      exact this
    have hN1 : (1 : ℝ) ≤ N := by exact_mod_cast hN
    have hsq : norm_integral_eq_of_measurable_lem ((core_arithmetic_prop_lem_1546 Finset.univ fun i => t P (mvpoly_poly_eq_lem_28 (CombinatoricsGraphNs270 i) (h_step_hyp_18274 i))) ⊞₂ r P (G P)) ^ 2 ≤ (3 * N * ϱ P) ^ 2 := by
      show dist _ 0 ^ 2 ≤ _
      have e : dist ((core_arithmetic_prop_lem_1546 Finset.univ fun i => t P (mvpoly_poly_eq_lem_28 (CombinatoricsGraphNs270 i) (h_step_hyp_18274 i))) ⊞₂ r P (G P)) 0 ^ 2 =
          ∑ i, dist (t P (mvpoly_poly_eq_lem_28 (CombinatoricsGraphNs270 i) (h_step_hyp_18274 i))) 0 ^ 2 + dist (r P (G P)) 0 ^ 2 := hsum
      have hq : 0 ≤ ϱ P ^ 2 := sq_nonneg _
      have hN2 : (N : ℝ) ≤ N ^ 2 := by nlinarith
      have a1 : (N : ℝ) * ϱ P ^ 2 ≤ N ^ 2 * ϱ P ^ 2 := mul_le_mul_of_nonneg_right hN2 hq
      have a2 : ϱ P ^ 2 ≤ N ^ 2 * ϱ P ^ 2 := by nlinarith
      have a3 : (3 * N * ϱ P) ^ 2 = 9 * (N ^ 2 * ϱ P ^ 2) := by ring
      rw [e, a3]
      nlinarith
    exact abs_le_of_sq_le_sq' hsq (by have := h_lt_hyp_1714 P hP; positivity) |>.2
  · intro P hP
    have h_le_hyp_10528 := (sum_eq_lem_2354 h_finite_hyp_74 (h_step_hyp_47444 P) hK hKN (x := fun i => t P (mvpoly_poly_eq_lem_28 (CombinatoricsGraphNs270 i) (h_step_hyp_18274 i))) (x' := fun _ => 0)
      (cardSumDef_10 P) h0K (h_le_hyp_12014 P) (h_step_hyp_52886 P)).1
    have h_mem_hyp_3206 : ConvexMeasureConeNs2 (fun ω i => (CombinatoricsGraphNs270 i ω, h_step_hyp_18274 i ω)) (core_arithmetic_prop_lem_1546 Finset.univ fun i => t P (mvpoly_poly_eq_lem_28 (CombinatoricsGraphNs270 i) (h_step_hyp_18274 i))) :=
      (closed_abs_eq_lem_2 _).1.core_arithmetic_prop_lem_1546 fun i _ => (cardSumDef_10 P i).1.mono (hZT i)
    have hc := (convex_measure_eq_lem_3186 (h_step_hyp_47444 P) h_le_hyp_10528 h_mem_hyp_3206 (h_le_hyp_12014 P) (h_step_hyp_52886 P)).1
    rw [convex_measure_eq_lem_2852] at hc
    rw [h_lt_hyp_1986 P hP]
    refine le_trans ((w.A.pl P).abs_eq_zero_lem_218 _ _).1 ?_
    rw [core_arithmetic_eq_zero_lem_808 (by rw [FilteredRingGrading.convex_measure_eq_lem_1062, h_le_hyp_10528.integrable_integral_eq_of_tendsto_lem, h_poly_hyp_34, add_zero]), core_arithmetic_eq_zero_lem_808 h_le_hyp_10528.integrable_integral_eq_of_tendsto_lem, hc]
    exact (h_lt_hyp_82 P hP (CombinatoricsGraphNs270 i0) (h_step_hyp_18274 i0) (G P) (val_fld_4290 P i0)).2

end AnalyticZeroFree
