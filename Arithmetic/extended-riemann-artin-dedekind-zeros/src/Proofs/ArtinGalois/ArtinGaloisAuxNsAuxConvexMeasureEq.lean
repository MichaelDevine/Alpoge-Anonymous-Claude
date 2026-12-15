module

public import Proofs.ArtinGalois.ArtinDedekindLSeriesDepth
public import Proofs.ArtinGalois.ArtinGaloisNs280DisjointEq22
public import Proofs.ArtinGalois.QuantitativeCubeZmod178
public import Proofs.ArtinGalois.QuantitativeArtinGaloisEqPart13
public import Proofs.ConvexMeasure.AnalyticZeroFreeFieldConvexMeasureEq
public import Proofs.ConvexMeasure.ConeConvexMeasureEq
public import Proofs.ConvexMeasure.ConeSubmoduleLe94
public import Proofs.ConvexMeasure.ConvexMeasureNs620ConvexMeasure402
public import Proofs.MatrixLinear.TopConeAbsEq1118Part2
public import Proofs.CombinatoricsGraph.CombinatoricsGraphVarNsConeAbsMem326Part2

@[expose] public section

noncomputable section
open MeasureTheory
open scoped BigOperators NumberField NNReal
namespace ArtinDedekindLSeries.ArtinGaloisNs36.ArtinGaloisAuxNs
open PlacedTensorLiouville PlacedTensorLiouville.MatrixLinearNs370 CoreArithmeticNs3666 AnalyticZeroFree AnalyticZeroFree.Field AnalyticZeroFree.Field.Quantitative

section Aux
open PlacedTensorLiouville.MatrixLinearNs1650

theorem convex_measure_eq_zero_lem_460 {K : Type} [Field K] {W : ConvexMeasureNs210 K} {σ : Type} (s : Finset σ) :
    core_arithmetic_prop_lem_1546 s (fun _ : σ => (0 : W.M.F)) = 0 := by
  unfold core_arithmetic_prop_lem_1546
  induction s.toList with
  | nil => rfl
  | cons b l ih => rw [List.map_cons, List.foldr_cons, ih, CoreArithmeticNs3666.convex_measure_eq_lem_2852]

theorem artin_galois_eq_of_zmod_lem_42 {T κ Δ : Type} [Fintype T] [DecidableEq T] {m : ℕ} [NeZero m] {Z : towerBound → Δ}
    (E' : Unit × T → towerBound → ZMod m) (h_exp_le_hyp_114 : MatrixLinearNs1134 (fun o i => E' i o)) (hi : Indep (fun o i => E' i o) Z)
    (g : κ × T → Δ → ZMod m) (i : κ × T) :
    MatrixLinearNs1134 (fun o => E' ((), i.2) o + g i (Z o)) ∧ Indep (fun o => E' ((), i.2) o + g i (Z o)) Z := by
  have hc : MatrixLinearNs1134 (E' ((), i.2)) := ((convex_measure_iff_lem_316 (E := E')).1 h_exp_le_hyp_114).1 ((), i.2)
  have h_eq_hyp_2230 : Indep (E' ((), i.2)) Z :=
    Indep.mono hi (fun ω ω' h => congrFun h ((), i.2)) (PlacedTensorLiouville.MatrixLinearNs370.CombinatoricsGraphNs104.core_arithmetic_eq_lem_17244 Z)
  exact Indep.wittSubspaceDef_454 hc h_eq_hyp_2230 fun d => Equiv.addRight (g i d)

theorem sum_mem_lem_1830 {n : ℕ} {κ : Type} [DecidableEq κ] (b : κ → ℕ → ℝ → ℝ≥0) (hb : ∀ k, ConvexMeasureNs1910 n (b k))
    (s : Finset κ) : ConvexMeasureNs1910 n (∑ k ∈ s, b k) := by
  induction s using Finset.induction_on with
  | empty =>
    rw [Finset.sum_empty]
    exact ⟨fun _ => measurable_const, ⟨0, fun _ _ => le_rfl⟩, fun _ _ => le_rfl, fun _ _ => rfl⟩
  | insert k s hk ih =>
    rw [Finset.sum_insert hk]
    obtain ⟨h1, ⟨A, hA⟩, h3, h4⟩ := hb k
    obtain ⟨g1, ⟨B, hB⟩, coreArithmeticDef_2204, artin_galois_eq_lem_10278⟩ := ih
    refine ⟨fun m => (h1 m).add (g1 m), ⟨A + B, fun m μ => add_le_add (hA m μ) (hB m μ)⟩,
      fun m μ => add_le_add (h3 m μ) (coreArithmeticDef_2204 m μ), fun m hm => ?_⟩
    rw [Pi.add_apply, h4 m hm, artin_galois_eq_lem_10278 m hm, add_zero]

variable {p : ℕ} [Fact p.Prime] {W : primeZmodDef_40 p} [W.IsDense] {D : ConvexMeasureNs90 W} (S : WittSubspaceNs1120 D) {n : ℕ}

theorem artin_galois_eq_zero_lem_1006 {Γ Δ : Type} {Z₁ : towerBound → Γ} {Z₂ : towerBound → Δ} (h : Indep Z₁ Z₂) {x u : W.M.F}
    (hN : ConvexMeasureConeNs14 x) (hx : ConvexMeasureConeNs2 Z₁ x) (hu : ConvexMeasureConeNs2 Z₂ u) : tensorLiouvilleDef_126 u x = 0 := by
  have h1 := CombinatoricsGraphVarNs.combinatorics_graph_eq_lem_4000 h hN hx hu hu
  have h2 := Top.matrix_linear_le_lem_970 u x
  rw [CoreArithmeticNs3666.convex_measure_eq_lem_5090 u x, convex_measure_eq_lem_500 u (x ⊞₂ u), h1, convex_measure_eq_zero_lem_266] at h2
  linarith

theorem sum_mem_of_zmod_lem_14 [NeZero (p ^ n)] {κ : Type} [DecidableEq κ] {ℒ : Set W.M.F} (h_step_hyp_57356 : CoreArithmeticNs488 ℒ)
    {E : towerBound → ZMod (p ^ n)} (hE : MatrixLinearNs1134 E) (hmem : ∀ c, ConvexMeasureNs1910 n c → primeZmodDef_20 S n c E ∈ ℒ)
    (b : κ → ℕ → ℝ → ℝ≥0) (hb : ∀ k, ConvexMeasureNs1910 n (b k)) (s : Finset κ) :
    primeZmodDef_20 S n (∑ k ∈ s, b k) E = core_arithmetic_prop_lem_1546 s fun k => primeZmodDef_20 S n (b k) E := by
  induction s using Finset.induction_on with
  | empty =>
    rw [Finset.sum_empty, AnalyticZeroFree.Cone.artin_galois_eq_zero_lem_536 S hE]
    simp [core_arithmetic_prop_lem_1546]
  | insert k s hk ih =>
    rw [Finset.sum_insert hk, AnalyticZeroFree.Cone.convex_measure_eq_lem_6886 S (hb k) (sum_mem_lem_1830 b hb s) hE, ih,
      PlacedTensorLiouville.MatrixLinearNs370.convex_measure_eq_lem_5106 h_step_hyp_57356 hk fun i _ => hmem _ (hb i)]

theorem artin_galois_prop_of_zmod_lem_4 [NeZero (p ^ n)] {κ T : Type} [Fintype κ] [DecidableEq κ] [Fintype T] [DecidableEq T]
    (a : κ × T → ℕ → ℝ → ℝ≥0) (ha : ∀ i, ConvexMeasureNs1910 n (a i)) (polynomial_rings_lt_lem_106 : ∀ i j μ, a i j μ ≤ 1)
    (h_step_hyp_7524 : ∀ k l τ, k ≠ l → AnalyticZeroFree.Cone.matrixMatrixDef_4 p n (a (k, τ)) (a (l, τ)) = 0) {Δ : Type} {Z : towerBound → Δ}
    (IsConvexMeasureExistsPred82 : Loc Z) (E' : Unit × T → towerBound → ZMod (p ^ n)) (h_exp_le_hyp_114 : MatrixLinearNs1134 (fun o i => E' i o))
    (hi : Indep (fun o i => E' i o) Z) (g : κ × T → Δ → ZMod (p ^ n))
    (matrix_eq_zero_lem_168 : MatrixLinearNs1134 (fun o (i : κ × T) => E' ((), i.2) o + g i (Z o)))
    (hip : tensorLiouvilleDef_126 (core_arithmetic_prop_lem_1546 Finset.univ fun i => primeZmodDef_20 S n (a i) fun o => E' ((), i.2) o + g i (Z o)) (IsMvpolyPolyIdealEqZeroPred12 W Z) ≤ 0) :
    (core_arithmetic_prop_lem_1546 Finset.univ fun i => primeZmodDef_20 S n (a i) fun o => E' ((), i.2) o + g i (Z o)) ⊞₂ IsMvpolyPolyIdealEqZeroPred12 W Z =
      (core_arithmetic_prop_lem_1546 Finset.univ fun q : Unit × T => primeZmodDef_20 S n (∑ k, a (k, q.2)) (E' q)) ⊞₂ IsMvpolyPolyIdealEqZeroPred12 W Z := by
  classical
  set F : W.M.F := IsMvpolyPolyIdealEqZeroPred12 W Z with hF
  set y : W.M.F := core_arithmetic_prop_lem_1546 Finset.univ fun i => primeZmodDef_20 S n (a i) fun o => E' ((), i.2) o + g i (Z o) with hy
  set R : W.M.F := core_arithmetic_prop_lem_1546 Finset.univ fun q : Unit × T => primeZmodDef_20 S n (∑ k, a (k, q.2)) (E' q) with hR
  have hs : ∀ q : Unit × T, ConvexMeasureNs1910 n (∑ k, a (k, q.2)) := fun q =>
    sum_mem_lem_1830 (fun k => a (k, q.2)) (fun k => ha _) _
  have h_card_eq_hyp_30 : ∀ i, MatrixLinearNs1134 (fun o => E' ((), i.2) o + g i (Z o)) ∧ Indep (fun o => E' ((), i.2) o + g i (Z o)) Z :=
    fun i => artin_galois_eq_of_zmod_lem_42 E' h_exp_le_hyp_114 hi g i
  have h_closed_hyp_24 : ∀ q, MatrixLinearNs1134 (E' q) := fun q => ((convex_measure_iff_lem_316 (E := E')).1 h_exp_le_hyp_114).1 q
  obtain ⟨ℒ, h_step_hyp_57356, hmem, hNF, -⟩ := S.convex_measure_eq_zero_of_zmod_lem_32 (E := E') h_exp_le_hyp_114
  have h_step_hyp_30336 : ∀ q c, ConvexMeasureNs1910 n c → primeZmodDef_20 S n c (E' q) ∈ ℒ := fun q c hc => hmem q _ (AnalyticZeroFree.Cone.abs_mem_lem_258 S hc)
  have h_step_hyp_12098 : ConvexMeasureConeNs2 Z F := convex_measure_eq_lem_6708 IsConvexMeasureExistsPred82
  have h_eq_hyp_7876 : ConvexMeasureConeNs14 F := convex_measure_eq_lem_3042 IsConvexMeasureExistsPred82
  have h_mem_hyp_2784 : ∀ x ∈ ℒ, tensorLiouvilleDef_126 F x = 0 := fun x hx => artin_galois_eq_zero_lem_1006 hi (hNF x hx).1 (hNF x hx).2 h_step_hyp_12098
  have h_mem_hyp_2400 : R ∈ ℒ := h_step_hyp_57356.abs_mem_lem_326.core_arithmetic_prop_lem_1546 fun q _ => h_step_hyp_30336 q _ (hs q)
  have hny : norm_integral_eq_of_measurable_lem y ^ 2 = ∑ i, AnalyticZeroFree.Cone.matrixMatrixDef_4 p n (a i) (a i) := by
    rw [← convex_measure_eq_zero_lem_266]
    exact AnalyticZeroFree.Cone.sum_eq_lem_664 S ha ha matrix_eq_zero_lem_168
  have hgs : ∀ q : Unit × T, AnalyticZeroFree.Cone.matrixMatrixDef_4 p n (∑ k, a (k, q.2)) (∑ k, a (k, q.2)) =
      ∑ k, AnalyticZeroFree.Cone.matrixMatrixDef_4 p n (a (k, q.2)) (a (k, q.2)) := by
    intro q
    rw [← AnalyticZeroFree.Cone.convex_measure_eq_lem_6076 S (hs q) (hs q) (h_closed_hyp_24 q),
      sum_mem_of_zmod_lem_14 S h_step_hyp_57356 (h_closed_hyp_24 q) (h_step_hyp_30336 q) (fun k => a (k, q.2)) (fun k => ha _) Finset.univ,
      h_step_hyp_57356.sum_mem_lem_946 (fun k _ => h_step_hyp_30336 q _ (ha _)) (fun k _ => h_step_hyp_30336 q _ (ha _))]
    refine Finset.sum_congr rfl fun k _ => ?_
    rw [Finset.sum_eq_single k (fun l _ hlk => ?_) (by simp)]
    · exact AnalyticZeroFree.Cone.convex_measure_eq_lem_6076 S (ha _) (ha _) (h_closed_hyp_24 q)
    · rw [AnalyticZeroFree.Cone.convex_measure_eq_lem_6076 S (ha _) (ha _) (h_closed_hyp_24 q)]
      exact h_step_hyp_7524 k l q.2 (Ne.symm hlk)
  have hnR : norm_integral_eq_of_measurable_lem R ^ 2 = ∑ i, AnalyticZeroFree.Cone.matrixMatrixDef_4 p n (a i) (a i) := by
    rw [← convex_measure_eq_zero_lem_266, show tensorLiouvilleDef_126 R R = ∑ q : Unit × T, AnalyticZeroFree.Cone.matrixMatrixDef_4 p n (∑ k, a (k, q.2)) (∑ k, a (k, q.2)) from
      AnalyticZeroFree.Cone.sum_eq_lem_664 S hs hs h_exp_le_hyp_114]
    simp only [hgs]
    rw [Fintype.sum_prod_type, Fintype.sum_prod_type]
    simp only [Finset.univ_unique, Finset.sum_singleton]
    exact Finset.sum_comm
  have h_step_hyp_53930 : tensorLiouvilleDef_126 R F = 0 := by rw [convex_measure_eq_lem_500]; exact h_mem_hyp_2784 R h_mem_hyp_2400
  have h_mem_hyp_2840 : tensorLiouvilleDef_126 (R ⊞₂ F) F = norm_integral_eq_of_measurable_lem F ^ 2 := by
    rw [CombinatoricsGraphVarNs.combinatorics_graph_eq_lem_4000 hi (hNF R h_mem_hyp_2400).1 (hNF R h_mem_hyp_2400).2 h_step_hyp_12098 h_step_hyp_12098, convex_measure_eq_zero_lem_266]
  have hci : ∀ i, AnalyticZeroFree.Cone.matrixMatrixDef_4 p n (a i) (a i) ≤
      tensorLiouvilleDef_126 (primeZmodDef_20 S n (a i) fun o => E' ((), i.2) o + g i (Z o)) (R ⊞₂ F) := by
    rintro ⟨k, τ⟩
    have polynomial_rings_eq_lem_1442 := h_closed_hyp_24 ((), τ)
    have h_step_hyp_36852 : Indep (E' ((), τ)) Z :=
      Indep.mono hi (fun ω ω' h => congrFun h ((), τ)) (PlacedTensorLiouville.MatrixLinearNs370.CombinatoricsGraphNs104.core_arithmetic_eq_lem_17244 Z)
    set c := primeZmodDef_20 S n (a (k, τ)) fun o => E' ((), τ) o + g (k, τ) (Z o) with hc
    set c' := primeZmodDef_20 S n (a (k, τ)) (E' ((), τ)) with hc'
    set r1 := core_arithmetic_prop_lem_1546 (Finset.univ.erase k) fun l => primeZmodDef_20 S n (a (l, τ)) (E' ((), τ)) with hr1
    set r2 := core_arithmetic_prop_lem_1546 (Finset.univ.erase ((), τ)) fun q : Unit × T => primeZmodDef_20 S n (∑ l, a (l, q.2)) (E' q) with norm_le_lem_480
    have h_mem_hyp_496 : c' ∈ ℒ := h_step_hyp_30336 _ _ (ha _)
    have h_mem_hyp_3266 : r1 ∈ ℒ := h_step_hyp_57356.abs_mem_lem_326.core_arithmetic_prop_lem_1546 fun l _ => h_step_hyp_30336 _ _ (ha _)
    have h_mem_hyp_3282 : r2 ∈ ℒ := h_step_hyp_57356.abs_mem_lem_326.core_arithmetic_prop_lem_1546 fun q _ => h_step_hyp_30336 q _ (hs q)
    have e1 : R = primeZmodDef_20 S n (∑ l, a (l, τ)) (E' ((), τ)) ⊞₂ r2 := by
      rw [hR, norm_le_lem_480]
      conv_lhs => rw [← Finset.insert_erase (Finset.mem_univ ((), τ))]
      rw [PlacedTensorLiouville.MatrixLinearNs370.convex_measure_eq_lem_5106 h_step_hyp_57356 (by simp) fun q _ => h_step_hyp_30336 q _ (hs q)]
    have e2 : primeZmodDef_20 S n (∑ l, a (l, τ)) (E' ((), τ)) = c' ⊞₂ r1 := by
      rw [sum_mem_of_zmod_lem_14 S h_step_hyp_57356 polynomial_rings_eq_lem_1442 (h_step_hyp_30336 _) (fun l => a (l, τ)) (fun l => ha _) Finset.univ, hr1, hc']
      conv_lhs => rw [← Finset.insert_erase (Finset.mem_univ k)]
      rw [PlacedTensorLiouville.MatrixLinearNs370.convex_measure_eq_lem_5106 h_step_hyp_57356 (by simp) fun l _ => h_step_hyp_30336 _ _ (ha _)]
    have hr : r1 ⊞₂ r2 ∈ ℒ := h_step_hyp_57356.box _ h_mem_hyp_3266 _ h_mem_hyp_3282
    have hsplit : R = c' ⊞₂ (r1 ⊞₂ r2) := by
      rw [e1, e2, AnalyticZeroFree.Cone.ConvexMeasureNs620.convex_measure_eq_lem_1120 h_step_hyp_57356 h_mem_hyp_496 h_mem_hyp_3266 h_mem_hyp_3282]
    set r := r1 ⊞₂ r2 with h_step_hyp_22344
    have h_coeff_eq_hyp_48 : c ⊞₂ F = c' ⊞₂ F := by
      have key := convex_measure_eq_lem_4232 (AnalyticZeroFree.Cone.convex_measure_eq_lem_180 S (ha (k, τ))).eqv
        (AnalyticZeroFree.Cone.convex_measure_eq_lem_1924 S (ha (k, τ)) (ϱ := 1) fun μ _ => polynomial_rings_lt_lem_106 _ 0 μ) polynomial_rings_eq_lem_1442 h_step_hyp_36852 (g (k, τ))
      rw [one_smul] at key
      exact key
    have hx : tensorLiouvilleDef_126 F (r ⊞₂ c') ≤ tensorLiouvilleDef_126 F r + tensorLiouvilleDef_126 F c' := by
      rw [h_mem_hyp_2784 _ (h_step_hyp_57356.box _ hr _ h_mem_hyp_496), h_mem_hyp_2784 _ hr, h_mem_hyp_2784 _ h_mem_hyp_496]; norm_num
    have hy' : tensorLiouvilleDef_126 r (F ⊞₂ c') ≤ tensorLiouvilleDef_126 r F + tensorLiouvilleDef_126 r c' := by
      rw [convex_measure_eq_lem_500 r (F ⊞₂ c'), CombinatoricsGraphVarNs.combinatorics_graph_eq_lem_4000 hi.symm h_eq_hyp_7876 h_step_hyp_12098 (hNF _ h_mem_hyp_496).2 (hNF _ hr).2,
        convex_measure_eq_lem_500 r F, h_mem_hyp_2784 _ hr, convex_measure_eq_lem_500 c' r]
      linarith
    have hcomm : R ⊞₂ F = r ⊞₂ (c ⊞₂ F) := by
      rw [hsplit, h_coeff_eq_hyp_48]
      calc (c' ⊞₂ r) ⊞₂ F = F ⊞₂ (r ⊞₂ c') := by rw [CoreArithmeticNs3666.convex_measure_eq_lem_5090, CoreArithmeticNs3666.convex_measure_eq_lem_5090 c' r]
        _ = r ⊞₂ (F ⊞₂ c') := Top.matrix_linear_eq_lem_12270 hx      hy'
        _ = r ⊞₂ (c' ⊞₂ F) := by rw [CoreArithmeticNs3666.convex_measure_eq_lem_5090 F c']
    have hcF : tensorLiouvilleDef_126 c F = 0 := by
      rw [convex_measure_eq_lem_500]
      exact artin_galois_eq_zero_lem_1006 (h_card_eq_hyp_30 (k, τ)).2 ((AnalyticZeroFree.Cone.convex_measure_eq_lem_180 S (ha _)).coreArithmeticDef_824 _ (h_card_eq_hyp_30 (k, τ)).1)
        ((AnalyticZeroFree.Cone.convex_measure_eq_lem_180 S (ha _)).eqv.polynomial_rings_exists_lem (h_card_eq_hyp_30 (k, τ)).1) h_step_hyp_12098
    have h_step_hyp_41694 : 0 ≤ tensorLiouvilleDef_126 c r := AnalyticZeroFree.Cone.core_arithmetic_lt_lem_72 S (ha _) (h_card_eq_hyp_30 (k, τ)).1 ((hNF _ hr).2.convex_measure_eq_lem_7594 h_exp_le_hyp_114.1)
    have hcc : tensorLiouvilleDef_126 c c = AnalyticZeroFree.Cone.matrixMatrixDef_4 p n (a (k, τ)) (a (k, τ)) := AnalyticZeroFree.Cone.convex_measure_eq_lem_6076 S (ha _) (ha _) (h_card_eq_hyp_30 (k, τ)).1
    rw [hcomm]
    have h1 := CoreArithmeticNs3666.convex_measure_le_lem_3684 c r (c ⊞₂ F)
    have h2 := Top.matrix_linear_le_lem_970 c F
    rw [← convex_measure_eq_zero_lem_266, hcc] at h2
    linarith
  have h_step_hyp_51396 : ∑ i, AnalyticZeroFree.Cone.matrixMatrixDef_4 p n (a i) (a i) + norm_integral_eq_of_measurable_lem F ^ 2 ≤ tensorLiouvilleDef_126 (y ⊞₂ F) (R ⊞₂ F) := by
    rw [convex_measure_eq_lem_500]
    have h1 := CoreArithmeticNs3666.convex_measure_le_lem_3684 (R ⊞₂ F) y F
    have h2 : ∑ i, tensorLiouvilleDef_126 (R ⊞₂ F) (primeZmodDef_20 S n (a i) fun o => E' ((), i.2) o + g i (Z o)) ≤ tensorLiouvilleDef_126 (R ⊞₂ F) y :=
      PlacedTensorLiouville.MatrixLinearNs370.abs_sum_le_lem_160 _ _ _
    have h3 : ∑ i, AnalyticZeroFree.Cone.matrixMatrixDef_4 p n (a i) (a i) ≤
        ∑ i, tensorLiouvilleDef_126 (R ⊞₂ F) (primeZmodDef_20 S n (a i) fun o => E' ((), i.2) o + g i (Z o)) :=
      Finset.sum_le_sum fun i _ => by rw [convex_measure_eq_lem_500]; exact hci i
    linarith
  apply Top.abs_eq_lem_1118
  · rw [CoreArithmeticNs3666.convex_measure_le_lem_3988, hny]
    linarith
  · rw [CoreArithmeticNs3666.convex_measure_le_lem_3988, hnR, h_step_hyp_53930]
    linarith

end Aux

variable {L : Type} [Field L] [NumberField L] [IsGalois ℚ L]

theorem convex_measure_eq_lem_124 (w : CombinatoricsGraphNs232 L) {P : Nat.Primes} (hP : P ∈ w.IsMultiplicativeSpectrumPoint) {n : ℕ} [NeZero ((P : ℕ) ^ n)] {κ : Type}
    [Fintype κ] [DecidableEq κ] [DecidableEq (L ≃ₐ[ℚ] L)] (a : κ × (L ≃ₐ[ℚ] L) → ℕ → ℝ → ℝ≥0)
    (ha : ∀ i, ConvexMeasureNs1910 n (a i)) (polynomial_rings_lt_lem_106 : ∀ i j μ, a i j μ ≤ 1) (matrix_linear_le_lem_662 : ∀ i j μ, a i j μ = 0 ∨ a i j μ = 1)
    (h_step_hyp_7524 : ∀ k l τ, k ≠ l → AnalyticZeroFree.Cone.matrixMatrixDef_4 (P : ℕ) n (a (k, τ)) (a (l, τ)) = 0) {Δ : Type} [Fintype Δ] {Z : towerBound → Δ}
    (IsConvexMeasureExistsPred82 : MatrixLinearNs1134 Z) (E' : Unit × (L ≃ₐ[ℚ] L) → towerBound → ZMod ((P : ℕ) ^ n)) (h_exp_le_hyp_114 : MatrixLinearNs1134 (fun o i => E' i o))
    (hi : Indep (fun o i => E' i o) Z) (g : κ × (L ≃ₐ[ℚ] L) → Δ → ZMod ((P : ℕ) ^ n))
    (matrix_eq_zero_lem_168 : MatrixLinearNs1134 (fun o (i : κ × (L ≃ₐ[ℚ] L)) => E' ((), i.2) o + g i (Z o))) :
    (core_arithmetic_prop_lem_1546 Finset.univ fun i : κ × (L ≃ₐ[ℚ] L) =>
        w.combinatoricsGraphDef_32.cone_2 P n (a i) (fun o => E' ((), i.2) o + g i (Z o))) ⊞₂ w.zmodZmodDef P (IsMvpolyPolyIdealEqZeroPred12 w.W Z) =
      (core_arithmetic_prop_lem_1546 Finset.univ fun p : Unit × (L ≃ₐ[ℚ] L) => w.combinatoricsGraphDef_32.cone_2 P n (∑ k, a (k, p.2)) (E' p)) ⊞₂
        w.zmodZmodDef P (IsMvpolyPolyIdealEqZeroPred12 w.W Z) := by
  by_cases h7 : 7 ≤ (P : ℕ)
  · have hip := ArtinGaloisNs280.artin_galois_prop_of_prime_zmod_lem w hP a ha polynomial_rings_lt_lem_106 matrix_linear_le_lem_662 h_step_hyp_7524 IsConvexMeasureExistsPred82 E' h_exp_le_hyp_114 hi g matrix_eq_zero_lem_168
    rw [w.artin_galois_eq_lem_9932 hP IsConvexMeasureExistsPred82.1] at hip
    erw [← (w.combinatoricsGraphDef_32.core P).convex_measure_iff_lem_276 IsConvexMeasureExistsPred82.1] at hip
    simp only [AnalyticZeroFree.CombinatoricsGraphNs232.cone_2, dif_pos h7] at hip
    rw [← AnalyticZeroFree.convex_measure_eq_lem_4208, ((w.combinatoricsGraphDef_32.core P).convex_measure_eq_lem_6734 _ _).1] at hip
    have key := artin_galois_prop_of_zmod_lem_4 (w.combinatoricsGraphDef_32.sys P h7) a ha polynomial_rings_lt_lem_106 h_step_hyp_7524 IsConvexMeasureExistsPred82.1 E' h_exp_le_hyp_114 hi g matrix_eq_zero_lem_168 hip
    have artin_galois_eq_lem_4406 := congrArg (w.combinatoricsGraphDef_32.core P).convexMeasureDef_4 key
    erw [(w.combinatoricsGraphDef_32.core P).convex_measure_eq_lem_510, (w.combinatoricsGraphDef_32.core P).convex_measure_eq_lem_510, (w.combinatoricsGraphDef_32.core P).convex_measure_iff_lem_276 IsConvexMeasureExistsPred82.1] at artin_galois_eq_lem_4406
    simp only [AnalyticZeroFree.convex_measure_eq_lem_4208] at artin_galois_eq_lem_4406
    rw [w.artin_galois_eq_lem_9932 hP IsConvexMeasureExistsPred82.1]
    simp only [AnalyticZeroFree.CombinatoricsGraphNs232.cone_2, dif_pos h7]
    exact artin_galois_eq_lem_4406
  · simp only [AnalyticZeroFree.CombinatoricsGraphNs232.cone_2, dif_neg h7, convex_measure_eq_zero_lem_460]

theorem artin_galois_prop_of_prime_zmod_lem_20 (w : CombinatoricsGraphNs232 L) {P : Nat.Primes} (hP : P ∈ w.IsMultiplicativeSpectrumPoint) {n : ℕ} [NeZero ((P : ℕ) ^ n)] {κ : Type}
    [Fintype κ] [DecidableEq κ] [DecidableEq (L ≃ₐ[ℚ] L)] (a : κ × (L ≃ₐ[ℚ] L) → ℕ → ℝ → ℝ≥0)
    (ha : ∀ i, ConvexMeasureNs1910 n (a i)) (polynomial_rings_lt_lem_106 : ∀ i j μ, a i j μ ≤ 1) (matrix_linear_le_lem_662 : ∀ i j μ, a i j μ = 0 ∨ a i j μ = 1)
    (h_step_hyp_7524 : ∀ k l τ, k ≠ l → AnalyticZeroFree.Cone.matrixMatrixDef_4 (P : ℕ) n (a (k, τ)) (a (l, τ)) = 0) {Δ : Type} [Fintype Δ] {Z : towerBound → Δ}
    (IsConvexMeasureExistsPred82 : MatrixLinearNs1134 Z) (E' : Unit × (L ≃ₐ[ℚ] L) → towerBound → ZMod ((P : ℕ) ^ n)) (h_exp_le_hyp_114 : MatrixLinearNs1134 (fun o i => E' i o))
    (hi : Indep (fun o i => E' i o) Z) (g : κ × (L ≃ₐ[ℚ] L) → Δ → ZMod ((P : ℕ) ^ n))
    (matrix_eq_zero_lem_168 : MatrixLinearNs1134 (fun o (i : κ × (L ≃ₐ[ℚ] L)) => E' ((), i.2) o + g i (Z o))) :
    tensorLiouvilleDef_126 (core_arithmetic_prop_lem_1546 Finset.univ fun i : κ × (L ≃ₐ[ℚ] L) =>
             w.combinatoricsGraphDef_32.cone_2 P n (a i) (fun o => E' ((), i.2) o + g i (Z o))) (w.zmodZmodDef P (IsMvpolyPolyIdealEqZeroPred12 w.W Z)) = 0 := by
  refine le_antisymm (ArtinGaloisNs280.artin_galois_prop_of_prime_zmod_lem w hP a ha polynomial_rings_lt_lem_106 matrix_linear_le_lem_662 h_step_hyp_7524 IsConvexMeasureExistsPred82 E' h_exp_le_hyp_114 hi g matrix_eq_zero_lem_168) ?_
  have hc := convex_measure_eq_lem_500 (core_arithmetic_prop_lem_1546 Finset.univ fun i : κ × (L ≃ₐ[ℚ] L) =>
      w.combinatoricsGraphDef_32.cone_2 P n (a i) (fun o => E' ((), i.2) o + g i (Z o))) (w.zmodZmodDef P (IsMvpolyPolyIdealEqZeroPred12 w.W Z))
  have h := PlacedTensorLiouville.MatrixLinearNs370.abs_sum_le_lem_160 (w.zmodZmodDef P (IsMvpolyPolyIdealEqZeroPred12 w.W Z)) Finset.univ fun i : κ × (L ≃ₐ[ℚ] L) =>
    w.combinatoricsGraphDef_32.cone_2 P n (a i) (fun o => E' ((), i.2) o + g i (Z o))
  have h0 : ∑ i : κ × (L ≃ₐ[ℚ] L), tensorLiouvilleDef_126 (w.zmodZmodDef P (IsMvpolyPolyIdealEqZeroPred12 w.W Z))
      (w.combinatoricsGraphDef_32.cone_2 P n (a i) (fun o => E' ((), i.2) o + g i (Z o))) = 0 := by
    refine Finset.sum_eq_zero fun i _ => ?_
    obtain ⟨hu, hind⟩ := artin_galois_eq_of_zmod_lem_42 E' h_exp_le_hyp_114 hi g i
    rw [w.artin_galois_eq_lem_9932 hP IsConvexMeasureExistsPred82.1]
    exact w.convex_measure_eq_zero_of_prime_zmod_lem P (ha i) hu hind
  exact le_of_le_of_eq ((le_of_eq h0.symm).trans h) hc.symm

end ArtinDedekindLSeries.ArtinGaloisNs36.ArtinGaloisAuxNs
