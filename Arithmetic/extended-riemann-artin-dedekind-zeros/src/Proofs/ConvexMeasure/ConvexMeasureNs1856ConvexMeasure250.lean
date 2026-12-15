module
public import Proofs.ConvexMeasure.ConvexMeasureNs1856ZmodZmod142
public import Proofs.ConvexMeasure.ConvexMeasureNs1856MeasurableEq218
public import Proofs.ConvexMeasure.ConvexMeasureNs188ConvexMeasureEq
public import Proofs.MatrixLinear.ConvexMeasureNs188SumMem1672
public import Proofs.ConvexMeasure.ConeConvexMeasureEqPart11
public import Proofs.ConvexMeasure.ConvexMeasureNs218Zmod182
public import Proofs.ConvexMeasure.MatrixLinearNs370ConvexMeasureEqPart48
public import Proofs.ConvexMeasure.MatrixLinearNs370ZmodZmodLePart2
public import Proofs.CombinatoricsGraph.MatrixLinearNs370CardLeZmod
public import Proofs.ConvexMeasure.CoreArithmeticNs2898DisjointConvexMeasureLtPart2
public import Proofs.ConvexMeasure.MatrixLinearNs370DiscrMeasurableEqPart2
public import Proofs.ConvexMeasure.MatrixLinearNs370ConvexMeasureIffPart4
public import Proofs.ConvexMeasure.MatrixLinearNs370IntegrableIntegralEqPart2
public import Proofs.ConvexMeasure.MatrixLinearNs370DisjointEq52
public import Proofs.ConvexMeasure.MatrixLinearNs370ConvexMeasure746Part2
public import Proofs.ConvexMeasure.ConvexMeasureNs878ConeAbelianHeightsMem
public import Proofs.ConvexMeasure.MatrixLinearNs370OrderConvexMeasureLePart2
public import Proofs.CoreArithmetic.PlacedTensorLiouvilleCoreArithmeticEqPart26
public import Proofs.CoreArithmetic.MatrixLinearNs370ArtinGaloisEq
public import Proofs.CombinatoricsGraph.MatrixLinearNs370CombinatoricsGraphMem

@[expose] public section

open MeasureTheory
open scoped NNReal BigOperators
noncomputable section
namespace ArtinDedekindLSeries.ConvexMeasureNs188.ConvexMeasureNs1856
open PlacedTensorLiouville PlacedTensorLiouville.MatrixLinearNs370 PlacedTensorLiouville.MatrixLinearNs1650 CoreArithmeticNs3666 CoreArithmeticNs176 ConvexMeasureNs2026

variable {p : ℕ} [Fact p.Prime] {W : primeZmodDef_40 p} [W.IsDense] {D : ConvexMeasureNs90 W} {r n : ℕ}

variable (S : WittSubspaceNs1120 D)

omit [W.IsDense] in
private theorem convex_measure_prop_lem_250 {Ξ h_step_hyp_16826 : W.M.F} (h : FilteredRingGrading.ConvexMeasureShiftNs Ξ h_step_hyp_16826) {σ : Type} (s : Finset σ) (u : σ → W.M.F)
    (hu : ∀ i ∈ s, FilteredRingGrading.WittSubspacePointsNs4 Ξ h_step_hyp_16826 (u i)) : FilteredRingGrading.WittSubspacePointsNs4 Ξ h_step_hyp_16826 (core_arithmetic_prop_lem_1546 s u) := by
  unfold core_arithmetic_prop_lem_1546
  have hl : ∀ i ∈ s.toList, FilteredRingGrading.WittSubspacePointsNs4 Ξ h_step_hyp_16826 (u i) := fun i hi => hu i (Finset.mem_toList.mp hi)
  generalize s.toList = l at hl ⊢
  induction l with
  | nil => exact h.convex_measure_eq_lem_7012 0
  | cons a l ih =>
    simp only [List.map_cons, List.foldr_cons]
    exact h.convex_measure_eq_lem_6714 (hl a (by simp)) (ih fun i hi => hl i (by simp [hi]))

omit [W.IsDense] in
private theorem matrix_sum_eq_lem_126 (Ξ x : W.M.F) : MatrixLinearNs370.MatrixLinearExpansionNs Ξ x x :=
  le_antisymm ((convex_measure_le_lem_3152 Ξ x x).trans (by simp)) (convex_measure_le_lem_3508 Ξ x x)

private theorem convex_measure_eq_lem_5760 {R σ : Type} [CommRing R] [Fintype R] [Fintype σ] [DecidableEq σ]
    {X : towerBound → σ → R} (hX : MatrixLinearNs1134 X) (g : Matrix σ σ R) (k : σ) (hk : g k k = 1) :
    MatrixLinearNs1134 fun ω => ∑ l, g k l * X ω l := by
  let f : (σ → R) →+ R :=
    { toFun := fun x => ∑ l, g k l * x l
      map_zero' := by simp
      map_add' := fun x y => by simp [mul_add, Finset.sum_add_distrib] }
  have hf : Function.Surjective f := by
    intro t
    refine ⟨Pi.single k t, ?_⟩
    simp [f, Pi.single_apply, hk]
  exact hX.comp (convex_measure_prop_of_surj_lem_8 f hf)

private theorem zmod_eq_lem_604 {m : ℕ} (x : ZMod (p ^ (m + 1))) :
    zmodZmodDef_58 p 0 x = ZMod.castHom (dvd_pow_self p (Nat.succ_ne_zero m)) (ZMod p) x := by
  rw [ZMod.castHom_apply, ZMod.cast_eq_val]
  unfold zmodZmodDef_58
  rw [pow_zero, Nat.div_one]

omit [Fact p.Prime] in
private theorem convex_measure_eq_lem_1996 {m : ℕ} {a : ℕ → ℝ → ℝ≥0} (ha : AnalyticZeroFree.ConvexMeasureNs1910 m a) (i : ℕ) : ConvexMeasureNs1140 p (a i) := by
  obtain ⟨hm, ⟨B, hB⟩, -, -⟩ := ha
  exact ⟨hm i, ⟨B, by rintro _ ⟨μ, -, rfl⟩; exact hB i μ⟩⟩

omit [Fact p.Prime] in
private theorem prime_eq_zero_lem_52 : ConvexMeasureNs1140 p (0 : ℝ → ℝ≥0) :=
  ⟨measurable_const, ⟨0, by rintro _ ⟨μ, -, rfl⟩; simp⟩⟩

omit [Fact p.Prime] in
private theorem zmod_eq_zero_lem_2 : AnalyticZeroFree.core_arithmetic_prop_lem_2 p (0 : ℝ → ℝ≥0) = 0 := by
  funext μ; unfold AnalyticZeroFree.core_arithmetic_prop_lem_2; simp

theorem convex_measure_le_of_zmod_lem_138 {Z : towerBound → Fin (r + 1) → ZMod (p ^ n)} (IsConvexMeasureExistsPred82 : MatrixLinearNs1134 Z) {Δ : Type} {Z' : towerBound → Δ}
    (h_eq_hyp_5036 : Indep Z Z') (N : Finset (OnePoint (ZMod p))) (T : OnePoint (ZMod p) → AbsAbsStruct r)
    (hT : ∀ v, IsConvexMeasureEqPred56 n (T v)) (ℓ : OnePoint (ZMod p) → Node2) {y : OnePoint (ZMod p) → W.M.F}
    (hy : ∀ v ∈ N, ConvexMeasureConeNs2 Z' (y v)) (s : OnePoint (ZMod p)) :
    norm_integral_eq_of_measurable_lem (zmodDef_6 p N (fun v => IsAbsZmodPropPred8 S n (T v) Z (ℓ v) ⊞₂ y v) s) ≤
      norm_integral_eq_of_measurable_lem (zmodDef_6 p N (fun v => core_arithmetic_prop_lem_1546 (Finset.range n) (fun j => absZmodZmodDef D (fun i => T v i j) (zmodZmodDef_142 Z j) (ℓ v)) ⊞₂
        y v) s) := by
  classical
  rcases n with _ | m
  · have h0 : ∀ v, IsAbsZmodPropPred8 S 0 (T v) Z (ℓ v) ⊞₂ y v =
        core_arithmetic_prop_lem_1546 (Finset.range 0) (fun j => absZmodZmodDef D (fun i => T v i j) (zmodZmodDef_142 Z j) (ℓ v)) ⊞₂ y v := by
      intro v
      have hc : ∀ (a : ℕ → ℝ → ℝ≥0) (X : towerBound → ZMod (p ^ 0)), AnalyticZeroFree.primeZmodDef_20 S 0 a X = 0 := by
        intro a X
        simp [AnalyticZeroFree.primeZmodDef_20, core_arithmetic_prop_lem_1546]
      have hz : ∀ (a : Fin (r + 1) → ℕ → ℝ → ℝ≥0) (X : towerBound → Fin (r + 1) → ZMod (p ^ 0)),
          AnalyticZeroFree.Cone.ideal_mem_of_mvpoly_poly_lem S 0 a X = 0 := by
        intro a X
        exact ConvexMeasureNs878.convex_measure_eq_zero_lem_176 fun α _ => hc _ _
      have ht : IsAbsZmodPropPred8 S 0 (T v) Z (ℓ v) = 0 := by
        rcases ℓ v with _ | u
        · exact hz _ _
        · exact hz _ _
      have hb : (core_arithmetic_prop_lem_1546 (Finset.range 0) fun j => absZmodZmodDef D (fun i => T v i j) (zmodZmodDef_142 Z j) (ℓ v)) = 0 :=
        ConvexMeasureNs878.convex_measure_eq_zero_lem_176 (by simp)
      rw [ht, hb]
    exact le_of_eq (congrArg norm_integral_eq_of_measurable_lem (convex_measure_eq_lem_7684 (fun v _ => h0 v) s))
  · have hp : 3 ≤ p := le_trans (by norm_num) S.val_fld_5902
    set E : Fin (r + 1) → towerBound → ZMod (p ^ (m + 1)) := fun α ω => Z ω α with hE
    have h_step_hyp_61088 : MatrixLinearNs1134 fun ω α => E α ω := IsConvexMeasureExistsPred82
    obtain ⟨B, hB, h_step_hyp_11636⟩ := MatrixLinearNs1134.core_arithmetic_ne_zero_lem_424 h_step_hyp_61088 h_eq_hyp_5036
    obtain ⟨h_step_hyp_16826, h_eq_hyp_3362, -, -, hoff, h_step_hyp_27402⟩ := convex_measure_exists_lem_414 (W := W) h_step_hyp_61088 hB
    have hud : ∀ j < m + 1, MatrixLinearNs1134 (zmodZmodDef_142 Z j) := by
      intro j hj
      have h := CoreArithmeticNs2898.combinatorics_graph_lt_lem_636 h_step_hyp_61088
      let f : (Fin (r + 1) × Fin (m + 1) → ZMod p) →+ (Fin (r + 1) → ZMod p) :=
        { toFun := fun x α => x (α, ⟨j, hj⟩), map_zero' := rfl, map_add' := fun _ _ => rfl }
      have hf : Function.Surjective f := fun z => ⟨fun q => z q.1, rfl⟩
      exact h.comp (convex_measure_prop_of_surj_lem_8 f hf)
    have h_step_hyp_3440 : ∀ v i j, ConvexMeasureNs1140 p (T v i j) := fun v i j => convex_measure_eq_lem_1996 (hT v i) j
    have h_step_hyp_35122 : ∀ v (w : Node2), ∀ j < m + 1, ConvexMeasureConeNs14 (absZmodZmodDef D (fun i => T v i j) (zmodZmodDef_142 Z j) w) ∧
        ConvexMeasureConeNs2 (zmodZmodDef_142 Z j) (absZmodZmodDef D (fun i => T v i j) (zmodZmodDef_142 Z j) w) :=
      fun v w j hj => convex_measure_prop_of_zmod_lem_2 (hud j hj) (fun i => h_step_hyp_3440 v i j) w
    have h_step_hyp_53470 : ∀ v (w : Node2), FilteredRingGrading.WittSubspacePointsNs4 (zmodDef_30 W (m + 1) E) h_step_hyp_16826
        (core_arithmetic_prop_lem_1546 (Finset.range (m + 1)) fun j => absZmodZmodDef D (fun i => T v i j) (zmodZmodDef_142 Z j) w) := fun v w =>
      convex_measure_prop_lem_250 h_eq_hyp_3362 _ _ fun j hj => h_step_hyp_27402 j (Finset.mem_range.mp hj) _ (h_step_hyp_35122 v w j (Finset.mem_range.mp hj)).2
    have h_step_hyp_54414 : ∀ v (w : Node2), ConvexMeasureConeNs14 (core_arithmetic_prop_lem_1546 (Finset.range (m + 1)) fun j => absZmodZmodDef D (fun i => T v i j) (zmodZmodDef_142 Z j) w) ∧
        ConvexMeasureConeNs2 Z (core_arithmetic_prop_lem_1546 (Finset.range (m + 1)) fun j => absZmodZmodDef D (fun i => T v i j) (zmodZmodDef_142 Z j) w) := by
      intro v w
      obtain ⟨𝒦, h_step_hyp_13302, hmem, h_step_hyp_2004⟩ := convex_measure_lt_of_zmod_lem_26 (D := D) IsConvexMeasureExistsPred82 w
      exact h_step_hyp_2004 _ (h_step_hyp_13302.core_arithmetic_mem_lem_430 fun j hj => hmem _ (fun i => h_step_hyp_3440 v i j) j (Finset.mem_range.mp hj))
    have h_eq_hyp_1326 : ∀ v (w : Node2), MatrixLinearNs370.MatrixLinearExpansionNs (zmodDef_30 W (m + 1) E) (IsAbsZmodPropPred8 S (m + 1) (T v) Z w)
        (core_arithmetic_prop_lem_1546 (Finset.range (m + 1)) fun j => absZmodZmodDef D (fun i => T v i j) (zmodZmodDef_142 Z j) w) := by
      intro v w
      cases w with
      | none =>
        obtain ⟨𝒦, h_step_hyp_13302, hmem, -⟩ := convex_measure_lt_of_zmod_lem_26 (D := D) IsConvexMeasureExistsPred82 none
        let g : Matrix (Fin (r + 1)) (Fin (r + 1)) (ZMod (p ^ (m + 1))) := 1
        have matrixLinearDef_1242 : ∀ α, matrix_linear_prop_of_mvpoly_poly_lem_16 (g α) E = fun ω => Z ω α := by
          intro α
          funext ω
          simp [g, matrix_linear_prop_of_mvpoly_poly_lem_16, Matrix.one_apply, hE]
        have hunif : ∀ α, MatrixLinearNs1134 (matrix_linear_prop_of_mvpoly_poly_lem_16 (g α) E) := by
          intro α
          rw [matrixLinearDef_1242 α]
          exact IsConvexMeasureExistsPred82.comp (convex_measure_prop_of_surj_lem_8 (Pi.evalAddMonoidHom (fun _ => ZMod (p ^ (m + 1))) α)
            (fun t => ⟨fun _ => t, rfl⟩))
        have hut : ∀ i < m + 1, ∀ k, MatrixLinearNs1134 fun ω => zmodZmodDef_142 Z i ω k := fun i hi k =>
          (hud i hi).comp (convex_measure_prop_of_surj_lem_8 (Pi.evalAddMonoidHom (fun _ => ZMod p) k) (fun t => ⟨fun _ => t, rfl⟩))
        let γ : Fin (r + 1) → ℕ → ℝ → ℝ≥0 := fun α i => AnalyticZeroFree.core_arithmetic_prop_lem_2 p (T v (Fin.rev α) i)
        let x : Fin (r + 1) → W.M.F := fun α => AnalyticZeroFree.primeZmodDef_20 S (m + 1) (T v (Fin.rev α)) (matrix_linear_prop_of_mvpoly_poly_lem_16 (g α) E)
        have key := artin_galois_eq_lem_7100 h_step_hyp_61088 g isUnit_one γ
          (fun α i => AnalyticZeroFree.Cone.ConvexMeasureNs218.convex_measure_eq_lem_7328 (hT v (Fin.rev α)) i) x
          (fun α => AnalyticZeroFree.Cone.ConvexMeasureNs218.convex_measure_prop_of_zmod_lem_258 S (hT v (Fin.rev α)) (hunif α))
          (fun α => AnalyticZeroFree.Cone.convex_measure_eq_lem_6038 S (hT v (Fin.rev α)) (hunif α)) hp
        have hx : core_arithmetic_prop_lem_1546 Finset.univ x = IsAbsZmodPropPred8 S (m + 1) (T v) Z none := by
          simp only [x, matrixLinearDef_1242]
          rfl
        have hdl : ∀ α i, zmodZmodDef_18 i (g α) E = fun ω => zmodZmodDef_142 Z i ω α := by
          intro α i
          funext ω
          simp [zmodZmodDef_18, matrix_linear_prop_of_mvpoly_poly_lem_16, zmod_eq_lem_604, g, Matrix.one_apply, apply_ite, zmodZmodDef_142, hE]
        have hb : ∀ α, ∀ i < m + 1, D.zmod_eq_of_measurable_lem_2 (γ α i) (zmodZmodDef_18 i (g α) E) ∈ 𝒦 := by
          intro α i hi
          have h1 := hmem (Pi.single (Fin.rev α) (T v (Fin.rev α) i)) (fun k => by
            by_cases hk : k = Fin.rev α
            · subst hk
              simpa using h_step_hyp_3440 v (Fin.rev α) i
            · simpa [Pi.single_eq_of_ne hk] using (prime_eq_zero_lem_52 (p := p))) i hi
          have hs : absZmodZmodDef D (Pi.single (Fin.rev α) (T v (Fin.rev α) i)) (zmodZmodDef_142 Z i) none =
              D.zmod_eq_of_measurable_lem_2 (γ α i) (zmodZmodDef_18 i (g α) E) := by
            rw [hdl]
            simp only [absZmodZmodDef]
            rw [ConvexMeasureNs878.convex_measure_eq_lem_1656 (Finset.mem_univ α) (fun k _ hk => by
              rw [Pi.single_eq_of_ne (fun h => hk (Fin.rev_injective h)), zmod_eq_zero_lem_2]
              exact D.mvpoly_poly_eq_lem_20 (hut i hi k))]
            simp [γ]
          rw [← hs]
          exact h1
        rw [← hx]
        have hc := h_step_hyp_13302.core_arithmetic_eq_lem_3778 (s := Finset.univ) (t := Finset.range (m + 1))
          (u := fun α i => D.zmod_eq_of_measurable_lem_2 (γ α i) (zmodZmodDef_18 i (g α) E)) (fun α _ i hi => hb α i (Finset.mem_range.mp hi))
        rw [hc] at key
        convert key using 1
        simp only [absZmodZmodDef, γ, hdl]
      | some u =>
        obtain ⟨𝒦, h_step_hyp_13302, hmem, -⟩ := convex_measure_lt_of_zmod_lem_26 (D := D) IsConvexMeasureExistsPred82 (some u)
        let g : Matrix (Fin (r + 1)) (Fin (r + 1)) (ZMod (p ^ (m + 1))) := matrixDef_820 r (u : ZMod (p ^ (m + 1)))
        have hgU : IsUnit g := by
          rw [Matrix.isUnit_iff_isUnit_det]
          simp only [g, poly_matrix_det_eq_lem]
          exact isUnit_one
        have matrixLinearDef_1242 : ∀ α, matrix_linear_prop_of_mvpoly_poly_lem_16 (g α) E = fun ω => sumDef_528 (u : ZMod (p ^ (m + 1))) (Z ω) α := by
          intro α
          funext ω
          simp [g, matrix_linear_prop_of_mvpoly_poly_lem_16, sumDef_528, Matrix.mulVec, dotProduct, hE]
        have hunif : ∀ α, MatrixLinearNs1134 (matrix_linear_prop_of_mvpoly_poly_lem_16 (g α) E) := fun α =>
          convex_measure_eq_lem_5760 IsConvexMeasureExistsPred82 g α ((det_lt_lem_18 (r := r) _).2 α)
        have hut : ∀ i < m + 1, ∀ k, MatrixLinearNs1134 fun ω => sumDef_528 (u : ZMod p) (zmodZmodDef_142 Z i ω) k := by
          intro i hi k
          simpa [sumDef_528, Matrix.mulVec, dotProduct] using
            convex_measure_eq_lem_5760 (hud i hi) (matrixDef_820 r (u : ZMod p)) k ((det_lt_lem_18 (r := r) _).2 k)
        let γ : Fin (r + 1) → ℕ → ℝ → ℝ≥0 := fun α i => AnalyticZeroFree.core_arithmetic_prop_lem_2 p (T v α i)
        let x : Fin (r + 1) → W.M.F := fun α => AnalyticZeroFree.primeZmodDef_20 S (m + 1) (T v α) (matrix_linear_prop_of_mvpoly_poly_lem_16 (g α) E)
        have key := artin_galois_eq_lem_7100 h_step_hyp_61088 g hgU γ (fun α i => AnalyticZeroFree.Cone.ConvexMeasureNs218.convex_measure_eq_lem_7328 (hT v α) i) x
          (fun α => AnalyticZeroFree.Cone.ConvexMeasureNs218.convex_measure_prop_of_zmod_lem_258 S (hT v α) (hunif α))
          (fun α => AnalyticZeroFree.Cone.convex_measure_eq_lem_6038 S (hT v α) (hunif α)) hp
        have hx : core_arithmetic_prop_lem_1546 Finset.univ x = IsAbsZmodPropPred8 S (m + 1) (T v) Z (some u) := by
          simp only [x, matrixLinearDef_1242]
          rfl
        have hdl : ∀ α i, zmodZmodDef_18 i (g α) E = fun ω => sumDef_528 (u : ZMod p) (zmodZmodDef_142 Z i ω) α := by
          intro α i
          funext ω
          simp [zmodZmodDef_18, matrix_linear_prop_of_mvpoly_poly_lem_16, zmod_eq_lem_604, g, matrixDef_820, sumDef_528, Matrix.mulVec, dotProduct, zmodZmodDef_142, hE]
        have hb : ∀ α, ∀ i < m + 1, D.zmod_eq_of_measurable_lem_2 (γ α i) (zmodZmodDef_18 i (g α) E) ∈ 𝒦 := by
          intro α i hi
          have h1 := hmem (Pi.single α (T v α i)) (fun k => by
            by_cases hk : k = α
            · subst hk
              simpa using h_step_hyp_3440 v k i
            · simpa [Pi.single_eq_of_ne hk] using (prime_eq_zero_lem_52 (p := p))) i hi
          have hs : absZmodZmodDef D (Pi.single α (T v α i)) (zmodZmodDef_142 Z i) (some u) =
              D.zmod_eq_of_measurable_lem_2 (γ α i) (zmodZmodDef_18 i (g α) E) := by
            rw [hdl]
            simp only [absZmodZmodDef]
            rw [ConvexMeasureNs878.convex_measure_eq_lem_1656 (Finset.mem_univ α) (fun k _ hk => by
              rw [Pi.single_eq_of_ne hk, zmod_eq_zero_lem_2]
              exact D.mvpoly_poly_eq_lem_20 (hut i hi k))]
            simp [γ]
          rw [← hs]
          exact h1
        rw [← hx]
        have hc := h_step_hyp_13302.core_arithmetic_eq_lem_3778 (s := Finset.univ) (t := Finset.range (m + 1))
          (u := fun α i => D.zmod_eq_of_measurable_lem_2 (γ α i) (zmodZmodDef_18 i (g α) E)) (fun α _ i hi => hb α i (Finset.mem_range.mp hi))
        rw [hc] at key
        convert key using 1
        simp only [absZmodZmodDef, γ, hdl]
    have h_step_hyp_47996 : ∀ v ∈ N, MatrixLinearNs370.MatrixLinearExpansionNs (zmodDef_30 W (m + 1) E) (IsAbsZmodPropPred8 S (m + 1) (T v) Z (ℓ v) ⊞₂ y v)
        ((core_arithmetic_prop_lem_1546 (Finset.range (m + 1)) fun j => absZmodZmodDef D (fun i => T v i j) (zmodZmodDef_142 Z j) (ℓ v)) ⊞₂ y v) := by
      intro v core_arithmetic_eq_lem_15176
      refine (convex_measure_le_lem_3902 h_eq_hyp_3362 (h_step_hyp_53470 v (ℓ v)) (hoff _ ((hy v core_arithmetic_eq_lem_15176).IsTensorLiouvilleLtPred h_step_hyp_11636)) (h_eq_hyp_1326 v (ℓ v))
        (matrix_sum_eq_lem_126 _ _)).2 ?_
      rw [convex_measure_eq_zero_lem_192 h_eq_hyp_5036 (h_step_hyp_54414 v (ℓ v)).1 (h_step_hyp_54414 v (ℓ v)).2 (hy v core_arithmetic_eq_lem_15176),
        convex_measure_eq_zero_lem_192 h_eq_hyp_5036 (abs_eq_lem_548 S (hT v) IsConvexMeasureExistsPred82 (ℓ v)) (abs_eq_lem_228 S (hT v) IsConvexMeasureExistsPred82 (ℓ v)) (hy v core_arithmetic_eq_lem_15176)]
    have h_witt_le_hyp : ∀ v ∈ N, FilteredRingGrading.WittSubspacePointsNs4 (zmodDef_30 W (m + 1) E) h_step_hyp_16826
        ((core_arithmetic_prop_lem_1546 (Finset.range (m + 1)) fun j => absZmodZmodDef D (fun i => T v i j) (zmodZmodDef_142 Z j) (ℓ v)) ⊞₂ y v) :=
      fun v core_arithmetic_eq_lem_15176 => h_eq_hyp_3362.convex_measure_eq_lem_6714 (h_step_hyp_53470 v (ℓ v)) (hoff _ ((hy v core_arithmetic_eq_lem_15176).IsTensorLiouvilleLtPred h_step_hyp_11636))
    exact (card_le_of_zmod_lem_24 h_eq_hyp_3362 N h_witt_le_hyp h_step_hyp_47996 s).1

end ArtinDedekindLSeries.ConvexMeasureNs188.ConvexMeasureNs1856
