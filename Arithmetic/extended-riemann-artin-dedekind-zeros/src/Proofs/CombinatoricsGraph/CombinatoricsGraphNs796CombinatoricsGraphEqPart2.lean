module

public import Proofs.CoreArithmetic.CombinatoricsGraphNs796Abs284
public import Proofs.ConvexMeasure.AnalyticZeroFreeConvexMeasureLePart10
public import Proofs.CombinatoricsGraph.AnalyticZeroFreeConvexMeasureEq
public import Proofs.CoreArithmetic.AnalyticZeroFreeCoreArithmeticEqPart17
public import Proofs.CoreArithmetic.ConvexMeasureNs1320MvpolyPoly60
public import Proofs.CombinatoricsGraph.AnalyticZeroFreeAbsZmodStruct
public import Proofs.CombinatoricsGraph.AnalyticZeroFreeCombinatoricsGraphEqPart2

@[expose] public section

open scoped NNReal

noncomputable section

namespace ArtinDedekindLSeries.CoreArithmeticNs2200.CombinatoricsGraphNs796

open AnalyticZeroFree PlacedTensorLiouville PlacedTensorLiouville.MatrixLinearNs370 CoreArithmeticNs3666 ArtinDedekindLSeries.PolynomialRingsNs52 ArtinDedekindLSeries.CoreArithmeticNs2200

theorem combinatorics_graph_eq_lem_1638 {A : MatrixLinearNs110} (x : A.M.F) : (0 : A.M.F) ⊞₂ x = x := by
  have h := convex_measure_mem_lem_142 (0 : ℝ≥0) 1 x
  rwa [CoreArithmeticNs3666.zero_smul', one_smul, zero_add, one_smul] at h

theorem sum_le_lem_1180 {A : MatrixLinearNs110} {ι : Type} (s : Finset ι) (u u' : ι → A.M.F) :
    dist (core_arithmetic_prop_lem_1546 s u) (core_arithmetic_prop_lem_1546 s u') ≤ ∑ i ∈ s, dist (u i) (u' i) := by
  unfold core_arithmetic_prop_lem_1546
  rw [← Finset.sum_map_toList]
  induction s.toList with
  | nil => simp
  | cons i l ih =>
    simp only [List.map_cons, List.foldr_cons, List.sum_cons]
    exact (convex_measure_eq_lem_7224 _ _ _ _).trans (add_le_add le_rfl ih)

variable {σ Pl h_step_hyp_49496 : Type} [Fintype σ] [DecidableEq σ] [Fintype Pl] [DecidableEq Pl] (e : CombinatoricsGraphPairNs Pl h_step_hyp_49496 σ)

def coreArithmeticDef_16 (β : σ) : σ :=
  match e.symm β with
  | Sum.inl (π, _) => e.up π
  | Sum.inr _ => β

def absDef_134 {q : σ → ℕ} (v : ℤ) (X : Box q) (α : σ) : Fin 2 :=
  match e.symm α with
  | Sum.inl (π, i) => if i = 0 then e.convexMeasureDef_556 v X π else 0
  | Sum.inr _ => 0

def artin_galois_eq_lem_6730 (q : σ → ℕ) (α : σ) (c : Fin 2) : ℤ :=
  match e.symm α with
  | Sum.inl (_, i) => if i = 0 then (q α : ℤ) * (c : ℕ) else 0
  | Sum.inr _ => 0

omit [Fintype σ] [DecidableEq σ] [Fintype Pl] [DecidableEq Pl] in
theorem combinatorics_graph_eq_lem_4648 {q : σ → ℕ} [∀ α, NeZero (q α)] {v : ℤ} (core_arithmetic_eq_lem_15176 : 0 ≤ v)
    (h_le_hyp_120 : ∀ π, v * q (e.lo π) ≤ q (e.up π)) (X : Box q) (α : σ) :
    absDef_284 e v X α = artin_galois_eq_lem_6730 e q α (absDef_134 e v X α) := by
  obtain ⟨x, rfl⟩ := e.surjective α
  rcases x with ⟨π, i⟩ | j
  · obtain rfl | rfl : i = 0 ∨ i = 1 := by fin_cases i <;> simp
    · simp only [absDef_284, artin_galois_eq_lem_6730, absDef_134, Equiv.symm_apply_apply, ite_true, CombinatoricsGraphPairNs.convexMeasureDef_556]
      rcases core_arithmetic_eq_zero_lem_314 e core_arithmetic_eq_lem_15176 h_le_hyp_120 X π  with h | h <;> simp [h]
    · simp [absDef_284, artin_galois_eq_lem_6730]
  · simp [absDef_284, artin_galois_eq_lem_6730]

def matrixLinearDef_990 (Q₀ q : σ → ℕ) :
    Box Q₀ × Box q ≃ ∀ α, ZMod (Q₀ α) × ∀ b : {β // coreArithmeticDef_16 e β = α}, ZMod (q b.1) where
  toFun p α := (p.1 α, fun b => p.2 b.1)
  invFun r := (fun α => (r α).1, fun β => (r (coreArithmeticDef_16 e β)).2 ⟨β, rfl⟩)
  left_inv _ := rfl
  right_inv r := by
    funext α
    refine Prod.ext rfl (funext fun b => ?_)
    obtain ⟨β, rfl⟩ := b
    rfl

theorem card_eq_lem_94 {w : AnalyticZeroFree.CombinatoricsGraphNs232} {sc : CoreArithmeticNs3364} {q Q₀ : σ → ℕ} [∀ α, NeZero (q α)] [∀ α, NeZero (Q₀ α)]
    {v : ℤ} (core_arithmetic_eq_lem_15176 : 0 ≤ v) (h_le_hyp_120 : ∀ π, v * q (e.lo π) ≤ q (e.up π)) (h_step_hyp_43780 : ∀ α, (q α : ℝ) * sc.T ^ 10 ≤ Q₀ α)
    {st : σ → ℕ → ℝ → ℝ≥0} (J : ∀ α, w.ConvexMeasureNs1206 sc (Q₀ α) (st α)) :
    Le (fun b X => IsZmodEqZeroPred10 e v b X) (ConvexMeasureNs1988.coreArithmeticDef_34 fun α => (J α).toArtinGaloisNs814.toConvexMeasureNs1988) (convex_measure_prop_lem_130 1 (e.convexMeasureDef_556 v) (mvpoly_poly_eq_lem_20 : ConvexMeasureNs1988 w (Box q)))
      (Fintype.card σ * (50 * sc.e + 20 * coreArithmeticDef_620 (2 * (sc.T ^ 10)⁻¹ + 2 * sc.τ) sc.T)) := by
  refine ⟨fun d => (Equiv.addRight (fun α => ((absDef_284 e v d α : ℤ) : ZMod (Q₀ α)))).bijective, fun A X h_log_hyp_334 => ?_⟩
  set B : ∀ α, towerBound → ZMod (Q₀ α) := fun α o => A o α with h_step_hyp_21066
  set W : ∀ α, towerBound → Fin 2 := fun α o => absDef_134 e v (X o) α with h_eq_hyp_5796
  set E : ∀ α, towerBound → ZMod (Q₀ α) × ∀ b : {β // coreArithmeticDef_16 e β = α}, ZMod (q b.1) :=
    fun α o => (A o α, fun b => X o b.1) with h_step_hyp_46612
  have hR : MatrixLinearNs1134 fun o α => E α o := CombinatoricsGraphNs104.convex_measure_eq_lem_4042 h_log_hyp_334 (matrixLinearDef_990 e Q₀ q)
  obtain ⟨h_step_hyp_18228, hRI⟩ := convex_measure_iff_lem_316.mp hR
  have hBX : ∀ α, MatrixLinearNs1134 (B α) ∧ Indep (B α) (fun o => (E α o).2) := fun α =>
    let h := convex_measure_iff_lem_102.mp (h_step_hyp_18228 α); ⟨h.1, h.2.2⟩
  have h_eq_hyp_7034 : ∀ α, IsConvexMeasureEqPred184 (W α) (fun o => (E α o).2) := by
    intro α ω ω' h
    obtain ⟨x, rfl⟩ := e.surjective α
    rcases x with ⟨π, i⟩ | j
    · obtain rfl | rfl : i = 0 ∨ i = 1 := by fin_cases i <;> simp
      · have hu : coreArithmeticDef_16 e (e.up π) = e (Sum.inl (π, 0)) := by simp [coreArithmeticDef_16, CombinatoricsGraphPairNs.up]
        have hl : coreArithmeticDef_16 e (e.lo π) = e (Sum.inl (π, 0)) := by simp [coreArithmeticDef_16, CombinatoricsGraphPairNs.lo, CombinatoricsGraphPairNs.up]
        have h1 : X ω (e.up π) = X ω' (e.up π) := congrFun h ⟨e.up π, hu⟩
        have h2 : X ω (e.lo π) = X ω' (e.lo π) := congrFun h ⟨e.lo π, hl⟩
        simp only [h_eq_hyp_5796, absDef_134, Equiv.symm_apply_apply, ite_true, CombinatoricsGraphPairNs.convexMeasureDef_556, CombinatoricsGraphPairNs.combinatoricsGraphDef_2, h1, h2]
        rfl
      · simp [h_eq_hyp_5796, absDef_134]
    · simp [h_eq_hyp_5796, absDef_134]
  have h_mem_hyp_3230 : ∀ α, Indep (B α) (W α) := fun α => (hBX α).2.mono (fun _ _ h => h) (h_eq_hyp_7034 α)
  have h_step_hyp_50406 : ∀ α, Loc (W α) := fun α => (h_mem_hyp_3230 α).2.1
  have h_mem_hyp_3946 : CombinatoricsGraphNs454 fun α => mvpoly_poly_eq_lem_28 (B α) (W α) := CombinatoricsGraphNs454.combinatorics_graph_prop_lem_496 hRI fun α ω ω' h => by
    have h1 : B α ω = B α ω' := congrArg Prod.fst h
    have h2 : W α ω = W α ω' := h_eq_hyp_7034 α ω ω' (congrArg Prod.snd h)
    simp only [mvpoly_poly_eq_lem_28, h1, h2]
  have h_step_hyp_44304 : CombinatoricsGraphNs454 W := CombinatoricsGraphNs454.combinatorics_graph_prop_lem_496 hRI fun α ω ω' h => h_eq_hyp_7034 α ω ω' (congrArg Prod.snd h)
  have h_ne_zero_hyp_2002 : ∀ α, MatrixLinearNs1134 (B α) := fun α => (hBX α).1
  have val_fld_1424 : IsMvpolyPolyIdealEqZeroPred12 w.A.toConvexMeasureNs210 (fun o => e.convexMeasureDef_556 v (X o)) = IsMvpolyPolyIdealEqZeroPred12 w.A.toConvexMeasureNs210 (fun o α => W α o) := by
    refine ConvexMeasureNs1320.core_arithmetic_eq_lem_4158 (fun ω ω' h => ?_) (fun ω ω' h => ?_)
    · funext π
      have h3 := congrFun h (e.up π)
      simpa [h_eq_hyp_5796, absDef_134, CombinatoricsGraphPairNs.up] using h3
    · funext α
      simp only [h_eq_hyp_5796, absDef_134]
      rw [h]
  have val_fld_2760 : IsMvpolyPolyIdealEqZeroPred12 w.A.toConvexMeasureNs210 (fun o α => W α o) = core_arithmetic_prop_lem_1546 Finset.univ fun α => IsMvpolyPolyIdealEqZeroPred12 w.A.toConvexMeasureNs210 (W α) :=
    (artin_galois_eq_lem_10080 w.A h_step_hyp_44304 h_step_hyp_50406).symm
  have h_coeff_eq_hyp_48 : ∀ α, (fun o => IsZmodEqZeroPred10 e v (A o) (X o) α) = mvpolyPolyDef_12 (B α) (fun o => artin_galois_eq_lem_6730 e q α (W α o)) := by
    intro α
    funext o
    simp only [IsZmodEqZeroPred10, mvpolyPolyDef_12, h_step_hyp_21066, h_eq_hyp_5796, combinatorics_graph_eq_lem_4648 e core_arithmetic_eq_lem_15176 h_le_hyp_120]
  have h_step_hyp_13554 : ∀ α, MatrixLinearNs1134 (mvpolyPolyDef_12 (B α) (fun o => artin_galois_eq_lem_6730 e q α (W α o))) := fun α =>
    (Indep.wittSubspaceDef_454 (h_ne_zero_hyp_2002 α) (h_mem_hyp_3230 α) fun c => Equiv.addRight ((artin_galois_eq_lem_6730 e q α c : ℤ) : ZMod (Q₀ α))).1
  have hx0 : ∀ α, ((J α).Y (B α)).integrable_integral_eq_of_tendsto_lem = 0 ∧ ConvexMeasureConeNs2 (mvpoly_poly_eq_lem_28 (B α) (W α)) ((J α).Y (B α)) := fun α =>
    ⟨(J α).toArtinGaloisNs814.mean _ (h_ne_zero_hyp_2002 α), ((J α).toArtinGaloisNs814.fix _ (h_ne_zero_hyp_2002 α)).mono fun ω ω' h => congrArg Prod.fst h⟩
  have hx1 : ∀ α, ((J α).Y (mvpolyPolyDef_12 (B α) (fun o => artin_galois_eq_lem_6730 e q α (W α o)))).integrable_integral_eq_of_tendsto_lem = 0 ∧
      ConvexMeasureConeNs2 (mvpoly_poly_eq_lem_28 (B α) (W α)) ((J α).Y (mvpolyPolyDef_12 (B α) (fun o => artin_galois_eq_lem_6730 e q α (W α o)))) := fun α =>
    ⟨(J α).toArtinGaloisNs814.mean _ (h_step_hyp_13554 α), ((J α).toArtinGaloisNs814.fix _ (h_step_hyp_13554 α)).mono fun ω ω' h => by
      have h1 : B α ω = B α ω' := congrArg Prod.fst h
      have h2 : W α ω = W α ω' := congrArg Prod.snd h
      simp only [mvpolyPolyDef_12, h1, h2]⟩
  have hy : ∀ α, (IsMvpolyPolyIdealEqZeroPred12 w.A.toConvexMeasureNs210 (W α)).integrable_integral_eq_of_tendsto_lem = 0 ∧ ConvexMeasureConeNs2 (mvpoly_poly_eq_lem_28 (B α) (W α)) (IsMvpolyPolyIdealEqZeroPred12 w.A.toConvexMeasureNs210 (W α)) :=
    fun α => ⟨combinatorics_graph_eq_zero_lem_344 _ (h_step_hyp_50406 α), (convex_measure_eq_lem_6708 (h_step_hyp_50406 α)).mono fun ω ω' h => congrArg Prod.snd h⟩
  have abelianHeightsDef_526 := (IsMvpolyPolyEqPred34 h_mem_hyp_3946 hx0 hy).1
  have r1 := (IsMvpolyPolyEqPred34 h_mem_hyp_3946 hx1 hy).1
  have hH : ∀ α, H (W α) ≤ sc.G := fun α => by
    have h1 := log_card_sum_le_lem_20 (h_step_hyp_50406 α)
    norm_num at h1
    linarith [sc.artin_galois_le_lem_1846, sc.polynomial_rings_le_lem_1844, Real.log_two_lt_d9]
  have val_fld_1524 : (4 : ℝ) ≤ sc.T ^ 10 :=
    le_trans (by norm_num) (pow_le_pow_left₀ (by norm_num) sc.artin_galois_le_lem_1846 10)
  have h_step_hyp_15398 : (sc.T ^ 10)⁻¹ ≤ 1 / 4 := by
    have h1 := inv_anti₀ (by norm_num : (0 : ℝ) < 4) val_fld_1524
    simpa [one_div] using h1
  have hκ : ∀ α c, |(artin_galois_eq_lem_6730 e q α c : ℝ)| ≤ (sc.T ^ 10)⁻¹ * Q₀ α := by
    intro α c
    have hq : (q α : ℝ) ≤ (sc.T ^ 10)⁻¹ * Q₀ α := by
      rw [le_inv_mul_iff₀ (by positivity)]
      linarith [h_step_hyp_43780 α]
    have h0 : (0 : ℝ) ≤ (sc.T ^ 10)⁻¹ * Q₀ α := by positivity
    obtain ⟨x, rfl⟩ := e.surjective α
    rcases x with ⟨π, i⟩ | j
    · by_cases hi : i = 0
      · subst hi
        fin_cases c <;> simp [artin_galois_eq_lem_6730] <;> linarith
      · simpa [artin_galois_eq_lem_6730, hi] using h0
    · simpa [artin_galois_eq_lem_6730] using h0
  have hgoal : dist (core_arithmetic_prop_lem_1546 Finset.univ (fun α => (J α).Y (B α)) ⊞₂ IsMvpolyPolyIdealEqZeroPred12 w.A.toConvexMeasureNs210 (fun o α => W α o))
      (core_arithmetic_prop_lem_1546 Finset.univ (fun α => (J α).Y (mvpolyPolyDef_12 (B α) (fun o => artin_galois_eq_lem_6730 e q α (W α o)))) ⊞₂
        IsMvpolyPolyIdealEqZeroPred12 w.A.toConvexMeasureNs210 (fun o α => W α o)) ≤
      Fintype.card σ * (50 * sc.e + 20 * coreArithmeticDef_620 (2 * (sc.T ^ 10)⁻¹ + 2 * sc.τ) sc.T) := by
    rw [val_fld_2760, abelianHeightsDef_526, r1]
    refine (sum_le_lem_1180 _ _ _).trans ?_
    refine (Finset.sum_le_sum (g := fun _ => 50 * sc.e + 20 * coreArithmeticDef_620 (2 * (sc.T ^ 10)⁻¹ + 2 * sc.τ) sc.T)
      fun α _ => ?_).trans (le_of_eq ?_)
    · rw [dist_comm]
      exact CombinatoricsGraphNs232.ConvexMeasureNs1206.convex_measure_le_of_abs_zmod_lem_6 w (J α) (h_ne_zero_hyp_2002 α) (h_step_hyp_50406 α) (h_mem_hyp_3230 α) (hH α) (artin_galois_eq_lem_6730 e q α) h_step_hyp_15398 (hκ α)
    · simp only [Finset.sum_const, Finset.card_univ, nsmul_eq_mul]
  have h_eq_hyp_9734 : (fun α => (J α).toArtinGaloisNs814.Y (fun o => IsZmodEqZeroPred10 e v (A o) (X o) α)) =
      fun α => (J α).Y (mvpolyPolyDef_12 (B α) (fun o => artin_galois_eq_lem_6730 e q α (W α o))) := funext fun α => by rw [h_coeff_eq_hyp_48 α]
  change dist (core_arithmetic_prop_lem_1546 Finset.univ (fun α => (J α).toArtinGaloisNs814.Y (fun o => A o α)) ⊞₂
      ((0 : w.A.M.F) ⊞₂ (1 : ℝ≥0) • IsMvpolyPolyIdealEqZeroPred12 w.A.toConvexMeasureNs210 fun o => e.convexMeasureDef_556 v (X o)))
      (core_arithmetic_prop_lem_1546 Finset.univ (fun α => (J α).toArtinGaloisNs814.Y (fun o => IsZmodEqZeroPred10 e v (A o) (X o) α)) ⊞₂
      ((0 : w.A.M.F) ⊞₂ (1 : ℝ≥0) • IsMvpolyPolyIdealEqZeroPred12 w.A.toConvexMeasureNs210 fun o => e.convexMeasureDef_556 v (X o))) ≤ _
  rw [one_smul, combinatorics_graph_eq_lem_1638, val_fld_1424, h_eq_hyp_9734]
  exact hgoal

end ArtinDedekindLSeries.CoreArithmeticNs2200.CombinatoricsGraphNs796
