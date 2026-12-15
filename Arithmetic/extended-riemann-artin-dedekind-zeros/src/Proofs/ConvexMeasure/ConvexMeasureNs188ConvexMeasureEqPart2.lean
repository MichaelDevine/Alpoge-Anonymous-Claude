module
public import Proofs.ConvexMeasure.ConvexMeasureNs188PrimeZmod50
public import Proofs.ConvexMeasure.ConvexMeasureNs1856ConvexMeasure250
public import Proofs.ConvexMeasure.ConvexMeasureNs1856MeasurableEq218
public import Proofs.ConvexMeasure.ConvexMeasureNs1856ZmodEq10
public import Proofs.ConvexMeasure.MatrixLinearNs370ZmodZmodLePart2
public import Proofs.ConvexMeasure.MatrixLinearNs370FramesSurjectivePart2
public import Proofs.ConvexMeasure.MatrixLinearNs370IntegrableIntegralEqPart2
public import Proofs.CombinatoricsGraph.CombinatoricsGraphVarNsConeAbsMem326Part2
public import Proofs.ConvexMeasure.MatrixLinearNs370OrderConvexMeasureLePart2
public import Proofs.ConvexMeasure.MatrixLinearNs370DiscrMeasurableEqPart2
public import Proofs.MatrixLinear.MatrixLinearNs370DigitsZmodZmodPart2
public import Proofs.CombinatoricsGraph.MatrixLinearNs370CombinatoricsGraphMem

@[expose] public section

open MeasureTheory
open scoped NNReal BigOperators
noncomputable section
namespace ArtinDedekindLSeries.ConvexMeasureNs188
open PlacedTensorLiouville PlacedTensorLiouville.MatrixLinearNs370 PlacedTensorLiouville.MatrixLinearNs1650 CoreArithmeticNs3666 CoreArithmeticNs176 ConvexMeasureNs2026 ConvexMeasureNs1856

variable {p : ℕ} [Fact p.Prime] {W : primeZmodDef_40 p} [W.IsDense] {D : ConvexMeasureNs90 W} (S : WittSubspaceNs1120 D) {r n : ℕ}
  {Z : towerBound → Fin (r + 1) → ZMod (p ^ n)}

omit [W.IsDense] in
private theorem convex_measure_eq_lem_7016 {Γ : Type} (Y : towerBound → Γ) : ConvexMeasureConeNs2 Y (0 : W.M.F) := by
  intro g _
  calc g • (0 : W.M.F) = g • ((0 : ℝ≥0) • (0 : W.M.F)) := by rw [CoreArithmeticNs3666.convex_measure_eq_zero_lem_22]
    _ = (0 : ℝ≥0) • (g • (0 : W.M.F)) := smul_comm _ _ _
    _ = 0 := by rw [CoreArithmeticNs3666.convex_measure_eq_zero_lem_22]

omit [W.IsDense] in
private theorem convex_measure_prop_lem_936 {Γ : Type} {Y : towerBound → Γ} {σ : Type} (s : Finset σ) (u : σ → W.M.F)
    (hu : ∀ i ∈ s, ConvexMeasureConeNs2 Y (u i)) : ConvexMeasureConeNs2 Y (core_arithmetic_prop_lem_1546 s u) := by
  unfold core_arithmetic_prop_lem_1546
  have hl : ∀ i ∈ s.toList, ConvexMeasureConeNs2 Y (u i) := fun i hi => hu i (Finset.mem_toList.mp hi)
  generalize s.toList = l at hl ⊢
  induction l with
  | nil => exact convex_measure_eq_lem_7016 Y
  | cons a l ih =>
    simp only [List.map_cons, List.foldr_cons]
    exact ConvexMeasureNs1908.convex_measure_eq_lem_178 (hl a (by simp)) (ih fun i hi => hl i (by simp [hi]))

private theorem convex_measure_prop_lem_420 {a b : ℕ → ℝ → ℝ≥0} (ha : AnalyticZeroFree.ConvexMeasureNs1910 n a) (hb : AnalyticZeroFree.ConvexMeasureNs1910 n b) :
    IsConvexMeasureEqPred56 n (primeZmodDef_50 r a b) := by
  intro i
  obtain ⟨hm, ⟨B, hB⟩, hd, hz⟩ := ha
  obtain ⟨hm', ⟨B', hB'⟩, hd', hz'⟩ := hb
  refine ⟨fun m => ((hm m).const_smul _).add (hm' m), ⟨(r - (i : ℕ)) • B + B', fun m μ => ?_⟩,
    fun m μ => ?_, fun m hm => ?_⟩
  · simp only [primeZmodDef_50, Pi.add_apply, Pi.smul_apply]
    exact add_le_add (nsmul_le_nsmul_right (hB m μ) _) (hB' m μ)
  · simp only [primeZmodDef_50, Pi.add_apply, Pi.smul_apply]
    exact add_le_add (nsmul_le_nsmul_right (hd m μ) _) (hd' m μ)
  · simp only [primeZmodDef_50, hz m hm, hz' m hm, _root_.smul_zero, add_zero]

private theorem convex_measure_eq_lem_1570 {a : ℕ → ℝ → ℝ≥0} (ha : AnalyticZeroFree.ConvexMeasureNs1910 n a) (j : ℕ) : ConvexMeasureNs1140 p (a j) := by
  obtain ⟨hm, ⟨B, hB⟩, -, -⟩ := ha
  exact ⟨hm j, ⟨B, by rintro _ ⟨μ, -, rfl⟩; exact hB j μ⟩⟩

private theorem convex_measure_prop_lem_694 {a b : ℕ → ℝ → ℝ≥0} (ha : AnalyticZeroFree.ConvexMeasureNs1910 n a) (hb : AnalyticZeroFree.ConvexMeasureNs1910 n b) (j : ℕ)
    (i : Fin (r + 1)) : ConvexMeasureNs1140 p (absZmodDef_30 r (a j) (b j) i) := by
  obtain ⟨hm, ⟨B, hB⟩, -, -⟩ := ha
  obtain ⟨hm', ⟨B', hB'⟩, -, -⟩ := hb
  refine ⟨((hm j).const_smul _).add (hm' j), ⟨(r - (i : ℕ)) • B + B', ?_⟩⟩
  rintro _ ⟨μ, -, rfl⟩
  simp only [absZmodDef_30, Pi.add_apply, Pi.smul_apply]
  exact add_le_add (nsmul_le_nsmul_right (hB j μ) _) (hB' j μ)

private theorem convex_measure_eq_lem_4874 {j k : ℕ} (hjk : j < k) (matrix_linear_eq_lem_14132 : k ≤ n) :
    IsConvexMeasureEqPred184 (zmodZmodDef_142 Z j) (IsZmodZmodLePred k fun α ω => Z ω α) := by
  intro ω ω' h
  funext α
  have h1 := congrFun h α
  simp only [zmodZmodDef_142]
  rw [← zmod_eq_lem_558 hjk matrix_linear_eq_lem_14132 (Z ω α), ← zmod_eq_lem_558 hjk matrix_linear_eq_lem_14132 (Z ω' α)]
  exact congrArg (zmodZmodDef_58 p j) h1

private theorem convex_measure_eq_lem_3296 (IsConvexMeasureExistsPred82 : MatrixLinearNs1134 Z) {k : ℕ} (hk : k < n) : MatrixLinearNs1134 (zmodZmodDef_142 Z k) := by
  have hG := MatrixLinearNs370.combinatorics_graph_lt_lem_636 (E := fun α ω => Z ω α) IsConvexMeasureExistsPred82
  let f : (Fin (r + 1) × Fin n → ZMod p) →+ (Fin (r + 1) → ZMod p) :=
    { toFun := fun x α => x (α, ⟨k, hk⟩), map_zero' := rfl, map_add' := fun _ _ => rfl }
  have hf : Function.Surjective f := fun y => ⟨fun a => y a.1, rfl⟩
  exact hG.comp (convex_measure_prop_of_surj_lem_8 f hf)

private theorem convex_measure_eq_lem_6730 (IsConvexMeasureExistsPred82 : MatrixLinearNs1134 Z) {Δ : Type} {Z' : towerBound → Δ} (h_eq_hyp_5036 : Indep Z Z') {k : ℕ} (hk : k < n) :
    Indep (zmodZmodDef_142 Z k) (mvpoly_poly_eq_lem_28 Z' (IsZmodZmodLePred k fun α ω => Z ω α)) := by
  have h_step_hyp_14410 := convex_measure_le_lem_2128 (E := fun α ω => Z ω α) IsConvexMeasureExistsPred82 (i := k) hk.le
  have hf1 : IsConvexMeasureEqPred184 (zmodZmodDef_142 Z k) (IsZmodZmodLePred12 k fun α ω => Z ω α) := by
    intro ω ω' h
    funext α
    exact congrFun h ⟨(α, ⟨k, hk⟩), le_rfl⟩
  have hi1 : Indep (zmodZmodDef_142 Z k) (IsZmodZmodLePred k fun α ω => Z ω α) :=
    h_step_hyp_14410.symm.mono hf1 (CombinatoricsGraphNs104.core_arithmetic_eq_lem_17244 _)
  have h_ne_zero_hyp_1314 : IsConvexMeasureEqPred184 (mvpoly_poly_eq_lem_28 (zmodZmodDef_142 Z k) (IsZmodZmodLePred k fun α ω => Z ω α)) Z := by
    intro ω ω' h
    exact Prod.ext (funext fun α => congrArg (zmodZmodDef_58 p k) (congrFun h α))
      (funext fun α => congrArg (zmodZmodDef p k) (congrFun h α))
  have norm_le_lem_352 : Indep Z' (mvpoly_poly_eq_lem_28 (zmodZmodDef_142 Z k) (IsZmodZmodLePred k fun α ω => Z ω α)) :=
    h_eq_hyp_5036.symm.mono (CombinatoricsGraphNs104.core_arithmetic_eq_lem_17244 _) h_ne_zero_hyp_1314
  exact (Indep.convex_measure_eq_lem_18 norm_le_lem_352 hi1).2

include S in
private theorem zmod_le_lem_84 (hW : AnalyticZeroFree.IsConvexMeasureIffPred8) (IsConvexMeasureExistsPred82 : MatrixLinearNs1134 Z) {Δ : Type} {Z' : towerBound → Δ}
    (h_eq_hyp_5036 : Indep Z Z') (N : Finset (OnePoint (ZMod p))) (ω c : OnePoint (ZMod p) → ℕ → ℝ → ℝ≥0)
    (hω : ∀ v, AnalyticZeroFree.ConvexMeasureNs1910 n (ω v)) (hc : ∀ v, AnalyticZeroFree.ConvexMeasureNs1910 n (c v))
    (ℓ : OnePoint (ZMod p) → Node2) (hℓ : ∀ v, (ℓ v).IsSubmoduleIffPred p = v) (s : OnePoint (ZMod p)) (k : ℕ) :
    k ≤ n → ∀ {y : OnePoint (ZMod p) → W.M.F}, (∀ v ∈ N, ConvexMeasureConeNs2 Z' (y v)) →
      norm_integral_eq_of_measurable_lem (zmodDef_6 p N (fun v => core_arithmetic_prop_lem_1546 (Finset.range k) (fun j =>
              absZmodZmodDef D (absZmodDef_30 r (ω v j) (c v j)) (zmodZmodDef_142 Z j) (ℓ v)) ⊞₂ y v) s) ^ 2 ≤
        ∑ j ∈ Finset.range k, primeZmodDef_44 p r N ω c j + norm_integral_eq_of_measurable_lem (zmodDef_6 p N y s) ^ 2 := by
  induction k with
  | zero =>
    intro _ y _
    simp [core_arithmetic_prop_lem_1546, convex_measure_eq_lem_2438]
  | succ k ih =>
    intro hk y hy
    have matrix_linear_eq_lem_14132 : k < n := hk
    have hsplit : ∀ v ∈ N,
        core_arithmetic_prop_lem_1546 (Finset.range (k + 1)) (fun j => absZmodZmodDef D (absZmodDef_30 r (ω v j) (c v j)) (zmodZmodDef_142 Z j) (ℓ v)) ⊞₂ y v =
          absZmodZmodDef D (absZmodDef_30 r (ω v k) (c v k)) (zmodZmodDef_142 Z k) (ℓ v) ⊞₂
            (core_arithmetic_prop_lem_1546 (Finset.range k) (fun j => absZmodZmodDef D (absZmodDef_30 r (ω v j) (c v j)) (zmodZmodDef_142 Z j) (ℓ v)) ⊞₂ y v) := by
      intro v core_arithmetic_eq_lem_15176
      obtain ⟨𝒦, h_step_hyp_13302, hmem, h_step_hyp_2004⟩ := convex_measure_lt_of_zmod_lem_26 (D := D) IsConvexMeasureExistsPred82 (ℓ v)
      have hP : ∀ j < n, absZmodZmodDef D (absZmodDef_30 r (ω v j) (c v j)) (zmodZmodDef_142 Z j) (ℓ v) ∈ 𝒦 :=
        fun j hj => hmem _ (convex_measure_prop_lem_694 (hω v) (hc v) j) j hj
      have hB : core_arithmetic_prop_lem_1546 (Finset.range k) (fun j => absZmodZmodDef D (absZmodDef_30 r (ω v j) (c v j)) (zmodZmodDef_142 Z j) (ℓ v)) ∈ 𝒦 :=
        h_step_hyp_13302.core_arithmetic_mem_lem_430 fun j hj => hP j (by simp at hj; omega)
      rw [CombinatoricsGraphVarNs.combinatorics_graph_eq_lem_2848 h_step_hyp_13302 (fun j hj => hP j (by omega)), convex_measure_eq_lem_5090 (core_arithmetic_prop_lem_1546 _ _)]
      have h := (convex_measure_eq_lem_7626 h_eq_hyp_5036 (h_step_hyp_2004 _ (hP k matrix_linear_eq_lem_14132)).1 (h_step_hyp_2004 _ hB).1
        (h_step_hyp_2004 _ (h_step_hyp_13302.box _ (hP k matrix_linear_eq_lem_14132) _ hB)).1 (h_step_hyp_2004 _ (hP k matrix_linear_eq_lem_14132)).2 (h_step_hyp_2004 _ hB).2
        (convex_measure_eq_lem_7016 Z') (hy v core_arithmetic_eq_lem_15176)).2.2
      rw [convex_measure_eq_lem_2852, convex_measure_eq_lem_2438] at h
      exact h.symm
    have h_mem_hyp_876 : ∀ v ∈ N, ConvexMeasureConeNs2 (mvpoly_poly_eq_lem_28 Z' (IsZmodZmodLePred k fun α ω => Z ω α))
        (core_arithmetic_prop_lem_1546 (Finset.range k) (fun j => absZmodZmodDef D (absZmodDef_30 r (ω v j) (c v j)) (zmodZmodDef_142 Z j) (ℓ v)) ⊞₂ y v) := by
      intro v core_arithmetic_eq_lem_15176
      refine ConvexMeasureNs1908.convex_measure_eq_lem_178 (convex_measure_prop_lem_936 _ _ fun j hj => ?_)
        ((hy v core_arithmetic_eq_lem_15176).mono (CombinatoricsGraphNs104.convex_measure_eq_lem_7102 _ _))
      have hj' := Finset.mem_range.mp hj
      exact (((convex_measure_prop_of_zmod_lem_2 (D := D) (convex_measure_eq_lem_3296 IsConvexMeasureExistsPred82 (by omega)) (convex_measure_prop_lem_694 (hω v) (hc v) j)
        (ℓ v)).2.mono (convex_measure_eq_lem_4874 hj' matrix_linear_eq_lem_14132.le))).mono (CombinatoricsGraphNs104.inj_eq_lem_156 _ _)
    have h_eq_hyp_7178 := convex_measure_eq_of_zmod_lem_226 (D := D) hW S (convex_measure_eq_lem_3296 IsConvexMeasureExistsPred82 matrix_linear_eq_lem_14132) (convex_measure_eq_lem_6730 IsConvexMeasureExistsPred82 h_eq_hyp_5036 matrix_linear_eq_lem_14132) N
      (fun v => ω v k) (fun v => c v k) (fun v => convex_measure_eq_lem_1570 (hω v) k) (fun v => convex_measure_eq_lem_1570 (hc v) k)
      ℓ hℓ h_mem_hyp_876 s
    have hb : primeZmodDef_44 p r N (fun v => AnalyticZeroFree.Cone.IsPrimeZmodLtPred4 1 (ω v k)) (fun v => AnalyticZeroFree.Cone.IsPrimeZmodLtPred4 1 (c v k)) 0 =
        primeZmodDef_44 p r N ω c k := by
      simp [primeZmodDef_44, AnalyticZeroFree.Cone.zmodZmodDef_270, AnalyticZeroFree.Cone.IsPrimeZmodLtPred4]
    have h_eq_hyp_6674 := ih matrix_linear_eq_lem_14132.le hy
    rw [convex_measure_eq_lem_7684 hsplit s, Finset.sum_range_succ]
    linarith

theorem convex_measure_eq_of_zmod_lem_270 (hW : AnalyticZeroFree.IsConvexMeasureIffPred8) (hn : 1 ≤ n) (IsConvexMeasureExistsPred82 : MatrixLinearNs1134 Z) {Δ : Type} {Z' : towerBound → Δ}
    (h_eq_hyp_5036 : Indep Z Z') (N : Finset (OnePoint (ZMod p))) (ω c : OnePoint (ZMod p) → ℕ → ℝ → ℝ≥0)
    (hω : ∀ v, AnalyticZeroFree.ConvexMeasureNs1910 n (ω v)) (hc : ∀ v, AnalyticZeroFree.ConvexMeasureNs1910 n (c v))
    (ℓ : OnePoint (ZMod p) → Node2) (hℓ : ∀ v, (ℓ v).IsSubmoduleIffPred p = v) {y : OnePoint (ZMod p) → W.M.F}
    (hy : ∀ v ∈ N, ConvexMeasureConeNs2 Z' (y v)) (s : OnePoint (ZMod p)) :
    norm_integral_eq_of_measurable_lem (zmodDef_6 p N (fun v => IsAbsZmodPropPred8 S n (primeZmodDef_50 r (ω v) (c v)) Z (ℓ v) ⊞₂ y v) s) ^ 2 ≤
      ∑ j ∈ Finset.range n, primeZmodDef_44 p r N ω c j + norm_integral_eq_of_measurable_lem (zmodDef_6 p N y s) ^ 2 := by
  have h1 := convex_measure_le_of_zmod_lem_138 (D := D) S IsConvexMeasureExistsPred82 h_eq_hyp_5036 N (fun v => primeZmodDef_50 r (ω v) (c v))
    (fun v => convex_measure_prop_lem_420 (hω v) (hc v)) ℓ hy s
  exact (pow_le_pow_left₀ (convex_measure_eq_zero_lem_728 _) h1 2).trans
    (zmod_le_lem_84 (D := D) S hW IsConvexMeasureExistsPred82 h_eq_hyp_5036 N ω c hω hc ℓ hℓ s n le_rfl hy)

end ArtinDedekindLSeries.ConvexMeasureNs188
