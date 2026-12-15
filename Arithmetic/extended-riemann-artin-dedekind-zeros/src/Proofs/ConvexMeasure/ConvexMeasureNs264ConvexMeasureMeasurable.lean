module
public import Proofs.ConvexMeasure.ConvexMeasureNs264PrimeZmod
public import Proofs.ConvexMeasure.ConvexMeasureNs188Zmod382
public import Proofs.MatrixLinear.MatrixLinearNs532DetMatrix44
public import Proofs.ConvexMeasure.ConeConvexMeasureEq
public import Proofs.ConvexMeasure.ConeConvexMeasureEqPart8
public import Proofs.ConvexMeasure.ConeMeasurableEq68

@[expose] public section

open MeasureTheory
open scoped NNReal BigOperators
noncomputable section
namespace ArtinDedekindLSeries.ConvexMeasureNs188.ConvexMeasureNs264
open PlacedTensorLiouville PlacedTensorLiouville.MatrixLinearNs370 PlacedTensorLiouville.MatrixLinearNs1650 CoreArithmeticNs3666 CoreArithmeticNs176 ConvexMeasureNs2026 ArtinDedekindLSeries.ConvexMeasureNs188

variable {p : ℕ} [Fact p.Prime] {W : primeZmodDef_40 p} [W.IsDense] {D : ConvexMeasureNs90 W} (S : WittSubspaceNs1120 D) {r : ℕ}

omit [Fact p.Prime] in
private theorem convex_measure_prop_of_measurable_lem_114 {f γ : ℝ → ℝ≥0} (hf : Measurable f) (hγ : ConvexMeasureNs1140 p γ) (hle : ∀ μ, f μ ≤ γ μ) :
    ConvexMeasureNs1140 p f := by
  refine ⟨hf, ?_⟩
  obtain ⟨B, hB⟩ := hγ.2
  refine ⟨B, ?_⟩
  rintro _ ⟨μ, hμ, rfl⟩
  exact (hle μ).trans (hB ⟨μ, hμ, rfl⟩)

omit [Fact p.Prime] in
private theorem convex_measure_prop_lem_514 {f γ : ℝ → ℝ≥0} (hf : ConvexMeasureNs1140 p f) (hγ : ConvexMeasureNs1140 p γ) : ConvexMeasureNs1140 p (f + γ) := by
  refine ⟨hf.1.add hγ.1, ?_⟩
  obtain ⟨B, hB⟩ := hf.2
  obtain ⟨C, hC⟩ := hγ.2
  refine ⟨B + C, ?_⟩
  rintro _ ⟨μ, hμ, rfl⟩
  exact add_le_add (hB ⟨μ, hμ, rfl⟩) (hC ⟨μ, hμ, rfl⟩)

omit [Fact p.Prime] in
private theorem measurable_eq_lem_90 (k : ℕ) {f : ℝ → ℝ≥0} (hf : ConvexMeasureNs1140 p f) : ConvexMeasureNs1140 p (k • f) := by
  have hm : Measurable (k • f) := by
    have : k • f = fun μ => (k : ℝ≥0) * f μ := by
      funext μ
      simp [nsmul_eq_mul]
    rw [this]
    exact measurable_const.mul hf.1
  refine ⟨hm, ?_⟩
  obtain ⟨B, hB⟩ := hf.2
  refine ⟨k • B, ?_⟩
  rintro _ ⟨μ, hμ, rfl⟩
  exact nsmul_le_nsmul_right (hB ⟨μ, hμ, rfl⟩) k

private theorem convex_measure_prop_lem_1380 {ω c : ℝ → ℝ≥0} (hω : ConvexMeasureNs1140 p ω) (hc : ConvexMeasureNs1140 p c) (i : Fin (r + 1)) (m : ℕ) :
    CombinatoricsGraphNs812 p (AnalyticZeroFree.Cone.IsZmodEqPred32 (primeZmodDef r (AnalyticZeroFree.Cone.IsPrimeZmodLtPred4 1 ω) (AnalyticZeroFree.Cone.IsPrimeZmodLtPred4 1 c) i) p m) := by
  have hγ : ConvexMeasureNs1140 p ((r - (i : ℕ)) • ω + c) := convex_measure_prop_lem_514 (measurable_eq_lem_90 _ hω) hc
  have artin_galois_le_lem_3434 : ∀ k μ, primeZmodDef r (AnalyticZeroFree.Cone.IsPrimeZmodLtPred4 1 ω) (AnalyticZeroFree.Cone.IsPrimeZmodLtPred4 1 c) i k μ ≤
      ((r - (i : ℕ)) • ω + c) μ := by
    intro k μ
    simp only [primeZmodDef, AnalyticZeroFree.Cone.IsPrimeZmodLtPred4, Pi.add_apply, Pi.smul_apply]
    split_ifs <;> simp
  have hmeas : ∀ k, Measurable (primeZmodDef r (AnalyticZeroFree.Cone.IsPrimeZmodLtPred4 1 ω) (AnalyticZeroFree.Cone.IsPrimeZmodLtPred4 1 c) i k) := by
    intro k
    have h1 := (measurable_eq_lem_90 (r - (i : ℕ)) hω).1
    simp only [primeZmodDef, AnalyticZeroFree.Cone.IsPrimeZmodLtPred4]
    split_ifs
    · exact h1.add hc.1
    · simp only [_root_.smul_zero, add_zero]
      exact measurable_const
  refine ⟨convex_measure_prop_of_measurable_lem_114 ?_ hγ fun μ => ?_, fun μ hμ => ?_⟩
  · exact ((hmeas m).sub (hmeas (m + 1))).indicator AnalyticZeroFree.Cone.measurable_eq_lem_68
  · simp only [AnalyticZeroFree.Cone.IsZmodEqPred32, AnalyticZeroFree.core_arithmetic_prop_lem_2]
    exact (Set.indicator_le_self _ _ μ).trans (tsub_le_self.trans (artin_galois_le_lem_3434 m μ))
  · simp only [AnalyticZeroFree.Cone.IsZmodEqPred32, AnalyticZeroFree.core_arithmetic_prop_lem_2]
    exact Set.indicator_of_notMem hμ _

private theorem convex_measure_eq_of_zmod_lem_416 {n : ℕ} {a : ℕ → ℝ → ℝ≥0} (ha : ∀ m, CombinatoricsGraphNs812 p (AnalyticZeroFree.Cone.IsZmodEqPred32 a p m)) (g : convexMeasureDef_312)
    {E : towerBound → ZMod (p ^ n)} (hE : MatrixLinearNs1134 E) : g • AnalyticZeroFree.primeZmodDef_20 S n a E = AnalyticZeroFree.primeZmodDef_20 S n a (convex_measure_eq_lem_1760 g E) := by
  rw [AnalyticZeroFree.Cone.abs_eq_lem_598, AnalyticZeroFree.Cone.abs_eq_lem_598, abs_eq_lem_178]
  exact convex_measure_eq_lem_5068 fun m hm => (S.convex_measure_le_lem_3974 (ha m) (Finset.mem_range.1 hm)).eqv g E hE

private theorem convex_measure_eq_of_zmod_lem_288 {n : ℕ} {σ : Type} [Fintype σ] [DecidableEq σ] {A : σ → ℕ → ℝ → ℝ≥0}
    (hA : ∀ α m, CombinatoricsGraphNs812 p (AnalyticZeroFree.Cone.IsZmodEqPred32 (A α) p m)) (g : convexMeasureDef_312) {F : towerBound → σ → ZMod (p ^ n)} (hF : MatrixLinearNs1134 F) :
    g • AnalyticZeroFree.Cone.ideal_mem_of_mvpoly_poly_lem S n A F = AnalyticZeroFree.Cone.ideal_mem_of_mvpoly_poly_lem S n A (convex_measure_eq_lem_1760 g F) := by
  simp only [AnalyticZeroFree.Cone.ideal_mem_of_mvpoly_poly_lem, abs_eq_lem_178]
  exact convex_measure_eq_lem_5068 fun α _ => convex_measure_eq_of_zmod_lem_416 S (hA α) g (((convex_measure_iff_lem_316 (E := fun α ω => F ω α)).1 hF).1 α)

theorem convex_measure_exists_of_zmod_lem_8 {Z : towerBound → Fin (r + 1) → ZMod (p ^ 1)} (IsConvexMeasureExistsPred82 : MatrixLinearNs1134 Z) {Δ : Type} {Z' : towerBound → Δ}
    (h_eq_hyp_5036 : Indep Z Z') :
    ∃ (ι : ℕ ↪ ℕ) (g : convexMeasureDef_312), convex_measure_eq_lem_1760 g Z = zmodDef_382 ι r ∧
      (WittSubspaceNs122.core_arithmetic_le_lem_6 (IsZmodLePred12 (p ^ (0 + 1)) ι (r + 1))).IsConvexMeasureLePred66 (convex_measure_eq_lem_1760 g Z') := by
  classical
  obtain ⟨B, hB, hoff⟩ := MatrixLinearNs1134.core_arithmetic_ne_zero_lem_424 IsConvexMeasureExistsPred82 h_eq_hyp_5036
  have hq : 2 ≤ p ^ 1 := by rw [pow_one]; exact (Fact.out : p.Prime).two_le
  have : NeZero (p ^ 1) := ⟨pow_ne_zero _ (Fact.out : p.Prime).ne_zero⟩
  obtain ⟨g, hg, hcov⟩ := WittSubspaceNs122.convex_measure_eq_of_zmod_lem_86 (q := p ^ 1) (E := fun (α : Fin (r + 1)) ω => Z ω α) hq hB IsConvexMeasureExistsPred82
    (Fin.valEmbedding.trans (Function.Embedding.refl ℕ))
  refine ⟨Function.Embedding.refl ℕ, g⁻¹, ?_, ?_⟩
  · funext ω l
    have h1 := congrFun (hg l) (g.1 ω)
    simp only [convex_measure_eq_lem_1760, Function.comp_apply, Equiv.symm_apply_apply] at h1
    show Z ((g⁻¹ : convexMeasureDef_312).1.symm ω) l = polynomial_rings_iff_lem_218 (Function.Embedding.refl ℕ) (convexMeasureDef_40 (l : ℕ) : IsSubmoduleIffPred42 p 0) ω
    have h2 : (g⁻¹ : convexMeasureDef_312).1.symm ω = g.1 ω := by
      rw [Subgroup.coe_inv, Equiv.Perm.inv_def, Equiv.symm_symm]
    rw [h2, ← h1, polynomial_rings_iff_lem_218, matrix_linear_eq_lem_716]
    rfl
  · have h2 : (WittSubspaceNs122.mk g (Finset.univ.image fun α : Fin (r + 1) =>
        val_iff_lem_8 (p ^ 1) ((Fin.valEmbedding.trans (Function.Embedding.refl ℕ)) α))).IsConvexMeasureLePred66 Z' :=
      ⟨hoff.1, hcov ▸ hoff.2⟩
    have h3 := CombinatoricsGraphNs104.convex_measure_eq_lem_7504 h2 g⁻¹
    convert h3 using 1
    simp only [WittSubspaceNs122.move, WittSubspaceNs122.core_arithmetic_le_lem_6, inv_mul_cancel]
    congr 1
    ext x
    simp [IsZmodLePred12, Fin.exists_iff]


theorem convex_measure_eq_of_zmod_lem_454 {Z : towerBound → Fin (r + 1) → ZMod (p ^ 1)} (IsConvexMeasureExistsPred82 : MatrixLinearNs1134 Z) {ω c : ℝ → ℝ≥0}
    (hω : ConvexMeasureNs1140 p ω) (hc : ConvexMeasureNs1140 p c) (g : convexMeasureDef_312) (w : Node2) :
    g • IsAbsZmodPropPred8 S 1 (primeZmodDef r (AnalyticZeroFree.Cone.IsPrimeZmodLtPred4 1 ω) (AnalyticZeroFree.Cone.IsPrimeZmodLtPred4 1 c)) Z w =
      IsAbsZmodPropPred8 S 1 (primeZmodDef r (AnalyticZeroFree.Cone.IsPrimeZmodLtPred4 1 ω) (AnalyticZeroFree.Cone.IsPrimeZmodLtPred4 1 c)) (convex_measure_eq_lem_1760 g Z) w := by
  have hA : ∀ (i : Fin (r + 1)) m,
      CombinatoricsGraphNs812 p (AnalyticZeroFree.Cone.IsZmodEqPred32 (primeZmodDef r (AnalyticZeroFree.Cone.IsPrimeZmodLtPred4 1 ω) (AnalyticZeroFree.Cone.IsPrimeZmodLtPred4 1 c) i) p m) :=
    convex_measure_prop_lem_1380 hω hc
  cases w with
  | none =>
    exact convex_measure_eq_of_zmod_lem_288 S (fun α m => hA (Fin.rev α) m) g IsConvexMeasureExistsPred82
  | some v =>
    exact convex_measure_eq_of_zmod_lem_288 S hA g (MatrixLinearNs532.zmod_eq_lem_1144 IsConvexMeasureExistsPred82 _)


end ArtinDedekindLSeries.ConvexMeasureNs188.ConvexMeasureNs264
