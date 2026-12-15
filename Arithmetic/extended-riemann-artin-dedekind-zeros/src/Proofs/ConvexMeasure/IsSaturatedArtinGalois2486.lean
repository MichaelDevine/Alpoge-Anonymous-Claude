module

public import Proofs.ConvexMeasure.ConePrimeZmodLt
public import Proofs.ConvexMeasure.MatrixLinearNs370ConvexMeasureNs250Part2
import Proofs.ConvexMeasure.ConeConvexMeasureEq
import Proofs.ConvexMeasure.ConeConvexMeasureEqPart8
import Proofs.CoreArithmetic.CoreArithmeticNs3666CoreArithmeticLePart2
import Proofs.ConvexMeasure.MatrixLinearNs370IntegrableIntegralEqPart2
import Proofs.CombinatoricsGraph.ConvexMeasureNs182CombinatoricsGraphIffPart2
import Proofs.ConvexMeasure.MatrixLinearNs370ConvexMeasureExistsPart16
import Proofs.CoreArithmetic.CoreArithmeticNs2318FlatAbelianHeightsIffPart2
import Proofs.ConvexMeasure.ConvexMeasureGeometryNsGeometryConvexMeasureEq
import Proofs.ConvexMeasure.ConvexMeasureNs1586ConvexMeasureZmod

@[expose] public section

open MeasureTheory
open scoped NNReal BigOperators
noncomputable section
namespace ArtinDedekindLSeries.IsSaturated
open PlacedTensorLiouville PlacedTensorLiouville.MatrixLinearNs370 PlacedTensorLiouville.MatrixLinearNs1650 CoreArithmeticNs3666 CoreArithmeticNs176

variable {p : ℕ} [Fact p.Prime] {W : primeZmodDef_40 p} [W.IsDense] {D : ConvexMeasureNs90 W} (S : WittSubspaceNs1120 D) {n : ℕ}
  {σ : Type} [Fintype σ] [DecidableEq σ]

private theorem artin_galois_prop_lem_2486 {Γ Δ : Type} {Z : towerBound → Γ} {Z' : towerBound → Δ} {y : W.M.F} (hy : ConvexMeasureConeNs2 Z y)
    (h : IsConvexMeasureEqPred184 Z Z') : ConvexMeasureConeNs2 Z' y :=
  fun g hg => hy g (ConvexMeasureNs182.combinatorics_graph_eq_lem_6082 h hg)

private theorem convex_measure_prop_lem_714 {Γ : Type} {Z : towerBound → Γ} {x y : W.M.F} (hx : ConvexMeasureConeNs2 Z x) (hy : ConvexMeasureConeNs2 Z y) :
    ConvexMeasureConeNs2 Z (x ⊞₂ y) :=
  fun g hg => by rw [convex_measure_eq_lem_3814, hx g hg, hy g hg]

private theorem convex_measure_eq_lem_6974 {Γ : Type} {Z : towerBound → Γ} {x : W.M.F} (hx : ConvexMeasureConeNs2 Z x) (t : ℝ≥0) : ConvexMeasureConeNs2 Z (t • x) :=
  fun g hg => by rw [smul_comm g t x, hx g hg]

private theorem convex_measure_eq_lem_3750 {Γ₁ Γ₂ h_step_hyp_48056 : Type} {Z₁ : towerBound → Γ₁} {Z₂ : towerBound → Γ₂} (f : Γ₁ → Γ₂ → h_step_hyp_48056) :
    IsConvexMeasureEqPred184 (fun ω => f (Z₁ ω) (Z₂ ω)) (mvpoly_poly_eq_lem_28 Z₁ Z₂) := by
  intro ω ω' h
  simp only [mvpoly_poly_eq_lem_28, Prod.mk.injEq] at h
  simp only [h.1, h.2]

private theorem convex_measure_prop_of_surj_lem_6 {Γ₀ Γ₁ : Type} [Fintype Γ₀] [Fintype Γ₁] [AddCommGroup Γ₀] [AddCommGroup Γ₁]
    {X : towerBound → Γ₀} (hX : MatrixLinearNs1134 X) (f : Γ₀ →+ Γ₁) (hf : Function.Surjective f) {Y : towerBound → Γ₁}
    (hY : ∀ ω, Y ω = f (X ω)) : MatrixLinearNs1134 Y := by
  have h_finite_hyp_36 : Y = f ∘ X := funext hY
  rw [h_finite_hyp_36]
  exact hX.comp (convex_measure_prop_of_surj_lem_8 f hf)

private theorem convex_measure_eq_lem_7394 {a b : ℕ → ℝ → ℝ≥0} (ha : AnalyticZeroFree.ConvexMeasureNs1910 n a) (hb : AnalyticZeroFree.ConvexMeasureNs1910 n b) :
    AnalyticZeroFree.ConvexMeasureNs1910 n fun i μ => max (a i μ) (b i μ) := by
  obtain ⟨m₁, ⟨B₁, hB₁⟩, d₁, z₁⟩ := ha
  obtain ⟨m₂, ⟨B₂, hB₂⟩, d₂, z₂⟩ := hb
  refine ⟨fun m => (m₁ m).max (m₂ m), ⟨max B₁ B₂, fun m μ => max_le_max (hB₁ m μ) (hB₂ m μ)⟩,
    fun m μ => max_le_max (d₁ m μ) (d₂ m μ), fun m hm => ?_⟩
  funext μ
  simp [z₁ m hm, z₂ m hm]

private theorem convex_measure_eq_lem_7396 {a b : ℕ → ℝ → ℝ≥0} (ha : AnalyticZeroFree.ConvexMeasureNs1910 n a) (hb : AnalyticZeroFree.ConvexMeasureNs1910 n b) :
    AnalyticZeroFree.ConvexMeasureNs1910 n fun i μ => min (a i μ) (b i μ) := by
  obtain ⟨m₁, ⟨B₁, hB₁⟩, d₁, z₁⟩ := ha
  obtain ⟨m₂, -, d₂, z₂⟩ := hb
  refine ⟨fun m => (m₁ m).min (m₂ m), ⟨B₁, fun m μ => (min_le_left _ _).trans (hB₁ m μ)⟩,
    fun m μ => min_le_min (d₁ m μ) (d₂ m μ), fun m hm => ?_⟩
  funext μ
  simp [z₁ m hm, z₂ m hm]

theorem convex_measure_prop_of_measurable_zmod_lem_14 (hW : AnalyticZeroFree.IsConvexMeasureIffPred8) {ξ₁ ξ₂ : σ → ℕ → ℝ → ℝ≥0} (h₁ : ∀ α, AnalyticZeroFree.ConvexMeasureNs1910 n (ξ₁ α))
    (h₂ : ∀ α, AnalyticZeroFree.ConvexMeasureNs1910 n (ξ₂ α)) {K : ℝ≥0} (hK₁ : ∀ α i, ∀ μ ∈ matrix_linear_eq_lem_80 p, ξ₁ α i μ ≤ K)
    (hK₂ : ∀ α i, ∀ μ ∈ matrix_linear_eq_lem_80 p, ξ₂ α i μ ≤ K) {c : σ → ℝ → ℝ≥0} (hc : ∀ α, Measurable (c α))
    (mvpoly_poly_ideal_exists_lem_42 : ∀ α i, ∀ μ ∈ matrix_linear_eq_lem_80 p, ξ₂ α i μ - c α μ ≤ ξ₁ α i μ - c α μ)
    (h_step_hyp_8128 : ∀ α i, ∀ μ ∈ matrix_linear_eq_lem_80 p, min (ξ₁ α i μ) (c α μ) ≤ min (ξ₂ α i μ) (c α μ))
    {h : (towerBound → σ → ZMod (p ^ n)) → W.M.F} (hh : Eqv h) {δ₁ δ₂ : ℝ}
    (hl₁ : IsConvexMeasureLePred118 δ₁ (AnalyticZeroFree.Cone.ideal_mem_of_mvpoly_poly_lem S n ξ₁) h) (hl₂ : IsConvexMeasureLePred118 δ₂ (AnalyticZeroFree.Cone.ideal_mem_of_mvpoly_poly_lem S n ξ₂) h) :
    IsConvexMeasureLePred118 (δ₁ + δ₂) (AnalyticZeroFree.Cone.ideal_mem_of_mvpoly_poly_lem S n fun α i μ => max (ξ₁ α i μ) (ξ₂ α i μ)) h := by
  classical
  intro E T h_le_hyp_7238
  have hmax : ∀ α, AnalyticZeroFree.ConvexMeasureNs1910 n fun i μ => max (ξ₁ α i μ) (ξ₂ α i μ) :=
    fun α => convex_measure_eq_lem_7394 (h₁ α) (h₂ α)
  have artin_galois_exists_of_submodule_matrix_lem : ∀ α, AnalyticZeroFree.ConvexMeasureNs1910 n fun i μ => min (ξ₁ α i μ) (ξ₂ α i μ) :=
    fun α => convex_measure_eq_lem_7396 (h₁ α) (h₂ α)
  obtain ⟨Δ, hΔ, h_step_hyp_49594⟩ := sum_eq_zero_of_submodule_card_lem (σ → ZMod (p ^ n)) h_le_hyp_7238.1
  have hX : MatrixLinearNs1134 (mvpoly_poly_eq_lem_28 Δ (mvpoly_poly_eq_lem_28 E T)) := convex_measure_iff_lem_102.2 ⟨hΔ, h_le_hyp_7238, h_step_hyp_49594⟩
  let mvpoly_poly_det_exists_lem_2 := AddMonoidHom.fst (σ → ZMod (p ^ n)) ((σ → ZMod (p ^ n)) × (σ → ZMod (p ^ n)))
  let matrix_linear_eq_lem_2192 := (AddMonoidHom.fst (σ → ZMod (p ^ n)) (σ → ZMod (p ^ n))).comp
    (AddMonoidHom.snd (σ → ZMod (p ^ n)) ((σ → ZMod (p ^ n)) × (σ → ZMod (p ^ n))))
  let tt := (AddMonoidHom.snd (σ → ZMod (p ^ n)) (σ → ZMod (p ^ n))).comp
    (AddMonoidHom.snd (σ → ZMod (p ^ n)) ((σ → ZMod (p ^ n)) × (σ → ZMod (p ^ n))))
  have u1 : MatrixLinearNs1134 (mvpoly_poly_eq_lem_28 E Δ) := convex_measure_prop_of_surj_lem_6 hX (matrix_linear_eq_lem_2192.prod mvpoly_poly_det_exists_lem_2)
    (by rintro ⟨u, v⟩; exact ⟨(v, (u, 0)), by simp [matrix_linear_eq_lem_2192, mvpoly_poly_det_exists_lem_2]⟩) (fun ω => by simp [matrix_linear_eq_lem_2192, mvpoly_poly_det_exists_lem_2])
  have core_arithmetic_eq_lem_20322 : MatrixLinearNs1134 (mvpoly_poly_eq_lem_28 (fun ω => E ω + T ω) Δ) := convex_measure_prop_of_surj_lem_6 hX ((matrix_linear_eq_lem_2192 + tt).prod mvpoly_poly_det_exists_lem_2)
    (by rintro ⟨u, v⟩; exact ⟨(v, (u, 0)), by simp [matrix_linear_eq_lem_2192, mvpoly_poly_det_exists_lem_2, tt]⟩) (fun ω => by simp [matrix_linear_eq_lem_2192, mvpoly_poly_det_exists_lem_2, tt])
  have wittMvpolyPolyDef_84 : MatrixLinearNs1134 (mvpoly_poly_eq_lem_28 (fun ω => E ω - Δ ω) T) := convex_measure_prop_of_surj_lem_6 hX ((matrix_linear_eq_lem_2192 - mvpoly_poly_det_exists_lem_2).prod tt)
    (by rintro ⟨u, v⟩; exact ⟨(0, (u, v)), by simp [matrix_linear_eq_lem_2192, mvpoly_poly_det_exists_lem_2, tt]⟩) (fun ω => by simp [matrix_linear_eq_lem_2192, mvpoly_poly_det_exists_lem_2, tt])
  have u4 : MatrixLinearNs1134 (mvpoly_poly_eq_lem_28 (fun ω => E ω + T ω - Δ ω) (mvpoly_poly_eq_lem_28 E T)) := convex_measure_prop_of_surj_lem_6 hX ((matrix_linear_eq_lem_2192 + tt - mvpoly_poly_det_exists_lem_2).prod (matrix_linear_eq_lem_2192.prod tt))
    (by rintro ⟨w, u, v⟩; exact ⟨(u + v - w, (u, v)), by simp [matrix_linear_eq_lem_2192, mvpoly_poly_det_exists_lem_2, tt]⟩) (fun ω => by simp [matrix_linear_eq_lem_2192, mvpoly_poly_det_exists_lem_2, tt])
  have h_lt_hyp_1872 : MatrixLinearNs1134 (mvpoly_poly_eq_lem_28 E (mvpoly_poly_eq_lem_28 (fun ω => E ω - Δ ω) T)) := convex_measure_prop_of_surj_lem_6 hX (matrix_linear_eq_lem_2192.prod ((matrix_linear_eq_lem_2192 - mvpoly_poly_det_exists_lem_2).prod tt))
    (by rintro ⟨u, w, v⟩; exact ⟨(u - w, (u, v)), by simp [matrix_linear_eq_lem_2192, mvpoly_poly_det_exists_lem_2, tt]⟩) (fun ω => by simp [matrix_linear_eq_lem_2192, mvpoly_poly_det_exists_lem_2, tt])
  have h_eq_hyp_2792 : MatrixLinearNs1134 (mvpoly_poly_eq_lem_28 (mvpoly_poly_eq_lem_28 E Δ) T) := convex_measure_prop_of_surj_lem_6 hX ((matrix_linear_eq_lem_2192.prod mvpoly_poly_det_exists_lem_2).prod tt)
    (by rintro ⟨⟨u, v⟩, w⟩; exact ⟨(v, (u, w)), by simp [matrix_linear_eq_lem_2192, mvpoly_poly_det_exists_lem_2, tt]⟩) (fun ω => by simp [matrix_linear_eq_lem_2192, mvpoly_poly_det_exists_lem_2, tt])
  have h_le_hyp_13770 : MatrixLinearNs1134 (mvpoly_poly_eq_lem_28 (mvpoly_poly_eq_lem_28 (fun ω => E ω + T ω) Δ) T) := convex_measure_prop_of_surj_lem_6 hX (((matrix_linear_eq_lem_2192 + tt).prod mvpoly_poly_det_exists_lem_2).prod tt)
    (by rintro ⟨⟨u, v⟩, w⟩; exact ⟨(v, (u - w, w)), by simp [matrix_linear_eq_lem_2192, mvpoly_poly_det_exists_lem_2, tt]⟩) (fun ω => by simp [matrix_linear_eq_lem_2192, mvpoly_poly_det_exists_lem_2, tt])
  have h_step_hyp_22606 : MatrixLinearNs1134 (mvpoly_poly_eq_lem_28 E (fun ω => E ω - Δ ω)) := convex_measure_prop_of_surj_lem_6 hX (matrix_linear_eq_lem_2192.prod (matrix_linear_eq_lem_2192 - mvpoly_poly_det_exists_lem_2))
    (by rintro ⟨u, w⟩; exact ⟨(u - w, (u, 0)), by simp [matrix_linear_eq_lem_2192, mvpoly_poly_det_exists_lem_2]⟩) (fun ω => by simp [matrix_linear_eq_lem_2192, mvpoly_poly_det_exists_lem_2])
  have h_le_hyp_15110 : MatrixLinearNs1134 (mvpoly_poly_eq_lem_28 (fun ω => E ω + T ω) (fun ω => E ω + T ω - Δ ω)) := convex_measure_prop_of_surj_lem_6 hX ((matrix_linear_eq_lem_2192 + tt).prod (matrix_linear_eq_lem_2192 + tt - mvpoly_poly_det_exists_lem_2))
    (by rintro ⟨u, w⟩; exact ⟨(u - w, (u, 0)), by simp [matrix_linear_eq_lem_2192, mvpoly_poly_det_exists_lem_2, tt]⟩) (fun ω => by simp [matrix_linear_eq_lem_2192, mvpoly_poly_det_exists_lem_2, tt])
  have submoduleDef_44 : MatrixLinearNs1134 E := (convex_measure_iff_lem_102.1 h_le_hyp_7238).1
  have IsMvpolyPolyMatrixExistsPred32 : MatrixLinearNs1134 T := (convex_measure_iff_lem_102.1 h_le_hyp_7238).2.1
  have artinGaloisDef_738 : MatrixLinearNs1134 fun ω => E ω + T ω := (convex_measure_iff_lem_102.1 core_arithmetic_eq_lem_20322).1
  have h_step_hyp_23610 : MatrixLinearNs1134 fun ω => E ω + T ω - Δ ω := (convex_measure_iff_lem_102.1 u4).1
  have h_step_hyp_9118 : MatrixLinearNs1134 fun ω => E ω - Δ ω := (convex_measure_iff_lem_102.1 wittMvpolyPolyDef_84).1
  have polynomial_rings_mem_lem_416 : ∀ {a : σ → ℕ → ℝ → ℝ≥0}, (∀ α, AnalyticZeroFree.ConvexMeasureNs1910 n (a α)) → ∀ {F : towerBound → σ → ZMod (p ^ n)}, MatrixLinearNs1134 F →
      ConvexMeasureConeNs2 F (AnalyticZeroFree.Cone.ideal_mem_of_mvpoly_poly_lem S n a F) := fun ha _ hF => AnalyticZeroFree.Cone.convex_measure_eq_lem_2588 S ha hF
  have prop_fld_1120 : ∀ {a : σ → ℕ → ℝ → ℝ≥0}, (∀ α, AnalyticZeroFree.ConvexMeasureNs1910 n (a α)) → ∀ {F : towerBound → σ → ZMod (p ^ n)}, MatrixLinearNs1134 F →
      ConvexMeasureConeNs14 (AnalyticZeroFree.Cone.ideal_mem_of_mvpoly_poly_lem S n a F) := fun ha F hF => (AnalyticZeroFree.Cone.convex_measure_eq_lem_2708 S ha).coreArithmeticDef_824 F hF
  have h_step_hyp_52422 : ConvexMeasureConeNs2 T (h T) := fun g hg => by rw [hh g T IsMvpolyPolyMatrixExistsPred32, hg]
  have h_step_hyp_60748 : ConvexMeasureConeNs2 T (0 : W.M.F) := fun g _ => convex_measure_eq_zero_lem_972 g
  have h_step_hyp_54930 : ConvexMeasureConeNs2 Δ (K • IsMvpolyPolyIdealEqZeroPred12 W Δ) := convex_measure_eq_lem_6974 (convex_measure_eq_lem_6708 hΔ.1) K
  have h_step_hyp_62216 : ConvexMeasureConeNs14 (K • IsMvpolyPolyIdealEqZeroPred12 W Δ) := (convex_measure_eq_lem_3042 hΔ.1).smul K
  have polynomial_rings_exists_lem_56 : ConvexMeasureConeNs2 Δ (AnalyticZeroFree.Cone.ideal_mem_of_mvpoly_poly_lem S n (fun α i μ => min (ξ₁ α i μ) (ξ₂ α i μ)) Δ ⊞₂ K • IsMvpolyPolyIdealEqZeroPred12 W Δ) :=
    convex_measure_prop_lem_714 (polynomial_rings_mem_lem_416 artin_galois_exists_of_submodule_matrix_lem hΔ) h_step_hyp_54930
  have h_eq_hyp_5582 := ConvexMeasureNs1586.convex_measure_prop_of_zmod_lem_296 S hW artin_galois_exists_of_submodule_matrix_lem K hΔ
  have IsSumEqPred54 := ConvexMeasureGeometryNs.convex_measure_prop_of_measurable_zmod_lem_4 S hW h₁ h₂ hK₁ hK₂ hc mvpoly_poly_ideal_exists_lem_42 h_step_hyp_8128 u1
  have h_le_hyp_6934 := ConvexMeasureGeometryNs.convex_measure_prop_of_measurable_zmod_lem_4 S hW h₁ h₂ hK₁ hK₂ hc mvpoly_poly_ideal_exists_lem_42 h_step_hyp_8128 core_arithmetic_eq_lem_20322
  beta_reduce at h_le_hyp_6934
  set IsGaloisExistsPred2 := K • IsMvpolyPolyIdealEqZeroPred12 W Δ with h_le_hyp_5402
  set z := AnalyticZeroFree.Cone.ideal_mem_of_mvpoly_poly_lem S n (fun α i μ => min (ξ₁ α i μ) (ξ₂ α i μ)) Δ ⊞₂ IsGaloisExistsPred2 with hz
  set P₁ := AnalyticZeroFree.Cone.ideal_mem_of_mvpoly_poly_lem S n ξ₁ with hP₁
  set P₂ := AnalyticZeroFree.Cone.ideal_mem_of_mvpoly_poly_lem S n ξ₂ with hP₂
  set Pm := AnalyticZeroFree.Cone.ideal_mem_of_mvpoly_poly_lem S n fun α i μ => max (ξ₁ α i μ) (ξ₂ α i μ) with h_step_hyp_1450
  set U : towerBound → σ → ZMod (p ^ n) := fun ω => E ω + T ω with hU
  set V : towerBound → σ → ZMod (p ^ n) := fun ω => E ω + T ω - Δ ω with hV
  set E' : towerBound → σ → ZMod (p ^ n) := fun ω => E ω - Δ ω with h_exp_le_hyp_114
  have h_step_hyp_46408 : ConvexMeasureConeNs2 (mvpoly_poly_eq_lem_28 E T) (Pm U) := artin_galois_prop_lem_2486 (polynomial_rings_mem_lem_416 hmax artinGaloisDef_738) (convex_measure_eq_lem_3750 fun a b => a + b)
  have h_step_hyp_19184 : ConvexMeasureConeNs2 (mvpoly_poly_eq_lem_28 E T) (Pm E) := artin_galois_prop_lem_2486 (polynomial_rings_mem_lem_416 hmax submoduleDef_44) (CombinatoricsGraphNs104.convex_measure_eq_lem_7102 E T)
  have h_step_hyp_36542 : ConvexMeasureConeNs2 (mvpoly_poly_eq_lem_28 E T) (h T) := artin_galois_prop_lem_2486 h_step_hyp_52422 (CombinatoricsGraphNs104.inj_eq_lem_156 E T)
  have h_norm_lt_hyp_34 := convex_measure_eq_lem_3186 h_step_hyp_49594 h_eq_hyp_5582 polynomial_rings_exists_lem_56 (convex_measure_prop_lem_714 h_step_hyp_46408 h_step_hyp_36542) (convex_measure_prop_lem_714 h_step_hyp_19184 h_step_hyp_36542)
  have h_eq_hyp_7362 := convex_measure_eq_lem_3186 h_step_hyp_49594 h_eq_hyp_5582 polynomial_rings_exists_lem_56 h_step_hyp_46408 h_step_hyp_36542
  have matrixLinearDef_1502 := convex_measure_eq_lem_3186 h_step_hyp_49594 h_eq_hyp_5582 polynomial_rings_exists_lem_56 h_step_hyp_19184 h_step_hyp_36542
  have core_arithmetic_le_lem_4728 : Indep E Δ := (convex_measure_iff_lem_102.1 u1).2.2
  have core_arithmetic_le_lem_2850 : Indep U Δ := (convex_measure_iff_lem_102.1 core_arithmetic_eq_lem_20322).2.2
  have core_arithmetic_le_lem_5848 : Indep (mvpoly_poly_eq_lem_28 E Δ) T := (convex_measure_iff_lem_102.1 h_eq_hyp_2792).2.2
  have core_arithmetic_le_lem_5370 : Indep (mvpoly_poly_eq_lem_28 U Δ) T := (convex_measure_iff_lem_102.1 h_le_hyp_13770).2.2
  have core_arithmetic_le_lem_5186 : Indep E E' := (convex_measure_iff_lem_102.1 h_step_hyp_22606).2.2
  have core_arithmetic_le_lem_2266 : Indep U V := (convex_measure_iff_lem_102.1 h_le_hyp_15110).2.2
  have polynomial_rings_eq_lem_1896 : IsConvexMeasureEqPred184 V (mvpoly_poly_eq_lem_28 U Δ) := convex_measure_eq_lem_3750 fun u d => u - d
  have h_step_hyp_28000 : IsConvexMeasureEqPred184 E' (mvpoly_poly_eq_lem_28 E Δ) := convex_measure_eq_lem_3750 fun u d => u - d
  have h_step_hyp_29608 : ConvexMeasureConeNs2 (mvpoly_poly_eq_lem_28 U Δ) (P₁ U ⊞₂ P₂ V) :=
    convex_measure_prop_lem_714 (artin_galois_prop_lem_2486 (polynomial_rings_mem_lem_416 h₁ artinGaloisDef_738) (CombinatoricsGraphNs104.convex_measure_eq_lem_7102 U Δ)) (artin_galois_prop_lem_2486 (polynomial_rings_mem_lem_416 h₂ h_step_hyp_23610) polynomial_rings_eq_lem_1896)
  have matrixMatrixDef_222 : ConvexMeasureConeNs2 (mvpoly_poly_eq_lem_28 E Δ) (P₁ E ⊞₂ P₂ E') :=
    convex_measure_prop_lem_714 (artin_galois_prop_lem_2486 (polynomial_rings_mem_lem_416 h₁ submoduleDef_44) (CombinatoricsGraphNs104.convex_measure_eq_lem_7102 E Δ)) (artin_galois_prop_lem_2486 (polynomial_rings_mem_lem_416 h₂ h_step_hyp_9118) h_step_hyp_28000)
  have h_step_hyp_58142 : ConvexMeasureConeNs14 (P₁ U ⊞₂ P₂ V) := (convex_measure_eq_lem_350 core_arithmetic_le_lem_2266 (prop_fld_1120 h₁ artinGaloisDef_738) (polynomial_rings_mem_lem_416 h₁ artinGaloisDef_738) (polynomial_rings_mem_lem_416 h₂ h_step_hyp_23610)).2 (prop_fld_1120 h₂ h_step_hyp_23610)
  have h_step_hyp_57966 : ConvexMeasureConeNs14 (P₁ E ⊞₂ P₂ E') := (convex_measure_eq_lem_350 core_arithmetic_le_lem_5186 (prop_fld_1120 h₁ submoduleDef_44) (polynomial_rings_mem_lem_416 h₁ submoduleDef_44) (polynomial_rings_mem_lem_416 h₂ h_step_hyp_9118)).2 (prop_fld_1120 h₂ h_step_hyp_9118)
  have h_step_hyp_40700 : ConvexMeasureConeNs14 ((P₁ U ⊞₂ P₂ V) ⊞₂ IsGaloisExistsPred2) := by
    rw [h_le_hyp_6934]; exact (convex_measure_eq_lem_350 core_arithmetic_le_lem_2850 (prop_fld_1120 hmax artinGaloisDef_738) (polynomial_rings_mem_lem_416 hmax artinGaloisDef_738) polynomial_rings_exists_lem_56).2 h_eq_hyp_5582
  have h_step_hyp_22310 : ConvexMeasureConeNs14 ((P₁ E ⊞₂ P₂ E') ⊞₂ IsGaloisExistsPred2) := by
    rw [IsSumEqPred54]; exact (convex_measure_eq_lem_350 core_arithmetic_le_lem_4728 (prop_fld_1120 hmax submoduleDef_44) (polynomial_rings_mem_lem_416 hmax submoduleDef_44) polynomial_rings_exists_lem_56).2 h_eq_hyp_5582
  have h_eq_hyp_5410 := (convex_measure_eq_lem_7626 core_arithmetic_le_lem_5370 h_step_hyp_58142 h_step_hyp_62216 h_step_hyp_40700 h_step_hyp_29608 (artin_galois_prop_lem_2486 h_step_hyp_54930 (CombinatoricsGraphNs104.inj_eq_lem_156 U Δ)) h_step_hyp_52422 h_step_hyp_60748).2.2
  have h_eq_hyp_2942 := (convex_measure_eq_lem_7626 core_arithmetic_le_lem_5848 h_step_hyp_57966 h_step_hyp_62216 h_step_hyp_22310 matrixMatrixDef_222 (artin_galois_prop_lem_2486 h_step_hyp_54930 (CombinatoricsGraphNs104.inj_eq_lem_156 E Δ)) h_step_hyp_52422 h_step_hyp_60748).2.2
  simp only [convex_measure_eq_lem_2852] at h_eq_hyp_5410 h_eq_hyp_2942
  have core_arithmetic_le_lem_3792 : Indep V (mvpoly_poly_eq_lem_28 E T) := (convex_measure_iff_lem_102.1 u4).2.2
  have h_step_hyp_47422 : ConvexMeasureConeNs2 (mvpoly_poly_eq_lem_28 E T) (P₁ U) := artin_galois_prop_lem_2486 (polynomial_rings_mem_lem_416 h₁ artinGaloisDef_738) (convex_measure_eq_lem_3750 fun a b => a + b)
  have h_step_hyp_12222 : ConvexMeasureConeNs2 (mvpoly_poly_eq_lem_28 E T) (P₁ E) := artin_galois_prop_lem_2486 (polynomial_rings_mem_lem_416 h₁ submoduleDef_44) (CombinatoricsGraphNs104.convex_measure_eq_lem_7102 E T)
  have h_eq_hyp_6268 := convex_measure_eq_lem_3186 core_arithmetic_le_lem_3792 (prop_fld_1120 h₂ h_step_hyp_23610) (polynomial_rings_mem_lem_416 h₂ h_step_hyp_23610) h_step_hyp_47422 h_step_hyp_36542
  have h_eq_hyp_9440 := convex_measure_eq_lem_3186 core_arithmetic_le_lem_3792 (prop_fld_1120 h₂ h_step_hyp_23610) (polynomial_rings_mem_lem_416 h₂ h_step_hyp_23610) h_step_hyp_12222 h_step_hyp_36542
  have combinatorics_graph_eq_lem_3330 := convex_measure_eq_lem_3186 core_arithmetic_le_lem_3792 (prop_fld_1120 h₂ h_step_hyp_23610) (polynomial_rings_mem_lem_416 h₂ h_step_hyp_23610) (convex_measure_prop_lem_714 h_step_hyp_47422 h_step_hyp_36542) (convex_measure_prop_lem_714 h_step_hyp_12222 h_step_hyp_36542)
  have h_step_hyp_29104 : dist ((P₁ U ⊞₂ P₂ V) ⊞₂ h T) ((P₁ E ⊞₂ P₂ V) ⊞₂ h T) ≤ δ₁ := by
    rw [convex_measure_eq_lem_5090 (P₁ U), convex_measure_eq_lem_5090 (P₁ E), ← h_eq_hyp_6268.2, ← h_eq_hyp_9440.2, combinatorics_graph_eq_lem_3330.1]
    exact hl₁ E T h_le_hyp_7238
  have core_arithmetic_le_lem_5312 : Indep E (mvpoly_poly_eq_lem_28 E' T) := (convex_measure_iff_lem_102.1 h_lt_hyp_1872).2.2
  have h_step_hyp_15312 : IsConvexMeasureEqPred184 V (mvpoly_poly_eq_lem_28 E' T) := by
    intro ω ω' hw
    simp only [mvpoly_poly_eq_lem_28, Prod.mk.injEq, h_exp_le_hyp_114] at hw
    simp only [hV]
    calc E ω + T ω - Δ ω = (E ω - Δ ω) + T ω := by abel
      _ = (E ω' - Δ ω') + T ω' := by rw [hw.1, hw.2]
      _ = E ω' + T ω' - Δ ω' := by abel
  have h_step_hyp_7426 : ConvexMeasureConeNs2 (mvpoly_poly_eq_lem_28 E' T) (P₂ V) := artin_galois_prop_lem_2486 (polynomial_rings_mem_lem_416 h₂ h_step_hyp_23610) h_step_hyp_15312
  have h_step_hyp_22500 : ConvexMeasureConeNs2 (mvpoly_poly_eq_lem_28 E' T) (P₂ E') := artin_galois_prop_lem_2486 (polynomial_rings_mem_lem_416 h₂ h_step_hyp_9118) (CombinatoricsGraphNs104.convex_measure_eq_lem_7102 E' T)
  have h_step_hyp_50938 : ConvexMeasureConeNs2 (mvpoly_poly_eq_lem_28 E' T) (h T) := artin_galois_prop_lem_2486 h_step_hyp_52422 (CombinatoricsGraphNs104.inj_eq_lem_156 E' T)
  have h_eq_hyp_2840 := convex_measure_eq_lem_3186 core_arithmetic_le_lem_5312 (prop_fld_1120 h₁ submoduleDef_44) (polynomial_rings_mem_lem_416 h₁ submoduleDef_44) h_step_hyp_7426 h_step_hyp_50938
  have h_eq_hyp_5098 := convex_measure_eq_lem_3186 core_arithmetic_le_lem_5312 (prop_fld_1120 h₁ submoduleDef_44) (polynomial_rings_mem_lem_416 h₁ submoduleDef_44) h_step_hyp_22500 h_step_hyp_50938
  have matrix_linear_eq_lem_8308 := convex_measure_eq_lem_3186 core_arithmetic_le_lem_5312 (prop_fld_1120 h₁ submoduleDef_44) (polynomial_rings_mem_lem_416 h₁ submoduleDef_44) (convex_measure_prop_lem_714 h_step_hyp_7426 h_step_hyp_50938) (convex_measure_prop_lem_714 h_step_hyp_22500 h_step_hyp_50938)
  have h_step_hyp_54404 : dist ((P₁ E ⊞₂ P₂ V) ⊞₂ h T) ((P₁ E ⊞₂ P₂ E') ⊞₂ h T) ≤ δ₂ := by
    rw [← h_eq_hyp_2840.2, ← h_eq_hyp_5098.2, matrix_linear_eq_lem_8308.1]
    have h5 := hl₂ E' T wittMvpolyPolyDef_84
    have h_step_hyp_38376 : (fun ω => E' ω + T ω) = V := by
      funext ω; simp only [hV, h_exp_le_hyp_114]; abel
    rw [h_step_hyp_38376] at h5
    exact h5
  calc dist (Pm U ⊞₂ h T) (Pm E ⊞₂ h T)
      = dist (z ⊞₂ (Pm U ⊞₂ h T)) (z ⊞₂ (Pm E ⊞₂ h T)) := h_norm_lt_hyp_34.1.symm
    _ = dist (((P₁ U ⊞₂ P₂ V) ⊞₂ h T) ⊞₂ IsGaloisExistsPred2) (((P₁ E ⊞₂ P₂ E') ⊞₂ h T) ⊞₂ IsGaloisExistsPred2) := by
        rw [h_eq_hyp_7362.2, matrixLinearDef_1502.2, convex_measure_eq_lem_5090 z (Pm U), convex_measure_eq_lem_5090 z (Pm E), ← h_le_hyp_6934, ← IsSumEqPred54, h_eq_hyp_5410, h_eq_hyp_2942]
    _ ≤ dist ((P₁ U ⊞₂ P₂ V) ⊞₂ h T) ((P₁ E ⊞₂ P₂ E') ⊞₂ h T) + dist IsGaloisExistsPred2 IsGaloisExistsPred2 :=
        CoreArithmeticNs3666.CoreArithmeticNs2318.convex_measure_eq_lem_7224 _ _ _ _
    _ = dist ((P₁ U ⊞₂ P₂ V) ⊞₂ h T) ((P₁ E ⊞₂ P₂ E') ⊞₂ h T) := by rw [dist_self, add_zero]
    _ ≤ dist ((P₁ U ⊞₂ P₂ V) ⊞₂ h T) ((P₁ E ⊞₂ P₂ V) ⊞₂ h T) +
          dist ((P₁ E ⊞₂ P₂ V) ⊞₂ h T) ((P₁ E ⊞₂ P₂ E') ⊞₂ h T) := dist_triangle _ _ _
    _ ≤ δ₁ + δ₂ := add_le_add h_step_hyp_29104 h_step_hyp_54404

end ArtinDedekindLSeries.IsSaturated
