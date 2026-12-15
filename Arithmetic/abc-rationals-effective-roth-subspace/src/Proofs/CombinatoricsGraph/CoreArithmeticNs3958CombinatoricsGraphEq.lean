import Proofs.CombinatoricsGraph.CoreArithmeticNs3958CombinatoricsGraphLe
import Proofs.ConvexMeasure.CoreArithmeticNs3958PointsConvexMeasureZmod
import Proofs.ConvexMeasure.CoreArithmeticNs1618LatticeConvexMeasureLe
import Proofs.ConvexMeasure.PlacedTensorLiouvilleConvexMeasureMemPart2
import Proofs.CombinatoricsGraph.ExplicitBoundsPrimeLePred32
import Proofs.CoreArithmetic.ExplicitBoundsCoreArithmeticLePart2
import Proofs.ConvexMeasure.ExplicitBoundsConvexMeasureStruct84

open scoped NNReal BigOperators

noncomputable section

namespace ExplicitBounds.CoreArithmeticNs3958

open PlacedTensorLiouville PlacedTensorLiouville.Heights CoreArithmeticNs3666

def IsCombinatoricsGraphEqPred36 : Prop :=
  ∀ {A : MatrixLinearNs110} (d : ConvexMeasureNs62 A) (y : A.M.F) (R : ℕ) (g : SchemesCurvesNs400), A.ConvexMeasureReductionNs2 y → ConvexMeasureNs2026.ConvexMeasureNs836 y R →
    A.ConvexMeasureReductionNs2 (g • y) ∧ ConvexMeasureNs2026.ConvexMeasureNs836 (g • y) R ∧ d.D (g • y) = d.D y

theorem combinatorics_graph_eq_lem_1474 : IsCombinatoricsGraphEqPred36 := fun d _ _ g hF hI =>
  ⟨hF.matrix_linear_eq_lem_120 g, CoreArithmeticNs1618.convex_measure_le_lem_210 hI g, d.convex_measure_eq_lem_2552 g hF⟩

def IsCombinatoricsGraphLePred20 : Prop :=
  ∀ {A : MatrixLinearNs110} (d : ConvexMeasureNs62 A) (y : A.M.F) (R k : ℕ), A.ConvexMeasureReductionNs2 y → ConvexMeasureNs2026.ConvexMeasureNs836 y R →
    A.ConvexMeasureReductionNs2 ((k : ℝ≥0) • y) ∧ ConvexMeasureNs2026.ConvexMeasureNs836 ((k : ℝ≥0) • y) (k * R) ∧ d.D ((k : ℝ≥0) • y) ≤ k * d.D y

theorem combinatorics_graph_eq_lem_3328 : IsCombinatoricsGraphLePred20 := by
  intro A d y R k hF hI
  refine ⟨hF.smul _, hI.smul k, le_of_eq ?_⟩
  have h := d.convex_measure_eq_lem_1554 (k : ℝ≥0) 0 y
  rw [FilteredRingGrading.convex_measure_eq_lem_2798] at h
  rw [h, NNReal.coe_natCast]

def IsCombinatoricsGraphExistsPred24 : Prop :=
  ∀ {A : MatrixLinearNs110} {d : ConvexMeasureNs62 A} {n : ℕ} (S : CoreArithmeticNs1672 d n) {σ : Type} [Fintype σ] [DecidableEq σ]
      (Z : σ → convexMeasureDef_228) (z : σ → ℝ) (π p : ℝ) (α : σ) (j : Fin n) (ξ : ℝ≥0),
    z α ∈ S.sizes → NormAbsStruct (Z α) (z α) π → S.val_fld_6478 + π + p ≤ 1 / 2 →
    ∃ y, A.ConvexMeasureReductionNs2 y ∧ ConvexMeasureNs2026.ConvexMeasureNs836 y (⌈(ξ : ℝ) * S.zmodDef_356⌉₊ + 1) ∧
      d.D y ≤ ξ * ((1 + S.coreArithmeticDef_1112) * ((j : ℕ) + 1) * S.κ * z α + S.coreArithmeticDef_672) ∧
      ∀ P ∈ S.IsDisjointAbsPrimeEventuallyPred, ∀ E, ConvexMeasureNs634 ((P : ℕ) ^ n) Z E p →
        dist (A.primeDef_126 P y) (S.IsAbsExistsPred204 P E (Pi.single (α, j) ξ)) ≤ ξ * (S.coreArithmeticDef_864 + S.primeDef_160
            (S.val_fld_6478 + π + p)) + 2

theorem combinatorics_graph_eq_lem_3630 : IsCombinatoricsGraphExistsPred24 := by
  intro A d n S σ _ _ Z z π p α j ξ hz IsConvexMeasureExistsPred82 hp
  obtain ⟨g, hg⟩ := convex_measure_eq_lem_4868 (Z α) (z α) π IsConvexMeasureExistsPred82 (S.prop_fld_598 _ hz)
  obtain ⟨fL, lL, matrixLinearDef_724, hL⟩ := S.lift_spec (z α) hz j
  obtain ⟨y, polynomial_rings_eq_lem_7266, matrix_exists_lem_224, ny, ly⟩ := CoreArithmeticNs1618.artin_galois_ne_zero_lem_280 d (fL.matrix_linear_eq_lem_120 g) ξ
  refine ⟨y, polynomial_rings_eq_lem_7266, ly _ (CoreArithmeticNs1618.convex_measure_le_lem_210 lL g), ?_, fun P hP E hE => ?_⟩
  · rw [d.convex_measure_eq_lem_2552 g fL] at matrix_exists_lem_224
    exact matrix_exists_lem_224.trans (mul_le_mul_of_nonneg_left matrixLinearDef_724 ξ.coe_nonneg)
  have hζ := S.prop_fld_56 P hP
  obtain ⟨E₀, h_step_hyp_40588, h_step_hyp_60358⟩ := hL P hP
  have loc : Loc (MatrixLinearNs370.expDef (z α) 0) := ⟨_, MatrixLinearNs370.convex_measure_eventually_lem_32 (z α) 0⟩
  have hoff : IsConvexMeasureExistsPred96 (convexMeasureDef_894 g
      fun _ : Unit => MatrixLinearNs370.expDef (z α) 0) (fun _ : Unit => Z α) π := by
    simpa [IsConvexMeasureExistsPred96, convexMeasureDef_894] using hg
  have h_step_hyp_23638 := convex_measure_eq_lem_6560 _ _ _ _ _ _ (zmod_exists_lem_62 _ _ _ _ h_step_hyp_40588 (fun _ => loc) g) hoff
  have sum_ne_zero_of_abs_lem := convex_measure_le_lem_2702 S (fun _ : Unit => Z α) P (fun u => convex_measure_eq_lem_1760 g (E₀ u))
    (E ∘ TensorLiouvilleNs26.only α) (S.val_fld_6478 + π) p (Pi.single ((), j) 1) hP h_step_hyp_23638
    (zmod_eq_lem_460 _ _ _ _ hE (TensorLiouvilleNs26.only α)) (by linarith)
  have hs : (∑ x, ((Pi.single ((), j) (1 : ℝ≥0) : Unit × Fin n → ℝ≥0) x : ℝ)) = 1 := by
    rw [← NNReal.coe_sum]; simp
  rw [hs, one_mul, ← hζ.zmod_eq_lem_226 E₀ _ g h_step_hyp_40588.1] at sum_ne_zero_of_abs_lem
  have supp_deg_mem_lem : S.IsAbsExistsPred204 P E (Pi.single (α, j) ξ) = ξ • S.IsAbsExistsPred204 P E (Pi.single (α, j) 1) := by
    rw [← hζ.smul E ξ _ hE.1, ← Pi.single_smul, smul_eq_mul, mul_one]
  have h_step_hyp_26672 : A.primeDef_126 P (ξ • A.toConvexMeasureNs210.matrix_linear_eq_lem_120 g (S.lift (z α) j)) =
      ξ • (A.res P).matrix_linear_eq_lem_120 g (A.primeDef_126 P (S.lift (z α) j)) := by
    rw [MatrixLinearNs110.convex_measure_eq_lem_6320, MatrixLinearNs110.convex_measure_eq_lem_7158]
  have h_eq_hyp_7540 : dist (A.primeDef_126 P y) (A.primeDef_126 P (ξ • A.toConvexMeasureNs210.matrix_linear_eq_lem_120 g (S.lift (z α) j))) ≤ 2 :=
    ((MatrixLinearNs110.convex_measure_le_lem_2554 P).dist_le_mul _ _).trans (by simpa using ny)
  have hiso : dist ((A.res P).matrix_linear_eq_lem_120 g (A.primeDef_126 P (S.lift (z α) j))) (g • S.IsAbsExistsPred204 P E₀ (Pi.single ((), j)
      1))
      ≤ S.coreArithmeticDef_864 := by
    rwa [ConvexMeasureNs210.convex_measure_eq_lem_14, ((A.res P).convex_measure_eq_lem_2734 g).dist_eq]
  have h_abs_hyp_36 : dist ((A.res P).matrix_linear_eq_lem_120 g (A.primeDef_126 P (S.lift (z α) j))) (S.IsAbsExistsPred204 P E (Pi.single (α, j) 1))
      ≤ S.coreArithmeticDef_864 + S.primeDef_160 (S.val_fld_6478 + π + p) := by
    rw [TensorLiouvilleNs26.witt_subspace_eq_lem_1662 hζ hE.1 (α, j) 1]
    exact (dist_triangle _ _ _).trans (add_le_add hiso sum_ne_zero_of_abs_lem)
  calc dist (A.primeDef_126 P y) (S.IsAbsExistsPred204 P E (Pi.single (α, j) ξ))
      ≤ 2 + ξ * (S.coreArithmeticDef_864 + S.primeDef_160 (S.val_fld_6478 + π + p)) := by
        refine (dist_triangle _ (A.primeDef_126 P (ξ • A.toConvexMeasureNs210.matrix_linear_eq_lem_120 g (S.lift (z α) j))) _).trans
          (add_le_add h_eq_hyp_7540 ?_)
        rw [h_step_hyp_26672, supp_deg_mem_lem, CoreArithmeticNs3666.convex_measure_eq_zero_lem]
        exact mul_le_mul_of_nonneg_left h_abs_hyp_36 ξ.coe_nonneg
    _ = ξ * (S.coreArithmeticDef_864 + S.primeDef_160 (S.val_fld_6478 + π + p)) + 2 := add_comm _ _

def IsCardExistsPred18 : Prop :=
  ∀ {A : MatrixLinearNs110} {d : ConvexMeasureNs62 A} {n : ℕ} (S : CoreArithmeticNs1672 d n) {σ : Type} [Fintype σ] [DecidableEq σ]
      (Z : σ → convexMeasureDef_228) (z : σ → ℝ) (π p : ℝ) (a : σ × Fin n → ℝ≥0) (r : ℕ),
    (∀ α, z α ∈ S.sizes ∧ NormAbsStruct (Z α) (z α) π) → (∀ x, ⌈(a x : ℝ) * S.zmodDef_356⌉₊ + 1 ≤ r) →
    Fintype.card (σ × Fin n) * r ≤ S.core_arithmetic_le_lem_1038 → S.val_fld_6478 + π + p ≤ 1 / 2 →
    ∃ y, A.ConvexMeasureReductionNs2 y ∧ ConvexMeasureNs2026.ConvexMeasureNs836 y (Fintype.card (σ × Fin n) * r) ∧
        d.D y ≤ cardSumDef_8 S z a ∧
      CoreArithmeticNs2784 S Z a y
          ((∑ x, (a x : ℝ)) * (S.coreArithmeticDef_864 + S.primeDef_160 (S.val_fld_6478 + π + p)) + Fintype.card (σ ×
              Fin n) *
              (2 + S.coreArithmeticDef_2036)) p
        (2 * cardSumDef_8 S z a / S.η)

theorem combinatorics_graph_eq_lem_2908 : IsCardExistsPred18 := by
  intro A d n S σ _ _ Z z π p a r IsConvexMeasureExistsPred82 hr hcard hπ
  choose y polynomial_rings_eq_lem_7266 ly CoreArithmeticNs834 ry using fun x : σ × Fin n =>
    combinatorics_graph_eq_lem_3630 S Z z π p x.1 x.2 (a x) (IsConvexMeasureExistsPred82 x.1).1 (IsConvexMeasureExistsPred82 x.1).2 hπ
  obtain ⟨Y, err, primeZmodDef_6, hY⟩ := CombinatoricsGraphNs786.card_exists_lem_64 d y S.finrank_lt_lem_104 (r := r) S.prop_fld_876 polynomial_rings_eq_lem_7266
    (fun x => (ly x).core_arithmetic_le_lem_78 (hr x)) Finset.univ (by rwa [Finset.card_univ])
  rw [Finset.card_univ] at primeZmodDef_6
  have hD : ∑ x, d.D (y x) + Fintype.card (σ × Fin n) * (2 * S.schemesCurvesDef_788 * (S.core_arithmetic_le_lem_1038 : ℝ) ^
      2) ≤
      cardSumDef_8 S z a := by
    have := Finset.sum_le_sum fun x (_ : x ∈ Finset.univ) => CoreArithmeticNs834 x
    rw [cardSumDef_8]
    linarith
  obtain ⟨B, hB, h_step_hyp_58940⟩ := combinatorics_graph_lt_lem_480 S err (cardSumDef_8 S z a) S.η
    hY.convex_measure_le_lem_1566 S.val_fld_6058 fun s => by
      have := hY.height s
      rw [Finset.card_univ] at this
      linarith [d.convex_measure_eq_zero_lem_348 hY.fin]
  refine ⟨Y, hY.fin, primeZmodDef_6, ?_, B, hB, fun P hP h_le_hyp_15198 E hE => ?_⟩
  · have h0 := hY.height ∅
    simp only [Finset.sum_empty, add_zero, Finset.card_univ] at h0
    linarith
  have hζ := S.prop_fld_56 P hP
  have prop_fld_972 : S.IsAbsExistsPred204 P E 0 = 0 := by
    simpa using hζ.smul E 0 0 hE.1
  have h_step_hyp_26672 := hY.red P (fun w => S.IsAbsExistsPred204 P E w) (fun x => Pi.single x (a x)) prop_fld_972
    fun u v => hζ.add E u v hE.1
  rw [Finset.univ_sum_single a, Finset.card_univ] at h_step_hyp_26672
  have h_abs_hyp_36 : ∑ x, dist (A.primeDef_126 P (y x)) (S.IsAbsExistsPred204 P E (Pi.single x (a x))) ≤
      (∑ x, (a x : ℝ)) * (S.coreArithmeticDef_864 + S.primeDef_160 (S.val_fld_6478 + π + p)) + Fintype.card (σ × Fin n)
          * 2 := by
    refine (Finset.sum_le_sum fun x _ => ry x P hP E hE).trans_eq ?_
    rw [Finset.sum_add_distrib, Finset.sum_mul, Finset.sum_const, Finset.card_univ, nsmul_eq_mul]
  have hsq : √(8 * (S.core_arithmetic_le_lem_1038 : ℝ) * err P) ≤ S.coreArithmeticDef_2036 :=
    Real.sqrt_le_sqrt (mul_le_mul_of_nonneg_left (h_step_hyp_58940 P hP h_le_hyp_15198) (by positivity))
  calc dist (A.primeDef_126 P Y) (S.IsAbsExistsPred204 P E a) ≤ _ := h_step_hyp_26672
    _ ≤ _ := add_le_add h_abs_hyp_36 (mul_le_mul_of_nonneg_left hsq (Nat.cast_nonneg _))
    _ = _ := by ring

end ExplicitBounds.CoreArithmeticNs3958
