module

public import Proofs.ArtinGalois.SchemesCurvesNs564Prod2
public import Proofs.ConvexMeasure.QuantitativeLogExpGalois
public import Proofs.CombinatoricsGraph.ArtinGaloisNs2494SumMem1948
public import Proofs.CombinatoricsGraph.CombinatoricsGraphVarNsVarConvexMeasureExistsPart2
public import Proofs.ConvexMeasure.MatrixLinearNs370FramesSurjectivePart2
public import Proofs.ConvexMeasure.MatrixLinearNs370IntegrableIntegralEqPart2
public import Proofs.ConvexMeasure.MatrixLinearNs370DiscrMeasurableEqPart2
public import Proofs.ConvexMeasure.MatrixLinearNs370ConvexMeasureExistsPart16
public import Proofs.ConvexMeasure.ConvexMeasureNs320ConvexMeasureEqPart2

@[expose] public section

noncomputable section
open MeasureTheory
open scoped BigOperators NumberField NNReal
namespace ArtinDedekindLSeries.SchemesCurvesNs564.ArtinGaloisNs2494
open PlacedTensorLiouville PlacedTensorLiouville.MatrixLinearNs370 CoreArithmeticNs3666 CoreArithmeticNs176 AnalyticZeroFree AnalyticZeroFree.Field

variable {L : Type} [Field L] [NumberField L] [IsGalois ℚ L]

instance h_step_hyp_59654 (E : SchemesCurvesNs564 L) : Fact E.P.Prime := ⟨(E.p.1.P).prop⟩

theorem artin_galois_eq_lem_5446 (E : SchemesCurvesNs564 L) {j r q : ℕ} (h : j ≤ r) (X : towerBound → convexMeasureDef_696 E.w.D q) (ω : towerBound) (c : E.w.D) :
    E.tensor_liouville_le_lem_2 j X ω c = zmodZmodDef E.P j (E.tensor_liouville_le_lem_2 r X ω c) := by
  have : NeZero (E.P ^ r) := ⟨pow_ne_zero _ (Fact.out : E.P.Prime).ne_zero⟩
  simp only [SchemesCurvesNs564.tensor_liouville_le_lem_2, AnalyticZeroFree.Field.zmodDef_370, zmodZmodDef]
  rw [ZMod.natCast_val, ZMod.cast_intCast (pow_dvd_pow _ h)]

def IsArtinGaloisLePred82 (E : SchemesCurvesNs564 L) {r : ℕ} (j : ℕ) (V : towerBound → convexMeasureDef_696 E.w.D (E.P ^ r)) : towerBound → convexMeasureDef_696 E.w.D (E.P ^ j) :=
  fun ω c => zmodZmodDef E.P j (V ω c)

theorem artin_galois_eq_lem_3510 (E : SchemesCurvesNs564 L) {j r q : ℕ} (h : j ≤ r) (X : towerBound → convexMeasureDef_696 E.w.D q) :
    E.tensor_liouville_le_lem_2 j X = IsArtinGaloisLePred82 E j (E.tensor_liouville_le_lem_2 r X) :=
  funext fun ω => funext fun c => artin_galois_eq_lem_5446 E h X ω c

theorem artin_galois_iff_lem_364 (E : SchemesCurvesNs564 L) {j r : ℕ} (h : j ≤ r) (V : towerBound → convexMeasureDef_696 E.w.D (E.P ^ r)) (ω ω' : towerBound) :
    IsArtinGaloisLePred82 E j V ω = IsArtinGaloisLePred82 E j V ω' ↔ ∀ c, ∀ l < j, zmodZmodDef_58 E.P l (V ω c) = zmodZmodDef_58 E.P l (V ω' c) := by
  rw [funext_iff]
  exact forall_congr' fun c => CombinatoricsGraphVarNs.combinatorics_graph_iff_of_zmod_lem_6 h

def zmodDef_346 (E : SchemesCurvesNs564 L) {r : ℕ} (V : towerBound → convexMeasureDef_696 E.w.D (E.P ^ r)) : Fin r × E.w.D → towerBound → ZMod E.P :=
  fun a ω => zmodZmodDef_58 E.P (a.1 : ℕ) (V ω a.2)

theorem artin_galois_eq_lem_2742 (E : SchemesCurvesNs564 L) {r : ℕ} {V : towerBound → convexMeasureDef_696 E.w.D (E.P ^ r)} (hU : MatrixLinearNs1134 V) :
    MatrixLinearNs1134 fun ω a => zmodDef_346 E V a ω := by
  let f : convexMeasureDef_696 E.w.D (E.P ^ r) → (Fin r × E.w.D → ZMod E.P) := fun v a => zmodZmodDef_58 E.P (a.1 : ℕ) (v a.2)
  have hf : Function.Bijective f := by
    rw [Fintype.bijective_iff_injective_and_card]
    refine ⟨fun v v' core_arithmetic_eq_lem_15176 => funext fun c => CombinatoricsGraphVarNs.zmod_iff_lem_80 fun i hi => ?_, ?_⟩
    · exact congrFun core_arithmetic_eq_lem_15176 (⟨i, hi⟩, c)
    · simp only [Fintype.card_fun, ZMod.card, Fintype.card_prod, Fintype.card_fin, AnalyticZeroFree.Field.convexMeasureDef_696]
      rw [← pow_mul]
  exact CombinatoricsGraphVarNs.convex_measure_prop_of_bij_lem_18 hU hf

theorem log_card_le_lem_70 (E : SchemesCurvesNs564 L) {j : ℕ} {Z : towerBound → convexMeasureDef_696 E.w.D (E.P ^ j)} (h : Loc Z) :
    H Z ≤ (j : ℝ) * (Fintype.card E.w.D * Real.log (E.P : ℝ)) := by
  refine (PlacedTensorLiouville.Heights.ConvexMeasureNs320.log_card_le_lem_28 h).trans (le_of_eq ?_)
  simp only [AnalyticZeroFree.Field.convexMeasureDef_696, Fintype.card_fun, ZMod.card]
  push_cast
  rw [Real.log_pow, Real.log_pow]
  ring

def IsArtinGaloisLtPred30 (E : SchemesCurvesNs564 L) (r j : ℕ) : Finset (Fin r × E.w.D) :=
  Finset.univ.filter fun a => (a.1 : ℕ) < j + 1

def artinGaloisDef_504 (E : SchemesCurvesNs564 L) {r : ℕ} (σ : ℕ → ℝ) (V : towerBound → convexMeasureDef_696 E.w.D (E.P ^ r)) : E.w.W.M.F :=
  core_arithmetic_prop_lem_1546 (Finset.range r) fun j => (σ j - σ (j + 1)).toNNReal • IsMvpolyPolyIdealEqZeroPred12 E.w.W (IsArtinGaloisLePred82 E (j + 1) V)

theorem artin_galois_eq_lem_7416 (E : SchemesCurvesNs564 L) (σ : ℕ → ℝ) {r q : ℕ} (X : towerBound → convexMeasureDef_696 E.w.D q) :
    E.prodDef_2 σ r X = artinGaloisDef_504 E σ (E.tensor_liouville_le_lem_2 r X) := by
  unfold SchemesCurvesNs564.prodDef_2 artinGaloisDef_504
  refine CombinatoricsGraphVarNs.convex_measure_eq_lem_5068 fun j hj => ?_
  rw [artin_galois_eq_lem_3510 E (Nat.succ_le_of_lt (Finset.mem_range.1 hj)) X]

theorem log_card_sum_le_lem_4 (E : SchemesCurvesNs564 L) {r : ℕ} (σ : ℕ → ℝ) {V : towerBound → convexMeasureDef_696 E.w.D (E.P ^ r)}
    (hσ : Antitone σ) (h0 : ∀ j, r ≤ j → σ j = 0) (hU : MatrixLinearNs1134 V) :
    norm_integral_eq_of_measurable_lem (artinGaloisDef_504 E σ V) ^ 2 ≤
      Fintype.card E.w.D * Real.log (E.P : ℝ) * ∑ j ∈ Finset.range r, σ j ^ 2 := by
  have : E.w.W.IsDense := AnalyticZeroFree.Field.Ext.artin_galois_eq_lem_1964 E.w.toExt
  have sumDef_588 := artin_galois_eq_lem_2742 E hU
  obtain ⟨h_step_hyp_40784, hI⟩ := convex_measure_iff_lem_316.1 sumDef_588
  have hx : ∀ a, ConvexMeasureConeNs14 (IsMvpolyPolyIdealEqZeroPred12 E.w.W (zmodDef_346 E V a)) ∧ ConvexMeasureConeNs2 (zmodDef_346 E V a) (IsMvpolyPolyIdealEqZeroPred12 E.w.W (zmodDef_346 E V a)) :=
    fun a => ⟨convex_measure_eq_lem_3042 (h_step_hyp_40784 a).1, convex_measure_eq_lem_6708 (h_step_hyp_40784 a).1⟩
  obtain ⟨𝒦, h_step_hyp_13302, hmem, -⟩ := convex_measure_mem_lem_294 hI hx
  have hF : ∀ j < r, IsMvpolyPolyIdealEqZeroPred12 E.w.W (IsArtinGaloisLePred82 E (j + 1) V) = core_arithmetic_prop_lem_1546 (IsArtinGaloisLtPred30 E r j) fun a => IsMvpolyPolyIdealEqZeroPred12 E.w.W (zmodDef_346 E V a) := by
    intro j hj
    refine convex_measure_eq_lem_6542 sumDef_588 _ fun ω ω' => ?_
    rw [artin_galois_iff_lem_364 E (Nat.succ_le_of_lt hj) V ω ω']
    simp only [IsArtinGaloisLtPred30, Finset.mem_filter, Finset.mem_univ, true_and, zmodDef_346]
    constructor
    · intro h a ha
      exact h a.2 a.1 ha
    · intro h c l hl
      exact h (⟨l, by omega⟩, c) hl
  have hK : ∀ j ∈ Finset.range r, IsMvpolyPolyIdealEqZeroPred12 E.w.W (IsArtinGaloisLePred82 E (j + 1) V) ∈ 𝒦 := by
    intro j hj
    rw [hF j (Finset.mem_range.1 hj)]
    exact (CombinatoricsGraphVarNs.abs_mem_lem_326 h_step_hyp_13302).core_arithmetic_prop_lem_1546 fun a _ => hmem a
  have hloc : ∀ j, Loc (IsArtinGaloisLePred82 E j V) := fun j => Loc.comp hU.1 (fun v c => zmodZmodDef E.P j (v c))
  have h_eq_hyp_9734 : ∀ a b, a ≤ b → b < r → IsConvexMeasureEqPred184 (IsArtinGaloisLePred82 E (a + 1) V) (IsArtinGaloisLePred82 E (b + 1) V) := by
    intro a b hab hb ω ω' hω
    have e := (artin_galois_iff_lem_364 E (by omega : b + 1 ≤ r) V ω ω').1 hω
    exact (artin_galois_iff_lem_364 E (by omega : a + 1 ≤ r) V ω ω').2 fun c l hl => e c l (by omega)
  have hip : ∀ a ∈ Finset.range r, ∀ b ∈ Finset.range r,
      tensorLiouvilleDef_126 (IsMvpolyPolyIdealEqZeroPred12 E.w.W (IsArtinGaloisLePred82 E (a + 1) V)) (IsMvpolyPolyIdealEqZeroPred12 E.w.W (IsArtinGaloisLePred82 E (b + 1) V)) ≤
        ((min a b + 1 : ℕ) : ℝ) * (Fintype.card E.w.D * Real.log (E.P : ℝ)) := by
    intro a ha b hb
    rw [Finset.mem_range] at ha hb
    rcases le_total a b with hab | hab
    · rw [convex_measure_eq_lem_500, convex_measure_eq_lem_470 (hloc (b + 1)) (h_eq_hyp_9734 a b hab hb), min_eq_left hab]
      exact log_card_le_lem_70 E (hloc _)
    · rw [convex_measure_eq_lem_470 (hloc (a + 1)) (h_eq_hyp_9734 b a hab ha), min_eq_right hab]
      exact log_card_le_lem_70 E (hloc _)
  unfold artinGaloisDef_504
  rw [sum_mem_lem_928 h_step_hyp_13302 _ _ _ hK]
  have hΔ : ∀ a, (((σ a - σ (a + 1)).toNNReal : ℝ≥0) : ℝ) = σ a - σ (a + 1) :=
    fun a => Real.coe_toNNReal _ (sub_nonneg.2 (hσ (Nat.le_succ a)))
  calc ∑ a ∈ Finset.range r, ∑ b ∈ Finset.range r,
        (((σ a - σ (a + 1)).toNNReal : ℝ≥0) : ℝ) * (((σ b - σ (b + 1)).toNNReal : ℝ≥0) : ℝ) *
          tensorLiouvilleDef_126 (IsMvpolyPolyIdealEqZeroPred12 E.w.W (IsArtinGaloisLePred82 E (a + 1) V)) (IsMvpolyPolyIdealEqZeroPred12 E.w.W (IsArtinGaloisLePred82 E (b + 1) V))
      ≤ ∑ a ∈ Finset.range r, ∑ b ∈ Finset.range r,
          (σ a - σ (a + 1)) * (σ b - σ (b + 1)) * ((min a b + 1 : ℕ) : ℝ) *
            (Fintype.card E.w.D * Real.log (E.P : ℝ)) := by
        refine Finset.sum_le_sum fun a ha => Finset.sum_le_sum fun b hb => ?_
        rw [hΔ, hΔ, mul_assoc _ _ (Fintype.card E.w.D * Real.log (E.P : ℝ))]
        exact mul_le_mul_of_nonneg_left (hip a ha b hb)
          (mul_nonneg (sub_nonneg.2 (hσ (Nat.le_succ a))) (sub_nonneg.2 (hσ (Nat.le_succ b))))
    _ = Fintype.card E.w.D * Real.log (E.P : ℝ) * ∑ j ∈ Finset.range r, σ j ^ 2 := by
        rw [← sum_mem_lem_2054 σ r h0, Finset.mul_sum]
        refine Finset.sum_congr rfl fun a _ => ?_
        rw [Finset.mul_sum]
        refine Finset.sum_congr rfl fun b _ => ?_
        ring

end ArtinDedekindLSeries.SchemesCurvesNs564.ArtinGaloisNs2494

end
