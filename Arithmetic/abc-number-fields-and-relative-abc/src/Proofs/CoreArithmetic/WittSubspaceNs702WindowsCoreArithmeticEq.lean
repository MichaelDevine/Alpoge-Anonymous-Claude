import Proofs.WittSubspace.WittSubspaceNs702MatrixEqZeroPart2
import Proofs.WittSubspace.WittSubspaceNs702BlocksWittCoeffAbs
import Proofs.WittSubspace.CoreArithmeticNs2430MatrixMatrix110Part2
import Proofs.WittSubspace.CoreArithmeticNs2430WittSubspaceMatrixPart3
import Proofs.WittSubspace.WittSubspaceNs1046WittSubspace170Part2
import Proofs.WittSubspace.AllDegreesFormAbstractWittSubspace1002Part2
import Proofs.CoreArithmetic.MatrixLinearNs1650PrimeSum208
import Proofs.CoreArithmetic.CoreArithmeticNs2200CoreArithmeticEq

namespace Arithmetic2.AllDegreesForm.WittSubspaceNs702
open Arithmetic2.AllDegreesForm

theorem core_arithmetic_eq_lem_6810 : IsWittSubspaceExistsPred42 :=
  core_arithmetic_prop_lem_3020 witt_subspace_eq_lem_2060 witt_subspace_eq_zero_lem_48 witt_subspace_eq_lem_940 core_arithmetic_eq_lem_16632
      core_arithmetic_eq_lem_17938
    combinatorics_graph_eq_lem_1328

end Arithmetic2.AllDegreesForm.WittSubspaceNs702

namespace Arithmetic2.AllDegreesForm

theorem core_arithmetic_eq_lem_16872 : IsWittSubspaceEqPred612 :=
  WittSubspaceNs702.CoreArithmeticNs2430.sum_zmod_le_lem_6 WittSubspaceNs702.CoreArithmeticNs2430.witt_subspace_eq_lem_2534 WittSubspaceNs702.CoreArithmeticNs2430.core_arithmetic_eq_lem_4684
      WittSubspaceNs702.CoreArithmeticNs2430.core_arithmetic_le_lem_2648
    WittSubspaceNs702.CoreArithmeticNs2430.inj_eq_lem_124 WittSubspaceNs702.CoreArithmeticNs2430.inj_zmod_eq_lem_6

end Arithmetic2.AllDegreesForm

section

open Filter
noncomputable section
namespace Arithmetic2.AllDegreesForm
open PlacedTensorLiouville PlacedTensorLiouville.Heights CoreArithmeticNs3666 PlacedTensorLiouville.MatrixLinearNs1650
open PlacedTensorLiouville.MatrixLinearNs370 (AlgClosureLoc6 primeZmodDef_40 Core)

namespace CoreArithmeticNs1094
variable {p : ℕ} [Fact p.Prime] {W : primeZmodDef_40 p} (c : Core W) {n : ℕ}

theorem core_arithmetic_eq_lem_17418 : ConvexMeasureNs826.ConvexMeasureNs748 c.φ := c.matrixLinearDef_900

theorem core_arithmetic_eq_lem_18752 (N : ConvexMeasureCellNs8 c.W'.M) (D : ℕ) (t : (AlgClosureLoc6 p)ˣ) (x : c.W'.M.F) :
    c.convexMeasureDef_4 (convexMeasureDef_274 (N.tor p D t) • x) = convexMeasureDef_274 ((N.map (core_arithmetic_eq_lem_17418 c)).tor p D t) • c.convexMeasureDef_4 x := by
  rw [← N.convex_measure_eq_lem_3018 (core_arithmetic_eq_lem_17418 c)]
  exact convex_measure_eq_lem_1438 (core_arithmetic_eq_lem_17418 c) _ x

theorem core_arithmetic_iff_lem_888 {x y : c.W'.M.F} {δ : ℝ} : MatrixLinearExpansionNs (c.convexMeasureDef_4 x) (c.convexMeasureDef_4 y) δ ↔ MatrixLinearExpansionNs x y δ :=
  convex_measure_iff_lem_46 (core_arithmetic_eq_lem_17418 c)

theorem zmod_eq_lem_134 (N : ConvexMeasureCellNs8 c.W'.M) {x : c.W'.M.F} (h : N.WittSubspacePointsNs4 x) :
    (N.map (core_arithmetic_eq_lem_17418 c)).WittSubspacePointsNs4 (c.convexMeasureDef_4 x) :=
  (MatrixLinearNs370.convex_measure_prop_lem_716 c.φ ((core_arithmetic_eq_lem_17418 c) Unit)).2 h

theorem core_arithmetic_eq_of_zmod_lem_234 {ζ : SchemesCurvesNs758 c.W' n} {ξ : MatrixZmodStruct10 c.W' n} {A : Type} [Fintype A]
    [DecidableEq A]
    {Z : A → towerBound → ZMod (p ^ n)} {l : A} {N : ConvexMeasureCellNs8 c.W'.M} (h : IsZmodPropPred24 ζ ξ Z l N) :
    IsZmodPropPred24 (zmodDef_350 c ζ) (fun Z w a => c.convexMeasureDef_4 (ξ Z w a)) Z l (N.map (core_arithmetic_eq_lem_17418 c)) := by
  refine ⟨fun a => zmod_eq_lem_134 c N (h.1 a), fun w a t hw => ?_⟩
  obtain ⟨C, hC⟩ := h.2 w a t hw
  refine ⟨C, hC.mono fun D hD => ?_⟩
  beta_reduce at hD ⊢
  rw [← core_arithmetic_eq_lem_18752]
  exact (core_arithmetic_iff_lem_888 c).2 hD

variable [NeZero p]

theorem core_arithmetic_eq_lem_21824 {ζ : SchemesCurvesNs758 c.W' n} {ξ : MatrixZmodStruct10 c.W' n} (h : MatrixSumZmodStruct4 ζ ξ) :
    MatrixSumZmodStruct4 (zmodDef_350 c ζ) fun Z w a => c.convexMeasureDef_4 (ξ Z w a) where
  base E a hE := congrArg c.convexMeasureDef_4 (h.base E a hE)
  pull Z L w a IsConvexMeasureExistsPred82 hL hw := congrArg c.convexMeasureDef_4 (h.pull Z L w a IsConvexMeasureExistsPred82 hL hw)
  zmod_eq_lem_226 Z w a g IsConvexMeasureExistsPred82 hw := (c.convex_measure_eq_lem_3386 g _).symm.trans (congrArg c.convexMeasureDef_4 (h.zmod_eq_lem_226 Z w a g IsConvexMeasureExistsPred82 hw))
  congr Z w w' a IsConvexMeasureExistsPred82 hw hd := congrArg c.convexMeasureDef_4 (h.congr Z w w' a IsConvexMeasureExistsPred82 hw hd)
  convexMeasureDef_208 Z l IsConvexMeasureExistsPred82 := by
    obtain ⟨_, hN⟩ := h.convexMeasureDef_208 Z l IsConvexMeasureExistsPred82
    exact ⟨_, core_arithmetic_eq_of_zmod_lem_234 c hN⟩
  core_arithmetic_eq_lem_5888 := by
    intro _ B _ _ _ _ Z Z' IsConvexMeasureExistsPred82 hZ'
    obtain ⟨V, hV, hV', tor⟩ := h.core_arithmetic_eq_lem_5888 (B := B) Z Z' IsConvexMeasureExistsPred82 hZ'
    refine ⟨V, hV, hV', fun b => ?_⟩
    obtain ⟨_, k, k'⟩ := tor b
    exact ⟨_, core_arithmetic_eq_of_zmod_lem_234 c k, core_arithmetic_eq_of_zmod_lem_234 c k'⟩
  wittSubspaceDef_454 E a α γ i χ ne hE hl := congrArg c.convexMeasureDef_4 (h.wittSubspaceDef_454 E a α γ i χ ne hE hl)

omit [NeZero p] in
theorem matrix_linear_eq_lem_10306 {Ω : ConvexMeasureNs826.{0} (AlgClosureLoc6 p)} {φ : Ω.toCoreArithmeticNs170.Hom c.W'.M.toCoreArithmeticNs170} (h : ConvexMeasureNs826.ConvexMeasureNs748 φ)
    (x : Ω.F) :
    ConvexMeasureNs826.matrix_linear_prop_lem_2170 (c.φ.comp φ) (h.comp (core_arithmetic_eq_lem_17418 c) Unit) x = c.convexMeasureDef_4 (ConvexMeasureNs826.matrix_linear_prop_lem_2170 φ (h Unit) x) :=
        FilteredRingGrading.ext rfl

def zmodDef_322 {ζ : SchemesCurvesNs758 c.W' n} {κ : ℝ} {σ : Type} {j : σ → ℕ} {E : σ × Bool → towerBound → ZMod (p ^ n)}
    (b : CoreArithmeticNs168 ζ κ j E) : CoreArithmeticNs168 (zmodDef_350 c ζ) κ j E where
  Ω := b.Ω
  X := b.X
  φ β := c.φ.comp (b.φ β)
  matrixLinearDef_900 β := (b.matrixLinearDef_900 β).comp (core_arithmetic_eq_lem_17418 c)
  matrix_linear_eq_zero_lem_1342 β β' N N' ne hN hN' := by
    rw [matrix_linear_eq_lem_10306 c (b.matrixLinearDef_900 β), matrix_linear_eq_lem_10306 c (b.matrixLinearDef_900 β'), (c.convex_measure_eq_lem_6734 _ _).1,
        b.matrix_linear_eq_zero_lem_1342 β β' N N' ne hN hN']
  zmod_le_fld_2 β y i hi := by rw [matrix_linear_eq_lem_10306 c (b.matrixLinearDef_900 β), b.zmod_le_fld_2 β y i hi]; rfl
  abelianHeightsDef_790 β i hi := by rw [matrix_linear_eq_lem_10306 c (b.matrixLinearDef_900 β), b.abelianHeightsDef_790 β i hi]; rfl

theorem core_arithmetic_eq_lem_19944 {ζ : SchemesCurvesNs758 c.W' n} {ξ : MatrixZmodStruct10 c.W' n} {κ : ℝ}
    (h : WittZmodStruct ζ ξ κ) :
    WittZmodStruct (zmodDef_350 c ζ) (fun Z w a => c.convexMeasureDef_4 (ξ Z w a)) κ := by
  intro σ _ _ j hj E hE
  obtain ⟨b, hb⟩ := h j hj E hE
  refine ⟨zmodDef_322 c b, fun β z => ?_⟩
  obtain ⟨C, hC⟩ := hb β z
  refine ⟨C, hC.mono fun D hD x hx => ?_⟩
  have key := (convex_measure_iff_lem_46 (core_arithmetic_eq_lem_17418 c)).2 (hD x hx)
  rw [convex_measure_eq_lem_1438 (core_arithmetic_eq_lem_17418 c), witt_subspace_eq_of_witt_lem_50 _ _ (core_arithmetic_eq_lem_17418 c)] at key
  exact key

end CoreArithmeticNs1094

theorem core_arithmetic_eq_lem_3744 : CoreArithmeticNs1094 := fun _ _ _ _ c _ _ _ _ =>
  ⟨CoreArithmeticNs1094.core_arithmetic_eq_lem_21824 c, CoreArithmeticNs1094.core_arithmetic_eq_lem_19944 c⟩

end Arithmetic2.AllDegreesForm

end

end

section

open Filter
open scoped NNReal BigOperators
noncomputable section
namespace Arithmetic2.AllDegreesForm
open PlacedTensorLiouville PlacedTensorLiouville.MatrixLinearNs1650 CoreArithmeticNs3666 MatrixLinearNs370

private def tower {p : ℕ} [Fact p.Prime] [NeZero p] {W : primeZmodDef_40 p} [W.IsDense] {D : ConvexMeasureNs90 W}
    {n : ℕ} {η l : ℝ}
    (T : CoreArithmeticNs106 D n η l) (h : MatrixLinearNs370.ConvexMeasureNs1122 p η l) : TowerConstants W n l η where
  G := T.G
  q := T.q
  f := T.f
  convex_measure_eq_zero_lem_32 E _ := T.convex_measure_eq_zero_lem_32 E
  convex_measure_le_lem_3974 := T.convex_measure_le_lem_3974
  prop_fld_906 j hj := T.convex_measure_prop_lem_922 j j le_rfl hj
  prop_fld_650 j hj E hE := by simpa using T.convex_measure_eq_of_zmod_lem_152 j hj (-1) E hE
  zmod_le_fld j hj E E' _ _ := T.zmod_le_fld j hj E E'
  convex_measure_prop_lem_922 := T.convex_measure_eq_lem_6666
  prop_fld_1926 j hj E hE := ⟨(T.convex_measure_eq_lem_2468 j hj E hE).2, CoreArithmeticNs2200.abs_eq_of_zmod_lem_2 T (by linarith [h.val_fld_5902]) hj hE⟩
  convex_measure_prop_lem_406 j hj α hα := by
    simpa only [CoreArithmeticNs2200.core_arithmetic_eq_of_zmod_lem_158 _ _ hα.1] using (T.convex_measure_prop_lem_406 j hj _ (Real.toNNReal_le_one.2 hα.2)).1
  zmod_eq_lem_122 j hj α hα := by
    simpa only [CoreArithmeticNs2200.core_arithmetic_eq_of_zmod_lem_158 _ _ hα.1] using (T.convex_measure_prop_lem_406 j hj _ (Real.toNNReal_le_one.2 hα.2)).2.1
  core_arithmetic_le_of_zmod_lem_14 _ hj _ hα _ hE := CoreArithmeticNs2200.core_arithmetic_le_of_zmod_lem_14 T hj h hα hE
  prop_fld_360 := T.prop_fld_360
  core_arithmetic_eq_lem_5852 := T.core_arithmetic_eq_lem_5852
  prop_fld_494 := T.prop_fld_494
  convex_measure_eq_lem_4822 := T.convex_measure_eq_lem_4822
  val_le_lem_24 := T.zmod_eq_lem_384
  log_lt_fld := T.log_lt_fld
  prop_fld_890 j hj E₁ E₂ hE := (T.convex_measure_prop_lem_1822 j hj 1 le_rfl E₁ E₂ hE).2.2.2
  prop_fld_334 j hj _ _ _ _ hE hs := CoreArithmeticNs2200.CombinatoricsGraphNs282.combinatorics_graph_eq_of_zmod_lem_118 (y := ConvexMeasureNs1340.mul (PolynomialRingsNs1156 η l) (T.G j))
      (T.prop_fld_2078 j hj) hE hs
  core_arithmetic_prop_lem_3838 _ hj _ hr _ _ hE := CoreArithmeticNs2200.core_arithmetic_prop_lem_3838 T hj hE h.val_fld_5902 hr
  prop_fld_464 j hj ρ hρ E hE := ⟨(T.convex_measure_le_lem_3728 j hj ρ hρ).1.coreArithmeticDef_824 E hE,
      (T.convex_measure_le_lem_3728 j hj ρ hρ).2 E hE⟩
  prop_fld_1330 j hj ϱ h_lt_hyp_82 E E' hE := by
    have line : MatrixLinearNs370.mvpolyPolyDef_42 E E' p = fun ω => E ω + p * E' ω := funext fun ω => by
      rw [MatrixLinearNs370.mvpolyPolyDef_42, Int.cast_natCast]
    exact line ▸ T.zmod_le_fld_4 j hj _ ϱ (Real.toNNReal_le_iff_le_coe.2 h_lt_hyp_82) E E' hE
  core_arithmetic_prop_of_exp_lem_12 _ hj _ _ s _ _ _ hk hc hα hα₁ hE := CoreArithmeticNs2200.core_arithmetic_prop_of_exp_lem_12 T hj hE hk hc h hα hα₁ s
  core_arithmetic_le_lem_6334 _ hj _ _ s _ _ hk hc hE := CoreArithmeticNs2200.core_arithmetic_le_lem_6334 T hj hE hk hc s

section Windows
variable {p : ℕ} [Fact p.Prime] [NeZero p] {W : primeZmodDef_40 p} {n : ℕ} {η : ℝ} {Λ : Finset ℝ}

private def prodDef_102 (η : ℝ) (Λ : Finset ℝ) : Set ℝ := ⋃ l ∈ Λ, coreArithmeticDef_804 η l

private theorem prime_mem_lem_34 : IsOpen (prodDef_102 η Λ) := isOpen_biUnion fun _ _ => isOpen_Ioo

omit [Fact p.Prime] [NeZero p] in
private theorem prime_lt_lem_16 (hI : ∀ l ∈ Λ, coreArithmeticDef_804 η l ⊆ matrix_linear_eq_lem_80 p) : prodDef_102 η Λ ⊆ matrix_linear_eq_lem_80 p :=
  Set.iUnion₂_subset hI

omit [Fact p.Prime] [NeZero p] in
private theorem core_arithmetic_lt_lem_386 (h : CoreArithmeticNs2898.CoreArithmeticNs3062 p η Λ) (coeff_ne_zero_of_val_lem : Λ.Nonempty) : 0 < sumDef_208 η Λ := by
  refine Finset.sum_pos (fun l hl => ?_) coeff_ne_zero_of_val_lem
  obtain ⟨-, val_fld_3528, val_fld_1200, sqrtNormIntegralDef, -⟩ := h.par l hl
  have convex_measure_le_lem_4258 : 0 < lo η l := mul_pos (by linarith) (by linarith)
  have val_fld_2630 : lo η l < polynomial_rings_prop_lem_12 η l := by rw [lo, polynomial_rings_prop_lem_12]; nlinarith
  nlinarith

omit [NeZero p] in
private theorem core_arithmetic_prop_lem_294 (h : CoreArithmeticNs2898.CoreArithmeticNs3062 p η Λ) (coeff_ne_zero_of_val_lem : Λ.Nonempty)
    (hI : ∀ l ∈ Λ, coreArithmeticDef_804 η l ⊆ matrix_linear_eq_lem_80 p) {lam : ℝ≥0}
    (hl : ∀ l ∈ Λ, polynomial_rings_prop_lem_12 η l ≤ lam) : ConvexMeasureSitesNs2 p (artinGaloisDef_1432 (prodDef_102 η Λ)) lam where
  pf := convex_measure_eq_of_measurable_lem_10 prime_mem_lem_34.measurableSet (prime_lt_lem_16 hI)
  le μ := by
    refine Set.indicator_apply_le' (fun hμ => ?_) fun _ => zero_le
    obtain ⟨l, h_step_hyp_22598, hμ⟩ := Set.mem_iUnion₂.1 hμ
    exact Real.toNNReal_le_iff_le_coe.2 (hμ.2.le.trans (hl l h_step_hyp_22598))
  pos := (card_sum_le_lem_60 h hl).1 ▸ core_arithmetic_lt_lem_386 h coeff_ne_zero_of_val_lem

omit [NeZero p] in
private theorem core_arithmetic_eq_lem_9642 (h : CoreArithmeticNs2898.CoreArithmeticNs3062 p η Λ) {lam : ℝ} (hl : ∀ l ∈ Λ, polynomial_rings_prop_lem_12 η l ≤ lam) :
    primeIntegralPrimeDef p (artinGaloisDef_1432 (prodDef_102 η Λ)) (artinGaloisDef_1432 (prodDef_102 η Λ)) = sumDef_208 η Λ ∧ primeIntegralPrimeDef_2 p (artinGaloisDef_1432 (prodDef_102 η Λ)) = primeSumDef η Λ :=
  ⟨(card_sum_le_lem_60 h hl).1, (card_sum_le_lem_60 h hl).2.1⟩

open Classical in
private theorem core_arithmetic_prop_of_zmod_lem_18 [W.IsDense] {D : ConvexMeasureNs90 W} (S : WittSubspaceNs1120 D) (h : CoreArithmeticNs2898.CoreArithmeticNs3062 p η Λ)
    (L : ∀ l : Λ, WittSubspaceNs138 D η l) (𝒥 : ConvexMeasureNs280 W n η Λ) (e : ∀ (l : Λ) (j : Fin n) E, MatrixLinearNs1134 E →
      𝒥.comb (fun _ : Unit => E) (fun q => if q.2 = (l, j) then 1 else 0) =
          ((L l).G (j + 1)).up n E)
    (hI : ∀ l ∈ Λ, coreArithmeticDef_804 η l ⊆ matrix_linear_eq_lem_80 p) {lam : ℝ≥0} (ok : ConvexMeasureSitesNs2 p (artinGaloisDef_1432 (prodDef_102 η Λ)) lam)
    (hl : ∀ l ∈ Λ, polynomial_rings_prop_lem_12 η l ≤ lam)
    {σ : Type} [Fintype σ] [DecidableEq σ] (E : σ → towerBound → ZMod (p ^ n)) (a : σ × Fin n → ℝ≥0)
    (hE : MatrixLinearNs1134 (fun ω α => E α ω)) :
    dist (S.polynomial_rings_mem_lem_2 (artinGaloisDef_1432 (prodDef_102 η Λ)) n E a) (Heights.absDef_114 𝒥 E a) ^ 2 ≤
      n * (∑ q, (a q : ℝ)) ^ 2 * ((η * lam) ^ 2 * (Λ.card * absDef_16 η)) := by
  obtain ⟨-, -, sum_ne_zero_of_abs_lem⟩ := card_sum_le_lem_60 h hl
  have link : ∀ (l : Λ) (j : Fin n) E, MatrixLinearNs1134 E → 𝒥.comb (fun _ : Unit => E)
      (fun q => if q.2 = (l, j) then 1 else 0) = S.G (convexMeasureDef_566 η l) n (j + 1) E := fun l j E hE => by
    rw [e l j E hE]
    exact (S.link η l (h.par l l.2) (hI l l.2) (L l) _ _ (ConvexMeasureNs1282.convex_measure_le_lem_882 j.2 hE)).symm
  have steps : CombinatoricsGraphNs812 p (∑ l ∈ Λ, (lo η l).toNNReal • convexMeasureDef_566 η l) :=
      CombinatoricsGraphNs812.core_arithmetic_prop_lem_8 fun l hl => (measurable_subset_lem (hI l hl)).smul _
  rw [S.sum_mem_lem_604 hI 𝒥 link hE a]
  exact (S.sum_le_lem_552 ok.pf steps hE a).trans (mul_le_mul_of_nonneg_left sum_ne_zero_of_abs_lem (by positivity))

end Windows

open Classical in
theorem core_arithmetic_exists_lem_1224 : IsWittSubspaceEqPred1142 := by
  intro sc p _ _ W n η Λ hn h0 h4 hl hd hp
  obtain ⟨m, rfl⟩ : ∃ m, n = m + 1 := ⟨n - 1, by omega⟩
  obtain ⟨c⟩ := convex_measure_eq_lem_3720 (zmod_ne_zero_of_prime_lem_22 p) W
  obtain ⟨D⟩ := convex_measure_eq_lem_3700 (W := c.W')
  obtain ⟨S⟩ := core_arithmetic_eq_lem_5154 D hp
  have h : ∀ l ∈ Λ, MatrixLinearNs370.ConvexMeasureNs1122 p η l := fun l h => ⟨hp, h0, h4, (hl l h).1, (hl l h).2⟩
  have L : ∀ l : Λ, WittSubspaceNs138 D η l := fun l => (tensor_liouville_exists_lem_56 (h l l.2)).some
  choose T hT using fun l : Λ => core_arithmetic_eq_lem_8228 (h l l.2) (L l) (m + 1)
  obtain ⟨𝒥, hK, e⟩ := convex_measure_eq_lem_2860 h hd T hp ⟨h0, h4⟩
  obtain ⟨h_step_hyp_55064, hK', e'⟩ := c.zmod_eq_lem_188 𝒥 hK
  have hw : CoreArithmeticNs2898.CoreArithmeticNs3062 p η Λ := ⟨h, hd⟩
  refine ⟨h_step_hyp_55064, ⟨hK', fun coeff_ne_zero_of_val_lem hI lam val_fld_4140 => ?_⟩, fun l =>
      ⟨⟨c.W', c.φ, c.matrixLinearDef_900 Unit, c.g, c.F, tower (T l) (h l l.2)⟩,
    ⟨D, L l, hT l⟩, fun j E hE => (e' _ _).trans (congrArg c.convexMeasureDef_4 (e l j E hE))⟩⟩
  have ok := core_arithmetic_prop_lem_294 hw coeff_ne_zero_of_val_lem hI val_fld_4140
  obtain ⟨ξ, hξ⟩ := sc p W c D S (prodDef_102 η Λ) lam m prime_mem_lem_34 (prime_lt_lem_16 hI) ok
  obtain ⟨ackermannBound, IsPrimeSumMemPred⟩ := core_arithmetic_eq_lem_9642 hw val_fld_4140
  have zeta := S.convex_measure_prop_lem_1608 (n := m + 1) ok.pf ok.le
  rw [ackermannBound, IsPrimeSumMemPred] at zeta
  rw [ackermannBound] at hξ
  refine ⟨zmodDef_350 c (S.polynomial_rings_mem_lem_2 (artinGaloisDef_1432 (prodDef_102 η Λ)) (m + 1)), ξ, matrix_linear_prop_lem_278 c zeta, hξ, fun E a hE => ?_⟩
  have absDef_114 : Heights.absDef_114 h_step_hyp_55064 E a = c.convexMeasureDef_4 (Heights.absDef_114 𝒥 E a) := e' _ _
  rw [absDef_114]
  exact (congrArg (· ^ 2) (c.convex_measure_eq_lem_1636.dist_eq _ _)).trans_le
    (core_arithmetic_prop_of_zmod_lem_18 S hw L 𝒥 (fun l j E hE => by rw [e l j E hE, hT]) hI ok val_fld_4140 E a hE)

end Arithmetic2.AllDegreesForm

end

end
