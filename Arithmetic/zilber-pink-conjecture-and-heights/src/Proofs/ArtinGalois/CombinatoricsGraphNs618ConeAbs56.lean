module
public import Proofs.ArtinGalois.CombinatoricsGraphNs618CoreArithmeticNs3832
public import Proofs.ArtinGalois.CombinatoricsGraphNs618CoreArithmeticEqPart3
public import Proofs.ArtinGalois.CombinatoricsGraphNs618ArtinGaloisEqPart26
public import Proofs.ArtinGalois.CombinatoricsGraphNs618ArtinGaloisEqPart65
import Proofs.CombinatoricsGraph.CombinatoricsGraphVarNsConeAbsMem326Part2
public import Proofs.CoreArithmetic.CombinatoricsGraphNs618VarsConvexMeasureEq
public import Proofs.CoreArithmetic.CombinatoricsGraphNs618CoreArithmeticLePart10
public import Proofs.ConvexMeasure.CombinatoricsGraphNs618BoxConvexMeasureLe
public import Proofs.ConvexMeasure.ConvexMeasureNs878ConeAbelianHeightsMem
public import Proofs.ConvexMeasure.IndepFramesSurjective
public import Proofs.ConvexMeasure.MatrixLinearNs370IntegrableIntegralEqPart2
public import Proofs.ConvexMeasure.MatrixLinearNs370DisjointEq52
public import Proofs.ConvexMeasure.MatrixLinearNs370ConvexMeasureIffPart4

namespace PlacedTensorLiouville.CombinatoricsGraphNs618
end PlacedTensorLiouville.CombinatoricsGraphNs618
open PlacedTensorLiouville.CombinatoricsGraphNs618

@[expose] public section

noncomputable section
open scoped NNReal
namespace AnalyticZeroFree.Field.Quantitative
open PlacedTensorLiouville CoreArithmeticNs3666 PlacedTensorLiouville.MatrixLinearNs370 AnalyticZeroFree.Field

variable {L : Type} [Field L] [NumberField L] [IsGalois ℚ L]

section Cone
variable {h : ConvexMeasureReductionNs L}

theorem abs_prop_lem_56 {Γ : Type} (Z : towerBound → Γ) : ConvexMeasureConeNs22 {y : h.W.M.F | ConvexMeasureConeNs14 y ∧ MatrixLinearNs370.ConvexMeasureConeNs2 Z y}  where
  zero := ⟨CombinatoricsGraphVarNs.combinatorics_graph_eq_lem_170, (closed_abs_eq_lem_2 Z).1.zero⟩
  smul a x hx := ⟨h.convex_measure_prop_lem_88.2.2 a x hx.1, (closed_abs_eq_lem_2 Z).1.smul a x hx.2⟩
  box x hx y hy := ⟨h.convex_measure_prop_lem_88.2.1 x y hx.1 hy.1, (closed_abs_eq_lem_2 Z).1.box x hx.2 y hy.2⟩

theorem abs_mem_lem_248 {Γ Δ : Type} {T : towerBound → Γ} {Z : towerBound → Δ} (hT : Loc T) (IsConvexMeasureExistsPred82 : IsConvexMeasureEqPred184 Z T) (c : ℝ≥0) :
    c • IsMvpolyPolyIdealEqZeroPred12 h.W Z ∈ {y : h.W.M.F | ConvexMeasureConeNs14 y ∧ MatrixLinearNs370.ConvexMeasureConeNs2 T y} :=
  (abs_prop_lem_56 (h := h) T).smul c _ ⟨convex_measure_eq_lem_3042 (hT.convex_measure_eq_lem_7476 IsConvexMeasureExistsPred82), (convex_measure_eq_lem_6708 (hT.convex_measure_eq_lem_7476 IsConvexMeasureExistsPred82)).mono IsConvexMeasureExistsPred82⟩

variable {σ : Type} [Fintype σ] [DecidableEq σ] {Γ : σ → Type} {T : ∀ α, towerBound → Γ α} {Θ : Type} {G : towerBound → Θ}

theorem artin_galois_eq_of_abs_lem_10 (hT : CombinatoricsGraphNs454 T) (h_step_hyp_47444 : Indep (fun ω α => T α ω) G) {x : σ → h.W.M.F}
    (hx : ∀ β, x β ∈ {y : h.W.M.F | ConvexMeasureConeNs14 y ∧ MatrixLinearNs370.ConvexMeasureConeNs2 (T β) y}) {r : h.W.M.F} (hr : MatrixLinearNs370.ConvexMeasureConeNs2 G r)
    (α : σ) {v u : h.W.M.F} (core_arithmetic_eq_lem_15176 : v ∈ {y : h.W.M.F | ConvexMeasureConeNs14 y ∧ MatrixLinearNs370.ConvexMeasureConeNs2 (T α) y})
    (hu : u ∈ {y : h.W.M.F | ConvexMeasureConeNs14 y ∧ MatrixLinearNs370.ConvexMeasureConeNs2 (T α) y}) :
    (core_arithmetic_prop_lem_1546 Finset.univ (Function.update x α v) ⊞₂ r) ⊞₂ u =
      core_arithmetic_prop_lem_1546 Finset.univ (Function.update x α (v ⊞₂ u)) ⊞₂ r := by
  haveI := h.artin_galois_eq_lem_1964
  set x₁ := Function.update x α v
  have hK : ∀ β, ConvexMeasureConeNs22 {y : h.W.M.F | ConvexMeasureConeNs14 y ∧ MatrixLinearNs370.ConvexMeasureConeNs2 (T β) y} := fun β => abs_prop_lem_56 (T β)
  have hN : ∀ β, ∀ z ∈ {y : h.W.M.F | ConvexMeasureConeNs14 y ∧ MatrixLinearNs370.ConvexMeasureConeNs2 (T β) y}, ConvexMeasureConeNs14 z ∧ MatrixLinearNs370.ConvexMeasureConeNs2 (T β) z :=
    fun β z hz => hz
  have hx₁ : ∀ β, x₁ β ∈ {y : h.W.M.F | ConvexMeasureConeNs14 y ∧ MatrixLinearNs370.ConvexMeasureConeNs2 (T β) y} := by
    intro β
    by_cases hb : β = α
    · subst hb; simpa [x₁] using core_arithmetic_eq_lem_15176
    · simpa [x₁, Function.update_of_ne hb] using hx β
  set x₂ : σ → h.W.M.F := fun β => if β = α then u else 0
  have hx₂ : ∀ β, x₂ β ∈ {y : h.W.M.F | ConvexMeasureConeNs14 y ∧ MatrixLinearNs370.ConvexMeasureConeNs2 (T β) y} := by
    intro β
    by_cases hb : β = α
    · subst hb; simpa [x₂] using hu
    · simpa [x₂, hb] using (hK β).zero
  have e₄ := (sum_eq_lem_2354 hT h_step_hyp_47444 hK hN hx₁ hx₂ hr hr).2.2.2
  have hs : core_arithmetic_prop_lem_1546 Finset.univ x₂ = u := by
    rw [ConvexMeasureNs878.convex_measure_eq_lem_1656 (Finset.mem_univ α) fun i _ hi => by simp [x₂, hi]]
    simp [x₂]
  have polynomial_rings_mem_of_card_lem : ∀ β (z : h.W.M.F), MatrixLinearNs370.ConvexMeasureConeNs2 (T β) z → MatrixLinearNs370.ConvexMeasureConeNs2 (fun ω α => T α ω) z :=
    fun β z hz => hz.mono fun ω ω' e => congrFun e β
  have hb : core_arithmetic_prop_lem_1546 Finset.univ x₁ ∈ {y : h.W.M.F | ConvexMeasureConeNs14 y ∧ MatrixLinearNs370.ConvexMeasureConeNs2 (fun ω α => T α ω) y} :=
    (abs_prop_lem_56 _).core_arithmetic_prop_lem_1546 fun β _ => ⟨(hx₁ β).1, polynomial_rings_mem_of_card_lem β _ (hx₁ β).2⟩
  have e₃ := (convex_measure_eq_lem_7626 h_step_hyp_47444 hb.1 hu.1 (h.convex_measure_prop_lem_88.2.1 _ _ hb.1 hu.1) hb.2 (polynomial_rings_mem_of_card_lem α u hu.2) hr
    (closed_abs_eq_lem_2 G).1.zero).2.2
  rw [convex_measure_eq_lem_2852, convex_measure_eq_lem_2852] at e₃
  rw [e₃]
  congr 1
  conv_lhs => rw [← hs]
  rw [e₄]
  congr 1
  funext β
  by_cases hb : β = α
  · subst hb; simp [x₁, x₂]
  · simp [x₁, x₂, hb, convex_measure_eq_lem_2852]

end Cone

section h_step_hyp_53812
variable {h : ConvexMeasureReductionNs L} {σ : Type} [Fintype σ] [DecidableEq σ] {Γ : σ → Type} {T : ∀ α, towerBound → Γ α} {Θ : Type}
  {G : towerBound → Θ}

theorem abs_ne_lem_12 {x : σ → h.W.M.F} (hx : ∀ β, x β ∈ {y : h.W.M.F | ConvexMeasureConeNs14 y ∧ MatrixLinearNs370.ConvexMeasureConeNs2 (T β) y}) {r : h.W.M.F}
    (hr : MatrixLinearNs370.ConvexMeasureConeNs2 G r) (hr0 : ConvexMeasureConeNs14 r) (α : σ) {h_step_hyp_3290 : Type} {V : towerBound → h_step_hyp_3290} {v : h.W.M.F} (abs_sum_le_lem_246 : ConvexMeasureConeNs14 v)
    (h_mem_hyp_68 : MatrixLinearNs370.ConvexMeasureConeNs2 V v) :
    core_arithmetic_prop_lem_1546 Finset.univ (Function.update x α v) ⊞₂ r ∈
      {y : h.W.M.F | ConvexMeasureConeNs14 y ∧ MatrixLinearNs370.ConvexMeasureConeNs2 (mvpoly_poly_eq_lem_28 V (mvpoly_poly_eq_lem_28 (fun ω (β : {β // β ≠ α}) => T β ω) G)) y} := by
  refine (abs_prop_lem_56 _).box _ ((abs_prop_lem_56 _).core_arithmetic_prop_lem_1546 fun β _ => ?_) _ ⟨hr0, hr.mono ?_⟩
  · by_cases hb : β = α
    · subst hb
      simpa using ⟨abs_sum_le_lem_246, h_mem_hyp_68.mono (CombinatoricsGraphNs104.convex_measure_eq_lem_7102 _ _)⟩
    · simp only [Function.update_of_ne hb]
      refine ⟨(hx β).1, (hx β).2.mono fun ω ω' e => ?_⟩
      simp only [mvpoly_poly_eq_lem_28, Prod.mk.injEq] at e
      exact congrFun e.2.1 ⟨β, hb⟩
  · intro ω ω' e
    simp only [mvpoly_poly_eq_lem_28, Prod.mk.injEq] at e
    exact e.2.2

theorem artin_galois_prop_of_abs_lem_2 (hI : IsArtinGaloisEqPred1330 h) (p : CoreArithmeticNs226 L) (hT : CombinatoricsGraphNs454 T) (h_step_hyp_47444 : Indep (fun ω α => T α ω) G)
    {x : σ → h.W.M.F} (hx : ∀ β, x β ∈ {y : h.W.M.F | ConvexMeasureConeNs14 y ∧ MatrixLinearNs370.ConvexMeasureConeNs2 (T β) y}) {r : h.W.M.F}
    (hr : MatrixLinearNs370.ConvexMeasureConeNs2 G r) (hr0 : ConvexMeasureConeNs14 r) {y : h.W.M.F} (hy : ConvexMeasureConeNs14 y) (α : σ) {h_step_hyp_3290 h_step_hyp_1672 : Type}
    {V : towerBound → h_step_hyp_3290} {Z : towerBound → h_step_hyp_1672} {v : h.W.M.F} (core_arithmetic_eq_lem_15176 : v ∈ {y : h.W.M.F | ConvexMeasureConeNs14 y ∧ MatrixLinearNs370.ConvexMeasureConeNs2 (T α) y})
    (h_mem_hyp_68 : MatrixLinearNs370.ConvexMeasureConeNs2 V v) (IsConvexMeasureExistsPred82 : Indep Z (mvpoly_poly_eq_lem_28 V (mvpoly_poly_eq_lem_28 (fun ω (β : {β // β ≠ α}) => T β ω) G)))
    (hZT : IsConvexMeasureEqPred184 Z (T α)) (c : ℝ≥0) :
    (h.norm_iff_lem p).b y ((h.norm_iff_lem p).nu_2 (core_arithmetic_prop_lem_1546 Finset.univ (Function.update x α v) ⊞₂ r)) +
        c * tensorLiouvilleDef_126 y (IsMvpolyPolyIdealEqZeroPred12 h.W Z) ≤
      (h.norm_iff_lem p).b y ((h.norm_iff_lem p).nu_2
        (core_arithmetic_prop_lem_1546 Finset.univ (Function.update x α (v ⊞₂ c • IsMvpolyPolyIdealEqZeroPred12 h.W Z)) ⊞₂ r)) := by
  rw [← artin_galois_eq_of_abs_lem_10 hT h_step_hyp_47444 hx hr α core_arithmetic_eq_lem_15176 (abs_mem_lem_248 (hT.1 α) hZT c)]
  have hP := abs_ne_lem_12 hx hr hr0 α core_arithmetic_eq_lem_15176.1 h_mem_hyp_68
  by_cases hc : c = 0
  · subst hc
    simp [convex_measure_eq_lem_2852]
  · have hc' : (0 : ℝ) < c := NNReal.coe_pos.2 (pos_iff_ne_zero.2 hc)
    have hp : ((ConvexMeasureNs406.F (Setoid.ker Z)).tensorLiouvilleDef_6 (c : ℝ)).CombinatoricsGraphNs34 := (convex_measure_eq_lem_3392 IsConvexMeasureExistsPred82.1).imp fun _ hq => hq.tensorLiouvilleDef_6 hc'
    have hF : h.W.F ((ConvexMeasureNs406.F (Setoid.ker Z)).tensorLiouvilleDef_6 (c : ℝ)) = c • IsMvpolyPolyIdealEqZeroPred12 h.W Z :=
      h.W.scale c _ hc (convex_measure_eq_lem_3392 IsConvexMeasureExistsPred82.1)
    have hu : MatrixLinearNs370.ConvexMeasureConeNs2 Z (h.W.F ((ConvexMeasureNs406.F (Setoid.ker Z)).tensorLiouvilleDef_6 (c : ℝ))) := by
      rw [hF]; exact (closed_abs_eq_lem_2 Z).1.smul c _ (convex_measure_eq_lem_6708 IsConvexMeasureExistsPred82.1)
    have hr' := core_arithmetic_le_of_prime_lem_84 hI p IsConvexMeasureExistsPred82 hp hu hP.2 hP.1.integrable_integral_eq_of_tendsto_lem hy.integrable_integral_eq_of_tendsto_lem
    rwa [hF, convex_measure_eq_lem_5064] at hr'

theorem artin_galois_eq_lem_8616 (hI : IsArtinGaloisEqPred1330 h) (p : CoreArithmeticNs226 L) {h_step_hyp_1638 : Type} {B : WittSubspaceNs122} {Y : towerBound → h_step_hyp_1638} (hB : B.Is Y) (c t : ℝ≥0) :
    dist ((h.norm_iff_lem p).nu_2 (t • c • B.mvpoly_poly_eq_lem_14 h.W)) ((h.norm_iff_lem p).nu_2 (t • c • B.top h.W)) =
      t * dist (c • B.mvpoly_poly_eq_lem_14 h.W) (c • B.top h.W) := by
  have hL : Loc Y := hB.core_arithmetic_eq_lem_236
  have hn : (ConvexMeasureNs406.move (↑B.g) (ConvexMeasureNs406.ArtinGaloisNs2422 ⊤ B.I)).CombinatoricsGraphNs34 :=
    ConvexMeasureNs406.CombinatoricsGraphNs34.move (⟨B.I, ConvexMeasureNs406.convex_measure_eq_lem_4354 le_top⟩ : (ConvexMeasureNs406.ArtinGaloisNs2422 ⊤ B.I).CombinatoricsGraphNs34) B.g.2
  have h_eq_hyp_4586 : B.mvpoly_poly_eq_lem_14 h.W = h.W.F (ConvexMeasureNs406.move (↑B.g) (ConvexMeasureNs406.ArtinGaloisNs2422 ⊤ B.I)) :=
    convex_measure_eq_lem_3964 B.g ⟨B.I, ConvexMeasureNs406.convex_measure_eq_lem_4354 le_top⟩
  have h_step_hyp_52172 : B.top h.W = h.W.F (ConvexMeasureNs406.F (Setoid.ker Y)) := hB.top
  rw [smul_smul, smul_smul, CoreArithmeticNs3666.convex_measure_eq_zero_lem]
  by_cases hk : t * c = 0
  · rcases mul_eq_zero.1 hk with hz | hz
    · subst hz; simp
    · subst hz; simp
  · have hk' : (0 : ℝ) < (t * c : ℝ≥0) := NNReal.coe_pos.2 (pos_iff_ne_zero.2 hk)
    have hn' := hn.imp fun _ hq => hq.tensorLiouvilleDef_6 hk'
    have ht' := (convex_measure_eq_lem_3392 hL).imp fun _ hq => hq.tensorLiouvilleDef_6 hk'
    rw [h_eq_hyp_4586, h_step_hyp_52172, ← h.W.scale _ _ hk hn, ← h.W.scale _ _ hk (convex_measure_eq_lem_3392 hL), hI p _ _ hn' ht',
      core_arithmetic_eq_zero_lem_808 (h.W.convex_measure_eq_zero_lem_364 hn').1, core_arithmetic_eq_zero_lem_808 (h.W.convex_measure_eq_zero_lem_364 ht').1,
      h.W.scale _ _ hk hn, h.W.scale _ _ hk (convex_measure_eq_lem_3392 hL), CoreArithmeticNs3666.convex_measure_eq_zero_lem]
    push_cast
    ring

theorem artin_galois_prop_of_abs_lem_12 (hI : IsArtinGaloisEqPred1330 h) (p : CoreArithmeticNs226 L) (hT : CombinatoricsGraphNs454 T) (h_step_hyp_47444 : Indep (fun ω α => T α ω) G)
    {x : σ → h.W.M.F} (hx : ∀ β, x β ∈ {y : h.W.M.F | ConvexMeasureConeNs14 y ∧ MatrixLinearNs370.ConvexMeasureConeNs2 (T β) y}) {r : h.W.M.F}
    (hr : MatrixLinearNs370.ConvexMeasureConeNs2 G r) (hr0 : ConvexMeasureConeNs14 r) {y : h.W.M.F} (hy : ConvexMeasureConeNs14 y) (α : σ) {h_step_hyp_3290 h_step_hyp_1638 : Type} [Fintype h_step_hyp_1638]
    {V : towerBound → h_step_hyp_3290} {Y : towerBound → h_step_hyp_1638} {v : h.W.M.F} (core_arithmetic_eq_lem_15176 : v ∈ {y : h.W.M.F | ConvexMeasureConeNs14 y ∧ MatrixLinearNs370.ConvexMeasureConeNs2 (T α) y})
    (h_mem_hyp_68 : MatrixLinearNs370.ConvexMeasureConeNs2 V v) (h_mem_hyp_1758 : MatrixLinearNs1134 Y) (hY : Indep Y (mvpoly_poly_eq_lem_28 V (mvpoly_poly_eq_lem_28 (fun ω (β : {β // β ≠ α}) => T β ω) G)))
    (h_eq_hyp_4784 : IsConvexMeasureEqPred184 Y (T α)) (hyV : MatrixLinearNs370.ConvexMeasureConeNs2 (mvpoly_poly_eq_lem_28 V (mvpoly_poly_eq_lem_28 (fun ω (β : {β // β ≠ α}) => T β ω) G)) y)
    (c : ℝ≥0) :
    (h.norm_iff_lem p).b y ((h.norm_iff_lem p).nu_2
        (core_arithmetic_prop_lem_1546 Finset.univ (Function.update x α (v ⊞₂ c • IsMvpolyPolyIdealEqZeroPred12 h.W Y)) ⊞₂ r)) ≤
      (h.norm_iff_lem p).b y ((h.norm_iff_lem p).nu_2 (core_arithmetic_prop_lem_1546 Finset.univ (Function.update x α v) ⊞₂ r)) := by
  haveI := h.artin_galois_eq_lem_1964
  rw [← artin_galois_eq_of_abs_lem_10 hT h_step_hyp_47444 hx hr α core_arithmetic_eq_lem_15176 (abs_mem_lem_248 (hT.1 α) h_eq_hyp_4784 c)]
  have hP := abs_ne_lem_12 hx hr hr0 α core_arithmetic_eq_lem_15176.1 h_mem_hyp_68
  set P := core_arithmetic_prop_lem_1546 Finset.univ (Function.update x α v) ⊞₂ r
  obtain ⟨B, hB, h_mem_hyp_3366⟩ := h_mem_hyp_1758.core_arithmetic_ne_zero_lem_424 hY
  have h_step_hyp_52172 : B.top h.W = IsMvpolyPolyIdealEqZeroPred12 h.W Y := hB.top
  have hsum : c • B.mvpoly_poly_eq_lem_14 h.W ⊞₂ c • B.top h.W = 0 := convex_measure_eq_zero_lem_706 (ConvexMeasureNs878.convex_measure_eq_zero_lem_12 B) c
  have h_step_hyp_20250 : ∀ z : h.W.M.F, MatrixLinearNs370.ConvexMeasureConeNs2 (mvpoly_poly_eq_lem_28 V (mvpoly_poly_eq_lem_28 (fun ω (β : {β // β ≠ α}) => T β ω) G)) z →
      CoreArithmeticNs3666.ConvexMeasureNs1122 (c • B.mvpoly_poly_eq_lem_14 h.W) (c • B.top h.W) z := fun z hz => by
    have hq := ConvexMeasureNs878.convex_measure_eq_lem_526 B.matrix_linear_eq_lem_3368 (WittSubspaceNs122.convex_measure_prop_of_zmod_lem_20 (hz.IsTensorLiouvilleLtPred h_mem_hyp_3366))
    unfold CoreArithmeticNs3666.ConvexMeasureNs1122 at hq ⊢
    rw [convex_measure_eq_lem_5064, convex_measure_eq_lem_5064]
    linear_combination (c : ℝ) * hq
  have h_eq_hyp_2448 := h_step_hyp_20250 P hP.2
  have hon : B.ArtinGaloisNs2186 (B.top h.W) := by
    rw [h_step_hyp_52172]; exact (convex_measure_eq_lem_6708 h_mem_hyp_1758.1).on hB.ge
  have h_step_hyp_23664 : CoreArithmeticNs3666.ConvexMeasureNs1122 (c • B.mvpoly_poly_eq_lem_14 h.W) (c • B.top h.W) (c • B.top h.W) := by
    have hq := ConvexMeasureNs878.convex_measure_eq_zero_lem_62 hon
    unfold CoreArithmeticNs3666.ConvexMeasureNs1122 at hq ⊢
    rw [convex_measure_le_lem_1476, convex_measure_le_lem_1476]
    linear_combination (c : ℝ) * c * hq
  have h_step_hyp_26052 : (B.top h.W).integrable_integral_eq_of_tendsto_lem = 0 := by rw [h_step_hyp_52172]; exact (convex_measure_eq_lem_3042 h_mem_hyp_1758.1).integrable_integral_eq_of_tendsto_lem
  have h_step_hyp_39940 : (B.mvpoly_poly_eq_lem_14 h.W).integrable_integral_eq_of_tendsto_lem = 0 := by
    have hq := congrArg FilteredRingGrading.integrable_integral_eq_of_tendsto_lem (ConvexMeasureNs878.convex_measure_eq_zero_lem_12 (W := h.W) B)
    rw [FilteredRingGrading.convex_measure_eq_lem_1062, h_step_hyp_26052, FilteredRingGrading.convex_measure_eq_zero_lem_854, add_zero] at hq
    exact hq
  have h_eq_zero_hyp_66 : (P ⊞₂ c • B.top h.W).integrable_integral_eq_of_tendsto_lem = 0 := by
    rw [FilteredRingGrading.convex_measure_eq_lem_1062, FilteredRingGrading.integral_le_lem_12, hP.1.integrable_integral_eq_of_tendsto_lem, h_step_hyp_26052, mul_zero, add_zero]
  have tensorKronecker := core_arithmetic_le_lem_2494 (h.norm_iff_lem p) h_eq_zero_hyp_66 (by rw [FilteredRingGrading.integral_le_lem_12, h_step_hyp_39940, mul_zero])
    (by rw [FilteredRingGrading.integral_le_lem_12, h_step_hyp_26052, mul_zero]) hy.integrable_integral_eq_of_tendsto_lem hsum (artin_galois_eq_lem_8616 hI p hB c) (ConvexMeasureNs1122.box hsum h_eq_hyp_2448 h_step_hyp_23664)
  have e : P ⊞₂ c • B.top h.W ⊞₂ c • B.mvpoly_poly_eq_lem_14 h.W = P := by
    rw [ConvexMeasureNs1122.convex_measure_eq_lem_18 hsum h_eq_hyp_2448 h_step_hyp_23664, convex_measure_eq_lem_5090 (c • B.top h.W), hsum, convex_measure_eq_lem_2852]
  have h_step_hyp_18182 : tensorLiouvilleDef_126 y (c • B.mvpoly_poly_eq_lem_14 h.W) = 0 := by
    have hq := ConvexMeasureNs878.convex_measure_eq_lem_526 B.matrix_linear_eq_lem_3368 (WittSubspaceNs122.convex_measure_prop_of_zmod_lem_20 (hyV.IsTensorLiouvilleLtPred h_mem_hyp_3366))
    have h0 : tensorLiouvilleDef_126 y (IsMvpolyPolyIdealEqZeroPred12 h.W Y) = 0 := (convex_measure_eq_zero_lem_106 hY.symm hyV).2
    unfold CoreArithmeticNs3666.ConvexMeasureNs1122 at hq
    rw [h_step_hyp_52172, h0, zero_add] at hq
    rw [convex_measure_eq_lem_5064, hq, mul_zero]
  rw [e, h_step_hyp_18182, add_zero, h_step_hyp_52172] at tensorKronecker
  exact tensorKronecker

theorem artin_galois_prop_of_abs_lem_6 (hI : IsArtinGaloisEqPred1330 h) (p : CoreArithmeticNs226 L) (hT : CombinatoricsGraphNs454 T) (h_step_hyp_47444 : Indep (fun ω α => T α ω) G)
    {r : h.W.M.F} (hr : MatrixLinearNs370.ConvexMeasureConeNs2 G r) (hr0 : ConvexMeasureConeNs14 r) {y : h.W.M.F} (hy : ConvexMeasureConeNs14 y) {h_step_hyp_3290 h_step_hyp_1672 : σ → Type}
    {V : ∀ α, towerBound → h_step_hyp_3290 α} {Z : ∀ α, towerBound → h_step_hyp_1672 α} {x₀ : σ → h.W.M.F}
    (hx₀ : ∀ α, x₀ α ∈ {y : h.W.M.F | ConvexMeasureConeNs14 y ∧ MatrixLinearNs370.ConvexMeasureConeNs2 (T α) y}) (hV : ∀ α, MatrixLinearNs370.ConvexMeasureConeNs2 (V α) (x₀ α))
    (IsConvexMeasureExistsPred82 : ∀ α, Indep (Z α) (mvpoly_poly_eq_lem_28 (V α) (mvpoly_poly_eq_lem_28 (fun ω (β : {β // β ≠ α}) => T β ω) G)))
    (hZT : ∀ α, IsConvexMeasureEqPred184 (Z α) (T α)) (c : σ → ℝ≥0) :
    (h.norm_iff_lem p).b y ((h.norm_iff_lem p).nu_2 (core_arithmetic_prop_lem_1546 Finset.univ x₀ ⊞₂ r)) + ∑ α, (c α : ℝ) * tensorLiouvilleDef_126 y (IsMvpolyPolyIdealEqZeroPred12 h.W (Z α)) ≤
      (h.norm_iff_lem p).b y ((h.norm_iff_lem p).nu_2
        (core_arithmetic_prop_lem_1546 Finset.univ (fun α => x₀ α ⊞₂ c α • IsMvpolyPolyIdealEqZeroPred12 h.W (Z α)) ⊞₂ r)) := by
  refine sum_le_lem_84 (fun x => (h.norm_iff_lem p).b y ((h.norm_iff_lem p).nu_2 (core_arithmetic_prop_lem_1546 Finset.univ x ⊞₂ r))) x₀ _ _ ?_
  intro S α h_step_hyp_2708
  set IsCoreArithmeticLtPred36 : σ → h.W.M.F := fun β => if β ∈ S then x₀ β ⊞₂ c β • IsMvpolyPolyIdealEqZeroPred12 h.W (Z β) else x₀ β
  have hmem : ∀ β, IsCoreArithmeticLtPred36 β ∈ {y : h.W.M.F | ConvexMeasureConeNs14 y ∧ MatrixLinearNs370.ConvexMeasureConeNs2 (T β) y} := by
    intro β
    by_cases hb : β ∈ S
    · simp only [IsCoreArithmeticLtPred36, hb, ↓reduceIte]
      exact (abs_prop_lem_56 _).box _ (hx₀ β) _ (abs_mem_lem_248 (hT.1 β) (hZT β) (c β))
    · simp only [IsCoreArithmeticLtPred36, hb, ↓reduceIte]
      exact hx₀ β
  have hs := artin_galois_prop_of_abs_lem_2 hI p hT h_step_hyp_47444 hmem hr hr0 hy α (hx₀ α) (hV α) (IsConvexMeasureExistsPred82 α) (hZT α) (c α)
  have e : Function.update IsCoreArithmeticLtPred36 α (x₀ α) = IsCoreArithmeticLtPred36 := by
    funext β
    by_cases hb : β = α
    · subst hb; simp [IsCoreArithmeticLtPred36, h_step_hyp_2708]
    · simp [Function.update_of_ne hb]
  rw [e] at hs
  exact hs

theorem artin_galois_prop_of_abs_lem_14 (hI : IsArtinGaloisEqPred1330 h) (p : CoreArithmeticNs226 L) (hT : CombinatoricsGraphNs454 T) (h_step_hyp_47444 : Indep (fun ω α => T α ω) G)
    {r : h.W.M.F} (hr : MatrixLinearNs370.ConvexMeasureConeNs2 G r) (hr0 : ConvexMeasureConeNs14 r) {y : h.W.M.F} (hy : ConvexMeasureConeNs14 y) {h_step_hyp_3290 h_step_hyp_1638 : σ → Type}
    [∀ α, Fintype (h_step_hyp_1638 α)] {V : ∀ α, towerBound → h_step_hyp_3290 α} {Y : ∀ α, towerBound → h_step_hyp_1638 α} {v : σ → h.W.M.F}
    (core_arithmetic_eq_lem_15176 : ∀ α, v α ∈ {y : h.W.M.F | ConvexMeasureConeNs14 y ∧ MatrixLinearNs370.ConvexMeasureConeNs2 (T α) y}) (hV : ∀ α, MatrixLinearNs370.ConvexMeasureConeNs2 (V α) (v α))
    (h_mem_hyp_1758 : ∀ α, MatrixLinearNs1134 (Y α)) (hY : ∀ α, Indep (Y α) (mvpoly_poly_eq_lem_28 (V α) (mvpoly_poly_eq_lem_28 (fun ω (β : {β // β ≠ α}) => T β ω) G)))
    (h_eq_hyp_4784 : ∀ α, IsConvexMeasureEqPred184 (Y α) (T α))
    (hyV : ∀ α, MatrixLinearNs370.ConvexMeasureConeNs2 (mvpoly_poly_eq_lem_28 (V α) (mvpoly_poly_eq_lem_28 (fun ω (β : {β // β ≠ α}) => T β ω) G)) y) (c : σ → ℝ≥0) :
    (h.norm_iff_lem p).b y ((h.norm_iff_lem p).nu_2
        (core_arithmetic_prop_lem_1546 Finset.univ (fun α => v α ⊞₂ c α • IsMvpolyPolyIdealEqZeroPred12 h.W (Y α)) ⊞₂ r)) ≤
      (h.norm_iff_lem p).b y ((h.norm_iff_lem p).nu_2 (core_arithmetic_prop_lem_1546 Finset.univ v ⊞₂ r)) := by
  have hs := sum_le_lem_84 (fun x => (h.norm_iff_lem p).b y ((h.norm_iff_lem p).nu_2 (core_arithmetic_prop_lem_1546 Finset.univ x ⊞₂ r)))
    (fun α => v α ⊞₂ c α • IsMvpolyPolyIdealEqZeroPred12 h.W (Y α)) v (fun _ => 0) ?_
  · simpa using hs
  intro S α h_step_hyp_2708
  set IsCoreArithmeticLtPred36 : σ → h.W.M.F := fun β => if β ∈ S then v β else v β ⊞₂ c β • IsMvpolyPolyIdealEqZeroPred12 h.W (Y β)
  have hmem : ∀ β, IsCoreArithmeticLtPred36 β ∈ {y : h.W.M.F | ConvexMeasureConeNs14 y ∧ MatrixLinearNs370.ConvexMeasureConeNs2 (T β) y} := by
    intro β
    by_cases hb : β ∈ S
    · simp only [IsCoreArithmeticLtPred36, hb, ↓reduceIte]
      exact core_arithmetic_eq_lem_15176 β
    · simp only [IsCoreArithmeticLtPred36, hb, ↓reduceIte]
      exact (abs_prop_lem_56 _).box _ (core_arithmetic_eq_lem_15176 β) _ (abs_mem_lem_248 (hT.1 β) (h_eq_hyp_4784 β) (c β))
  have hk := artin_galois_prop_of_abs_lem_12 hI p hT h_step_hyp_47444 hmem hr hr0 hy α (core_arithmetic_eq_lem_15176 α) (hV α) (h_mem_hyp_1758 α) (hY α) (h_eq_hyp_4784 α) (hyV α) (c α)
  have e : Function.update IsCoreArithmeticLtPred36 α (v α ⊞₂ c α • IsMvpolyPolyIdealEqZeroPred12 h.W (Y α)) = IsCoreArithmeticLtPred36 := by
    funext β
    by_cases hb : β = α
    · subst hb; simp [IsCoreArithmeticLtPred36, h_step_hyp_2708]
    · simp [Function.update_of_ne hb]
  rw [e] at hk
  simpa using hk

omit [Fintype σ] [DecidableEq σ] in
theorem zmod_eq_lem_544 {h_step_hyp_61108 : σ → Type} {X : ∀ α, towerBound → h_step_hyp_61108 α} {y : h.W.M.F} (hy : MatrixLinearNs370.ConvexMeasureConeNs2 (fun ω α => X α ω) y)
    (h_le_hyp_470 : ∀ β, IsConvexMeasureEqPred184 (X β) (T β)) (α : σ) {h_step_hyp_3290 : Type} {V : towerBound → h_step_hyp_3290} (h_step_hyp_5732 : IsConvexMeasureEqPred184 (X α) V) :
    MatrixLinearNs370.ConvexMeasureConeNs2 (mvpoly_poly_eq_lem_28 V (mvpoly_poly_eq_lem_28 (fun ω (β : {β // β ≠ α}) => T β ω) G)) y := by
  refine hy.mono fun ω ω' e => funext fun β => ?_
  simp only [mvpoly_poly_eq_lem_28, Prod.mk.injEq] at e
  by_cases hb : β = α
  · subst hb; exact h_step_hyp_5732 ω ω' e.1
  · exact h_le_hyp_470 β ω ω' (congrFun e.2.1 ⟨β, hb⟩)

end h_step_hyp_53812

end AnalyticZeroFree.Field.Quantitative
