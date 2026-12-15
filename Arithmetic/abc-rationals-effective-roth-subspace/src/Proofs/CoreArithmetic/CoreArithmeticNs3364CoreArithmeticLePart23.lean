import Proofs.CoreArithmetic.CoreArithmeticNs3364CoreArithmeticEqPart19
import Proofs.CombinatoricsGraph.CoreArithmeticNs3364CombinatoricsGraphLePart6
import Proofs.CoreArithmetic.CoreArithmeticNs3364CoreArithmeticLePart21
import Proofs.CombinatoricsGraph.CoreArithmeticNs3364CombinatoricsGraphEqPart3
import Proofs.CoreArithmetic.CoreArithmeticNs3364CoreArithmeticEqPart16
import Proofs.CoreArithmetic.CoreArithmeticNs3364CoreArithmeticLePart20
import Proofs.CombinatoricsGraph.CoreArithmeticNs3364CoreArithmeticLe

open scoped NNReal BigOperators
noncomputable section
namespace ExplicitBounds.CoreArithmeticNs3364
open PlacedTensorLiouville PlacedTensorLiouville.Heights CoreArithmeticNs3666 Arithmetic2
open Arithmetic2.G (WittSubspaceNs122 MatrixLinearNs1586)
open PlacedTensorLiouville.MatrixLinearNs1650 (ArtinGaloisJoinNs)
open PlacedTensorLiouville.MatrixLinearNs1650.ConvexMeasureNs1770 (absDef_456)

private theorem core_arithmetic_le_of_prime_lem_24 (A : MatrixLinearNs110) (q : Nat.Primes) (S T : A.M.Sub Unit) :
    0 ≤ ConvexMeasureNs2062.rel S T ∧ ConvexMeasureNs2062.rel S T ≤ 1 :=
  ⟨sub_nonneg.2 (ConvexMeasureNs2062.strict.monotone inf_le_left),
    (sub_le_self _ (FilteredRingGrading.convex_measure_le_lem_4022 _)).trans ((FilteredRingGrading.convex_measure_le_lem_156 _).trans_eq (A.pl q).convex_measure_eq_lem_1214)⟩

private theorem core_arithmetic_le_lem_1580 (A : MatrixLinearNs110) (q : Nat.Primes) (T : A.M.Sub Unit) :
    norm_integral_eq_of_measurable_lem (FilteredRingGrading.propIndicator T).matrix_linear_eq_lem_3254 ≤ 1 := by
  have hm := (A.pl q).convex_measure_eq_lem_1214
  have hsq : norm_integral_eq_of_measurable_lem (FilteredRingGrading.propIndicator T) ^ 2 ≤ 1 :=
    (FilteredRingGrading.integral_eq_lem_300 T).trans_le ((FilteredRingGrading.convex_measure_le_lem_156 T).trans_eq hm)
  exact (FilteredRingGrading.matrix_linear_le_lem_668 hm (FilteredRingGrading.propIndicator T)).trans ((sq_le_one_iff₀ (convex_measure_eq_zero_lem_728 _)).1 hsq)

namespace CoreArithmeticLawsNs2.CoreArithmeticNs64
variable {A : MatrixLinearNs110} {d : ConvexMeasureNs62 A} {n : ℕ} {ι : Type} [Fintype ι] [DecidableEq ι]
  {K : CombinatoricsGraphNs514 d n} {dep : ι → ℕ} {τ : ι → ℝ≥0} {a : CoreArithmeticLawsNs2 K dep τ}
  (V : a.CoreArithmeticNs64)

private theorem core_arithmetic_le_lem_2626 (h : K.CombinatoricsGraphNs1010) :
    4 + 2 * (K.mvpolyPolyFinrankDef 3 * K.J) + 2 * (K.mvpolyPolyFinrankDef 10 * K.J) + K.mvpolyPolyFinrankDef 10 * K.J +
      K.J * (2 * K.mvpolyPolyFinrankDef 60 + 1 + 2 * K.mvpolyPolyFinrankDef 10) + 2 * K.mvpolyPolyFinrankDef 4 * K.J ≤
        K.mvpolyPolyFinrankDef 2 * K.J := by
  have matrix_eq_zero_lem_168 := h.core_arithmetic_eventually_lem_60
  have h_le_hyp_4054 := h.core_arithmetic_le_lem_5662 (i := 60) le_rfl
  have h₁ := h.core_arithmetic_le_lem_548 (i := 2) (j := 3) (by norm_num)
  have h₂ := h.core_arithmetic_le_lem_548 (i := 3) (j := 4) (by norm_num)
  have h₃ := h.core_arithmetic_le_lem_548 (i := 4) (j := 10) (by norm_num)
  have h₄ := h.core_arithmetic_le_lem_548 (i := 10) (j := 60) (by norm_num)
  have hsum : 2 * K.mvpolyPolyFinrankDef 3 + 2 * K.mvpolyPolyFinrankDef 4 + 5 * K.mvpolyPolyFinrankDef 10 + 7 * K.mvpolyPolyFinrankDef 60 ≤
      K.mvpolyPolyFinrankDef 2 := by
    linarith [h.core_arithmetic_le_lem_6698 60]
  nlinarith [mul_le_mul_of_nonneg_right hsum (zero_le_one.trans matrix_eq_zero_lem_168),
    mul_nonneg (sub_nonneg.2 h_le_hyp_4054) (zero_le_one.trans matrix_eq_zero_lem_168)]

theorem core_arithmetic_prop_of_prime_lem_52 (h : K.CombinatoricsGraphNs1010) (hs : CardStruct94 K dep τ) (z : ι → ℤ) (ω : ι → ℝ≥0)
    (γ : ℝ) (x x' : ArtinGaloisJoinNs (G.CoreArithmeticModNs dep (ι → ℤ))) (hz : a.MatrixLinearNs106 z) (h_step_hyp_2592 : a.IsLogExistsPred40 ω)
    (hω : ∀ l, ω l ≤ 1) (h_ne_hyp_346 : ∀ l, ω l ≠ τ l → z l = 0) (hx : x.CoreArithmeticNs186 a.IsCoreArithmeticEqPred2242)
    (hx' : x'.CoreArithmeticNs186 a.IsCoreArithmeticEqPred2242) (hw : absDef_456 x + absDef_456 x' ≤ K.Q)
    (h_det_hyp_6 : ∀ β, x.eval V.matrixDef_172 ≤ V.matrixDef_172 ⟨0, 0, Pi.single β 1, 0⟩)
    (h_step_hyp_35970 : (x.eval V.matrixDef_172 ⊔ x'.eval V.matrixDef_172) ⊓
      V.matrixDef_172 ⟨0, 0, fun β => ω (G.WittSubspaceNs122.core_arithmetic_mem_lem_6 β), γ⟩ ≤ x'.eval V.matrixDef_172) :
    CoreArithmeticNs2618.logPrimeDef_6 A a.q (x.eval V.matrixDef_172) (x'.eval V.matrixDef_172) ≤
      γ * K.coreArithmeticDef_1074 * K.J * ConvexMeasureNs2062.rel (x.eval V.matrixDef_172) (x'.eval V.matrixDef_172) -
        a.logPrimeDef_4 z (x.eval V.matrixDef_172) - a.logPrimeDef_4 0 (x'.eval V.matrixDef_172) +
        K.mvpolyPolyFinrankDef 2 * K.J := by
  obtain ⟨p, h_step_hyp_43406, h_step_hyp_31952, h_step_hyp_52044⟩ := h_step_hyp_2592
  set S := x.eval V.matrixDef_172
  set T := x'.eval V.matrixDef_172
  set c : WittSubspaceNs122 dep → ℝ≥0 := fun β => ω (G.WittSubspaceNs122.core_arithmetic_mem_lem_6 β)
  have matrix_eq_zero_lem_168 : 0 ≤ K.J := h.core_arithmetic_le_lem_4924.le
  have hc : ∀ β, c β ≤ 1 := fun β => hω _
  obtain ⟨y', hyy', hsub⟩ := V.combinatorics_graph_le_lem_1090 h hs c hc
  have hrep := (V.rep_spec 0 c fun β => ⟨zero_le, hc β⟩).2.1
  set y := V.rep 0 c
  have hS : A.ConvexMeasureNs104 S := (V.core_arithmetic_prop_lem_664 h hs x hx (le_of_add_le_left hw)).1
  have hT : A.ConvexMeasureNs104 T := (V.core_arithmetic_prop_lem_664 h hs x' hx' (le_of_add_le_right hw)).1
  have polynomial_rings_le_of_mvpoly_poly_lem_152 : ∀ U, CoreArithmeticNs2618.logPrimeDef_4 d a.q a.Λ U + K.J * tensorLiouvilleDef_126 (FilteredRingGrading.propIndicator U).matrix_linear_eq_lem_3254 y.matrix_linear_eq_lem_3254 - K.mvpolyPolyFinrankDef
      10 * K.J ≤
      CoreArithmeticNs2618.logPrimeDef_4 d a.q p U := by
    intro U
    have h_mem_hyp_3566 := (h_step_hyp_31952 _ (hrep.mono h (h.core_arithmetic_le_lem_1632 (by norm_num)) (by norm_num)
      (h.core_arithmetic_le_lem_418 10))).2 (FilteredRingGrading.propIndicator U)
    have hΛ := (CoreArithmeticNs2618.core_arithmetic_eq_lem_21036.abs_eq_zero_lem_246 A d a.q a.Λ a.convex_measure_eq_lem_7024).1 U 1
    have hp := (CoreArithmeticNs2618.core_arithmetic_eq_lem_21036.abs_eq_zero_lem_246 A d a.q p h_step_hyp_43406).1 U 1
    simp only [CoreArithmeticNs2618.logPrimePrimeDef, one_smul, NNReal.coe_one, one_mul] at hΛ hp
    have hn := mul_le_mul_of_nonneg_left (core_arithmetic_le_lem_1580 A a.q U)
      (mul_nonneg (h.core_arithmetic_le_lem_6698 10).le matrix_eq_zero_lem_168)
    linarith
  have mvpoly_poly_ideal_exists_lem_42 : ∀ U, U = S ⊔ T ∨ U = S ⊓ T →
      CoreArithmeticNs2618.logPrimeDef_4 d a.q p U ≤ K.J * tensorLiouvilleDef_126 (FilteredRingGrading.propIndicator U).matrix_linear_eq_lem_3254 y.matrix_linear_eq_lem_3254 + K.mvpolyPolyFinrankDef 3 * K.J := by
    rintro U (rfl | rfl)
    · exact V.core_arithmetic_le_lem_2096 h hs ω p (x ⊔ x') hω h_step_hyp_43406 h_step_hyp_31952 ⟨hx, hx'⟩ hw
    · exact V.core_arithmetic_le_lem_2096 h hs ω p (x ⊓ x') hω h_step_hyp_43406 h_step_hyp_31952 ⟨hx, hx'⟩ hw
  have hgy : dist (a.move z • y) y ≤ 2 * K.mvpolyPolyFinrankDef 60 + 1 := by
    have h_exists_hyp_296 := (hrep.smul h (a.move z) a.val_fld_160.1).matrix_linear_eq_lem_8810 h (a.combinatorics_graph_eq_lem_1886 z hz)
    have hframe : K.CoreArithmeticNs3568 a.frame (G.wt dep 0 c) (a.move z • y) (K.mvpolyPolyFinrankDef 60) 99 1 := by
      have := (CombinatoricsGraphNs514.combinatorics_graph_iff_lem_40 (K := K) a.frame z 0 c 1 (a.move z • y)
        (K.mvpolyPolyFinrankDef 60) 99 1 fun β => Or.inl zero_le).1
        (by rwa [one_smul])
      rwa [one_smul] at this
    have sumDef_588 := (CombinatoricsGraphNs514.core_arithmetic_prop_of_card_lem_42 h (Z' := a.frame) 1 a.val_fld_160 (fun α => (a.size α).2)
      (card_le_lem_654 h hs).2.2).2.1
    have hQ : 1 + 1 ≤ K.Q ^ 59 := by
      have := h.core_arithmetic_le_lem_5590 (i := 0) (j := 59) (by norm_num)
      rw [pow_zero] at this
      omega
    have hd := hframe.abs_le_lem_2208 h sumDef_588 hrep (by norm_num) (by norm_num) hQ
    rw [hd.2.2.2.2, sub_zero] at hd
    linarith [(abs_le.1 hd.1).2]
  have h_le_hyp_11860 : (S ⊔ T) ⊓ y.step (V.level 0 c γ) ≤ T := by
    have e : V.matrixDef_172 ⟨0, 0, c, γ⟩ = y.step (V.level 0 c γ) := by
      simp only [matrixDef_172, a.combinatorics_graph_eq_lem_5764]
      exact A.act.one Unit _
    rw [← e]
    exact h_step_hyp_35970
  have hIB := ExplicitBounds.CoreArithmeticNs3364.core_arithmetic_prop_of_prime_lem_52 d hS hT h_step_hyp_43406 matrix_eq_zero_lem_168 h_le_hyp_11860 (hsub _ h_det_hyp_6) mvpoly_poly_ideal_exists_lem_42 polynomial_rings_le_of_mvpoly_poly_lem_152
    (h_step_hyp_52044 z hz h_ne_hyp_346)
  obtain ⟨hr0, hr1⟩ := core_arithmetic_le_of_prime_lem_24 A a.q S T
  have h_eq_hyp_3550 : a.logPrimeDef_4 0 T = CoreArithmeticNs2618.logPrimeDef_4 d a.q a.Λ T :=
      by simp [logPrimeDef_4, a.combinatorics_graph_eq_lem_5764]
  have h_step_hyp_42100 : a.logPrimeDef_4 z S = CoreArithmeticNs2618.logPrimeDef_4 d a.q (a.move z • a.Λ) S := rfl
  have h_step_hyp_24042 := (V.prop_fld_656 0 c γ).2
  have hA : K.J * (V.level 0 c γ : ℝ) * ConvexMeasureNs2062.rel S T ≤
      γ * K.coreArithmeticDef_1074 * K.J * ConvexMeasureNs2062.rel S T + 2 * K.mvpolyPolyFinrankDef 4 * K.J := by
    have h₁ := mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left h_step_hyp_24042 matrix_eq_zero_lem_168) hr0
    have h₂ := mul_le_of_le_one_right
      (mul_nonneg (mul_nonneg zero_le_two (h.core_arithmetic_le_lem_6698 4).le) matrix_eq_zero_lem_168) hr1
    nlinarith
  have hB := mul_le_mul_of_nonneg_left
    (add_le_add hgy (mul_le_mul_of_nonneg_left hyy' zero_le_two)) matrix_eq_zero_lem_168
  rw [h_eq_hyp_3550, h_step_hyp_42100]
  linarith [core_arithmetic_le_lem_2626 h, hIB]

private theorem abs_mem_lem_106 (S : CoreArithmeticNs1672 d n) {α : Type} (sz : α → ℕ) (c : ℝ)
    (r : α → Nat.Primes → Prop) :
    ∀ l : List α, (∀ x ∈ l, S.CoreArithmeticNs3990 (sz x * c) (r x)) →
      S.CoreArithmeticNs3990 ((l.map sz).sum * c) fun P => ∀ x ∈ l, r x P := by
  obtain ⟨-, -, -, -, -, -, -, hmono, hand, -, -, core_arithmetic_eq_lem_7230, -⟩ := core_arithmetic_eq_lem_12288
  intro l
  induction l with
  | nil =>
    intro _
    refine hmono S 0 _ _ _ (core_arithmetic_eq_lem_7230 S (fun _ => True) fun _ _ => trivial) (by simp) ?_
    simp
  | cons x l ih =>
    intro hl
    refine hmono S _ _ _ _ (hand S _ _ _ _ (hl x List.mem_cons_self)
      (ih fun y hy => hl y (List.mem_cons_of_mem _ hy))) (by simp [add_mul]) ?_
    rintro P - ⟨hx, hl⟩ y hy
    rcases List.mem_cons.1 hy with rfl | hy
    exacts [hx, hl y hy]

theorem abs_zmod_mem_of_exp_lem (h : K.CombinatoricsGraphNs1010) (hs : CardStruct94 K dep τ)
    (𝒲 : List (ArtinGaloisJoinNs (G.CoreArithmeticModNs dep (ι → ℤ)))) (M : ℤ) (core_arithmetic_eq_lem_7230 : ∀ x ∈ 𝒲, x.CoreArithmeticNs186 a.IsCoreArithmeticEqPred2242)
    (hw : (𝒲.map absDef_456).sum ≤ K.Q) (hM : M ≠ 0) (h_step_hyp_39898 : |(M : ℝ)| ≤ Real.exp (K.Q * K.J)) :
    ∃ P ∈ K.level.IsDisjointAbsPrimeEventuallyPred, P ≠ a.q ∧ ¬ ((P : ℕ) : ℤ) ∣ M ∧
      ∃ E : MatrixLinearNs1586 dep → towerBound → ZMod ((P : ℕ) ^ n), MatrixLinearNs1134 (fun ω α => E α ω) ∧ ∀ x ∈ 𝒲,
        |ConvexMeasureNs2062.val (x.eval V.matrixDef_172) -
          ConvexMeasureNs2062.val (x.eval fun i => a.coreArithmeticDef_2120 i.y i.s i.t (i.β * K.coreArithmeticDef_1074) P E)| ≤
            absDef_456 x * (6 / (K.Q : ℝ) ^ 4) := by
  obtain ⟨-, -, -, -, -, -, -, hmono, hand, -, hex, -, -, hdvd, -⟩ := core_arithmetic_eq_lem_12288
  have hμ : 0 ≤ K.μ := h.core_arithmetic_le_lem_5734
  have h_step_hyp_38392 : ∀ x ∈ 𝒲, K.level.CoreArithmeticNs3990 (absDef_456 x * (4 * K.μ)) fun P => P ≠ a.q ∧
      ∀ E, ConvexMeasureNs634 ((P : ℕ) ^ n) a.frame E (90 * K.π) →
        ConvexMeasureNs2062.convexMeasureDef_34 (A.red P (x.eval V.matrixDef_172))
          (x.eval fun i => a.coreArithmeticDef_2120 i.y i.s i.t (i.β * K.coreArithmeticDef_1074) P E) ≤
            absDef_456 x * (5 / (K.Q : ℝ) ^ 4 + 1 / (K.Q : ℝ) ^ 60) := by
    intro x hx
    have hle : absDef_456 x ≤ K.Q :=
      (List.le_sum_of_mem (List.mem_map_of_mem hx)).trans hw
    have h_eq_hyp_32 := h.core_arithmetic_le_lem_5590 (i := 1) (j := 9) (by norm_num)
    have log_height_finrank_log_le_lem_8 : absDef_456 x * (3 + 1) ≤ K.Q ^ 9 := by rw [pow_one] at h_eq_hyp_32; omega
    have matrix_linear_mem_lem_1702 := CoreArithmeticLawsNs2.CombinatoricsGraphNs180.eval h hs V.matrixDef_172
      (fun i => a.coreArithmeticDef_2120 i.y i.s i.t (i.β * K.coreArithmeticDef_1074)) (5 / (K.Q : ℝ) ^ 4) 3 x
      ((core_arithmetic_eq_lem_7230 x hx).mono fun i hi => (V.combinatorics_graph_prop_lem_600 h hs i hi).2) log_height_finrank_log_le_lem_8
    exact hmono K.level _ _ _ _ matrix_linear_mem_lem_1702.2.2 (le_of_eq (by push_cast; ring)) fun P _ hP => hP
  have sumDef_588 := (CombinatoricsGraphNs514.core_arithmetic_prop_of_card_lem_42 h (Z' := a.frame) 1 a.val_fld_160 (fun α => (a.size α).2)
    (card_le_lem_654 h hs).2.2).1
  have coeff_ne_zero_of_val_lem : K.level.CoreArithmeticNs3990 1
      fun P => P ≠ a.q := ⟨{a.q}, by simp, fun P _ hP => by simpa using hP⟩
  have hcard : ((𝒲.map absDef_456).sum : ℝ) * (4 * K.μ) + 2 * (K.Q * K.J) + 1 + 0 <
      K.level.IsDisjointAbsPrimeEventuallyPred.card := by
    refine h.card_le_lem_716 ?_
    have h₁ : ((𝒲.map absDef_456).sum : ℝ) * (4 * K.μ) ≤ K.Q * (4 * K.μ) :=
      mul_le_mul_of_nonneg_right (by exact_mod_cast hw) (by linarith)
    have h₂ : (K.Q : ℝ) * K.J ≤ K.μ := by
      have := mul_le_mul_of_nonneg_right (h.core_arithmetic_le_lem_2596 (i := 1) (j := 20) (by norm_num))
        h.core_arithmetic_le_lem_4924.le
      rw [pow_one] at this
      exact this.trans h.core_arithmetic_le_lem_1928
    have h₃ := h.core_arithmetic_le_lem_3370 (i := 1) (j := 60) (by norm_num)
    rw [pow_one] at h₃
    have h₄ : (4 * (K.Q : ℝ) + 3) * K.μ ≤ (K.Q : ℝ) ^ 60 * K.μ :=
      mul_le_mul_of_nonneg_right (by linarith [h.core_arithmetic_le_lem_5358]) hμ
    linarith [h.card_le_lem_364]
  obtain ⟨P, h_step_hyp_48220, ⟨⟨h_step_hyp_19640, h_eq_hyp_5400⟩, h_eq_hyp_1520⟩, E, hE⟩ := hex K.level _ _
    (hand K.level _ _ _ _ (hand K.level _ _ _ _
      (hand K.level _ _ _ _ (abs_mem_lem_106 K.level absDef_456 (4 * K.μ) _ 𝒲 h_step_hyp_38392)
        (hdvd K.level M (K.Q * K.J) hM h_step_hyp_39898)) coeff_ne_zero_of_val_lem) sumDef_588) hcard
  refine ⟨P, h_step_hyp_48220, h_eq_hyp_1520, h_eq_hyp_5400.1, E, hE.1, fun x hx => ?_⟩
  have hd := (h_step_hyp_19640 x hx).2 E ⟨hE.1, hE.2.trans (by linarith [h.normDef_24.1])⟩
  have hQ : 1 / (K.Q : ℝ) ^ 60 ≤ 1 / (K.Q : ℝ) ^ 4 :=
    one_div_le_one_div_of_le (h.core_arithmetic_le_lem_914 4) (h.core_arithmetic_le_lem_2596 (by norm_num))
  have zmodDef_48 : ConvexMeasureNs2062.val (A.red P (x.eval V.matrixDef_172)) = ConvexMeasureNs2062.val (x.eval V.matrixDef_172) :=
    A.convex_measure_eq_lem_6836 P _
  rw [← zmodDef_48]
  refine (ConvexMeasureNs2062.abs_le_lem_772 _ _).trans (hd.trans ?_)
  have core_arithmetic_eq_lem_23628 : (6 : ℝ) / (K.Q : ℝ) ^ 4 = 5 / (K.Q : ℝ) ^ 4 + 1 / (K.Q : ℝ) ^ 4 := by ring
  exact mul_le_mul_of_nonneg_left (by linarith) (Nat.cast_nonneg _)

end CoreArithmeticLawsNs2.CoreArithmeticNs64

end ExplicitBounds.CoreArithmeticNs3364
