module
public import Proofs.ArtinGalois.CombinatoricsGraphNs618ArtinGaloisEqPart76

namespace PlacedTensorLiouville.CombinatoricsGraphNs618
end PlacedTensorLiouville.CombinatoricsGraphNs618
open PlacedTensorLiouville.CombinatoricsGraphNs618

@[expose] public section

noncomputable section
open scoped BigOperators NumberField NNReal
namespace AnalyticZeroFree.Field
open PlacedTensorLiouville PlacedTensorLiouville.MatrixLinearNs370 CoreArithmeticNs3666

namespace Ext
variable {L : Type} [Field L] [NumberField L] [IsGalois ℚ L] (h : Ext L)

theorem artin_galois_eq_lem_1148 (x : h.W.M.F) : ConvexMeasureConeNs18 (absDef_564 x) :=
  (convex_measure_le_of_closed_lem (closed_abs_eq_lem (X := h.W.M.F)).1 (closed_abs_eq_lem (X := h.W.M.F)).2 x).1

theorem artin_galois_eq_lem_9522 (x p : h.W.M.F) (hp : ConvexMeasureConeNs18 p) : tensorLiouvilleDef_126 x p = tensorLiouvilleDef_126 (absDef_564 x) p := by
  obtain ⟨p', hp', -, hsum⟩ := h.linear_recurrence_eq_zero_of_matrix_det_lem p hp
  have hc := convex_measure_le_of_closed_lem (closed_abs_eq_lem (X := h.W.M.F)).1 (closed_abs_eq_lem (X := h.W.M.F)).2 x
  have h1 : tensorLiouvilleDef_126 x p ≤ tensorLiouvilleDef_126 (absDef_564 x) p := hc.2.2.1 p hp
  have h2 : tensorLiouvilleDef_126 x p' ≤ tensorLiouvilleDef_126 (absDef_564 x) p' := hc.2.2.1 p' hp'
  have h3 := hsum x
  have h4 := hsum (absDef_564 x)
  linarith

theorem convex_measure_iff_lem_368 (x : h.W.M.F) : ConvexMeasureConeNs14 x ↔ ∀ p : h.W.M.F, ConvexMeasureConeNs18 p → tensorLiouvilleDef_126 x p = 0 := by
  constructor
  · intro hx p hp
    obtain ⟨p', hp', -, hsum⟩ := h.linear_recurrence_eq_zero_of_matrix_det_lem p hp
    have h1 := hx p hp
    have h2 := hx p' hp'
    have h3 := hsum x
    linarith
  · intro hx p hp
    exact (hx p hp).le

theorem convex_measure_prop_lem_88 : IsClosed {x : h.W.M.F | ConvexMeasureConeNs14 x} ∧ (∀ x y : h.W.M.F, ConvexMeasureConeNs14 x → ConvexMeasureConeNs14 y → ConvexMeasureConeNs14 (x ⊞₂ y)) ∧
    ∀ (c : ℝ≥0) (x : h.W.M.F), ConvexMeasureConeNs14 x → ConvexMeasureConeNs14 (c • x) := by
  refine ⟨closed_abs_eq_lem_10, fun x y hx hy => ?_, fun c x hx => hx.smul c⟩
  intro p hp
  rw [(h.artin_galois_eq_lem_1158 p hp x y).1]
  have h1 := hx p hp
  have h2 := hy p hp
  linarith

theorem artin_galois_eq_lem_4946 (z q : h.W.M.F) (hq : ConvexMeasureConeNs18 q) (e : ∀ u : h.W.M.F, ConvexMeasureConeNs18 u → tensorLiouvilleDef_126 z u = tensorLiouvilleDef_126 q u) :
    absDef_564 z = q := by
  have h1 : absDef_564 z = absDef_564 q := convex_measure_eq_of_closed_lem_2 (closed_abs_eq_lem (X := h.W.M.F)).1 (closed_abs_eq_lem (X := h.W.M.F)).2 e
  rw [h1]
  exact CoreArithmeticNs176.convex_measure_mem_lem_500 ((closed_abs_eq_lem (X := h.W.M.F)).1.convex_measure_eq_of_closed_lem (closed_abs_eq_lem (X := h.W.M.F)).2) hq

theorem artin_galois_eq_lem_348 (x y : h.W.M.F) (c : ℝ≥0) (g : SchemesCurvesNs400 CombinatoricsGraphNs16) :
    ConvexMeasureConeNs18 (absDef_564 x) ∧ absDef_564 (x ⊞₂ y) = absDef_564 x ⊞₂ absDef_564 y ∧ absDef_564 (c • x) = c • absDef_564 x ∧ absDef_564 (g • x) = absDef_564 x := by
  refine ⟨h.artin_galois_eq_lem_1148 x, ?_, ?_, (convex_measure_eq_lem_3160 g x).1⟩
  · apply h.artin_galois_eq_lem_4946
    · exact (closed_abs_eq_lem (X := h.W.M.F)).1.box _ (h.artin_galois_eq_lem_1148 x) _ (h.artin_galois_eq_lem_1148 y)
    · intro u hu
      rw [(h.artin_galois_eq_lem_1158 u hu x y).1, (h.artin_galois_eq_lem_1158 u hu (absDef_564 x) (absDef_564 y)).1, ← h.artin_galois_eq_lem_9522 x u hu,
        ← h.artin_galois_eq_lem_9522 y u hu]
  · apply h.artin_galois_eq_lem_4946
    · exact (closed_abs_eq_lem (X := h.W.M.F)).1.smul c _ (h.artin_galois_eq_lem_1148 x)
    · intro u hu
      rw [convex_measure_eq_lem_1146, convex_measure_eq_lem_1146, ← h.artin_galois_eq_lem_9522 x u hu]

def matrixMatrixDef_14 (x : h.W.M.F) : h.W.M.F := x ⊞₂ (h.linear_recurrence_eq_zero_of_matrix_det_lem (absDef_564 x) (h.artin_galois_eq_lem_348 x x 0 1).1).choose

theorem artin_galois_eq_zero_lem_20 (x : h.W.M.F) : ∃ p' : h.W.M.F, ConvexMeasureConeNs18 p' ∧ absDef_564 x ⊞₂ p' = 0 ∧
    (∀ y : h.W.M.F, tensorLiouvilleDef_126 y (absDef_564 x) + tensorLiouvilleDef_126 y p' = 0) ∧ h.matrixMatrixDef_14 x = x ⊞₂ p' := by
  obtain ⟨a, b, c⟩ := (h.linear_recurrence_eq_zero_of_matrix_det_lem (absDef_564 x) (h.artin_galois_eq_lem_348 x x 0 1).1).choose_spec
  exact ⟨_, a, b, c, rfl⟩

theorem artin_galois_eq_lem_6116 {a b : h.W.M.F} (ha : ConvexMeasureConeNs18 a) (hb : ConvexMeasureConeNs18 b) (e : a = b) :
    (h.linear_recurrence_eq_zero_of_matrix_det_lem a ha).choose = (h.linear_recurrence_eq_zero_of_matrix_det_lem b hb).choose := by
  subst e
  rfl

theorem artin_galois_eq_lem_1732 (q : h.W.M.F) (hq : ConvexMeasureConeNs18 q) (z n : h.W.M.F) :
    tensorLiouvilleDef_126 z (n ⊞₂ q) = tensorLiouvilleDef_126 z n + tensorLiouvilleDef_126 z q := by
  obtain ⟨q', -, h_eq_hyp_3362, hsum⟩ := h.linear_recurrence_eq_zero_of_matrix_det_lem q hq
  have h_step_hyp_928 : q ⊞₂ q' = 0 := h_eq_hyp_3362
  exact ConvexMeasureNs1122.convex_measure_le_lem_3684 h_step_hyp_928 (hsum n) (hsum z)

theorem artin_galois_eq_lem_10136 (n n' q q' : h.W.M.F) (hn : ConvexMeasureConeNs14 n) (hn' : ConvexMeasureConeNs14 n') (hq : ConvexMeasureConeNs18 q) (hq' : ConvexMeasureConeNs18 q') :
    tensorLiouvilleDef_126 (n ⊞₂ q) (n' ⊞₂ q') = tensorLiouvilleDef_126 n n' + tensorLiouvilleDef_126 q q' := by
  rw [h.artin_galois_eq_lem_1732 q' hq', (h.artin_galois_eq_lem_1158 q' hq' n q).1, (h.convex_measure_iff_lem_368 n).1 hn q' hq', convex_measure_eq_lem_500 (n ⊞₂ q) n',
    h.artin_galois_eq_lem_1732 q hq, (h.convex_measure_iff_lem_368 n').1 hn' q hq, convex_measure_eq_lem_500 n' n]
  ring

theorem artin_galois_eq_lem_4664 (n n' q q' : h.W.M.F) (hn : ConvexMeasureConeNs14 n) (hn' : ConvexMeasureConeNs14 n') (hq : ConvexMeasureConeNs18 q) (hq' : ConvexMeasureConeNs18 q') :
    dist (n ⊞₂ q) (n' ⊞₂ q') ^ 2 = dist n n' ^ 2 + dist q q' ^ 2 := by
  have e1 := abs_le_lem_16 (n ⊞₂ q) (n' ⊞₂ q')
  have e2 := abs_le_lem_16 n n'
  have matrix_linear_eq_lem_9940 := abs_le_lem_16 q q'
  have s1 := h.artin_galois_eq_lem_10136 n n' q q' hn hn' hq hq'
  have s2 := h.artin_galois_eq_lem_10136 n n q q hn hn hq hq
  have witt_subspace_eq_lem_2272 := h.artin_galois_eq_lem_10136 n' n' q' q' hn' hn' hq' hq'
  rw [convex_measure_eq_zero_lem_266, convex_measure_eq_zero_lem_266, convex_measure_eq_zero_lem_266] at s2 witt_subspace_eq_lem_2272
  linarith

theorem artin_galois_eq_lem_9212 (n q : h.W.M.F) (hn : ConvexMeasureConeNs14 n) (hq : ConvexMeasureConeNs18 q) : dist n (n ⊞₂ q) = norm_integral_eq_of_measurable_lem q := by
  have e := h.artin_galois_eq_lem_4664 n n 0 q hn hn (closed_abs_eq_lem (X := h.W.M.F)).1.zero hq
  rw [convex_measure_eq_lem_2852, dist_self] at e
  have polynomial_rings_eq_lem_1442 : 0 ≤ norm_integral_eq_of_measurable_lem q := dist_nonneg
  have e' : dist n (n ⊞₂ q) ^ 2 = norm_integral_eq_of_measurable_lem q ^ 2 := by
    rw [e, dist_comm]
    show (0 : ℝ) ^ 2 + dist q 0 ^ 2 = dist q 0 ^ 2
    ring
  nlinarith [dist_nonneg (x := n) (y := n ⊞₂ q)]

theorem artin_galois_eq_lem_2322 (x : h.W.M.F) : ConvexMeasureConeNs14 (h.matrixMatrixDef_14 x) ∧ x = h.matrixMatrixDef_14 x ⊞₂ absDef_564 x ∧ dist (h.matrixMatrixDef_14 x) x = norm_integral_eq_of_measurable_lem (absDef_564 x) := by
  obtain ⟨p', hp', h_eq_hyp_3362, hsum, hrc⟩ := h.artin_galois_eq_zero_lem_20 x
  have hn : ConvexMeasureConeNs14 (h.matrixMatrixDef_14 x) := by
    intro p hp
    have e : tensorLiouvilleDef_126 (h.matrixMatrixDef_14 x) p = 0 := by
      rw [hrc, (h.artin_galois_eq_lem_1158 p hp x p').1, h.artin_galois_eq_lem_9522 x p hp, ← (h.artin_galois_eq_lem_1158 p hp (absDef_564 x) p').1, h_eq_hyp_3362,
        convex_measure_eq_zero_lem_578]
    exact e.le
  have hx : x = h.matrixMatrixDef_14 x ⊞₂ absDef_564 x := by
    have complex_analytic_eq_lem_858 : p' ⊞₂ absDef_564 x = 0 := by rw [convex_measure_eq_lem_5090]; exact h_eq_hyp_3362
    have coreArithmeticDef_1500 : ConvexMeasureNs1122 p' (absDef_564 x) x := by
      show tensorLiouvilleDef_126 x p' + tensorLiouvilleDef_126 x (absDef_564 x) = 0
      rw [add_comm]
      exact hsum x
    rw [hrc]
    exact (ConvexMeasureNs1122.witt_subspace_prop_lem_2 complex_analytic_eq_lem_858 coreArithmeticDef_1500).symm
  refine ⟨hn, hx, ?_⟩
  have e := h.artin_galois_eq_lem_9212 (h.matrixMatrixDef_14 x) (absDef_564 x) hn (h.artin_galois_eq_lem_1148 x)
  rw [← hx] at e
  exact e

theorem artin_galois_prop_lem_206 (x : h.W.M.F) (I : Finset CombinatoricsGraphNs16) {Γ : Type} (Z : towerBound → Γ) :
    (ConvexMeasureConeNs26 I x → ConvexMeasureConeNs26 I (h.matrixMatrixDef_14 x)) ∧ (ConvexMeasureConeNs2 Z x → ConvexMeasureConeNs2 Z (h.matrixMatrixDef_14 x)) := by
  obtain ⟨p', hp', -, -, hrc⟩ := h.artin_galois_eq_zero_lem_20 x
  constructor
  · intro hl g I' hg hd
    rw [hrc, convex_measure_eq_lem_3814, hl g I' hg hd, hp' g]
  · intro hf g hg
    rw [hrc, convex_measure_eq_lem_3814, hf g hg, hp' g]

theorem artin_galois_eq_lem_4952 (g : SchemesCurvesNs400 CombinatoricsGraphNs16) (x : h.W.M.F) : h.matrixMatrixDef_14 (g • x) = g • h.matrixMatrixDef_14 x := by
  have hc := h.artin_galois_eq_lem_6116 (h.artin_galois_eq_lem_348 (g • x) (g • x) 0 1).1 (h.artin_galois_eq_lem_348 x x 0 1).1 (convex_measure_eq_lem_3160 g x).1
  have hinv : ConvexMeasureConeNs18 (h.linear_recurrence_eq_zero_of_matrix_det_lem (absDef_564 x) (h.artin_galois_eq_lem_348 x x 0 1).1).choose :=
    (h.linear_recurrence_eq_zero_of_matrix_det_lem (absDef_564 x) (h.artin_galois_eq_lem_348 x x 0 1).1).choose_spec.1
  show g • x ⊞₂ (h.linear_recurrence_eq_zero_of_matrix_det_lem (absDef_564 (g • x)) (h.artin_galois_eq_lem_348 (g • x) (g • x) 0 1).1).choose =
    g • (x ⊞₂ (h.linear_recurrence_eq_zero_of_matrix_det_lem (absDef_564 x) (h.artin_galois_eq_lem_348 x x 0 1).1).choose)
  rw [hc, convex_measure_eq_lem_3814, hinv g]

theorem artin_galois_le_lem_2952 (x y : h.W.M.F) : dist (h.matrixMatrixDef_14 x) (h.matrixMatrixDef_14 y) ≤ dist x y := by
  obtain ⟨hnx, hx, -⟩ := h.artin_galois_eq_lem_2322 x
  obtain ⟨hny, hy, -⟩ := h.artin_galois_eq_lem_2322 y
  have e := h.artin_galois_eq_lem_4664 (h.matrixMatrixDef_14 x) (h.matrixMatrixDef_14 y) (absDef_564 x) (absDef_564 y) hnx hny (h.artin_galois_eq_lem_1148 x)
    (h.artin_galois_eq_lem_1148 y)
  rw [← hx, ← hy] at e
  nlinarith [dist_nonneg (x := h.matrixMatrixDef_14 x) (y := h.matrixMatrixDef_14 y), dist_nonneg (x := x) (y := y),
    sq_nonneg (dist (absDef_564 x) (absDef_564 y))]

theorem artin_galois_eq_zero_lem_592 (x : h.W.M.F) (hx : ConvexMeasureConeNs14 x) : h.matrixMatrixDef_14 x = x := by
  have h0 : absDef_564 x = 0 := (PlacedTensorLiouville.MatrixLinearNs370.convex_measure_iff_lem_368 x).1 hx
  have e := (h.artin_galois_eq_lem_2322 x).2.1
  rw [h0, convex_measure_eq_lem_2852] at e
  exact e.symm

end Ext

end AnalyticZeroFree.Field
