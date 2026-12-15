import Proofs.CoreArithmetic.CoreArithmeticNs2430CombinatoricsGraphNs272Part2
import Proofs.WittSubspace.CoreArithmeticNs2854WittSubspaceMatrixPart2

section

open Filter
open scoped NNReal BigOperators
noncomputable section
namespace Arithmetic2.AllDegreesForm.WittSubspaceNs702.CoreArithmeticNs2430
open PlacedTensorLiouville PlacedTensorLiouville.Heights CoreArithmeticNs3666 Arithmetic2.AllDegreesForm

namespace CombinatoricsGraphNs272

variable {p : ℕ} [Fact p.Prime]

theorem inj_zmod_eq_lem {k : ℕ} {N : Fin k → ℤ} (hN : Function.Injective fun v => (N v : ZMod p)) :
    Function.Injective fun v => zmodZmodDef_250 (N v : ZMod p) := by
  intro v v' h
  refine hN ?_
  have h' : algebraMap (ZMod p) (AlgebraicClosure (ZMod p)) (N v) =
      algebraMap (ZMod p) (AlgebraicClosure (ZMod p)) (N v') := Option.some_injective _ h
  exact (algebraMap (ZMod p) (AlgebraicClosure (ZMod p))).injective h'

theorem sum_zmod_le_of_inj_lem {W : MatrixLinearNs370.primeZmodDef_40 p} {k : ℕ} {N : Fin k → ℤ}
    (hN : Function.Injective fun v => (N v : ZMod p)) (u z : Fin k → W.M.F)
    (s : OnePoint (MatrixLinearNs370.AlgClosureLoc6 p)) :
    dist (primeDef_4 p (fun v => zmodZmodDef_250 (N v : ZMod p)) u s) (primeDef_4 p (fun v => zmodZmodDef_250 (N v : ZMod p)) z s) ≤
      ∑ v, dist (u v) (z v) := by
  classical
  have hi := inj_zmod_eq_lem hN
  refine (MatrixLinearNs370.sum_eq_zero_lem_60 p _ _ _ s).trans_eq ?_
  rw [Finset.sum_image hi.injOn]
  simp only [hi.extend_apply]

theorem witt_subspace_eq_of_matrix_zmod_lem [NeZero p] {W : MatrixLinearNs370.primeZmodDef_40 p} {n : ℕ} {ζ : SchemesCurvesNs758 W n}
    {ξ : MatrixZmodStruct10 W n} {κ : ℝ}
    (hR : MatrixSumZmodStruct8 ζ ξ κ) {A σ : Type} [Fintype A] [DecidableEq A] [Fintype σ] [DecidableEq σ]
    (Z : A → towerBound → ZMod (p ^ n)) {w w' : Matrix σ A (WittSubspaceNs46 p)} (a : σ × Fin n → ℝ≥0)
    (IsConvexMeasureExistsPred82 : MatrixLinearNs1134 (fun ω α => Z α ω))
    (hw : IsFrame w) (hw' : IsFrame w') : norm_integral_eq_of_measurable_lem (ξ Z w a) = norm_integral_eq_of_measurable_lem (ξ Z w' a) := by
  have h := hR.gram Z w a a IsConvexMeasureExistsPred82 hw
  have h' := hR.gram Z w' a a IsConvexMeasureExistsPred82 hw'
  rw [CoreArithmeticNs2318.convex_measure_eq_zero_lem_266] at h h'
  rw [← h'] at h
  exact (pow_left_inj₀ (CoreArithmeticNs2318.convex_measure_eq_zero_lem_728 _) (CoreArithmeticNs2318.convex_measure_eq_zero_lem_728 _) two_ne_zero).1 h

end CombinatoricsGraphNs272

open CombinatoricsGraphNs272 in
theorem combinatorics_graph_eq_lem_3764 : CombinatoricsGraphNs272 := by
  intro p _ _ W n ξ κ ζ hR hE A σ B _ _ _ _ _ Z w a top bot k N u s IsConvexMeasureExistsPred82 hw hinj hI hN hs
  set z : WittSubspaceNs46 p → W.M.F := fun t => ξ Z (matrixMatrixDef_234 top bot t w) a
  set X := norm_integral_eq_of_measurable_lem (ξ Z w a)
  have hX : 0 ≤ X := CoreArithmeticNs2318.convex_measure_eq_zero_lem_728 _
  have hzs : norm_integral_eq_of_measurable_lem (z s) = X :=
    witt_subspace_eq_of_matrix_zmod_lem hR Z a IsConvexMeasureExistsPred82 (CoreArithmeticNs2854.WittSubspaceNs660.witt_subspace_prop_of_matrix_inj_lem_6 hinj s hw) hw
  have hex := hE Z w a top bot k N s IsConvexMeasureExistsPred82 hw hinj hI hN hs
  have hd := sum_zmod_le_of_inj_lem hN u (fun v => z (N v : WittSubspaceNs46 p)) (coeffDef_52 s)
  have hip := convex_measure_le_lem_66 (z s) (primeDef_4 p (fun v => zmodZmodDef_250 (N v : ZMod p)) (fun v => z (N v : WittSubspaceNs46 p))
      (coeffDef_52 s))
    (primeDef_4 p (fun v => zmodZmodDef_250 (N v : ZMod p)) u (coeffDef_52 s))
  rw [convex_measure_eq_lem_500 (z s), convex_measure_eq_lem_500 (z s), hzs, dist_comm] at hip
  have hsum : ∑ v, X * (X - dist (u v) (z (N v : WittSubspaceNs46 p))) = k * X ^ 2 - X * ∑ v,
      dist (u v) (z (N v : WittSubspaceNs46 p)) := by
    simp only [mul_sub, Finset.sum_sub_distrib, Finset.sum_const, Finset.card_univ,
        Fintype.card_fin, nsmul_eq_mul,
      Finset.mul_sum]
    ring
  change ∑ v, X * (X - dist (u v) (z (N v : WittSubspaceNs46 p))) - sumDef_164 κ top bot a ≤ _
  rw [hsum]
  have := mul_le_mul_of_nonneg_left hd hX
  unfold sumDef_164 at hex ⊢
  linarith

end Arithmetic2.AllDegreesForm.WittSubspaceNs702.CoreArithmeticNs2430

end

end

section

open scoped NNReal BigOperators
noncomputable section
namespace Arithmetic2.AllDegreesForm.WittSubspaceNs702.CoreArithmeticNs2430
open PlacedTensorLiouville PlacedTensorLiouville.Heights CoreArithmeticNs3666 Arithmetic2.AllDegreesForm

namespace CombinatoricsGraphNs920

theorem combinatorics_graph_eq_of_matrix_prime_lem_2 {p : ℕ} [Fact p.Prime] [NeZero p] {W : MatrixLinearNs370.primeZmodDef_40 p} {n : ℕ}
    {ζ : SchemesCurvesNs758 W n}
    {ξ : MatrixZmodStruct10 W n} {κ : ℝ} (hR : MatrixSumZmodStruct8 ζ ξ κ) {A σ : Type} [Fintype A] [DecidableEq A]
        [Fintype σ]
    [DecidableEq σ] {Z : A → towerBound → ZMod (p ^ n)} (IsConvexMeasureExistsPred82 : MatrixLinearNs1134 (fun ω α => Z α ω))
    {w w' : Matrix σ A (WittSubspaceNs46 p)}
    (hw : IsFrame w) (hw' : IsFrame w') (a : σ × Fin n → ℝ≥0) :
    tensorLiouvilleDef_126 (ξ Z w' a) (ξ Z w' a) = norm_integral_eq_of_measurable_lem (ξ Z w a) ^ 2 := by
  rw [← convex_measure_eq_zero_lem_266, hR.gram Z w' a a IsConvexMeasureExistsPred82 hw', hR.gram Z w a a IsConvexMeasureExistsPred82 hw]

theorem sum_le_of_prime_inj_lem {p : ℕ} [Fact p.Prime] (W : MatrixLinearNs370.primeZmodDef_40 p) {k : ℕ}
    {N : Fin k → OnePoint (MatrixLinearNs370.AlgClosureLoc6 p)} (hN : Function.Injective N) (u : Fin k → W.M.F)
    (c : ConvexMeasureNs2026.ConvexMeasureNs1422 (ConvexMeasureNs2026.ConvexMeasureNs412.convexMeasureDef_12 (MatrixLinearNs370.AlgClosureLoc6 p) p) W.M) (hc : c.ConvexMeasureNs310)
    (s : OnePoint (MatrixLinearNs370.AlgClosureLoc6 p)) :
    ∑ v, c.convex_measure_le_lem_46 (N v) (u v) - c.matrix_linear_le_lem_12 ≤ tensorLiouvilleDef_126 (primeDef_4 p N u s) (c.convex_measure_eq_lem_120 s) := by
  classical
  have hle := (MatrixLinearNs370.convex_measure_eq_lem_3984 p (Finset.univ.image N) (Function.extend N u 0)).le c hc
  rw [ConvexMeasureNs2026.ConvexMeasureNs1422.PolynomialRingsLemmasNs, Finset.sum_image hN.injOn] at hle
  simp only [hN.extend_apply] at hle
  have h_step_hyp_26934 := ConvexMeasureNs2026.ConvexMeasureNs1422.convex_measure_le_lem_186 c (MatrixLinearNs370.submoduleDef p (Finset.univ.image N) (Function.extend N u 0)) s
  rw [MatrixLinearNs370.convex_measure_eq_lem_6696] at h_step_hyp_26934
  unfold primeDef_4
  rw [convex_measure_eq_lem_500]
  linarith

end CombinatoricsGraphNs920

open CombinatoricsGraphNs920 in
theorem combinatorics_graph_eq_lem_6176 : CombinatoricsGraphNs920 := by
  intro p _ _ W n ξ κ ζ hR hW A σ B _ _ _ _ _ Z w a top bot k N s IsConvexMeasureExistsPred82 hw hinj hI hN hs
  obtain ⟨c, hc⟩ := hW Z w a top bot k N s IsConvexMeasureExistsPred82 hw hinj hI hN hs
  have hK : Function.Injective (fun v => zmodZmodDef_250 (N v : ZMod p)) := fun v v' h =>
    hN ((algebraMap (ZMod p) (AlgebraicClosure (ZMod p))).injective (OnePoint.coe_injective h))
  have key := sum_le_of_prime_inj_lem W hK (fun v => ξ Z (matrixMatrixDef_234 top bot (N v : WittSubspaceNs46 p) w) a) c hc.fin
      (coeffDef_52 s)
  rw [hc.fib] at key
  have IsPolyCoeffNatDegLePred6 := hc.deg
  simp only [combinatorics_graph_eq_of_matrix_prime_lem_2 hR IsConvexMeasureExistsPred82 hw (CoreArithmeticNs2854.WittSubspaceNs660.witt_subspace_prop_of_matrix_inj_lem_6 hinj _ hw), Finset.sum_const,
    Finset.card_univ, Fintype.card_fin, nsmul_eq_mul] at IsPolyCoeffNatDegLePred6
  linarith

end Arithmetic2.AllDegreesForm.WittSubspaceNs702.CoreArithmeticNs2430

end

end

section

open Filter
open scoped NNReal BigOperators
noncomputable section
namespace Arithmetic2.AllDegreesForm.WittSubspaceNs702.CoreArithmeticNs2430
open PlacedTensorLiouville PlacedTensorLiouville.Heights CoreArithmeticNs3666 Arithmetic2.AllDegreesForm

namespace WittSubspaceNs462

theorem inj_eq_lem_208 {σ : Type} {α γ : σ} (h : α ≠ γ) :
    Function.Injective (Sum.elim (fun _ : Unit => α) fun _ : Unit => γ) := by
  rintro (⟨⟩ | ⟨⟩) (⟨⟩ | ⟨⟩) hxy
  · rfl
  · exact absurd hxy h
  · exact absurd hxy.symm h
  · rfl

section CoreArithmeticNs502

variable {p : ℕ} [Fact p.Prime] {A σ B : Type} [DecidableEq σ] [Fintype B] {top bot : B → σ}

theorem sum_eq_of_inj_lem_26 {R : Type} [AddCommMonoid R] (hinj : Function.Injective (Sum.elim top bot))
    (β : B) (f : B → R) :
    (∑ β', if top β' = top β then f β' else 0) = f β := by
  rw [Finset.sum_eq_single β]
  · simp
  · intro β' _ coeff_ne_zero_of_val_lem
    have h : top β' ≠ top β := fun h => coeff_ne_zero_of_val_lem (Sum.inl_injective (@hinj (.inl β') (.inl β) h))
    simp [h]
  · simp

theorem witt_subspace_eq_of_matrix_inj_lem_4 (hinj : Function.Injective (Sum.elim top bot)) (β : B) (t : WittSubspaceNs46 p)
    (w : Matrix σ A (WittSubspaceNs46 p)) (α : σ) (hα : α = top β ∨ α = bot β) :
    matrixMatrixDef_234 top bot t w α = matrixZmodMatrixDef_14 (top β) (bot β) t w α := by
  have hsep : ∀ β', top β' ≠ bot β := fun β' h => Sum.inl_ne_inr (@hinj (.inl β') (.inr β) h)
  funext l
  rcases hα with rfl | rfl
  · simp only [matrixMatrixDef_234, matrixZmodMatrixDef_14, sum_eq_of_inj_lem_26 hinj β]
    simp
  · simp [matrixMatrixDef_234, matrixZmodMatrixDef_14, hsep]

theorem witt_subspace_eq_of_matrix_inj_lem (hinj : Function.Injective (Sum.elim top bot)) (β : B) (t' u : WittSubspaceNs46 p)
    (w : Matrix σ A (WittSubspaceNs46 p)) (α : σ) (hα : α = top β ∨ α = bot β) :
    matrixZmodMatrixDef_14 (top β) (bot β) (t' - u) (matrixMatrixDef_234 top bot u w) α =
        matrixZmodMatrixDef_14 (top β) (bot β) t' w α := by
  have hsep : ∀ β β', top β' ≠ bot β := fun β β' h => Sum.inl_ne_inr (@hinj (.inl β') (.inr β) h)
  funext l
  rcases hα with rfl | rfl
  · simp only [matrixMatrixDef_234, matrixZmodMatrixDef_14, sum_eq_of_inj_lem_26 hinj β]
    simp [hsep]
    ring
  · simp [matrixMatrixDef_234, matrixZmodMatrixDef_14, hsep]

end CoreArithmeticNs502

variable {p : ℕ} [Fact p.Prime] [NeZero p] {W : MatrixLinearNs370.primeZmodDef_40 p} {n : ℕ} {ζ : SchemesCurvesNs758 W n}
  {ξ : MatrixZmodStruct10 W n}
  {κ : ℝ} {A σ : Type} [Fintype A] [DecidableEq A] [Fintype σ] {Z : A → towerBound → ZMod (p ^ n)}

theorem witt_subspace_eq_of_matrix_lem_86 (hr : MatrixSumZmodStruct8 ζ ξ κ) (IsConvexMeasureExistsPred82 : MatrixLinearNs1134 (fun ω α => Z α ω)) (S : σ → Prop)
    [DecidablePred S]
    {M M' : Matrix σ A (WittSubspaceNs46 p)} (hM : IsFrame M) (hM' : IsFrame M') (hMM' : ∀ α, S α → M α = M' α)
    {a : σ × Fin n → ℝ≥0} (ha : ∀ x, ¬ S x.1 → a x = 0) : ξ Z M a = ξ Z M' a := by
  have hs : ∀ q : σ × Fin n, q.1 ∉ Set.range (Function.Embedding.subtype S) → a q = 0 := fun q hq =>
    ha q fun h => hq ⟨⟨q.1, h⟩, rfl⟩
  rw [hr.sub Z M (Function.Embedding.subtype S) a IsConvexMeasureExistsPred82 hM hs,
      hr.sub Z M' (Function.Embedding.subtype S) a IsConvexMeasureExistsPred82 hM' hs]
  congr 1
  funext i l
  exact congrFun (hMM' i.1 i.2) l

end WittSubspaceNs462

end Arithmetic2.AllDegreesForm.WittSubspaceNs702.CoreArithmeticNs2430

end

end
