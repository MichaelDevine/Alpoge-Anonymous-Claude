import Proofs.WittSubspace.CoreArithmeticNs2854CoreArithmeticEq
import Proofs.WittSubspace.CoreArithmeticNs2854WeightsCoreArithmeticLe
import Proofs.ConvexMeasure.CoreArithmeticNs1618LatticeConvexMeasureLe
import Proofs.CoreArithmetic.CoreArithmeticNs1622FieldCoreArithmeticLe

section

open scoped NNReal BigOperators
noncomputable section
namespace Arithmetic2.AllDegreesForm.CoreArithmeticNs2854
open PlacedTensorLiouville PlacedTensorLiouville.Heights CoreArithmeticNs3666 CoreArithmeticNs176

namespace CoreArithmeticNs2532
variable {A : ConvexMeasureReductionNs} {n : ℕ} {L : CoreArithmeticGeneratorsNs A n}
structure WittSubspaceNs36 (L : CoreArithmeticGeneratorsNs A n) (K : ℕ) : Prop where
  range : (K + 2) * L.ρ ≤ L.S.CombinatoricsGraphNs470 ∧ 2 * (K + 2) < L.S.pmin ∧ ((K + 2 : ℕ) : ℝ) ≤
      Real.exp L.x ∧ 4 ≤ L.ρ
  normDef_24 : 2 * L.N * Real.exp (n * L.S.artinGaloisDef_1300 - L.x) ≤ L.π ∧ 2 * L.N * Real.exp (-L.x) ≤ L.π
  height : 0 ≤ L.h ∧ L.U * L.h ≤ L.top / 2 ∧
      (((K + 2 : ℕ) : ℝ) + 1) * logDef_2 L.S.c₀ (K + 2) L.ρ (K + 2) ≤ L.h ∧
    (2 + K / 2) * L.top + logDef_84 L.S.c₀ (K + 2) L.ρ (K + 2) ≤ (L.U : ℝ) ^ 14 * L.top
  coreArithmeticDef_1400 : 4 * ((K + 2 : ℕ) * L.ρ) * ((L.U : ℝ) ^ 14 * L.top) / L.S.η + 2 * (K + 2 : ℕ) *
      (2 * L.J) ≤ L.μ₁ ∧
    ((K + 2 : ℕ) : ℝ) + 1 ≤ L.J ∧ (L.U + 1) * L.μ₁ < L.S.card ∧ 0 ≤ L.μ₁
  schemes_curves_prop_lem_482 : 0 < L.ε ∧ √(4 * ((K + 2 : ℕ) * L.ρ) * L.S.η) ≤ 1 ∧ 1 + 2 * (K + 2) + √(2 * L.S.κ) ≤
      (2 + K / 2) * (L.ε / 2)
  wittSubspaceDef_534 : ∀ r e : ℝ, 0 ≤ r → 0 ≤ e → e ≤ L.U * L.ε → L.S.κ ≤ r ^ 2 → r ^ 2 ≤
      n * L.S.κ * (L.U : ℝ) ^ 2 →
    (0 : ℝ) < L.S.lam ∧ L.S.lam / 2 ≤ r ∧ 2 * e ≤ r ∧
    L.S.κ + K * e ^ 2 + r * (4 * e + 4 * (K + 2) + 1) ≤ (L.S.lam : ℝ) ^ 2 / 2 ∧
    L.S.κ + K * e ^ 2 + r * (4 * e + 4 * (K + 2) + 1) + (e + L.ε / 2) * L.S.lam ≤ L.κ₁

end CoreArithmeticNs2532

end Arithmetic2.AllDegreesForm.CoreArithmeticNs2854

end

end

section

open scoped NNReal BigOperators
noncomputable section
namespace Arithmetic2.AllDegreesForm.CoreArithmeticNs2854
open PlacedTensorLiouville PlacedTensorLiouville.Heights CoreArithmeticNs3666 CoreArithmeticNs176
open Arithmetic2.E (convexMeasureDef_52 ConvexMeasureNs2086 MatrixLinearNs2764 convexMeasureDef_90 IsZmodZmodExistsPred4)
open Arithmetic2.E.CoreArithmeticNs3364 (matrix_linear_exists_lem_20)

namespace CoreArithmeticNs2532
variable {A : ConvexMeasureReductionNs} {n : ℕ} {S : CoreArithmeticNs106 A n} {P : A.CoreArithmeticInjNs2} {𝒜 : Type} [Fintype 𝒜] [DecidableEq 𝒜]
  {w : 𝒜 → A.CoreArithmeticNs16} {j : Fin n}
  {K : ℕ} {N : Fin (K + 2) → ℤ} {s : A.CoreArithmeticNs16} {E : ConvexMeasureNs1482 A n P (𝒜 ⊕ 𝒜)}
  {u y : Fin (K + 2) → (A.tensor_liouville_le_lem_2 P).M.F} {x : (A.tensor_liouville_le_lem_2 P).M.F}
  {e : ℝ} (hP : P ∈ S.W) (deriv_norm_eventually_lem : MatrixLinearNs1134 fun ω α => E α ω) (frame : ConvexMeasureNs2250 P (CombinatoricsGraphNs350 w 0))
  (inj : Function.Injective fun v => (N v : ZMod P.1))
  (unit : ∀ v, IsUnit (P.2 s - (N v : WittSubspaceNs46 P.1)))
  (hd : ∀ v, dist (y v) (S.IsConvexMeasureExistsPred2 (CombinatoricsGraphNs350 w (N v)) (wittSubspaceDef_758 j) P E) ≤ e)
  (hu : ∀ v, dist (u v) (tendstoCardNcardDef v • y v) ≤ 2)
  (hx : dist x (primeDef_4 P.1 (fun v => zmodZmodDef_250 (N v : ZMod P.1)) u (coeffDef_52 (P.2 s))) ≤ 1)
include hP deriv_norm_eventually_lem frame inj unit hd hu hx

theorem sum_le_lem_782 : dist x ((∑ v : Fin (K + 2), tendstoCardNcardDef v) • S.IsConvexMeasureExistsPred2 (CombinatoricsGraphNs350 w s)
    (wittSubspaceDef_758 j) P E) ≤
    (2 + K / 2) * e + (1 + 2 * (K + 2) + √(2 * S.κ)) := by
  have exact := (S.cont P hP).fibre E _ j K N tendstoCardNcardDef (P.2 s) deriv_norm_eventually_lem frame inj unit (if_pos (by simp))
      (if_pos (by simp))
    fun v => by unfold tendstoCardNcardDef; split_ifs <;> norm_num
  simp only [← map_intCast P.2, ← matrix_eq_lem_558] at exact
  have IsSumZmodLePred8 := (sum_le_of_inj_lem_14 (A.tensor_liouville_le_lem_2 P).mass P.1 (N := fun v => zmodZmodDef_250 (N v : ZMod P.1))
      (CoreArithmeticNs1622.inj_zmod_eq_lem.comp inj) u
    (fun v => tendstoCardNcardDef v • S.IsConvexMeasureExistsPred2 (CombinatoricsGraphNs350 w (N v)) (wittSubspaceDef_758 j) P E) (coeffDef_52 (P.2 s))).1
  have sum : ∑ v, dist (u v) (tendstoCardNcardDef v • S.IsConvexMeasureExistsPred2 (CombinatoricsGraphNs350 w (N v)) (wittSubspaceDef_758 j) P E) ≤
      (2 + K / 2) * e + 2 * (K + 2) := by
    refine (Finset.sum_le_sum (g := fun v : Fin (K + 2) => (tendstoCardNcardDef v : ℝ) * e + 2) fun v _ =>
        ?_).trans_eq ?_
    · have det_eq_lem_342 := dist_triangle (u v) (tendstoCardNcardDef v • y v)
          (tendstoCardNcardDef v • S.IsConvexMeasureExistsPred2 (CombinatoricsGraphNs350 w (N v)) (wittSubspaceDef_758 j) P E)
      rw [CoreArithmeticNs3666.convex_measure_eq_zero_lem] at det_eq_lem_342
      linarith [hu v, mul_le_mul_of_nonneg_left (hd v) (tendstoCardNcardDef v).coe_nonneg]
    · rw [Finset.sum_add_distrib, ← Finset.sum_mul, core_arithmetic_eq_of_sum_lem_70]
      simp
      ring
  exact (dist_triangle4 _ _ _ _).trans ((add_le_add (add_le_add hx (IsSumZmodLePred8.trans sum)) exact).trans_eq
      (by ring))

theorem core_arithmetic_le_lem_6222 (det_eq_lem_278 : CoreArithmeticStruct148) {r ρ : ℝ} (abelianHeightsDef_526 : 0 < r) (he : 2 * e ≤ r)
    (hy : ∀ v, norm_integral_eq_of_measurable_lem (y v) = ρ)
    (hr : ∀ t, norm_integral_eq_of_measurable_lem (S.IsConvexMeasureExistsPred2 (CombinatoricsGraphNs350 w t) (wittSubspaceDef_758 j) P E) = r ∧
        (S.IsConvexMeasureExistsPred2 (CombinatoricsGraphNs350 w t) (wittSubspaceDef_758 j) P E).integrable_integral_eq_of_tendsto_lem = 0) :
    r * ((2 + K / 2) * ρ - 2 * (K + 2) - 4 * e - 1) - K * e ^ 2 - S.κ ≤ norm_integral_eq_of_measurable_lem x.matrix_linear_eq_lem_3254 * r := by
  have hm : PlacedTensorLiouville.mass_2 ((A.tensor_liouville_le_lem_2 P).M.Sub Unit) = 1 := (A.tensor_liouville_le_lem_2 P).mass
  have polynomial_rings_mem_of_has_deriv_deriv_lem := (S.cont P hP).polynomial_rings_mem_of_has_deriv_deriv_lem E _ (wittSubspaceDef_758 j) (fun _ : Unit => false) (fun _ => true)
      (K + 2) N u (P.2 s) deriv_norm_eventually_lem frame
    (by rintro (_ | _) (_ | _) h <;> simp_all) (fun _ => abs_lt_lem_508 j) inj unit
  simp only [← map_intCast P.2, ← matrix_eq_lem_558, card_lt_lem_30, Finset.univ_unique,
      Finset.sum_singleton] at polynomial_rings_mem_of_has_deriv_deriv_lem
  have h_sum_hyp_306 : ∑ v, r * (r - dist (u v) (S.IsConvexMeasureExistsPred2 (CombinatoricsGraphNs350 w (N v)) (wittSubspaceDef_758 j) P E)) - S.κ ≤
      tensorLiouvilleDef_126 (primeDef_4 P.1 (fun v => zmodZmodDef_250 (N v : ZMod P.1)) u (coeffDef_52 (P.2 s)))
               (S.IsConvexMeasureExistsPred2 (CombinatoricsGraphNs350 w s) (wittSubspaceDef_758 j) P E) :=
    (hr 0).1 ▸ polynomial_rings_mem_of_has_deriv_deriv_lem
  have IsConvexMeasureExistsPred58 := sum_le_lem_434 det_eq_lem_278 abelianHeightsDef_526 he (fun v => (hr (N v)).1) hy hd hu
  have sum_ne_zero_of_abs_lem := convex_measure_le_lem_66 (S.IsConvexMeasureExistsPred2 (CombinatoricsGraphNs350 w s) (wittSubspaceDef_758 j) P E)
    (primeDef_4 P.1 (fun v => zmodZmodDef_250 (N v : ZMod P.1)) u (coeffDef_52 (P.2 s))) x
  have cs := (abs_le.1 (abs_le_lem_606 x.matrix_linear_eq_lem_3254 (S.IsConvexMeasureExistsPred2 (CombinatoricsGraphNs350 w s) (wittSubspaceDef_758 j) P E).matrix_linear_eq_lem_3254)).2
  have c₂ := mul_le_mul_of_nonneg_left ((FilteredRingGrading.matrix_linear_le_lem_668 hm _).trans_eq (hr s).1) (convex_measure_eq_zero_lem_728 x.matrix_linear_eq_lem_3254)
  rw [FilteredRingGrading.convex_measure_eq_lem_3122 hm, (hr s).2, mul_zero, sub_zero, convex_measure_eq_lem_500] at cs
  rw [(hr s).1, dist_comm, convex_measure_eq_lem_500] at sum_ne_zero_of_abs_lem
  linarith [mul_le_mul_of_nonneg_left hx abelianHeightsDef_526.le]
end CoreArithmeticNs2532
open CoreArithmeticNs2532

end Arithmetic2.AllDegreesForm.CoreArithmeticNs2854

end

end
