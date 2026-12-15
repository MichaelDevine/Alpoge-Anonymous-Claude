import Mathlib
import Proofs.AbelianHeights.AbelianHeightsNs446AffineHeight
import Proofs.AbelianHeights.AbelianHeightsNs446RingPolynomialRingsLe
import Proofs.ArtinGalois.FFramesFrame
import Proofs.AbelianHeights.CInjExistsPred34
import Proofs.AbelianHeights.AbelianHeightsNs270Abs576

set_option autoImplicit false
set_option maxSynthPendingDepth 3
set_option linter.unusedSectionVars false

namespace AbelianHeightsNs446.C.AbelianHeightsNs270

open AbelianHeightsNs446 AbelianHeightsNs446.F Polynomial WeierstrassCurve.Affine

variable {K : Type} [Field K] [CharZero K] {W : WeierstrassCurve K}

local notation "φ" => algebraMap K (AlgebraicClosure K)

theorem abelian_heights_ne_zero_lem_166 (fr : Frame W) : fr.e 1 - fr.e 0 ≠ 0 :=
  sub_ne_zero.2 (fun h => by have := fr.inj h; simp at this)

theorem abelian_heights_ne_zero_lem_30 (fr : Frame W) : fr.e 2 - fr.e 0 ≠ 0 :=
  sub_ne_zero.2 (fun h => by have := fr.inj h; simp at this)

theorem abelian_heights_ne_zero_lem_326 (fr : Frame W) : fr.e 2 - fr.e 1 ≠ 0 :=
  sub_ne_zero.2 (fun h => by have := fr.inj h; simp at this)

theorem abelian_heights_ne_zero_lem_128 (fr : Frame W) : fr.s ≠ 0 := fun h0 => abelian_heights_ne_zero_lem_166 fr (by rw [← fr.sq, h0]; ring)

theorem abelian_heights_eq_lem_1530 (fr : Frame W) : fr.artinGaloisDef_26 = fr.s ^ 2 := by rw [Frame.artinGaloisDef_26, fr.sq]

theorem abelian_heights_eq_lem_1428 (fr : Frame W) : fr.e 1 = fr.e 0 + fr.s ^ 2 := by linear_combination -fr.sq

theorem abelian_heights_ne_zero_lem_54 (fr : Frame W) : fr.lam = (fr.e 2 - fr.e 0) / fr.s ^ 2 := by rw [Frame.lam, fr.sq]

theorem abelian_heights_ne_zero_lem_220 (fr : Frame W) : fr.lam ≠ 0 := div_ne_zero (abelian_heights_ne_zero_lem_30 fr) (abelian_heights_ne_zero_lem_166 fr)

theorem abelian_heights_eq_zero_lem_146 (fr : Frame W) : fr.lam ≠ 1 := by
  intro h
  rw [Frame.lam, div_eq_one_iff_eq (abelian_heights_ne_zero_lem_166 fr)] at h
  exact abelian_heights_ne_zero_lem_326 fr (by linear_combination h)

theorem abelian_heights_eq_zero_lem_226 (fr : Frame W) (i : Fin 3) :
    4 * fr.e i ^ 3 + φ W.b₂ * fr.e i ^ 2 + 2 * φ W.b₄ * fr.e i + φ W.b₆ = 0 := by
  have := fr.root i
  simp only [Cubic.toPoly, WeierstrassCurve.twoTorsionPolynomial, map_add, map_mul, map_pow, aeval_C,
    aeval_X, map_ofNat] at this
  exact this

theorem abelian_heights_eq_lem_2198 (fr : Frame W) :
    φ W.a₂ = -(fr.e 0 + fr.e 1 + fr.e 2) - φ W.a₁ ^ 2 / 4 ∧
      φ W.a₄ = (fr.e 0 * fr.e 1 + fr.e 0 * fr.e 2 + fr.e 1 * fr.e 2) - φ W.a₁ * φ W.a₃ / 2 ∧
        φ W.a₆ = -(fr.e 0 * fr.e 1 * fr.e 2) - φ W.a₃ ^ 2 / 4 := by
  have abelianHeightsDef_526 := abelian_heights_eq_zero_lem_226 fr 0
  have r1 := abelian_heights_eq_zero_lem_226 fr 1
  have r2 := abelian_heights_eq_zero_lem_226 fr 2
  have h_step_hyp_48100 := abelian_heights_ne_zero_lem_166 fr
  have h_le_hyp_11598 := abelian_heights_ne_zero_lem_30 fr
  have h21 := abelian_heights_ne_zero_lem_326 fr
  have h_step_hyp_40050 : 4 * (fr.e 1 ^ 2 + fr.e 1 * fr.e 0 + fr.e 0 ^ 2) + φ W.b₂ * (fr.e 1 + fr.e 0) +
      2 * φ W.b₄ = 0 := mul_left_cancel₀ h_step_hyp_48100 (by linear_combination r1 - abelianHeightsDef_526)
  have h_step_hyp_10534 : 4 * (fr.e 2 ^ 2 + fr.e 2 * fr.e 0 + fr.e 0 ^ 2) + φ W.b₂ * (fr.e 2 + fr.e 0) +
      2 * φ W.b₄ = 0 := mul_left_cancel₀ h_le_hyp_11598 (by linear_combination r2 - abelianHeightsDef_526)
  have q : 4 * (fr.e 0 + fr.e 1 + fr.e 2) + φ W.b₂ = 0 :=
    mul_left_cancel₀ h21 (by linear_combination h_step_hyp_10534 - h_step_hyp_40050)
  have hb2 : φ W.b₂ = φ W.a₁ ^ 2 + 4 * φ W.a₂ := by
    simp only [WeierstrassCurve.b₂, map_add, map_mul, map_pow, map_ofNat]
  have h_step_hyp_38566 : φ W.b₄ = 2 * φ W.a₄ + φ W.a₁ * φ W.a₃ := by
    simp only [WeierstrassCurve.b₄, map_add, map_mul, map_ofNat]
  have h_step_hyp_34224 : φ W.b₆ = φ W.a₃ ^ 2 + 4 * φ W.a₆ := by
    simp only [WeierstrassCurve.b₆, map_add, map_mul, map_pow, map_ofNat]
  rw [hb2, h_step_hyp_38566, h_step_hyp_34224] at abelianHeightsDef_526
  rw [hb2, h_step_hyp_38566] at h_step_hyp_40050
  rw [hb2] at q
  have v2 : φ W.a₂ = -(fr.e 0 + fr.e 1 + fr.e 2) - φ W.a₁ ^ 2 / 4 := by linear_combination q / 4
  have matrix_linear_le_lem_1238 : φ W.a₄ = (fr.e 0 * fr.e 1 + fr.e 0 * fr.e 2 + fr.e 1 * fr.e 2) - φ W.a₁ * φ W.a₃ / 2 := by
    rw [v2] at h_step_hyp_40050; linear_combination h_step_hyp_40050 / 4
  refine ⟨v2, matrix_linear_le_lem_1238, ?_⟩
  rw [v2, matrix_linear_le_lem_1238] at abelianHeightsDef_526
  linear_combination abelianHeightsDef_526 / 4

local notation "AlgClosureLoc6" => AlgebraicClosure K

theorem abelian_heights_eq_lem_542 : (W.toAffine⁄AlgClosureLoc6).a₁ = φ W.a₁ := rfl
theorem abelian_heights_eq_lem_1142 : (W.toAffine⁄AlgClosureLoc6).a₂ = φ W.a₂ := rfl
theorem abelian_heights_eq_lem_2592 : (W.toAffine⁄AlgClosureLoc6).a₃ = φ W.a₃ := rfl
theorem abelian_heights_eq_lem_2868 : (W.toAffine⁄AlgClosureLoc6).a₄ = φ W.a₄ := rfl
theorem abelian_heights_eq_zero_lem_82 : (W.toAffine⁄AlgClosureLoc6).a₆ = φ W.a₆ := rfl

theorem abelian_heights_eq_zero_lem_102 (l : AlgClosureLoc6) : (CoreArithmeticNs2748 l).toAffine.a₁ = 0 := rfl
theorem abelian_heights_eq_zero_lem_180 (l : AlgClosureLoc6) : (CoreArithmeticNs2748 l).toAffine.a₂ = -(1 + l) := rfl
theorem abelian_heights_eq_zero_lem_32 (l : AlgClosureLoc6) : (CoreArithmeticNs2748 l).toAffine.a₃ = 0 := rfl
theorem abelian_heights_eq_zero_lem_166 (l : AlgClosureLoc6) : (CoreArithmeticNs2748 l).toAffine.a₄ = l := rfl
theorem abelian_heights_eq_zero_lem_96 (l : AlgClosureLoc6) : (CoreArithmeticNs2748 l).toAffine.a₆ = 0 := rfl

theorem abelian_heights_ne_zero_lem_228 (l : AlgClosureLoc6) : (CoreArithmeticNs2748 l).toAffine.Δ = 16 * l ^ 2 * (l - 1) ^ 2 := by
  simp only [CoreArithmeticNs2748, polynomial_rings_le_lem_2, WeierstrassCurve.Δ, WeierstrassCurve.b₂, WeierstrassCurve.b₄,
    WeierstrassCurve.b₆, WeierstrassCurve.b₈]
  ring

theorem abelian_heights_iff_lem_154 (fr : Frame W) : (CoreArithmeticNs2748 fr.lam).toAffine.Δ ≠ 0 := by
  rw [abelian_heights_ne_zero_lem_228]
  exact mul_ne_zero (mul_ne_zero (by norm_num) (pow_ne_zero 2 (abelian_heights_ne_zero_lem_220 fr)))
    (pow_ne_zero 2 (sub_ne_zero.2 (abelian_heights_eq_zero_lem_146 fr)))

theorem abelian_heights_iff_lem_148 (fr : Frame W) (x y : AlgClosureLoc6) :
    (W.toAffine⁄AlgClosureLoc6).Equation x y ↔ (CoreArithmeticNs2748 fr.lam).toAffine.Equation (fr.X x) (fr.Y x y) := by
  obtain ⟨h2, h4, core_arithmetic_eq_lem_23628⟩ := abelian_heights_eq_lem_2198 fr
  have hs := abelian_heights_ne_zero_lem_128 fr
  have I : (y ^ 2 + φ W.a₁ * x * y + φ W.a₃ * y) - (x ^ 3 + φ W.a₂ * x ^ 2 + φ W.a₄ * x + φ W.a₆) =
      fr.s ^ 6 * ((fr.Y x y) ^ 2 - ((fr.X x) ^ 3 + (-(1 + fr.lam)) * (fr.X x) ^ 2 + fr.lam * fr.X x)) := by
    simp only [Frame.X, Frame.Y, abelian_heights_eq_lem_1530, abelian_heights_ne_zero_lem_54]
    rw [h2, h4, core_arithmetic_eq_lem_23628, abelian_heights_eq_lem_1428]
    field_simp
    ring
  rw [equation_iff, equation_iff, abelian_heights_eq_lem_542, abelian_heights_eq_lem_1142, abelian_heights_eq_lem_2592, abelian_heights_eq_lem_2868, abelian_heights_eq_zero_lem_82, abelian_heights_eq_zero_lem_102, abelian_heights_eq_zero_lem_180, abelian_heights_eq_zero_lem_32, abelian_heights_eq_zero_lem_166, abelian_heights_eq_zero_lem_96]
  constructor
  · intro h
    have h0 : fr.s ^ 6 * ((fr.Y x y) ^ 2 - ((fr.X x) ^ 3 + (-(1 + fr.lam)) * (fr.X x) ^ 2 +
        fr.lam * fr.X x)) = 0 := by rw [← I]; linear_combination h
    rcases mul_eq_zero.1 h0 with h0 | h0
    · exact absurd h0 (pow_ne_zero 6 hs)
    · linear_combination h0
  · intro h
    linear_combination I + fr.s ^ 6 * h

theorem abelian_heights_ne_zero_lem_388 [W.IsElliptic] : (W.toAffine⁄AlgClosureLoc6).Δ ≠ 0 := by
  rw [show (W.toAffine⁄AlgClosureLoc6).Δ = φ W.Δ from WeierstrassCurve.map_Δ _ _]
  exact (_root_.map_ne_zero _).2 W.isUnit_Δ.ne_zero

theorem abelian_heights_prop_lem_70 (fr : Frame W) (x y : AlgClosureLoc6) (h : (W.toAffine⁄AlgClosureLoc6).Nonsingular x y) :
    (CoreArithmeticNs2748 fr.lam).toAffine.Nonsingular (fr.X x) (fr.Y x y) :=
  (equation_iff_nonsingular_of_Δ_ne_zero (abelian_heights_iff_lem_154 fr)).1 ((abelian_heights_iff_lem_148 fr x y).1 h.1)

theorem abelian_heights_prop_lem_476 [W.IsElliptic] (fr : Frame W) (x y : AlgClosureLoc6)
    (h : (CoreArithmeticNs2748 fr.lam).toAffine.Nonsingular (fr.X x) (fr.Y x y)) : (W.toAffine⁄AlgClosureLoc6).Nonsingular x y :=
  (equation_iff_nonsingular_of_Δ_ne_zero abelian_heights_ne_zero_lem_388).1 ((abelian_heights_iff_lem_148 fr x y).2 h.1)

theorem abelian_heights_eq_lem_3178 (fr : Frame W) (x y : AlgClosureLoc6) :
    fr.Y x ((W.toAffine⁄AlgClosureLoc6).negY x y) = (CoreArithmeticNs2748 fr.lam).toAffine.negY (fr.X x) (fr.Y x y) := by
  have hs := abelian_heights_ne_zero_lem_128 fr
  simp only [negY, Frame.Y, abelian_heights_eq_lem_1530, abelian_heights_eq_lem_542, abelian_heights_eq_lem_2592, abelian_heights_eq_zero_lem_102, abelian_heights_eq_zero_lem_32]
  field_simp
  ring

theorem inj_eq_lem_50 (fr : Frame W) : Function.Injective fr.X := by
  intro a b h
  simp only [Frame.X, abelian_heights_eq_lem_1530] at h
  exact sub_left_injective ((div_left_inj' (pow_ne_zero 2 (abelian_heights_ne_zero_lem_128 fr))).1 h)

theorem inj_eq_lem_492 (fr : Frame W) (x : AlgClosureLoc6) : Function.Injective (fr.Y x) := by
  intro a b h
  simp only [Frame.Y] at h
  have h' := (div_left_inj' (mul_ne_zero (by rw [abelian_heights_eq_lem_1530]; exact pow_ne_zero 2 (abelian_heights_ne_zero_lem_128 fr)) (abelian_heights_ne_zero_lem_128 fr))).1 h
  exact add_right_cancel h'

theorem abelian_heights_eq_lem_2922 (fr : Frame W) (x1 core_arithmetic_le_lem_5742 t : AlgClosureLoc6) :
    fr.X ((W.toAffine⁄AlgClosureLoc6).addX x1 core_arithmetic_le_lem_5742 t) =
      (CoreArithmeticNs2748 fr.lam).toAffine.addX (fr.X x1) (fr.X core_arithmetic_le_lem_5742) ((t + φ W.a₁ / 2) / fr.s) := by
  obtain ⟨h2, -, -⟩ := abelian_heights_eq_lem_2198 fr
  have hs := abelian_heights_ne_zero_lem_128 fr
  simp only [addX, Frame.X, abelian_heights_eq_lem_1530, abelian_heights_ne_zero_lem_54, abelian_heights_eq_lem_542, abelian_heights_eq_lem_1142, abelian_heights_eq_zero_lem_102, abelian_heights_eq_zero_lem_180]
  rw [h2, abelian_heights_eq_lem_1428]
  field_simp
  ring

theorem abelian_heights_eq_lem_1856 (fr : Frame W) (x1 core_arithmetic_le_lem_5742 core_arithmetic_le_lem_1694 t : AlgClosureLoc6) :
    fr.Y ((W.toAffine⁄AlgClosureLoc6).addX x1 core_arithmetic_le_lem_5742 t) ((W.toAffine⁄AlgClosureLoc6).addY x1 core_arithmetic_le_lem_5742 core_arithmetic_le_lem_1694 t) =
      (CoreArithmeticNs2748 fr.lam).toAffine.addY (fr.X x1) (fr.X core_arithmetic_le_lem_5742) (fr.Y x1 core_arithmetic_le_lem_1694) ((t + φ W.a₁ / 2) / fr.s) := by
  obtain ⟨h2, -, -⟩ := abelian_heights_eq_lem_2198 fr
  have hs := abelian_heights_ne_zero_lem_128 fr
  simp only [addY, negAddY, negY, addX, Frame.X, Frame.Y, abelian_heights_eq_lem_1530, abelian_heights_ne_zero_lem_54, abelian_heights_eq_lem_542, abelian_heights_eq_lem_1142, abelian_heights_eq_lem_2592, abelian_heights_eq_zero_lem_102,
    abelian_heights_eq_zero_lem_180, abelian_heights_eq_zero_lem_32]
  rw [h2, abelian_heights_eq_lem_1428]
  field_simp
  ring

theorem abelian_heights_eq_lem_2390 (fr : Frame W) (x1 core_arithmetic_le_lem_5742 core_arithmetic_le_lem_1694 y2 : AlgClosureLoc6) (h1 : (W.toAffine⁄AlgClosureLoc6).Equation x1 core_arithmetic_le_lem_1694)
    (h2 : (W.toAffine⁄AlgClosureLoc6).Equation core_arithmetic_le_lem_5742 y2) (hxy : ¬(x1 = core_arithmetic_le_lem_5742 ∧ core_arithmetic_le_lem_1694 = (W.toAffine⁄AlgClosureLoc6).negY core_arithmetic_le_lem_5742 y2)) :
    (CoreArithmeticNs2748 fr.lam).toAffine.slope (fr.X x1) (fr.X core_arithmetic_le_lem_5742) (fr.Y x1 core_arithmetic_le_lem_1694) (fr.Y core_arithmetic_le_lem_5742 y2) =
      ((W.toAffine⁄AlgClosureLoc6).slope x1 core_arithmetic_le_lem_5742 core_arithmetic_le_lem_1694 y2 + φ W.a₁ / 2) / fr.s := by
  have hs := abelian_heights_ne_zero_lem_128 fr
  by_cases hx : x1 = core_arithmetic_le_lem_5742
  · have hy : core_arithmetic_le_lem_1694 ≠ (W.toAffine⁄AlgClosureLoc6).negY core_arithmetic_le_lem_5742 y2 := fun h => hxy ⟨hx, h⟩
    have h_step_hyp_19990 : core_arithmetic_le_lem_1694 = y2 := Y_eq_of_Y_ne h1 h2 hx hy
    subst hx
    subst h_step_hyp_19990
    have hY : fr.Y x1 core_arithmetic_le_lem_1694 ≠ (CoreArithmeticNs2748 fr.lam).toAffine.negY (fr.X x1) (fr.Y x1 core_arithmetic_le_lem_1694) := by
      rw [← abelian_heights_eq_lem_3178]
      exact fun h => hy (inj_eq_lem_492 fr x1 h)
    rw [slope_of_Y_ne rfl hY, slope_of_Y_ne rfl hy]
    have hL : fr.Y x1 core_arithmetic_le_lem_1694 - (CoreArithmeticNs2748 fr.lam).toAffine.negY (fr.X x1) (fr.Y x1 core_arithmetic_le_lem_1694) =
        (core_arithmetic_le_lem_1694 - (W.toAffine⁄AlgClosureLoc6).negY x1 core_arithmetic_le_lem_1694) / fr.s ^ 3 := by
      simp only [negY, Frame.Y, abelian_heights_eq_lem_1530, abelian_heights_eq_lem_542, abelian_heights_eq_lem_2592, abelian_heights_eq_zero_lem_102, abelian_heights_eq_zero_lem_32]
      field_simp
      ring
    have h_step_hyp_43102 : core_arithmetic_le_lem_1694 - (W.toAffine⁄AlgClosureLoc6).negY x1 core_arithmetic_le_lem_1694 = 2 * core_arithmetic_le_lem_1694 + φ W.a₁ * x1 + φ W.a₃ := by
      simp only [negY, abelian_heights_eq_lem_542, abelian_heights_eq_lem_2592]
      ring
    have hD : core_arithmetic_le_lem_1694 - (W.toAffine⁄AlgClosureLoc6).negY x1 core_arithmetic_le_lem_1694 ≠ 0 := sub_ne_zero.2 hy
    rw [hL]
    generalize h_eq_hyp_986 : core_arithmetic_le_lem_1694 - (W.toAffine⁄AlgClosureLoc6).negY x1 core_arithmetic_le_lem_1694 = D at hD h_step_hyp_43102 ⊢
    obtain ⟨c2, combinatoricsGraphDef_634, -⟩ := abelian_heights_eq_lem_2198 fr
    simp only [Frame.X, Frame.Y, abelian_heights_eq_lem_1530, abelian_heights_ne_zero_lem_54, abelian_heights_eq_lem_542, abelian_heights_eq_lem_1142, abelian_heights_eq_lem_2868, abelian_heights_eq_zero_lem_102, abelian_heights_eq_zero_lem_180, abelian_heights_eq_zero_lem_166]
    rw [c2, combinatoricsGraphDef_634, abelian_heights_eq_lem_1428]
    field_simp
    subst h_step_hyp_43102
    ring
  · have hX : fr.X x1 ≠ fr.X core_arithmetic_le_lem_5742 := fun h => hx (inj_eq_lem_50 fr h)
    have hd : x1 - core_arithmetic_le_lem_5742 ≠ 0 := sub_ne_zero.2 hx
    rw [slope_of_X_ne hX, slope_of_X_ne hx]
    have h_mem_hyp_2866 : fr.X x1 - fr.X core_arithmetic_le_lem_5742 = (x1 - core_arithmetic_le_lem_5742) / fr.s ^ 2 := by
      simp only [Frame.X, abelian_heights_eq_lem_1530]
      field_simp
      ring
    have h_tot_deg_le_hyp_96 : fr.Y x1 core_arithmetic_le_lem_1694 - fr.Y core_arithmetic_le_lem_5742 y2 = ((core_arithmetic_le_lem_1694 - y2) + φ W.a₁ * (x1 - core_arithmetic_le_lem_5742) / 2) / fr.s ^ 3 := by
      simp only [Frame.Y, abelian_heights_eq_lem_1530]
      field_simp
      ring
    rw [h_mem_hyp_2866, h_tot_deg_le_hyp_96]
    generalize x1 - core_arithmetic_le_lem_5742 = u at hd ⊢
    generalize core_arithmetic_le_lem_1694 - y2 = v
    field_simp

open Classical in
theorem abs_eq_lem_104 (fr : Frame W) : fr.IsConvexMeasureExistsPred2 = absDef_576 fr.X fr.Y (abelian_heights_prop_lem_70 fr) := by
  funext P
  rcases P with _ | ⟨x, y, h⟩
  · rfl
  · show (if h' : (CoreArithmeticNs2748 fr.lam).toAffine.Nonsingular (fr.X x) (fr.Y x y) then
        (Point.some _ _ h' : (CoreArithmeticNs2748 fr.lam).toAffine.Point) else 0) = _
    rw [dif_pos (abelian_heights_prop_lem_70 fr x y h)]
    rfl

theorem bij_eq_lem_48 (fr : Frame W) (P Q : ArtinGaloisNs1088 W) : fr.IsConvexMeasureExistsPred2 (P + Q) = fr.IsConvexMeasureExistsPred2 P + fr.IsConvexMeasureExistsPred2 Q := by
  rw [abs_eq_lem_104]
  exact abelian_heights_prop_of_inj_lem_6 fr.X fr.Y (fun t => (t + φ W.a₁ / 2) / fr.s) (abelian_heights_prop_lem_70 fr) (abelian_heights_eq_lem_3178 fr) (inj_eq_lem_50 fr)
    (inj_eq_lem_492 fr) (abelian_heights_eq_lem_2390 fr) (abelian_heights_eq_lem_2922 fr) (abelian_heights_eq_lem_1856 fr) P Q

theorem bij_abs_eq_lem_6 [W.IsElliptic] (fr : Frame W) : Function.Bijective fr.IsConvexMeasureExistsPred2 := by
  rw [abs_eq_lem_104]
  refine ⟨inj_prop_lem_18 fr.X fr.Y (abelian_heights_prop_lem_70 fr) (inj_eq_lem_50 fr) (inj_eq_lem_492 fr), ?_⟩
  rintro (_ | ⟨u, v, h⟩)
  · exact ⟨0, rfl⟩
  · have hs := abelian_heights_ne_zero_lem_128 fr
    have hX : fr.X (fr.s ^ 2 * u + fr.e 0) = u := by
      simp only [Frame.X, abelian_heights_eq_lem_1530]
      field_simp
      ring
    have hY : fr.Y (fr.s ^ 2 * u + fr.e 0)
        (fr.s ^ 3 * v - (φ W.a₁ * (fr.s ^ 2 * u + fr.e 0) + φ W.a₃) / 2) = v := by
      simp only [Frame.Y, abelian_heights_eq_lem_1530]
      field_simp
      ring
    have hns : (CoreArithmeticNs2748 fr.lam).toAffine.Nonsingular (fr.X (fr.s ^ 2 * u + fr.e 0))
        (fr.Y (fr.s ^ 2 * u + fr.e 0)
          (fr.s ^ 3 * v - (φ W.a₁ * (fr.s ^ 2 * u + fr.e 0) + φ W.a₃) / 2)) := by
      rw [hX, hY]
      exact h
    refine ⟨.some _ _ (abelian_heights_prop_lem_476 fr _ _ hns), ?_⟩
    rw [abelian_heights_eq_lem_354]
    simp only [Point.some.injEq]
    exact ⟨hX, hY⟩

theorem abelian_heights_eq_lem_3174 (l : AlgClosureLoc6) : (CoreArithmeticNs2748 l).c₄ = 16 * (l ^ 2 - l + 1) := by
  simp only [CoreArithmeticNs2748, polynomial_rings_le_lem_2, WeierstrassCurve.c₄, WeierstrassCurve.b₂, WeierstrassCurve.b₄]
  ring

theorem abelian_heights_ne_zero_lem_102 (l : AlgClosureLoc6) : (CoreArithmeticNs2748 l).Δ = 16 * l ^ 2 * (l - 1) ^ 2 := by
  simp only [CoreArithmeticNs2748, polynomial_rings_le_lem_2, WeierstrassCurve.Δ, WeierstrassCurve.b₂, WeierstrassCurve.b₄,
    WeierstrassCurve.b₆, WeierstrassCurve.b₈]
  ring

theorem abelian_heights_eq_lem_1720 (a s l : AlgClosureLoc6) (hs : s ≠ 0) (h_ne_zero_hyp_608 : l ≠ 0) (val_fld_1682 : l - 1 ≠ 0) :
    (16 * ((a + (a + s ^ 2) + (a + l * s ^ 2)) ^ 2 -
        3 * (a * (a + s ^ 2) + a * (a + l * s ^ 2) + (a + s ^ 2) * (a + l * s ^ 2)))) ^ 3 /
      (16 * ((a + s ^ 2 - a) * (a + l * s ^ 2 - a) * (a + l * s ^ 2 - (a + s ^ 2))) ^ 2) =
    (16 * (l ^ 2 - l + 1)) ^ 3 / (16 * l ^ 2 * (l - 1) ^ 2) := by
  have e : (a + s ^ 2 - a) * (a + l * s ^ 2 - a) * (a + l * s ^ 2 - (a + s ^ 2)) =
      s ^ 2 * (l * s ^ 2) * ((l - 1) * s ^ 2) := by ring
  have h1 : (16 : AlgClosureLoc6) * ((a + s ^ 2 - a) * (a + l * s ^ 2 - a) * (a + l * s ^ 2 - (a + s ^ 2))) ^ 2 ≠ 0 := by
    rw [e]
    exact mul_ne_zero (by norm_num) (pow_ne_zero 2 (mul_ne_zero (mul_ne_zero (pow_ne_zero 2 hs)
      (mul_ne_zero h_ne_zero_hyp_608 (pow_ne_zero 2 hs))) (mul_ne_zero val_fld_1682 (pow_ne_zero 2 hs))))
  have h2 : (16 : AlgClosureLoc6) * l ^ 2 * (l - 1) ^ 2 ≠ 0 :=
    mul_ne_zero (mul_ne_zero (by norm_num) (pow_ne_zero 2 h_ne_zero_hyp_608)) (pow_ne_zero 2 val_fld_1682)
  rw [div_eq_div_iff h1 h2]
  ring

theorem abelian_heights_eq_lem_2684 [W.IsElliptic] (fr : Frame W) :
    φ W.j = (CoreArithmeticNs2748 fr.lam).c₄ ^ 3 / (CoreArithmeticNs2748 fr.lam).Δ := by
  obtain ⟨h2, h4, core_arithmetic_eq_lem_23628⟩ := abelian_heights_eq_lem_2198 fr
  have hs := abelian_heights_ne_zero_lem_128 fr
  have hj : W.j = W.c₄ ^ 3 / W.Δ := by
    have hu : W.Δ ≠ 0 := W.isUnit_Δ.ne_zero
    rw [WeierstrassCurve.j, Units.val_inv_eq_inv_val, WeierstrassCurve.coe_Δ']
    field_simp
  have h_eq_hyp_1426 : φ W.c₄ = 16 * ((fr.e 0 + fr.e 1 + fr.e 2) ^ 2 -
      3 * (fr.e 0 * fr.e 1 + fr.e 0 * fr.e 2 + fr.e 1 * fr.e 2)) := by
    simp only [WeierstrassCurve.c₄, WeierstrassCurve.b₂, WeierstrassCurve.b₄, map_add, map_sub,
      map_mul, map_pow, map_ofNat]
    rw [h2, h4]
    ring
  have hD : φ W.Δ = 16 * ((fr.e 1 - fr.e 0) * (fr.e 2 - fr.e 0) * (fr.e 2 - fr.e 1)) ^ 2 := by
    simp only [WeierstrassCurve.Δ, WeierstrassCurve.b₂, WeierstrassCurve.b₄, WeierstrassCurve.b₆,
      WeierstrassCurve.b₈, map_add, map_sub, map_neg, map_mul, map_pow, map_ofNat]
    rw [h2, h4, core_arithmetic_eq_lem_23628]
    ring
  have matrix_linear_eq_lem_6442 : fr.e 2 = fr.e 0 + fr.lam * fr.s ^ 2 := by
    rw [abelian_heights_ne_zero_lem_54]
    field_simp
    ring
  have val_fld_1682 : fr.lam - 1 ≠ 0 := sub_ne_zero.2 (abelian_heights_eq_zero_lem_146 fr)
  rw [hj, map_div₀, map_pow, h_eq_hyp_1426, hD, abelian_heights_eq_lem_1428, matrix_linear_eq_lem_6442, abelian_heights_eq_lem_3174, abelian_heights_ne_zero_lem_102]
  exact abelian_heights_eq_lem_1720 (fr.e 0) fr.s fr.lam hs (abelian_heights_ne_zero_lem_220 fr) val_fld_1682

theorem abelian_heights_eq_lem_2122 (fr : Frame W) (σ : AlgClosureLoc6 ≃ₐ[K] AlgClosureLoc6) (hσ : ∀ i, σ (fr.e i) = fr.e i) (P : ArtinGaloisNs1088 W) :
    wittSubspaceDef_1026 (fr.IsConvexMeasureExistsPred2 (galois_mem_lem_4 W σ P)) = σ (wittSubspaceDef_1026 (fr.IsConvexMeasureExistsPred2 P)) ∧
      F.absDef_186 (fr.IsConvexMeasureExistsPred2 (galois_mem_lem_4 W σ P)) = σ fr.s / fr.s * σ (F.absDef_186 (fr.IsConvexMeasureExistsPred2 P)) := by
  rcases P with _ | ⟨x, y, h⟩
  · refine ⟨?_, ?_⟩
    · show (0 : AlgClosureLoc6) = σ 0
      rw [map_zero]
    · show (0 : AlgClosureLoc6) = σ fr.s / fr.s * σ 0
      rw [map_zero, mul_zero]
  · have hs := abelian_heights_ne_zero_lem_128 fr
    have h_ne_zero_hyp_1246 : σ fr.s ≠ 0 := (_root_.map_ne_zero σ).2 hs
    rw [abs_eq_lem_104]
    show wittSubspaceDef_1026 (absDef_576 fr.X fr.Y (abelian_heights_prop_lem_70 fr) (Point.some _ _ _)) = σ (wittSubspaceDef_1026 (absDef_576 fr.X fr.Y (abelian_heights_prop_lem_70 fr) (Point.some x y h))) ∧ _
    rw [abelian_heights_eq_lem_354, abelian_heights_eq_lem_354]
    show fr.X (σ x) = σ (fr.X x) ∧ fr.Y (σ x) (σ y) = σ fr.s / fr.s * σ (fr.Y x y)
    refine ⟨?_, ?_⟩
    · simp only [Frame.X, Frame.artinGaloisDef_26, map_div₀, map_sub, hσ]
    · simp only [Frame.Y, Frame.artinGaloisDef_26, map_div₀, map_sub, map_add, map_mul, hσ, AlgEquiv.commutes,
        map_ofNat]
      field_simp

end AbelianHeightsNs446.C.AbelianHeightsNs270

namespace AbelianHeightsNs446.C

open AbelianHeightsNs446 AbelianHeightsNs446.F AbelianHeightsNs446.C.AbelianHeightsNs270

theorem abelian_heights_eq_lem_454 : AbelianHeightsNs446.C.AbelianHeightsStruct194 := fun _ _ _ _ _ fr => ⟨abelian_heights_ne_zero_lem_220 fr, abelian_heights_eq_zero_lem_146 fr⟩

theorem abelian_heights_eq_lem_3244 : AbelianHeightsNs446.C.BijStruct2 := fun _ _ _ _ _ fr => ⟨abelian_heights_prop_lem_70 fr, bij_eq_lem_48 fr, bij_abs_eq_lem_6 fr⟩

theorem abelian_heights_eq_lem_3110 : AbelianHeightsNs446.C.AbelianHeightsStruct46 := fun _ _ _ _ _ fr σ hσ P => abelian_heights_eq_lem_2122 fr σ hσ P

theorem abelian_heights_eq_lem_2372 : AbelianHeightsNs446.C.AbelianHeightsStruct168 := fun _ _ _ _ _ fr => abelian_heights_eq_lem_2684 fr

end AbelianHeightsNs446.C
