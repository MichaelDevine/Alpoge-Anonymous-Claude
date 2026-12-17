import Mathlib
import Proofs.Weierstrass.WeierstrassNumberFieldPoly
import Proofs.Weierstrass.WeierstrassDerivationMvpoly4
import Proofs.Weierstrass.WeierstrassGaloisIntermediateField
import Proofs.Weierstrass.WeierstrassNumberFieldValuation
import Proofs.Weierstrass.WeierstrassMod

set_option autoImplicit false
set_option maxSynthPendingDepth 3
set_option linter.unusedSectionVars false

namespace aux_sym_8266.C.AuxNs3161

open aux_sym_8266 aux_sym_8266.F Polynomial WeierstrassCurve.Affine

variable {K : Type} [Field K] [CharZero K] {W : WeierstrassCurve K}

local notation "φ" => algebraMap K (AlgebraicClosure K)

theorem aux_ne_zero_lem_496 (fr : Frame W) : fr.e 1 - fr.e 0 ≠ 0 :=
  sub_ne_zero.2 (fun h => by have := fr.inj h; simp at this)

theorem aux_ne_zero_lem_162 (fr : Frame W) : fr.e 2 - fr.e 0 ≠ 0 :=
  sub_ne_zero.2 (fun h => by have := fr.inj h; simp at this)

theorem aux_ne_zero_lem_1009 (fr : Frame W) : fr.e 2 - fr.e 1 ≠ 0 :=
  sub_ne_zero.2 (fun h => by have := fr.inj h; simp at this)

theorem aux_ne_zero_lem_425 (fr : Frame W) : fr.s ≠ 0 := fun h0 => aux_ne_zero_lem_496 fr (by rw [← fr.sq, h0]; ring)

theorem aux_eq_lem_7681 (fr : Frame W) : fr.aux_sym_165 = fr.s ^ 2 := by rw [Frame.aux_sym_165, fr.sq]

theorem aux_eq_lem_7158 (fr : Frame W) : fr.e 1 = fr.e 0 + fr.s ^ 2 := by linear_combination -fr.sq

theorem aux_eq_lem_3395 (fr : Frame W) : fr.lam = (fr.e 2 - fr.e 0) / fr.s ^ 2 := by rw [Frame.lam, fr.sq]

theorem aux_ne_zero_lem_707 (fr : Frame W) : fr.lam ≠ 0 := div_ne_zero (aux_ne_zero_lem_162 fr) (aux_ne_zero_lem_496 fr)

theorem aux_ne_lem_143 (fr : Frame W) : fr.lam ≠ 1 := by
  intro h
  rw [Frame.lam, div_eq_one_iff_eq (aux_ne_zero_lem_496 fr)] at h
  exact aux_ne_zero_lem_1009 fr (by linear_combination h)

theorem aux_eq_zero_lem_1963 (fr : Frame W) (i : Fin 3) :
    4 * fr.e i ^ 3 + φ W.b₂ * fr.e i ^ 2 + 2 * φ W.b₄ * fr.e i + φ W.b₆ = 0 := by
  have := fr.root i
  simp only [Cubic.toPoly, WeierstrassCurve.twoTorsionPolynomial, map_add, map_mul, map_pow, aeval_C,
    aeval_X, map_ofNat] at this
  exact this

theorem aux_eq_lem_11359 (fr : Frame W) :
    φ W.a₂ = -(fr.e 0 + fr.e 1 + fr.e 2) - φ W.a₁ ^ 2 / 4 ∧
      φ W.a₄ = (fr.e 0 * fr.e 1 + fr.e 0 * fr.e 2 + fr.e 1 * fr.e 2) - φ W.a₁ * φ W.a₃ / 2 ∧
        φ W.a₆ = -(fr.e 0 * fr.e 1 * fr.e 2) - φ W.a₃ ^ 2 / 4 := by
  have aux_sym_6612 := aux_eq_zero_lem_1963 fr 0
  have r1 := aux_eq_zero_lem_1963 fr 1
  have r2 := aux_eq_zero_lem_1963 fr 2
  have h_step_42554 := aux_ne_zero_lem_496 fr
  have h_step_41701 := aux_ne_zero_lem_162 fr
  have h21 := aux_ne_zero_lem_1009 fr
  have h_step_35336 : 4 * (fr.e 1 ^ 2 + fr.e 1 * fr.e 0 + fr.e 0 ^ 2) + φ W.b₂ * (fr.e 1 + fr.e 0) +
      2 * φ W.b₄ = 0 := mul_left_cancel₀ h_step_42554 (by linear_combination r1 - aux_sym_6612)
  have h_step_9258 : 4 * (fr.e 2 ^ 2 + fr.e 2 * fr.e 0 + fr.e 0 ^ 2) + φ W.b₂ * (fr.e 2 + fr.e 0) +
      2 * φ W.b₄ = 0 := mul_left_cancel₀ h_step_41701 (by linear_combination r2 - aux_sym_6612)
  have q : 4 * (fr.e 0 + fr.e 1 + fr.e 2) + φ W.b₂ = 0 :=
    mul_left_cancel₀ h21 (by linear_combination h_step_9258 - h_step_35336)
  have hb2 : φ W.b₂ = φ W.a₁ ^ 2 + 4 * φ W.a₂ := by
    simp only [WeierstrassCurve.b₂, map_add, map_mul, map_pow, map_ofNat]
  have h_step_34045 : φ W.b₄ = 2 * φ W.a₄ + φ W.a₁ * φ W.a₃ := by
    simp only [WeierstrassCurve.b₄, map_add, map_mul, map_ofNat]
  have h_step_30172 : φ W.b₆ = φ W.a₃ ^ 2 + 4 * φ W.a₆ := by
    simp only [WeierstrassCurve.b₆, map_add, map_mul, map_pow, map_ofNat]
  rw [hb2, h_step_34045, h_step_30172] at aux_sym_6612
  rw [hb2, h_step_34045] at h_step_35336
  rw [hb2] at q
  have v2 : φ W.a₂ = -(fr.e 0 + fr.e 1 + fr.e 2) - φ W.a₁ ^ 2 / 4 := by linear_combination q / 4
  have aux_sym_5719 : φ W.a₄ = (fr.e 0 * fr.e 1 + fr.e 0 * fr.e 2 + fr.e 1 * fr.e 2) - φ W.a₁ * φ W.a₃ / 2 := by
    rw [v2] at h_step_35336; linear_combination h_step_35336 / 4
  refine ⟨v2, aux_sym_5719, ?_⟩
  rw [v2, aux_sym_5719] at aux_sym_6612
  linear_combination aux_sym_6612 / 4

local notation "w702044" => AlgebraicClosure K

theorem aux_eq_lem_3007 : (W.toAffine⁄aux_sym_7932).a₁ = φ W.a₁ := rfl
theorem aux_sym_3948 : (W.toAffine⁄aux_sym_7932).a₂ = φ W.a₂ := rfl
theorem aux_sym_9030 : (W.toAffine⁄aux_sym_7932).a₃ = φ W.a₃ := rfl
theorem aux_sym_9824 : (W.toAffine⁄aux_sym_7932).a₄ = φ W.a₄ := rfl
theorem aux_sym_3949 : (W.toAffine⁄aux_sym_7932).a₆ = φ W.a₆ := rfl

theorem aux_eq_zero_lem_889 (l : aux_sym_7932) : (aux_sym_7379 l).toAffine.a₁ = 0 := rfl
theorem aux_eq_lem_11536 (l : aux_sym_7932) : (aux_sym_7379 l).toAffine.a₂ = -(1 + l) := rfl
theorem aux_eq_zero_lem_280 (l : aux_sym_7932) : (aux_sym_7379 l).toAffine.a₃ = 0 := rfl
theorem aux_eq_lem_10566 (l : aux_sym_7932) : (aux_sym_7379 l).toAffine.a₄ = l := rfl
theorem aux_eq_zero_lem_844 (l : aux_sym_7932) : (aux_sym_7379 l).toAffine.a₆ = 0 := rfl

theorem aux_eq_lem_10120 (l : aux_sym_7932) : (aux_sym_7379 l).toAffine.Δ = 16 * l ^ 2 * (l - 1) ^ 2 := by
  simp only [aux_sym_7379, aux_decl_67, WeierstrassCurve.Δ, WeierstrassCurve.b₂, WeierstrassCurve.b₄,
    WeierstrassCurve.b₆, WeierstrassCurve.b₈]
  ring

theorem aux_ne_zero_lem_972 (fr : Frame W) : (aux_sym_7379 fr.lam).toAffine.Δ ≠ 0 := by
  rw [aux_eq_lem_10120]
  exact mul_ne_zero (mul_ne_zero (by norm_num) (pow_ne_zero 2 (aux_ne_zero_lem_707 fr)))
    (pow_ne_zero 2 (sub_ne_zero.2 (aux_ne_lem_143 fr)))

theorem aux_iff_lem_1681 (fr : Frame W) (x y : aux_sym_7932) :
    (W.toAffine⁄aux_sym_7932).Equation x y ↔ (aux_sym_7379 fr.lam).toAffine.Equation (fr.X x) (fr.Y x y) := by
  obtain ⟨h2, h4, aux_sym_10106⟩ := aux_eq_lem_11359 fr
  have hs := aux_ne_zero_lem_425 fr
  have I : (y ^ 2 + φ W.a₁ * x * y + φ W.a₃ * y) - (x ^ 3 + φ W.a₂ * x ^ 2 + φ W.a₄ * x + φ W.a₆) =
      fr.s ^ 6 * ((fr.Y x y) ^ 2 - ((fr.X x) ^ 3 + (-(1 + fr.lam)) * (fr.X x) ^ 2 + fr.lam * fr.X x)) := by
    simp only [Frame.X, Frame.Y, aux_eq_lem_7681, aux_eq_lem_3395]
    rw [h2, h4, aux_sym_10106, aux_eq_lem_7158]
    field_simp
    ring
  rw [equation_iff, equation_iff, aux_eq_lem_3007, aux_sym_3948, aux_sym_9030, aux_sym_9824, aux_sym_3949, aux_eq_zero_lem_889, aux_eq_lem_11536, aux_eq_zero_lem_280, aux_eq_lem_10566, aux_eq_zero_lem_844]
  constructor
  · intro h
    have h0 : fr.s ^ 6 * ((fr.Y x y) ^ 2 - ((fr.X x) ^ 3 + (-(1 + fr.lam)) * (fr.X x) ^ 2 +
        fr.lam * fr.X x)) = 0 := by rw [← I]; linear_combination h
    rcases mul_eq_zero.1 h0 with h0 | h0
    · exact absurd h0 (pow_ne_zero 6 hs)
    · linear_combination h0
  · intro h
    linear_combination I + fr.s ^ 6 * h

theorem aux_ne_zero_lem_1184 [W.IsElliptic] : (W.toAffine⁄aux_sym_7932).Δ ≠ 0 := by
  rw [show (W.toAffine⁄aux_sym_7932).Δ = φ W.Δ from WeierstrassCurve.map_Δ _ _]
  exact (_root_.map_ne_zero _).2 W.isUnit_Δ.ne_zero

theorem aux_lem_2882 (fr : Frame W) (x y : aux_sym_7932) (h : (W.toAffine⁄aux_sym_7932).Nonsingular x y) :
    (aux_sym_7379 fr.lam).toAffine.Nonsingular (fr.X x) (fr.Y x y) :=
  (equation_iff_nonsingular_of_Δ_ne_zero (aux_ne_zero_lem_972 fr)).1 ((aux_iff_lem_1681 fr x y).1 h.1)

theorem aux_lem_21493 [W.IsElliptic] (fr : Frame W) (x y : aux_sym_7932)
    (h : (aux_sym_7379 fr.lam).toAffine.Nonsingular (fr.X x) (fr.Y x y)) : (W.toAffine⁄aux_sym_7932).Nonsingular x y :=
  (equation_iff_nonsingular_of_Δ_ne_zero aux_ne_zero_lem_1184).1 ((aux_iff_lem_1681 fr x y).2 h.1)

theorem aux_eq_lem_16303 (fr : Frame W) (x y : aux_sym_7932) :
    fr.Y x ((W.toAffine⁄aux_sym_7932).negY x y) = (aux_sym_7379 fr.lam).toAffine.negY (fr.X x) (fr.Y x y) := by
  have hs := aux_ne_zero_lem_425 fr
  simp only [negY, Frame.Y, aux_eq_lem_7681, aux_eq_lem_3007, aux_sym_9030, aux_eq_zero_lem_889, aux_eq_zero_lem_280]
  field_simp
  ring

theorem aux_injective_lem_40 (fr : Frame W) : Function.Injective fr.X := by
  intro a b h
  simp only [Frame.X, aux_eq_lem_7681] at h
  exact sub_left_injective ((div_left_inj' (pow_ne_zero 2 (aux_ne_zero_lem_425 fr))).1 h)

theorem aux_injective_lem_353 (fr : Frame W) (x : aux_sym_7932) : Function.Injective (fr.Y x) := by
  intro a b h
  simp only [Frame.Y] at h
  have h' := (div_left_inj' (mul_ne_zero (by rw [aux_eq_lem_7681]; exact pow_ne_zero 2 (aux_ne_zero_lem_425 fr)) (aux_ne_zero_lem_425 fr))).1 h
  exact add_right_cancel h'

theorem aux_lem_30044 (fr : Frame W) (x1 aux_sym_9368 t : aux_sym_7932) :
    fr.X ((W.toAffine⁄aux_sym_7932).addX x1 aux_sym_9368 t) =
      (aux_sym_7379 fr.lam).toAffine.addX (fr.X x1) (fr.X aux_sym_9368) ((t + φ W.a₁ / 2) / fr.s) := by
  obtain ⟨h2, -, -⟩ := aux_eq_lem_11359 fr
  have hs := aux_ne_zero_lem_425 fr
  simp only [addX, Frame.X, aux_eq_lem_7681, aux_eq_lem_3395, aux_eq_lem_3007, aux_sym_3948, aux_eq_zero_lem_889, aux_eq_lem_11536]
  rw [h2, aux_eq_lem_7158]
  field_simp
  ring

theorem aux_lem_19162 (fr : Frame W) (x1 aux_sym_9368 aux_sym_2778 t : aux_sym_7932) :
    fr.Y ((W.toAffine⁄aux_sym_7932).addX x1 aux_sym_9368 t) ((W.toAffine⁄aux_sym_7932).addY x1 aux_sym_9368 aux_sym_2778 t) =
      (aux_sym_7379 fr.lam).toAffine.addY (fr.X x1) (fr.X aux_sym_9368) (fr.Y x1 aux_sym_2778) ((t + φ W.a₁ / 2) / fr.s) := by
  obtain ⟨h2, -, -⟩ := aux_eq_lem_11359 fr
  have hs := aux_ne_zero_lem_425 fr
  simp only [addY, negAddY, negY, addX, Frame.X, Frame.Y, aux_eq_lem_7681, aux_eq_lem_3395, aux_eq_lem_3007, aux_sym_3948, aux_sym_9030, aux_eq_zero_lem_889,
    aux_eq_lem_11536, aux_eq_zero_lem_280]
  rw [h2, aux_eq_lem_7158]
  field_simp
  ring

theorem aux_lem_24607 (fr : Frame W) (x1 aux_sym_9368 aux_sym_2778 y2 : aux_sym_7932) (h1 : (W.toAffine⁄aux_sym_7932).Equation x1 aux_sym_2778)
    (h2 : (W.toAffine⁄aux_sym_7932).Equation aux_sym_9368 y2) (hxy : ¬(x1 = aux_sym_9368 ∧ aux_sym_2778 = (W.toAffine⁄aux_sym_7932).negY aux_sym_9368 y2)) :
    (aux_sym_7379 fr.lam).toAffine.slope (fr.X x1) (fr.X aux_sym_9368) (fr.Y x1 aux_sym_2778) (fr.Y aux_sym_9368 y2) =
      ((W.toAffine⁄aux_sym_7932).slope x1 aux_sym_9368 aux_sym_2778 y2 + φ W.a₁ / 2) / fr.s := by
  have hs := aux_ne_zero_lem_425 fr
  by_cases hx : x1 = aux_sym_9368
  · have hy : aux_sym_2778 ≠ (W.toAffine⁄aux_sym_7932).negY aux_sym_9368 y2 := fun h => hxy ⟨hx, h⟩
    have h_step_17688 : aux_sym_2778 = y2 := Y_eq_of_Y_ne h1 h2 hx hy
    subst hx
    subst h_step_17688
    have hY : fr.Y x1 aux_sym_2778 ≠ (aux_sym_7379 fr.lam).toAffine.negY (fr.X x1) (fr.Y x1 aux_sym_2778) := by
      rw [← aux_eq_lem_16303]
      exact fun h => hy (aux_injective_lem_353 fr x1 h)
    rw [slope_of_Y_ne rfl hY, slope_of_Y_ne rfl hy]
    have hL : fr.Y x1 aux_sym_2778 - (aux_sym_7379 fr.lam).toAffine.negY (fr.X x1) (fr.Y x1 aux_sym_2778) =
        (aux_sym_2778 - (W.toAffine⁄aux_sym_7932).negY x1 aux_sym_2778) / fr.s ^ 3 := by
      simp only [negY, Frame.Y, aux_eq_lem_7681, aux_eq_lem_3007, aux_sym_9030, aux_eq_zero_lem_889, aux_eq_zero_lem_280]
      field_simp
      ring
    have h_step_38058 : aux_sym_2778 - (W.toAffine⁄aux_sym_7932).negY x1 aux_sym_2778 = 2 * aux_sym_2778 + φ W.a₁ * x1 + φ W.a₃ := by
      simp only [negY, aux_eq_lem_3007, aux_sym_9030]
      ring
    have hD : aux_sym_2778 - (W.toAffine⁄aux_sym_7932).negY x1 aux_sym_2778 ≠ 0 := sub_ne_zero.2 hy
    rw [hL]
    generalize h_step_5815 : aux_sym_2778 - (W.toAffine⁄aux_sym_7932).negY x1 aux_sym_2778 = D at hD h_step_38058 ⊢
    obtain ⟨c2, aux_sym_10046, -⟩ := aux_eq_lem_11359 fr
    simp only [Frame.X, Frame.Y, aux_eq_lem_7681, aux_eq_lem_3395, aux_eq_lem_3007, aux_sym_3948, aux_sym_9824, aux_eq_zero_lem_889, aux_eq_lem_11536, aux_eq_lem_10566]
    rw [c2, aux_sym_10046, aux_eq_lem_7158]
    field_simp
    subst h_step_38058
    ring
  · have hX : fr.X x1 ≠ fr.X aux_sym_9368 := fun h => hx (aux_injective_lem_40 fr h)
    have hd : x1 - aux_sym_9368 ≠ 0 := sub_ne_zero.2 hx
    rw [slope_of_X_ne hX, slope_of_X_ne hx]
    have h_step_37235 : fr.X x1 - fr.X aux_sym_9368 = (x1 - aux_sym_9368) / fr.s ^ 2 := by
      simp only [Frame.X, aux_eq_lem_7681]
      field_simp
      ring
    have h_step_53363 : fr.Y x1 aux_sym_2778 - fr.Y aux_sym_9368 y2 = ((aux_sym_2778 - y2) + φ W.a₁ * (x1 - aux_sym_9368) / 2) / fr.s ^ 3 := by
      simp only [Frame.Y, aux_eq_lem_7681]
      field_simp
      ring
    rw [h_step_37235, h_step_53363]
    generalize x1 - aux_sym_9368 = u at hd ⊢
    generalize aux_sym_2778 - y2 = v
    field_simp

open Classical in
theorem aux_eq_lem_1010 (fr : Frame W) : fr.aux_sym_283 = auxDef_14061 fr.X fr.Y (aux_lem_2882 fr) := by
  funext P
  rcases P with _ | ⟨x, y, h⟩
  · rfl
  · show (if h' : (aux_sym_7379 fr.lam).toAffine.Nonsingular (fr.X x) (fr.Y x y) then
        (Point.some _ _ h' : (aux_sym_7379 fr.lam).toAffine.Point) else 0) = _
    rw [dif_pos (aux_lem_2882 fr x y h)]
    rfl

theorem aux_eq_lem_15345 (fr : Frame W) (P Q : aux_sym_3628 W) : fr.aux_sym_283 (P + Q) = fr.aux_sym_283 P + fr.aux_sym_283 Q := by
  rw [aux_eq_lem_1010]
  exact aux_eq_lem_6024 fr.X fr.Y (fun t => (t + φ W.a₁ / 2) / fr.s) (aux_lem_2882 fr) (aux_eq_lem_16303 fr) (aux_injective_lem_40 fr)
    (aux_injective_lem_353 fr) (aux_lem_24607 fr) (aux_lem_30044 fr) (aux_lem_19162 fr) P Q

theorem aux_bijective_lem_45 [W.IsElliptic] (fr : Frame W) : Function.Bijective fr.aux_sym_283 := by
  rw [aux_eq_lem_1010]
  refine ⟨aux_injective_lem_53 fr.X fr.Y (aux_lem_2882 fr) (aux_injective_lem_40 fr) (aux_injective_lem_353 fr), ?_⟩
  rintro (_ | ⟨u, v, h⟩)
  · exact ⟨0, rfl⟩
  · have hs := aux_ne_zero_lem_425 fr
    have hX : fr.X (fr.s ^ 2 * u + fr.e 0) = u := by
      simp only [Frame.X, aux_eq_lem_7681]
      field_simp
      ring
    have hY : fr.Y (fr.s ^ 2 * u + fr.e 0)
        (fr.s ^ 3 * v - (φ W.a₁ * (fr.s ^ 2 * u + fr.e 0) + φ W.a₃) / 2) = v := by
      simp only [Frame.Y, aux_eq_lem_7681]
      field_simp
      ring
    have hns : (aux_sym_7379 fr.lam).toAffine.Nonsingular (fr.X (fr.s ^ 2 * u + fr.e 0))
        (fr.Y (fr.s ^ 2 * u + fr.e 0)
          (fr.s ^ 3 * v - (φ W.a₁ * (fr.s ^ 2 * u + fr.e 0) + φ W.a₃) / 2)) := by
      rw [hX, hY]
      exact h
    refine ⟨.some _ _ (aux_lem_21493 fr _ _ hns), ?_⟩
    rw [aux_eq_lem_2022]
    simp only [Point.some.injEq]
    exact ⟨hX, hY⟩

theorem aux_eq_lem_16284 (l : aux_sym_7932) : (aux_sym_7379 l).c₄ = 16 * (l ^ 2 - l + 1) := by
  simp only [aux_sym_7379, aux_decl_67, WeierstrassCurve.c₄, WeierstrassCurve.b₂, WeierstrassCurve.b₄]
  ring

theorem aux_eq_lem_5296 (l : aux_sym_7932) : (aux_sym_7379 l).Δ = 16 * l ^ 2 * (l - 1) ^ 2 := by
  simp only [aux_sym_7379, aux_decl_67, WeierstrassCurve.Δ, WeierstrassCurve.b₂, WeierstrassCurve.b₄,
    WeierstrassCurve.b₆, WeierstrassCurve.b₈]
  ring

theorem aux_lem_17609 (a s l : aux_sym_7932) (hs : s ≠ 0) (h_step_17229 : l ≠ 0) (aux_sym_2961 : l - 1 ≠ 0) :
    (16 * ((a + (a + s ^ 2) + (a + l * s ^ 2)) ^ 2 -
        3 * (a * (a + s ^ 2) + a * (a + l * s ^ 2) + (a + s ^ 2) * (a + l * s ^ 2)))) ^ 3 /
      (16 * ((a + s ^ 2 - a) * (a + l * s ^ 2 - a) * (a + l * s ^ 2 - (a + s ^ 2))) ^ 2) =
    (16 * (l ^ 2 - l + 1)) ^ 3 / (16 * l ^ 2 * (l - 1) ^ 2) := by
  have e : (a + s ^ 2 - a) * (a + l * s ^ 2 - a) * (a + l * s ^ 2 - (a + s ^ 2)) =
      s ^ 2 * (l * s ^ 2) * ((l - 1) * s ^ 2) := by ring
  have h1 : (16 : aux_sym_7932) * ((a + s ^ 2 - a) * (a + l * s ^ 2 - a) * (a + l * s ^ 2 - (a + s ^ 2))) ^ 2 ≠ 0 := by
    rw [e]
    exact mul_ne_zero (by norm_num) (pow_ne_zero 2 (mul_ne_zero (mul_ne_zero (pow_ne_zero 2 hs)
      (mul_ne_zero h_step_17229 (pow_ne_zero 2 hs))) (mul_ne_zero aux_sym_2961 (pow_ne_zero 2 hs))))
  have h2 : (16 : aux_sym_7932) * l ^ 2 * (l - 1) ^ 2 ≠ 0 :=
    mul_ne_zero (mul_ne_zero (by norm_num) (pow_ne_zero 2 h_step_17229)) (pow_ne_zero 2 aux_sym_2961)
  rw [div_eq_div_iff h1 h2]
  ring

theorem aux_eq_lem_13857 [W.IsElliptic] (fr : Frame W) :
    φ W.j = (aux_sym_7379 fr.lam).c₄ ^ 3 / (aux_sym_7379 fr.lam).Δ := by
  obtain ⟨h2, h4, aux_sym_10106⟩ := aux_eq_lem_11359 fr
  have hs := aux_ne_zero_lem_425 fr
  have hj : W.j = W.c₄ ^ 3 / W.Δ := by
    have hu : W.Δ ≠ 0 := W.isUnit_Δ.ne_zero
    rw [WeierstrassCurve.j, Units.val_inv_eq_inv_val, WeierstrassCurve.coe_Δ']
    field_simp
  have h_step_8279 : φ W.c₄ = 16 * ((fr.e 0 + fr.e 1 + fr.e 2) ^ 2 -
      3 * (fr.e 0 * fr.e 1 + fr.e 0 * fr.e 2 + fr.e 1 * fr.e 2)) := by
    simp only [WeierstrassCurve.c₄, WeierstrassCurve.b₂, WeierstrassCurve.b₄, map_add, map_sub,
      map_mul, map_pow, map_ofNat]
    rw [h2, h4]
    ring
  have hD : φ W.Δ = 16 * ((fr.e 1 - fr.e 0) * (fr.e 2 - fr.e 0) * (fr.e 2 - fr.e 1)) ^ 2 := by
    simp only [WeierstrassCurve.Δ, WeierstrassCurve.b₂, WeierstrassCurve.b₄, WeierstrassCurve.b₆,
      WeierstrassCurve.b₈, map_add, map_sub, map_neg, map_mul, map_pow, map_ofNat]
    rw [h2, h4, aux_sym_10106]
    ring
  have aux_sym_5187 : fr.e 2 = fr.e 0 + fr.lam * fr.s ^ 2 := by
    rw [aux_eq_lem_3395]
    field_simp
    ring
  have aux_sym_2961 : fr.lam - 1 ≠ 0 := sub_ne_zero.2 (aux_ne_lem_143 fr)
  rw [hj, map_div₀, map_pow, h_step_8279, hD, aux_eq_lem_7158, aux_sym_5187, aux_eq_lem_16284, aux_eq_lem_5296]
  exact aux_lem_17609 (fr.e 0) fr.s fr.lam hs (aux_ne_zero_lem_707 fr) aux_sym_2961

theorem eq_of_alg_hom_lem_196 (fr : Frame W) (σ : aux_sym_7932 ≃ₐ[K] aux_sym_7932) (hσ : ∀ i, σ (fr.e i) = fr.e i) (P : aux_sym_3628 W) :
    aux_sym_10735 (fr.aux_sym_283 (aux_sym_7594 W σ P)) = σ (aux_sym_10735 (fr.aux_sym_283 P)) ∧
      F.aux_sym_3429 (fr.aux_sym_283 (aux_sym_7594 W σ P)) = σ fr.s / fr.s * σ (F.aux_sym_3429 (fr.aux_sym_283 P)) := by
  rcases P with _ | ⟨x, y, h⟩
  · refine ⟨?_, ?_⟩
    · show (0 : aux_sym_7932) = σ 0
      rw [map_zero]
    · show (0 : aux_sym_7932) = σ fr.s / fr.s * σ 0
      rw [map_zero, mul_zero]
  · have hs := aux_ne_zero_lem_425 fr
    have h_step_34880 : σ fr.s ≠ 0 := (_root_.map_ne_zero σ).2 hs
    rw [aux_eq_lem_1010]
    show aux_sym_10735 (auxDef_14061 fr.X fr.Y (aux_lem_2882 fr) (Point.some _ _ _)) = σ (aux_sym_10735 (auxDef_14061 fr.X fr.Y (aux_lem_2882 fr) (Point.some x y h))) ∧ _
    rw [aux_eq_lem_2022, aux_eq_lem_2022]
    show fr.X (σ x) = σ (fr.X x) ∧ fr.Y (σ x) (σ y) = σ fr.s / fr.s * σ (fr.Y x y)
    refine ⟨?_, ?_⟩
    · simp only [Frame.X, Frame.aux_sym_165, map_div₀, map_sub, hσ]
    · simp only [Frame.Y, Frame.aux_sym_165, map_div₀, map_sub, map_add, map_mul, hσ, AlgEquiv.commutes,
        map_ofNat]
      field_simp

end aux_sym_8266.C.AuxNs3161

namespace aux_sym_8266.C

open aux_sym_8266 aux_sym_8266.F aux_sym_8266.C.AuxNs3161

theorem aux_lem_4835 : aux_sym_8266.C.weierstrassNumberFieldDef_15 := fun _ _ _ _ _ fr => ⟨aux_ne_zero_lem_707 fr, aux_ne_lem_143 fr⟩

theorem aux_lem_33484 : aux_sym_8266.C.weierstrassNumberFieldDef_10 := fun _ _ _ _ _ fr => ⟨aux_lem_2882 fr, aux_eq_lem_15345 fr, aux_bijective_lem_45 fr⟩

theorem aux_lem_32030 : aux_sym_8266.C.weierstrassNumberFieldAlgHomDef_3 := fun _ _ _ _ _ fr σ hσ P => eq_of_alg_hom_lem_196 fr σ hσ P

theorem aux_lem_24475 : aux_sym_8266.C.weierstrassNumberFieldAlgHomDef_8 := fun _ _ _ _ _ fr => aux_eq_lem_13857 fr

end aux_sym_8266.C
