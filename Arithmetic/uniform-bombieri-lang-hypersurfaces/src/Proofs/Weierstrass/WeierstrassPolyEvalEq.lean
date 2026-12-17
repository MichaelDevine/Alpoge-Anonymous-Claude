import Mathlib
import Proofs.Weierstrass.WeierstrassDerivationMvpoly4
import Proofs.Weierstrass.WeierstrassNumberFieldValuation

set_option autoImplicit false
set_option maxSynthPendingDepth 3
set_option linter.unusedSectionVars false

namespace aux_sym_8266.C.WeierstrassPolyNs3

open Polynomial WeierstrassCurve.Affine

noncomputable section

variable {aux_sym_1797 : Type} [Field aux_sym_1797] [DecidableEq aux_sym_1797]

theorem aux_decl_124 (l : aux_sym_1797) {x y : aux_sym_1797} (h : (aux_sym_7379 l).toAffine.Nonsingular x y) :
    y ^ 2 = x ^ 3 + aux_decl_67 l * x ^ 2 + l * x := by
  have e := h.1
  rw [equation_iff] at e
  simp [aux_sym_7379] at e
  linear_combination e

theorem aux_eq_lem_11318 (l x y : aux_sym_1797) : (aux_sym_7379 l).toAffine.negY x y = -y := by
  simp [negY, aux_sym_7379]

theorem eval_eq_lem_16 (l x : aux_sym_1797) : (f l).eval x = x ^ 3 + aux_decl_67 l * x ^ 2 + l * x := by
  simp [f, aux_decl_67]
  ring

theorem aux_eq_lem_720 (l : aux_sym_1797) (T : (aux_sym_7379 l).toAffine.Point) : aux_sym_10735 (-T) = aux_sym_10735 T := by
  rcases T with _ | ⟨x, y, h⟩ <;> rfl

theorem aux_eq_zero_lem_164 (l : aux_sym_1797) : aux_sym_10735 (0 : (aux_sym_7379 l).toAffine.Point) = 0 := rfl

theorem aux_sym_352 (l aux_sym_4665 aux_sym_6838 aux_sym_1703 aux_sym_10145 : aux_sym_1797) (hS : (aux_sym_7379 l).toAffine.Nonsingular aux_sym_4665 aux_sym_6838)
    (hT : (aux_sym_7379 l).toAffine.Nonsingular aux_sym_1703 aux_sym_10145) (hx : aux_sym_4665 ≠ aux_sym_1703) :
    aux_sym_10735 (Point.some aux_sym_4665 aux_sym_6838 hS + Point.some aux_sym_1703 aux_sym_10145 hT) * (aux_sym_4665 - aux_sym_1703) ^ 2 =
      (aux_sym_6838 - aux_sym_10145) ^ 2 - (aux_decl_67 l + aux_sym_4665 + aux_sym_1703) * (aux_sym_4665 - aux_sym_1703) ^ 2 := by
  rw [Point.add_some (fun h => hx h.1)]
  have hs : aux_sym_4665 - aux_sym_1703 ≠ 0 := sub_ne_zero.mpr hx
  simp only [aux_sym_10735, addX, slope_of_X_ne hx]
  simp only [aux_sym_7379]
  field_simp
  ring

theorem aux_sym_1413 (c u v : aux_sym_1797) : Polynomial.C c * (X - Polynomial.C u) * (X - Polynomial.C v) =
    Polynomial.C c * X ^ 2 - Polynomial.C (c * (u + v)) * X + Polynomial.C (c * u * v) := by
  simp only [map_add, map_mul]
  ring

end

end aux_sym_8266.C.WeierstrassPolyNs3

namespace aux_sym_8266.C.WeierstrassPolyNs3

open Polynomial WeierstrassCurve.Affine

noncomputable section

variable {aux_sym_1797 : Type} [Field aux_sym_1797] [DecidableEq aux_sym_1797]

theorem aux_lem_13596 (l aux_sym_4665 aux_sym_6838 aux_sym_1703 aux_sym_10145 : aux_sym_1797) (hS : (aux_sym_7379 l).toAffine.Nonsingular aux_sym_4665 aux_sym_6838)
    (hT : (aux_sym_7379 l).toAffine.Nonsingular aux_sym_1703 aux_sym_10145) (hx : aux_sym_4665 ≠ aux_sym_1703) :
    aux_sym_10735 (Point.some aux_sym_4665 aux_sym_6838 hS - Point.some aux_sym_1703 aux_sym_10145 hT) * (aux_sym_4665 - aux_sym_1703) ^ 2 =
      (aux_sym_6838 + aux_sym_10145) ^ 2 - (aux_decl_67 l + aux_sym_4665 + aux_sym_1703) * (aux_sym_4665 - aux_sym_1703) ^ 2 := by
  rw [sub_eq_add_neg, Point.neg_some, aux_sym_352 l aux_sym_4665 aux_sym_6838 aux_sym_1703 _ hS _ hx, aux_eq_lem_11318]
  ring

theorem aux_sym_1016 (l : aux_sym_1797) (S T : (aux_sym_7379 l).toAffine.Point) (hS0 : S ≠ 0) (aux_sym_4786 : T ≠ 0) (h1 : S ≠ T)
    (h2 : S ≠ -T) : aux_sym_10735 S ≠ aux_sym_10735 T := by
  rcases S with _ | ⟨aux_sym_4665, aux_sym_6838, hS⟩
  · exact absurd rfl hS0
  rcases T with _ | ⟨aux_sym_1703, aux_sym_10145, hT⟩
  · exact absurd rfl aux_sym_4786
  intro hx
  rcases (Point.X_eq_iff (h₁ := hS) (h₂ := hT)).mp hx with h | h
  · exact h1 h
  · exact h2 h

theorem aux_decl_468 (l : aux_sym_1797) (S T : (aux_sym_7379 l).toAffine.Point) (hS0 : S ≠ 0) (aux_sym_4786 : T ≠ 0)
    (hx : aux_sym_10735 S ≠ aux_sym_10735 T) :
    aux_sym_10735 (S + T) * aux_sym_10735 (S - T) * (aux_sym_10735 S - aux_sym_10735 T) ^ 2 = (aux_sym_10735 S * aux_sym_10735 T - l) ^ 2 ∧
      (aux_sym_10735 (S + T) + aux_sym_10735 (S - T)) * (aux_sym_10735 S - aux_sym_10735 T) ^ 2 =
        2 * (aux_sym_10735 S + aux_sym_10735 T) * (aux_sym_10735 S * aux_sym_10735 T + l) + 4 * aux_decl_67 l * aux_sym_10735 S * aux_sym_10735 T := by
  rcases S with _ | ⟨aux_sym_4665, aux_sym_6838, hS⟩
  · exact absurd rfl hS0
  rcases T with _ | ⟨aux_sym_1703, aux_sym_10145, hT⟩
  · exact absurd rfl aux_sym_4786
  have hx' : aux_sym_4665 ≠ aux_sym_1703 := hx
  have hP := aux_sym_352 l aux_sym_4665 aux_sym_6838 aux_sym_1703 aux_sym_10145 hS hT hx'
  have hM := aux_lem_13596 l aux_sym_4665 aux_sym_6838 aux_sym_1703 aux_sym_10145 hS hT hx'
  have aux_sym_5370 := aux_decl_124 l hS
  have eT := aux_decl_124 l hT
  have aux_sym_4074 : (aux_sym_4665 - aux_sym_1703) ^ 2 ≠ 0 := pow_ne_zero 2 (sub_ne_zero.mpr hx')
  show _ * _ * (aux_sym_4665 - aux_sym_1703) ^ 2 = (aux_sym_4665 * aux_sym_1703 - l) ^ 2 ∧ (_ + _) * (aux_sym_4665 - aux_sym_1703) ^ 2 =
    2 * (aux_sym_4665 + aux_sym_1703) * (aux_sym_4665 * aux_sym_1703 + l) + 4 * aux_decl_67 l * aux_sym_4665 * aux_sym_1703
  constructor
  · apply mul_right_cancel₀ aux_sym_4074
    linear_combination (aux_sym_10735 (Point.some aux_sym_4665 aux_sym_6838 hS - Point.some aux_sym_1703 aux_sym_10145 hT) * (aux_sym_4665 - aux_sym_1703) ^ 2) * hP +
      ((aux_sym_6838 - aux_sym_10145) ^ 2 - (aux_decl_67 l + aux_sym_4665 + aux_sym_1703) * (aux_sym_4665 - aux_sym_1703) ^ 2) * hM +
      ((aux_sym_6838 ^ 2 - aux_sym_10145 ^ 2 + (aux_sym_4665 ^ 3 + aux_decl_67 l * aux_sym_4665 ^ 2 + l * aux_sym_4665) - (aux_sym_1703 ^ 3 + aux_decl_67 l * aux_sym_1703 ^ 2 + l * aux_sym_1703)) -
        2 * (aux_decl_67 l + aux_sym_4665 + aux_sym_1703) * (aux_sym_4665 - aux_sym_1703) ^ 2) * aux_sym_5370 +
      (-(aux_sym_6838 ^ 2 - aux_sym_10145 ^ 2 + (aux_sym_4665 ^ 3 + aux_decl_67 l * aux_sym_4665 ^ 2 + l * aux_sym_4665) - (aux_sym_1703 ^ 3 + aux_decl_67 l * aux_sym_1703 ^ 2 + l * aux_sym_1703)) -
        2 * (aux_decl_67 l + aux_sym_4665 + aux_sym_1703) * (aux_sym_4665 - aux_sym_1703) ^ 2) * eT
  · linear_combination hP + hM + 2 * aux_sym_5370 + 2 * eT

theorem eval_ne_zero_lem_8 (l : aux_sym_1797) (T : (aux_sym_7379 l).toAffine.Point) (aux_sym_4786 : T ≠ 0) (h2 : T + T ≠ 0) :
    (f l).eval (aux_sym_10735 T) ≠ 0 ∧ 4 * (f l).eval (aux_sym_10735 T) ≠ 0 ∧
      aux_sym_10735 (T + T) = (aux_sym_10735 T ^ 2 - l) ^ 2 / (4 * (f l).eval (aux_sym_10735 T)) := by
  rcases T with _ | ⟨x, y, h⟩
  · exact absurd rfl aux_sym_4786
  have hy : y ≠ (aux_sym_7379 l).toAffine.negY x y := fun hy => h2 (Point.add_of_Y_eq rfl hy)
  have hneg := aux_eq_lem_11318 l x y
  have hD : y - -y ≠ 0 := by rw [← hneg]; exact sub_ne_zero.mpr hy
  have e := aux_decl_124 l h
  have h4 : 4 * (f l).eval x = (y - -y) ^ 2 := by rw [eval_eq_lem_16]; linear_combination (-4) * e
  have h_step_35100 : 4 * (f l).eval x ≠ 0 := by rw [h4]; exact pow_ne_zero 2 hD
  refine ⟨fun h0 => h_step_35100 (by change (f l).eval x = 0 at h0; rw [h0, mul_zero]), h_step_35100, ?_⟩
  rw [Point.add_some (fun h' => hy h'.2)]
  show addX _ x x _ = (x ^ 2 - l) ^ 2 / (4 * (f l).eval x)
  set L := (aux_sym_7379 l).toAffine.slope x x y y with h_step_47527
  have hL : L * (y - -y) = 3 * x ^ 2 + 2 * aux_decl_67 l * x + l := by
    rw [h_step_47527, slope_of_Y_ne rfl hy, hneg, div_mul_cancel₀ _ hD]
    simp [aux_sym_7379]
  rw [eq_div_iff h_step_35100, eval_eq_lem_16]
  simp only [addX, aux_sym_7379]
  linear_combination (L * (y - -y) + (3 * x ^ 2 + 2 * aux_decl_67 l * x + l)) * hL - 4 * L ^ 2 * e

theorem aux_eq_lem_3654 (l : aux_sym_1797) (hl : l ≠ 0) (T : (aux_sym_7379 l).toAffine.Point) (aux_sym_4786 : T ≠ 0)
    (h_step_39840 : T ≠ aux_sym_390 l hl) : aux_sym_10735 (T + aux_sym_390 l hl) = l / aux_sym_10735 T := by
  rcases T with _ | ⟨x, y, h⟩
  · exact absurd rfl aux_sym_4786
  have e := aux_decl_124 l h
  have hx : x ≠ 0 := by
    intro hx0
    apply h_step_39840
    have hy0 : y = 0 := by
      have : y ^ 2 = 0 := by rw [e, hx0]; ring
      exact pow_eq_zero_iff (two_ne_zero) |>.mp this
    simp only [aux_sym_390, Point.some.injEq]
    exact ⟨hx0, hy0⟩
  show aux_sym_10735 (Point.some x y h + Point.some 0 0 _) = l / x
  rw [Point.add_some (fun h' => hx h'.1)]
  show addX _ x 0 _ = l / x
  set L := (aux_sym_7379 l).toAffine.slope x 0 y 0 with h_step_47527
  have hx' : x - 0 ≠ 0 := by rw [sub_zero]; exact hx
  have hL : L * (x - 0) = y - 0 := by rw [h_step_47527, slope_of_X_ne hx, div_mul_cancel₀ _ hx']
  rw [eq_div_iff hx]
  simp only [addX, aux_sym_7379]
  apply mul_left_cancel₀ hx
  linear_combination (L * (x - 0) + (y - 0)) * hL + e

theorem eval_eq_lem_26 (l x : aux_sym_1797) :
    2 * (x + x) * (x * x + l) + 4 * aux_decl_67 l * x * x = 4 * (f l).eval x := by
  rw [eval_eq_lem_16]; ring

theorem poly_lem_108 (c b s2 u v : aux_sym_1797) (h1 : c * (u + v) = b) (h2 : c * u * v = s2) :
    Polynomial.C c * (X - Polynomial.C u) * (X - Polynomial.C v) =
      Polynomial.C c * X ^ 2 - Polynomial.C b * X + Polynomial.C s2 := by
  rw [aux_sym_1413, h1, h2]

theorem eval_ne_zero_lem_9 [CharZero aux_sym_1797] (l : aux_sym_1797) (T : (aux_sym_7379 l).toAffine.Point) (aux_sym_4786 : T ≠ 0)
    (hc : aux_sym_10735 T * aux_sym_10735 T ≠ l) :
    (T + T ≠ 0 → aux_sym_10735 (T + T) ≠ 0) ∧
      (aux_sym_10735 T * aux_sym_10735 T - l) ^ 2 * (aux_sym_10735 (T + T))⁻¹ = 4 * (f l).eval (aux_sym_10735 T) := by
  have aux_sym_514 : (aux_sym_10735 T ^ 2 - l) ^ 2 ≠ 0 := pow_ne_zero 2 (sub_ne_zero.mpr (by rw [sq]; exact hc))
  by_cases h2 : T + T = 0
  · refine ⟨fun h => absurd h2 h, ?_⟩
    rw [h2, aux_eq_zero_lem_164, inv_zero, mul_zero]
    rcases T with _ | ⟨x, y, h⟩
    · exact absurd rfl aux_sym_4786
    have hy : y = (aux_sym_7379 l).toAffine.negY x y := by
      by_contra hy
      rw [Point.add_some (fun h' => hy h'.2)] at h2
      exact Point.some_ne_zero _ h2
    rw [aux_eq_lem_11318] at hy
    have hy0 : y = 0 := by
      have : (2 : aux_sym_1797) * y = 0 := by linear_combination hy
      exact (mul_eq_zero.mp this).resolve_left two_ne_zero
    have e := aux_decl_124 l h
    show 0 = 4 * (f l).eval x
    rw [eval_eq_lem_16]
    rw [hy0] at e
    linear_combination 4 * e
  · obtain ⟨hf, h_step_35100, hx2⟩ := eval_ne_zero_lem_8 l T aux_sym_4786 h2
    have aux_sym_8036 : aux_sym_10735 (T + T) ≠ 0 := by rw [hx2]; exact div_ne_zero aux_sym_514 h_step_35100
    refine ⟨fun _ => aux_sym_8036, ?_⟩
    rw [hx2, inv_div, show (aux_sym_10735 T * aux_sym_10735 T - l) ^ 2 = (aux_sym_10735 T ^ 2 - l) ^ 2 by ring,
      mul_div_cancel₀ _ aux_sym_514]

end

end aux_sym_8266.C.WeierstrassPolyNs3

namespace aux_sym_8266.C

open Polynomial WeierstrassCurve.Affine

theorem aux_lem_31930 : auxDef_1944 := by
  intro aux_sym_1797 _ _ _ l _ _ S T hS0 aux_sym_4786 h1 h2
  exact WeierstrassPolyNs3.aux_decl_468 l S T hS0 aux_sym_4786 (WeierstrassPolyNs3.aux_sym_1016 l S T hS0 aux_sym_4786 h1 h2)

theorem aux_lem_11870 : auxDef_13301 := by
  intro aux_sym_1797 _ l aux_sym_4665 aux_sym_1703
  simp [f, aux_decl_67]
  ring

theorem aux_lem_10741 : evalDef_12 := by
  intro aux_sym_1797 _ _ _ l _ _ T aux_sym_4786 h2
  rw [two_nsmul] at h2 ⊢
  obtain ⟨hf, _, hx⟩ := WeierstrassPolyNs3.eval_ne_zero_lem_8 l T aux_sym_4786 h2
  exact ⟨hf, hx⟩

theorem aux_lem_21575 : auxDef_11028 := by
  intro aux_sym_1797 _ _ _ l hl _ T aux_sym_4786 h_step_39840
  exact WeierstrassPolyNs3.aux_eq_lem_3654 l hl T aux_sym_4786 h_step_39840

theorem aux_lem_15384 : polyDef_80 := by
  intro aux_sym_1797 _ _ _ l _ _ S T hS0 aux_sym_4786 hc
  by_cases hx : aux_sym_10735 S = aux_sym_10735 T
  · rcases S with _ | ⟨aux_sym_4665, aux_sym_6838, hS⟩
    · exact absurd rfl hS0
    rcases T with _ | ⟨aux_sym_1703, aux_sym_10145, hT⟩
    · exact absurd rfl aux_sym_4786
    rcases (Point.X_eq_iff (h₁ := hS) (h₂ := hT)).mp hx with h | h
    · rw [h] at hc ⊢
      obtain ⟨aux_sym_8036, hmul⟩ := WeierstrassPolyNs3.eval_ne_zero_lem_9 l _ aux_sym_4786 hc
      rw [sub_self, WeierstrassPolyNs3.aux_eq_zero_lem_164, inv_zero]
      refine ⟨aux_sym_8036, fun h' => absurd rfl h', WeierstrassPolyNs3.poly_lem_108 _ _ _ _ _ ?_ ?_⟩
      · rw [add_zero, hmul, WeierstrassPolyNs3.eval_eq_lem_26]
      · rw [mul_zero, sub_self]; ring
    · rw [h] at hc ⊢
      rw [WeierstrassPolyNs3.aux_eq_lem_720] at hc
      obtain ⟨aux_sym_8036, hmul⟩ := WeierstrassPolyNs3.eval_ne_zero_lem_9 l _ aux_sym_4786 hc
      rw [neg_add_cancel, show -Point.some aux_sym_1703 aux_sym_10145 hT - Point.some aux_sym_1703 aux_sym_10145 hT =
        -(Point.some aux_sym_1703 aux_sym_10145 hT + Point.some aux_sym_1703 aux_sym_10145 hT) by abel]
      simp only [WeierstrassPolyNs3.aux_eq_lem_720, WeierstrassPolyNs3.aux_eq_zero_lem_164, inv_zero]
      refine ⟨fun h' => absurd rfl h', fun h' => aux_sym_8036 (fun h2 => h' (by rw [h2, neg_zero])),
        WeierstrassPolyNs3.poly_lem_108 _ _ _ _ _ ?_ ?_⟩
      · rw [zero_add, hmul, WeierstrassPolyNs3.eval_eq_lem_26]
      · rw [mul_zero, sub_self]; ring
  · obtain ⟨hp, hs⟩ := WeierstrassPolyNs3.aux_decl_468 l S T hS0 aux_sym_4786 hx
    have hc0 : (aux_sym_10735 S * aux_sym_10735 T - l) ^ 2 ≠ 0 := pow_ne_zero 2 (sub_ne_zero.mpr hc)
    have hs0 : (aux_sym_10735 S - aux_sym_10735 T) ^ 2 ≠ 0 := pow_ne_zero 2 (sub_ne_zero.mpr hx)
    have hP : aux_sym_10735 (S + T) ≠ 0 := by intro h0; apply hc0; rw [← hp, h0]; ring
    have hM : aux_sym_10735 (S - T) ≠ 0 := by intro h0; apply hc0; rw [← hp, h0]; ring
    refine ⟨fun _ => hP, fun _ => hM, WeierstrassPolyNs3.poly_lem_108 _ _ _ _ _ ?_ ?_⟩
    · rw [← hp, ← hs]; field_simp; ring
    · rw [← hp]; field_simp

end aux_sym_8266.C
