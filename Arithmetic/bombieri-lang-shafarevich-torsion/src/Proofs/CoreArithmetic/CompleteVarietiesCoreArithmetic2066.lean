module
public import Proofs.CoreArithmetic.CoreArithmeticNs1116CoreArithmeticEqPart2
public import Proofs.CoreArithmetic.CoreArithmeticNs1116SumStruct14

@[expose] public section
namespace Arithmetic2.CompleteVarieties
open SchemesCurvesPointsNs Arithmetic2.V.SchemeSetting Arithmetic2.CompleteVarieties.CoreArithmeticNs1116

variable {k : Type} [Field k] {V : SchemesCurvesPointsNs k}

private theorem core_arithmetic_prop_lem_2066 {D : V.SchemesCurvesNs8} {U : V.X.affineOpens} {f : V.K} (hf : D.IsSchemesCurvesMemPred18 U f)
    {x : V.X} (hx : x ∈ U.1) (hD : x ∉ D.supp_eventually_lem) : IsUnitAt x f := by
  have hD' : IsUnitAt x (D.eqn x) := by
    by_contra h
    exact hD h
  have h := (hf x hx).mul hD'
  rwa [div_mul_cancel₀ f (D.schemes_curves_ne_zero_lem_142 x)] at h

private theorem core_arithmetic_prop_lem_3926 {D : V.SchemesCurvesNs8} {y : V.X} {f g : V.K} (hf : IsUnitAt y (f / D.eqn y))
    (hg : IsUnitAt y (g / D.eqn y)) : IsUnitAt y (f / g) := by
  have h := hf.mul hg.core_arithmetic_eq_lem_90
  rwa [inv_div, div_mul_div_cancel₀ (D.schemes_curves_ne_zero_lem_142 y)] at h

private theorem core_arithmetic_eq_lem_24068 {F : Type} [Field F] [Algebra k F] (P : V.CoreArithmeticNs62 F) {u v : V.K} (hu : IsUnitAt P.pt u)
    (core_arithmetic_eq_lem_15176 : IsUnitAt P.pt v) : P.value_2 (u / v) = P.value_2 u * (P.value_2 v)⁻¹ := by
  rw [div_eq_mul_inv, P.core_arithmetic_ne_zero_lem_250 hu.2.1 core_arithmetic_eq_lem_15176.2.2, P.schemes_curves_mem_lem_108 core_arithmetic_eq_lem_15176]

private theorem log_abs_le_lem_84 (hL : WittSubspaceNs188) {F : Type} [Field F] [NumberField F] (w : Place F) {l : ℝ}
    {u v : F} (hu : u ≠ 0) (core_arithmetic_eq_lem_15176 : v ≠ 0) {A B C : ℕ+} (hA : |l + Real.log (w.norm v)| ≤ Real.log (w.bound A))
    (hB : w.norm (u * v⁻¹) ≤ w.bound B) (hC : w.norm (v * u⁻¹) ≤ w.bound C) :
    |l + Real.log (w.norm u)| ≤ Real.log (w.bound (A * B * C)) := by
  have hpos : ∀ x : F, x ≠ 0 → 0 < w.norm x := fun x hx =>
    lt_of_le_of_ne ((hL F).1 w x x).2.2.1 (Ne.symm fun h => hx ((((hL F).1 w x x).2.2.2.1).1 h))
  have hquot : ∀ x y : F, x ≠ 0 → y ≠ 0 →
      Real.log (w.norm (x * y⁻¹)) = Real.log (w.norm x) - Real.log (w.norm y) := fun x y hx hy => by
    rw [((hL F).1 w x y⁻¹).1, ((hL F).1 w y y).2.1, Real.log_mul (hpos x hx).ne' (inv_pos.2 (hpos y hy)).ne',
      Real.log_inv, sub_eq_add_neg]
  have hbound : ∀ N : ℕ+, 1 ≤ w.bound N := fun N => ((hL F).2.1 w N N).1
  have hB' := Real.log_le_log (hpos _ (mul_ne_zero hu (inv_ne_zero core_arithmetic_eq_lem_15176))) hB
  have hC' := Real.log_le_log (hpos _ (mul_ne_zero core_arithmetic_eq_lem_15176 (inv_ne_zero hu))) hC
  rw [hquot u v hu core_arithmetic_eq_lem_15176] at hB'
  rw [hquot v u core_arithmetic_eq_lem_15176 hu] at hC'
  have h_mem_hyp_1260 := Real.log_nonneg (hbound B)
  have h_log_eq_hyp_24 := Real.log_nonneg (hbound C)
  have coeff_ne_zero_of_val_lem : ∀ N : ℕ+, w.bound N ≠ 0 := fun N => (one_pos.trans_le (hbound N)).ne'
  rw [((hL F).2.1 w (A * B) C).2.1, ((hL F).2.1 w A B).2.1, Real.log_mul (mul_ne_zero (coeff_ne_zero_of_val_lem A) (coeff_ne_zero_of_val_lem B)) (coeff_ne_zero_of_val_lem C),
    Real.log_mul (coeff_ne_zero_of_val_lem A) (coeff_ne_zero_of_val_lem B)]
  rw [abs_le] at hA ⊢
  constructor <;> linarith [hA.1, hA.2]

theorem core_arithmetic_exists_lem_432 : CoreArithmeticNs1116 := by
  intro hL hB hC k _ _ V D l U f s t hW hf ht N
  by_cases coeff_ne_zero_of_val_lem : ∃ x, x ∈ U.1
  swap
  · exact ⟨1, fun F _ _ _ P w hP => absurd ⟨P.pt, hP⟩ coeff_ne_zero_of_val_lem⟩
  choose IsMatrixExistsPred34 fx matrixLinearDef_1608 core_arithmetic_eq_lem_9912 hxU hfx htx h_abs_le_hyp_118 using hW
  obtain ⟨n, xa, g, c, hreg, hsum, deriv_coeff_nat_deg_le_lem_6⟩ := hC k V U (fun x => (IsMatrixExistsPred34 x).1) coeff_ne_zero_of_val_lem hxU
  obtain ⟨M, hM⟩ := SumStruct14 hL hB ht g c (fun a y hy => (hreg a y hy).1)
    (fun a y hy => (hreg a y hy).2.1) hsum N
  have h_step_hyp_33672 : ∀ x (j : Fin (matrixLinearDef_1608 x)), ∀ y ∈ (IsMatrixExistsPred34 x).1, PolynomialRingsNs314 y (core_arithmetic_eq_lem_9912 x j) := fun x j =>
    (htx x (core_arithmetic_eq_lem_9912 x j)).2 (Algebra.subset_adjoin ⟨j, rfl⟩)
  have hquot : ∀ x, ∀ y ∈ U.1, y ∈ (IsMatrixExistsPred34 x).1 → IsUnitAt y (f / fx x) := fun x y hy hyx =>
    core_arithmetic_prop_lem_3926 (hf y hy) (hfx x y hyx)
  have h_mem_hyp_182 : ∀ x, ∀ y ∈ U.1, y ∈ (IsMatrixExistsPred34 x).1 → IsUnitAt y (fx x / f) := fun x y hy hyx => by
    rw [← inv_div]
    exact (hquot x y hy hyx).core_arithmetic_eq_lem_90
  have abs_exists_lem_108 : ∀ (a : Fin n) (h : V.K), (∀ y ∈ U.1, y ∈ (IsMatrixExistsPred34 (xa a)).1 → PolynomialRingsNs314 y h) → ∃ N' : ℕ+,
      ∀ (F : Type) [Field F] [NumberField F] [Algebra k F] (P : V.CoreArithmeticNs62 F) (w : Place F), P.pt ∈ U.1 →
        PolynomialRingsNs314 P.pt h → (∀ j, w.norm (P.value_2 (t j)) ≤ w.bound N) → 1 ≤ w.bound M * w.norm (P.value_2 (g a)) →
          w.norm (P.value_2 h) ≤ w.bound N' := by
    intro a h hh
    obtain ⟨e, he⟩ := deriv_coeff_nat_deg_le_lem_6 a h hh
    exact CoreArithmeticStruct196 hL hB ht (fun y hy => (hreg a y hy).1) he N M
  choose NT h_step_hyp_44056 using fun a (j : Fin (matrixLinearDef_1608 (xa a))) => abs_exists_lem_108 a (core_arithmetic_eq_lem_9912 (xa a) j) fun y _ hy => h_step_hyp_33672 _ j y hy
  choose MvpolyPolyIdealStruct154 h_ne_zero_hyp_118 using fun a => abs_exists_lem_108 a (f / fx (xa a)) fun y hy hyx => (hquot _ y hy hyx).2.1
  choose IsSqrtPrimeLePred h_le_hyp_11796 using fun a => abs_exists_lem_108 a (fx (xa a) / f) fun y hy hyx => (h_mem_hyp_182 _ y hy hyx).2.1
  choose IsZmodLePred2 h_eq_hyp_4796 using fun a => h_abs_le_hyp_118 (xa a) (∏ j, NT a j)
  refine ⟨∏ a, IsZmodLePred2 a * MvpolyPolyIdealStruct154 a * IsSqrtPrimeLePred a, fun F _ _ _ P w h_eq_hyp_6392 h_step_hyp_56208 h_step_hyp_29500 => ?_⟩
  obtain ⟨a, ha⟩ := hM F P w h_eq_hyp_6392 h_step_hyp_29500
  have hga : IsUnitAt P.pt (g a) := by
    refine P.schemes_curves_iff_lem_154.1 fun h0 => ?_
    rw [h0, (((hL F).1 w 0 0).2.2.2.1).2 rfl, mul_zero] at ha
    exact absurd ha (by norm_num)
  have hPx : P.pt ∈ (IsMatrixExistsPred34 (xa a)).1 := (hreg a P.pt h_eq_hyp_6392).2.2 hga
  have hfP : IsUnitAt P.pt f := core_arithmetic_prop_lem_2066 hf h_eq_hyp_6392 h_step_hyp_56208
  have h_step_hyp_41864 : IsUnitAt P.pt (fx (xa a)) := core_arithmetic_prop_lem_2066 (hfx _) hPx h_step_hyp_56208
  have h_analytic_hyp_30 := h_eq_hyp_4796 a F P w hPx h_step_hyp_56208 fun j =>
    (h_step_hyp_44056 a j F P w h_eq_hyp_6392 (h_step_hyp_33672 _ j _ hPx) h_step_hyp_29500 ha).trans (prod_le_lem_92 hL w (NT a) j)
  have hQa := h_ne_zero_hyp_118 a F P w h_eq_hyp_6392 (hquot _ _ h_eq_hyp_6392 hPx).2.1 h_step_hyp_29500 ha
  have h_eq_hyp_5188 := h_le_hyp_11796 a F P w h_eq_hyp_6392 (h_mem_hyp_182 _ _ h_eq_hyp_6392 hPx).2.1 h_step_hyp_29500 ha
  rw [core_arithmetic_eq_lem_24068 P hfP h_step_hyp_41864] at hQa
  rw [core_arithmetic_eq_lem_24068 P h_step_hyp_41864 hfP] at h_eq_hyp_5188
  have matrix_linear_le_lem_796 : 1 ≤ w.bound (IsZmodLePred2 a * MvpolyPolyIdealStruct154 a * IsSqrtPrimeLePred a) := ((hL F).2.1 w _ 1).1
  exact (log_abs_le_lem_84 hL w (P.schemes_curves_iff_lem_154.2 hfP) (P.schemes_curves_iff_lem_154.2 h_step_hyp_41864) h_analytic_hyp_30 hQa h_eq_hyp_5188).trans
    (Real.log_le_log (one_pos.trans_le matrix_linear_le_lem_796) (prod_le_lem_92 hL w (fun a => IsZmodLePred2 a * MvpolyPolyIdealStruct154 a * IsSqrtPrimeLePred a) a))

end Arithmetic2.CompleteVarieties
