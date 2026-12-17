module
public import Proofs.Measure.MeasureIntegrableIntegralEqZero2
public import Proofs.Matrix.MatrixSubfieldComplexEq
public import Proofs.Polynomial.PolyMatrixDet20
import Mathlib.Analysis.SpecialFunctions.Integrals.Basic
import Mathlib.MeasureTheory.Integral.Prod

@[expose] public section

noncomputable section

namespace aux_sym_5167.aux_sym_6953

open Matrix Complex

variable {g : ℕ}

open aux_sym_5167.AuxStruct51

private theorem aux_le_lem_10526 {m : auxDef_8359 g → ℤ} (hm : AuxNs2141 m) (p : auxDef_8359 g) :
    |m p| ≤ aux_sym_5547 m := by
  have hdiag : ∀ j, 0 ≤ m (auxDef_12882 j) := fun j => by
    have h := hm (auxDef_12882 j)
    change 2 * |m (auxDef_12882 j)| ≤ m (auxDef_12882 j) + m (auxDef_12882 j) at h
    linarith [abs_nonneg (m (auxDef_12882 j)), le_abs_self (m (auxDef_12882 j))]
  have hle : ∀ j, m (auxDef_12882 j) ≤ aux_sym_5547 m := fun j =>
    Finset.single_le_sum (f := fun k => m (auxDef_12882 k)) (fun k _ => hdiag k) (Finset.mem_univ j)
  linarith [hm p, hle p.1.1, hle p.1.2]

private theorem aux_le_lem_8270 (D B : ℕ) :
    {q : {q : ℕ × (auxDef_8359 g → ℤ) | AuxNs2141 q.2} |
      q.1.1 ≤ D ∧ aux_sym_5547 q.1.2 ≤ B}.Finite := by
  have hfin : (Set.Iic D ×ˢ Set.pi Set.univ fun _ : auxDef_8359 g => Set.Icc (-(B : ℤ)) B).Finite :=
    (Set.finite_Iic D).prod (Set.Finite.pi fun _ => Set.finite_Icc _ _)
  refine (hfin.preimage Subtype.val_injective.injOn).subset ?_
  rintro ⟨⟨d, m⟩, hm⟩ ⟨hd, hB⟩
  exact ⟨hd, fun p _ => abs_le.mp ((aux_le_lem_10526 hm p).trans hB)⟩

private theorem aux_eq_lem_6113 (m m' : auxDef_8359 g → ℤ) :
    aux_sym_5547 (m + m') = aux_sym_5547 m + aux_sym_5547 m' := by
  simp [aux_sym_5547, Finset.sum_add_distrib]

private theorem eq_of_complex_lem_827 (M d d' : ℕ) (m m' : auxDef_8359 g → ℤ) (x : optionDef_95 g → ℂ) :
    complexDef_264 M (d + d') (m + m') x = complexDef_264 M d m x * complexDef_264 M d' m' x := by
  simp only [complexDef_264, pow_add, Pi.add_apply, Int.cast_add, add_mul, add_div, Finset.sum_add_distrib, mul_add,
    Complex.exp_add]
  ring

theorem aux_eq_zero_lem_882 {M : ℕ} (hM : 0 < M) {F G : aux_sym_765 g} (hF : AuxNs3064 ⊤ M F)
    (hG : AuxNs3064 ⊤ M G) {B : ℤ} (h : ∀ d m, aux_sym_5547 m < B → measureIntegralLinearMapDef M d m F = 0) :
    ∀ d m, aux_sym_5547 m < B → measureIntegralLinearMapDef M d m (F * G) = 0 := by
  intro d₀ m₀ hm₀
  obtain ⟨J, aux_sym_10016, h_step_20234, aux_sym_3718, -, h_step_24254, h_step_38240, h_step_22058⟩ := hG
  let S : Set (ℕ × (auxDef_8359 g → ℤ)) := {q | AuxNs2141 q.2}
  have hfin : ∀ D B : ℕ, {i : S × J | i.1.1.1 + aux_sym_10016 i.2 ≤ D ∧ aux_sym_5547 (i.1.1.2 + h_step_20234 i.2) ≤ B}.Finite := by
    intro D B
    refine ((aux_le_lem_8270 D B).prod (h_step_38240 D B)).subset ?_
    rintro ⟨q, j⟩ ⟨hd, hB⟩
    have h1 := aux_le_lem_2018 q.2
    have h2 := aux_le_lem_2018 (h_step_24254 j)
    rw [aux_eq_lem_6113] at hB
    exact ⟨⟨by omega, by linarith⟩, by omega, by linarith⟩
  have hsum : ∀ x : aux_sym_1936 g,
      HasSum (fun i : S × J => measureIntegralLinearMapDef M i.1.1.1 i.1.1.2 F * aux_sym_3718 i.2 *
        complexDef_264 M (i.1.1.1 + aux_sym_10016 i.2) (i.1.1.2 + h_step_20234 i.2) x.1) ((F * G).1 x) ∧
      Summable fun i : S × J => ‖measureIntegralLinearMapDef M i.1.1.1 i.1.1.2 F * aux_sym_3718 i.2 *
        complexDef_264 M (i.1.1.1 + aux_sym_10016 i.2) (i.1.1.2 + h_step_20234 i.2) x.1‖ := by
    intro x
    obtain ⟨h_step_36299, hFn⟩ := hF.norm_of_subfield_complex_lem hM x
    obtain ⟨h_step_48548, h_step_49339⟩ := h_step_22058 x
    have hsupp : Function.support
        (fun q : ℕ × (auxDef_8359 g → ℤ) => measureIntegralLinearMapDef M q.1 q.2 F * complexDef_264 M q.1 q.2 x.1) ⊆ S := by
      intro q hq
      by_contra h_step_32101
      refine hq ?_
      change measureIntegralLinearMapDef M q.1 q.2 F * complexDef_264 M q.1 q.2 x.1 = 0
      rw [hF.eq_zero_of_subfield_complex_lem hM q.1 h_step_32101, zero_mul]
    let aux_sym_5389 : S → ℂ := fun q => measureIntegralLinearMapDef M q.1.1 q.1.2 F * complexDef_264 M q.1.1 q.1.2 x.1
    let aux_sym_1876 : J → ℂ := fun j => aux_sym_3718 j * complexDef_264 M (aux_sym_10016 j) (h_step_20234 j) x.1
    have h_step_53958 : HasSum aux_sym_5389 (F.1 x) := (hasSum_subtype_iff_of_support_subset hsupp).mpr h_step_36299
    have h_step_34985 : Summable fun q => ‖aux_sym_5389 q‖ := hFn.subtype S
    have h_step_12338 : ∀ i : S × J, measureIntegralLinearMapDef M i.1.1.1 i.1.1.2 F * aux_sym_3718 i.2 *
        complexDef_264 M (i.1.1.1 + aux_sym_10016 i.2) (i.1.1.2 + h_step_20234 i.2) x.1 =
        measureIntegralLinearMapDef M i.1.1.1 i.1.1.2 F * complexDef_264 M i.1.1.1 i.1.1.2 x.1 *
          (aux_sym_3718 i.2 * complexDef_264 M (aux_sym_10016 i.2) (h_step_20234 i.2) x.1) := by
      intro i
      rw [eq_of_complex_lem_827]
      ring
    have hmul : HasSum (fun i : S × J => measureIntegralLinearMapDef M i.1.1.1 i.1.1.2 F * complexDef_264 M i.1.1.1 i.1.1.2 x.1 *
        (aux_sym_3718 i.2 * complexDef_264 M (aux_sym_10016 i.2) (h_step_20234 i.2) x.1)) (F.1 x * G.1 x) :=
      HasSum.mul (f := aux_sym_5389) (g := aux_sym_1876) h_step_53958 h_step_48548 (summable_mul_of_summable_norm (f := aux_sym_5389) (g := aux_sym_1876) h_step_34985 h_step_49339)
    have hnorm : Summable fun i : S × J => ‖measureIntegralLinearMapDef M i.1.1.1 i.1.1.2 F * complexDef_264 M i.1.1.1 i.1.1.2 x.1 *
        (aux_sym_3718 i.2 * complexDef_264 M (aux_sym_10016 i.2) (h_step_20234 i.2) x.1)‖ := Summable.mul_norm (f := aux_sym_5389) (g := aux_sym_1876) h_step_34985 h_step_49339
    have aux_sym_6589 : (F * G).1 x = F.1 x * G.1 x := rfl
    simp only [h_step_12338, aux_sym_6589]
    exact ⟨hmul, hnorm⟩
  rw [sum_eq_of_complex_norm_lem (I := S × J) hM (fun i => (i.1.2 : AuxNs2141 i.1.1.2).add (h_step_24254 i.2))
    hfin hsum d₀ m₀]
  refine (tsum_congr fun i => ?_).trans tsum_zero
  split_ifs with hi
  · obtain ⟨-, hm⟩ := hi
    have h2 := aux_le_lem_2018 (h_step_24254 i.2)
    have aux_sym_6778 := aux_eq_lem_6113 i.1.1.2 (h_step_20234 i.2)
    rw [hm] at aux_sym_6778
    rw [h _ _ (by linarith), zero_mul]
  · rfl

theorem aux_eq_zero_lem_468 {M : ℕ} (hM : 0 < M) {F : aux_sym_765 g} {d : ℕ}
    (hF : AuxNs3064 ⊤ M F) (hd : AuxNs6355 d F) {d' : ℕ} (h : d' ≠ d) (m : auxDef_8359 g → ℤ) :
    measureIntegralLinearMapDef M d' m F = 0 := by
  obtain ⟨f, hf⟩ := hd
  set c : ℂ := ((d : ℂ) - d') * I with h_step_12036
  have aux_sym_2202 : ∀ v : ℝ × (auxDef_8359 g → ℝ), complexExpSumDef_3 M d' m F v =
      exp (c * v.1) * (f (matrixDef_67 (complexExpDef_14 ((0 : ℝ), v.2))) *
        exp (-(2 * Real.pi * I * ∑ p, (m p : ℂ) * (v.2 p + auxDef_10581 g p * I) / (M : ℂ) ^ 2))) := by
    intro v
    have hx := hf ⟨_, aux_mem_lem_1447 v⟩
    have aux_sym_9549 : AuxNs6910.aux_sym_383 F (complexExpDef_14 v) = F.1 ⟨complexExpDef_14 v, aux_mem_lem_1447 v⟩ :=
      AuxNs6910.aux_eq_lem_12587 F ⟨_, aux_mem_lem_1447 v⟩
    have aux_sym_4200 : exp (c * v.1) = exp (v.1 * I) ^ d * exp (-(d' * v.1 * I)) := by
      rw [← Complex.exp_nat_mul, ← Complex.exp_add, h_step_12036]
      congr 1
      ring
    rw [complexExpSumDef_3, aux_sym_9549, hx, aux_sym_4200]
    have hb : matrixDef_67 (complexExpDef_14 v) = matrixDef_67 (complexExpDef_14 ((0 : ℝ), v.2)) := rfl
    change exp (v.1 * I) ^ d * f (matrixDef_67 (complexExpDef_14 v)) * _ * _ = _
    rw [hb]
    ring
  have hθ : ∫ θ in Set.Icc (0 : ℝ) (2 * Real.pi), exp (c * θ) = 0 := by
    have hc : c ≠ 0 := mul_ne_zero (sub_ne_zero.mpr (Nat.cast_injective.ne h.symm)) I_ne_zero
    rw [MeasureTheory.integral_Icc_eq_integral_Ioc, ← intervalIntegral.integral_of_le Real.two_pi_pos.le,
      integral_exp_mul_complex hc]
    have h1 : exp (c * ((2 * Real.pi : ℝ) : ℂ)) = 1 := by
      rw [← Complex.exp_int_mul_two_pi_mul_I ((d : ℤ) - d'), h_step_12036]
      congr 1
      push_cast
      ring
    rw [h1]
    simp
  simp only [measureIntegralLinearMapDef, LinearMap.coe_mk, AddHom.coe_mk]
  refine mul_eq_zero_of_right _ ?_
  simp_rw [aux_sym_2202]
  rw [MeasureTheory.Measure.volume_eq_prod, ← MeasureTheory.Measure.prod_restrict,
    MeasureTheory.integral_prod_mul (fun θ : ℝ => exp (c * θ)) (fun X : auxDef_8359 g → ℝ =>
      f (matrixDef_67 (complexExpDef_14 ((0 : ℝ), X))) *
        exp (-(2 * Real.pi * I * ∑ p, (m p : ℂ) * (X p + auxDef_10581 g p * I) / (M : ℂ) ^ 2))), hθ, zero_mul]

end aux_sym_5167.aux_sym_6953
