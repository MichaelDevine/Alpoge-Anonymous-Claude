module
public import Proofs.AbelianHeights.AbelianHeightsNs304FieldMatrixLinearNs2774
import all Proofs.MatrixLinear.CorollariesNormNeZeroPart2
import all Proofs.CoreArithmetic.CorollariesConvexMeasureEq
import all Proofs.CoreArithmetic.CorollariesDiscrExists6
import Proofs.MatrixLinear.CorollariesDiscrEq40
import Proofs.CoreArithmetic.CorollariesZmodEq158

@[expose] public section

open Corollaries UpperHalfPlane Matrix Real Function.Periodic
open scoped MatrixGroups Manifold

namespace AbelianHeightsNs304.E

abbrev CoreArithmeticNs1946 (p : ℕ) := Option (ZMod p)

variable {p : ℕ} [Fact p.Prime]

def absZmodDef_20 : CoreArithmeticNs1946 p → Fin 2 → ZMod p
  | none => ![1, 0]
  | some κ => ![-κ, 1]

def core_arithmetic_eq_lem_13672 (v : Fin 2 → ZMod p) : CoreArithmeticNs1946 p := if v 1 = 0 then none else some (-v 0 / v 1)

def discrAbsDef (G : matrixZmodDef_32 p) (l : CoreArithmeticNs1946 p) : CoreArithmeticNs1946 p := core_arithmetic_eq_lem_13672 (G *ᵥ absZmodDef_20 l)

noncomputable def discrAbsDef_6 : CoreArithmeticNs1946 p → ℍ → ℂ
  | none, τ => ModularForm.discriminant (ofComplex ((p : ℂ) * τ))
  | some κ, τ => ModularForm.discriminant (ofComplex (((τ : ℂ) + (κ.val : ℂ)) / p))

def coreArithmeticDef_1964 (l : CoreArithmeticNs1946 p) : ℕ := if l = none then p ^ 2 else 1

noncomputable def discrAbsDef_4 (l : CoreArithmeticNs1946 p) (τ : ℍ) : ℂ :=
  (p : ℂ) ^ (if l = none then 12 else 0) * discrAbsDef_6 l τ / ModularForm.discriminant τ

def absDef_236 : CoreArithmeticNs1946 p → matrixZmodDef_32 p
  | none => !![1, 0; 0, 1]
  | some κ => !![-κ, -1; 1, 0]

theorem abs_ne_zero_lem_42 (l : CoreArithmeticNs1946 p) : absZmodDef_20 l ≠ 0 := by
  cases l with
  | none => exact fun h => by simpa [absZmodDef_20] using congrFun h 0
  | some κ => exact fun h => by simpa [absZmodDef_20] using congrFun h 1

@[simp] theorem zmod_ne_zero_lem_68 (l : CoreArithmeticNs1946 p) : core_arithmetic_eq_lem_13672 (absZmodDef_20 l) = l := by
  cases l <;> simp [core_arithmetic_eq_lem_13672, absZmodDef_20]

theorem zmod_exists_lem_26 {k : ZMod p} (hk : k ≠ 0) (v : Fin 2 → ZMod p) : core_arithmetic_eq_lem_13672 (k • v) = core_arithmetic_eq_lem_13672 v := by
  simp only [core_arithmetic_eq_lem_13672, Pi.smul_apply, smul_eq_mul, mul_eq_zero, hk, false_or]
  split_ifs with h
  · rfl
  · congr 1
    field_simp

theorem det_zmod_exists_lem_2 {v : Fin 2 → ZMod p} (core_arithmetic_eq_lem_15176 : v ≠ 0) : ∃ k : ZMod p, k ≠ 0 ∧ v = k • absZmodDef_20 (core_arithmetic_eq_lem_13672 v) := by
  unfold core_arithmetic_eq_lem_13672
  split_ifs with h
  · refine ⟨v 0, fun h0 => core_arithmetic_eq_lem_15176 ?_, ?_⟩ <;> ext i <;> fin_cases i <;> simp [absZmodDef_20, *]
  · refine ⟨v 1, h, ?_⟩
    ext i
    fin_cases i
    · simp [absZmodDef_20]
      field_simp
    · simp [absZmodDef_20]

theorem zmod_ne_zero_of_det_lem {G : matrixZmodDef_32 p} (hG : G.det ≠ 0) (l : CoreArithmeticNs1946 p) :
    ∃ k : ZMod p, k ≠ 0 ∧ G *ᵥ absZmodDef_20 l = k • absZmodDef_20 (discrAbsDef G l) :=
  det_zmod_exists_lem_2 fun h => abs_ne_zero_lem_42 l (Matrix.eq_zero_of_mulVec_eq_zero hG h)

theorem core_arithmetic_eq_of_det_lem_32 (G : matrixZmodDef_32 p) {G' : matrixZmodDef_32 p} (hG : G'.det ≠ 0) (l : CoreArithmeticNs1946 p) :
    discrAbsDef (G * G') l = discrAbsDef G (discrAbsDef G' l) := by
  obtain ⟨k, hk, e⟩ := zmod_ne_zero_of_det_lem hG l
  rw [discrAbsDef, ← mulVec_mulVec, e, mulVec_smul, zmod_exists_lem_26 hk]
  rfl

@[simp] theorem det_bij_ne_zero_lem (l : CoreArithmeticNs1946 p) : discrAbsDef 1 l = l := by simp [discrAbsDef]

theorem bij_eq_of_det_lem {G : matrixZmodDef_32 p} (hG : G.det ≠ 0) : Function.Bijective (discrAbsDef G) := by
  refine Finite.injective_iff_bijective.1 (Function.LeftInverse.injective (g := discrAbsDef G⁻¹) fun l => ?_)
  rw [← core_arithmetic_eq_of_det_lem_32 _ hG, nonsing_inv_mul _ hG.isUnit, det_bij_ne_zero_lem]

theorem det_lt_of_zmod_lem {s : ZMod p} (hs : s ≠ 0) (l : CoreArithmeticNs1946 p) : discrAbsDef !![1, 0; 0, s⁻¹] l = l.map (s * ·) := by
  cases l <;> simp [discrAbsDef, core_arithmetic_eq_lem_13672, absZmodDef_20, hs, mul_comm]

theorem det_lt_lem_20 (l : CoreArithmeticNs1946 p) : (absDef_236 l).det = 1 := by cases l <;> simp [absDef_236, det_fin_two]

theorem zmod_iff_lem_68 (l : CoreArithmeticNs1946 p) : (fun i => absDef_236 l i 0) = absZmodDef_20 l := by
  cases l <;> ext i <;> fin_cases i <;> simp [absDef_236, absZmodDef_20]

theorem core_arithmetic_iff_of_zmod_lem_2 (v : Fin 2 → ZMod p) : core_arithmetic_eq_lem_13672 v = none ↔ v 1 = 0 := by simp [core_arithmetic_eq_lem_13672]

theorem abs_lt_lem_240 (ψ : matrixZmodDef_32 p) : discrDef_8 1 ψ = discrAbsDef_6 (core_arithmetic_eq_lem_13672 fun i => ψ i 0) := by
  funext τ
  unfold discrDef_8 core_arithmetic_eq_lem_13672
  split_ifs <;> first | rfl | contradiction

theorem core_arithmetic_eq_lem_1042 (ψ : matrixZmodDef_32 p) : combinatoricsGraphDef_224 ψ = coreArithmeticDef_1964 (core_arithmetic_eq_lem_13672 fun i => ψ i 0) := by
  simp only [combinatoricsGraphDef_224, coreArithmeticDef_1964, core_arithmetic_iff_of_zmod_lem_2]

theorem core_arithmetic_eq_lem_25616 (l : CoreArithmeticNs1946 p) : discrAbsDef_6 l = discrDef_8 1 (absDef_236 l) := by
  rw [abs_lt_lem_240, zmod_iff_lem_68, zmod_ne_zero_lem_68]

theorem core_arithmetic_eq_lem_19042 (g : SL(2, ℤ)) (l : CoreArithmeticNs1946 p) (τ : ℍ) : discrAbsDef_4 (discrAbsDef (zmodZmodDef p g.1) l) (g • τ) = discrAbsDef_4 l τ := by
  have h := discr_zmod_eq_zero_of_det_lem (ψ := absDef_236 l) (by rw [det_lt_lem_20]; exact one_ne_zero) g τ
  have e : (fun i => (zmodZmodDef p g.1 * absDef_236 l) i 0) = zmodZmodDef p g.1 *ᵥ absZmodDef_20 l := by
    rw [← zmod_iff_lem_68]; rfl
  have e1 : (zmodZmodDef p g.1 * absDef_236 l) 1 0 = 0 ↔ discrAbsDef (zmodZmodDef p g.1) l = none := by
    rw [discrAbsDef, core_arithmetic_iff_of_zmod_lem_2, ← e]
  have e2 : absDef_236 l 1 0 = 0 ↔ l = none := by cases l <;> simp [absDef_236]
  rw [abs_lt_lem_240, abs_lt_lem_240, e, zmod_iff_lem_68, zmod_ne_zero_lem_68] at h
  simp only [e1, e2] at h
  exact h

omit [Fact p.Prime] in
theorem discr_ne_zero_lem_12 (l : CoreArithmeticNs1946 p) (τ : ℍ) : discrAbsDef_6 l τ ≠ 0 := by
  cases l <;> exact ModularForm.discriminant_ne_zero _

theorem discr_prime_ne_zero_lem (l : CoreArithmeticNs1946 p) (τ : ℍ) : discrAbsDef_4 l τ ≠ 0 :=
  div_ne_zero (mul_ne_zero (pow_ne_zero _ (Nat.cast_ne_zero.2 (Fact.out : p.Prime).ne_zero)) (discr_ne_zero_lem_12 l τ))
    (ModularForm.discriminant_ne_zero τ)

theorem discr_has_sum_coeff_exists_lem (l : CoreArithmeticNs1946 p) : MDiff (discrAbsDef_6 l) := core_arithmetic_eq_lem_25616 l ▸ core_arithmetic_lt_lem_490 1 _

theorem discr_has_sum_coeff_ne_zero_lem :
    ∃ V : CoreArithmeticNs1946 p → PowerSeries (matrixZmodPrimeDef p),
      (∀ l, IsUnit (PowerSeries.constantCoeff (V l)) ∧ ∀ τ : ℍ,
        HasSum (fun n => ((PowerSeries.coeff n (V l) : matrixZmodPrimeDef p) : ℂ) * qParam p τ ^ n)
          (qParam p τ ^ ((p : ℤ) - coreArithmeticDef_1964 l) * discrAbsDef_6 l τ / ModularForm.discriminant τ)) ∧
      ∀ (σ : matrixZmodPrimeDef p ≃+* matrixZmodPrimeDef p) (s : ZMod p), s ≠ 0 →
        σ (zmodPrimeDef_14 p) = zmodPrimeDef_14 p ^ s.val → ∀ l, PowerSeries.map σ.toRingHom (V l) = V (l.map (s * ·)) := by
  obtain ⟨V, h1, h2⟩ := discr_det_has_sum_ne_zero_lem (p := p)
  have d : ∀ l : CoreArithmeticNs1946 p, (absDef_236 l).det ≠ 0 := fun l => by rw [det_lt_lem_20]; exact one_ne_zero
  have k : ∀ l (τ : ℍ), HasSum (fun n => ((PowerSeries.coeff n (V (absDef_236 l) 1) : matrixZmodPrimeDef p) : ℂ) * qParam p τ ^ n)
      (qParam p τ ^ ((p : ℤ) - coreArithmeticDef_1964 l) * discrAbsDef_6 l τ / ModularForm.discriminant τ) := fun l τ => by
    have := (h1 _ (d l) 1).2 τ
    rwa [abs_lt_lem_240, core_arithmetic_eq_lem_1042, zmod_iff_lem_68, zmod_ne_zero_lem_68] at this
  refine ⟨fun l => V (absDef_236 l) 1, fun l => ⟨(h1 _ (d l) 1).1, k l⟩, fun σ s hs hσ l => ?_⟩
  rw [h2 σ s hs hσ _ (d l)]
  have e : (core_arithmetic_eq_lem_13672 fun i => (!![1, 0; 0, s⁻¹] * absDef_236 l * !![1, 0; 0, s] : matrixZmodDef_32 p) i 0) = l.map (s * ·) := by
    cases l <;> simp [core_arithmetic_eq_lem_13672, absDef_236, hs, mul_comm]
  have d' : (!![1, 0; 0, s⁻¹] * absDef_236 l * !![1, 0; 0, s] : matrixZmodDef_32 p).det ≠ 0 := by
    rw [det_mul, det_mul, det_lt_lem_20]
    simp [det_fin_two_of, hs]
  ext n
  refine sub_eq_zero.1 (convex_measure_eq_zero_of_has_sum_norm_lem (h := p) (Nat.cast_pos.2 (Fact.out : p.Prime).pos)
    (d := fun n => ((PowerSeries.coeff n (V (!![1, 0; 0, s⁻¹] * absDef_236 l * !![1, 0; 0, s]) 1) : matrixZmodPrimeDef p) : ℂ) -
      ((PowerSeries.coeff n (V (absDef_236 (l.map (s * ·))) 1) : matrixZmodPrimeDef p) : ℂ)) (fun τ => ?_) n)
  have := ((h1 _ d' 1).2 τ).sub (k (l.map (s * ·)) τ)
  rw [abs_lt_lem_240, core_arithmetic_eq_lem_1042, e, sub_self] at this
  simpa only [sub_mul] using this

theorem discr_sum_eq_of_zmod_lem (e : ℕ × ZMod p → ℤ) (w : CoreArithmeticNs1946 p → ℤ) (c₀ : ℤ) (hw : ∀ l, (p : ℤ) ∣ w l)
    (he : ∀ x, e x = if (x.1 : ZMod p) + 1 = 0 ∧ x.2 = 0 then c₀ else w (core_arithmetic_eq_lem_13672 ![x.2, -((x.1 : ZMod p) + 1)])) (τ : ℍ) :
    Complex.exp (24 * ∑' x : ℕ × ZMod p, (e x : ℂ) * Complex.log (1 - ZMod.stdAddChar x.2 * qParam p τ ^ (x.1 + 1))) =
      (∏ l, (discrAbsDef_6 l τ / qParam p τ ^ coreArithmeticDef_1964 l) ^ w l) *
        (ModularForm.discriminant τ / qParam p τ ^ p) ^ (c₀ - ∑ l, w l) := by
  have hp0 : (0 : ℝ) < p := Nat.cast_pos.mpr (Fact.out : p.Prime).pos
  have hT : ‖qParam p (τ : ℂ)‖ < 1 := norm_qParam_lt_one hp0 τ.2
  have val_fld_2864 : qParam p (τ : ℂ) ≠ 0 := qParam_ne_zero _
  have hΔ : ModularForm.discriminant τ = qParam p (τ : ℂ) ^ p *
      (∏' n : ℕ, (1 - (qParam p (τ : ℂ) ^ p) ^ (n + 1))) ^ 24 := by
    rw [discr_prod_eq_lem_4, matrix_linear_ne_zero_lem_580 (p := p)]
  have core_arithmetic_eq_of_has_deriv_lem : 0 < ((p : ℂ) * τ).im := by simpa using mul_pos hp0 τ.im_pos
  have h_cont_hyp_250 : ∀ κ : ZMod p, 0 < (((τ : ℂ) + (κ.val : ℂ)) / p).im := fun κ => by
    rw [Complex.div_natCast_im, Complex.add_im, Complex.natCast_im, add_zero]
    exact div_pos τ.2 hp0
  rw [(div_eq_iff (pow_ne_zero p val_fld_2864)).2 (hΔ.trans (mul_comm _ _)), Fintype.prod_option, Fintype.sum_option]
  simp only [discrAbsDef_6, coreArithmeticDef_1964, ↓reduceIte, reduceCtorEq, discr_prod_eq_lem core_arithmetic_eq_of_has_deriv_lem, discr_prod_eq_lem (h_cont_hyp_250 _),
    matrix_linear_ne_zero_lem_52, zmod_eq_lem_92, pow_one]
  generalize qParam p (τ : ℂ) = T at hT val_fld_2864
  have hw1 : ∀ κ : ZMod p, ‖ZMod.stdAddChar κ * T‖ < 1 := fun κ => by
    rw [norm_mul, ZMod.stdAddChar_apply]
    simpa using hT
  have hw' : ‖T ^ p‖ < 1 := by
    rw [norm_pow]
    exact pow_lt_one₀ (norm_nonneg _) hT (Fact.out : p.Prime).ne_zero
  obtain ⟨S, hS, h_step_hyp_40278⟩ := matrix_linear_prop_of_has_sum_norm_lem (p := p) hT
  have hs : HasSum (fun x : ℕ × ZMod p => (e x : ℂ) * Complex.log (1 - ZMod.stdAddChar x.2 * T ^ (x.1 + 1)))
      (w none * S + ∑ κ : ZMod p, w (some κ) * ∑' n : ℕ, Complex.log (1 - (ZMod.stdAddChar κ * T) ^ (n + 1)) +
        (c₀ - (w none + ∑ κ, w (some κ)) : ℤ) * ∑' n : ℕ, Complex.log (1 - (T ^ p) ^ (n + 1))) := by
    convert ((hS.mul_left (w none : ℂ)).add (hasSum_sum (s := Finset.univ) fun κ _ =>
      (has_sum_sum_eq_of_matrix_lem_8 hT κ).mul_left (w (some κ) : ℂ))).add
      ((Corollaries.has_sum_sum_eq_zero_of_norm_lem (p := p) hT).mul_left ((c₀ - (w none + ∑ κ, w (some κ)) : ℤ) : ℂ)) using 1
    funext x
    simp only [← mul_assoc, ← Finset.sum_mul, ← add_mul]
    congr 1
    rw [he x]
    generalize (x.1 : ZMod p) + 1 = a
    generalize x.2 = b
    by_cases ha : a = 0
    · by_cases hb : b = 0 <;> simp [ha, hb, core_arithmetic_eq_lem_13672]
    · have : ∀ κ, b = a * κ ↔ b / a = κ := fun κ => by rw [div_eq_iff ha, mul_comm]
      simp [ha, core_arithmetic_eq_lem_13672, this]
  have hz : ∀ κ : ZMod p, (ZMod.stdAddChar κ : ℂ) ^ w (some κ) = 1 := fun κ => by
    obtain ⟨k, hk⟩ := hw (some κ)
    rw [hk, _root_.zpow_mul, zpow_natCast, ← AddChar.map_nsmul_eq_pow, nsmul_eq_mul, ZMod.natCast_self,
      zero_mul, AddChar.map_zero_eq_one, _root_.one_zpow]
  have h_le_hyp_12202 : ∀ (k : ℤ) (z : ℂ), Complex.exp (24 * (k * z)) = (Complex.exp z ^ 24) ^ k := fun k z => by
    rw [← Complex.exp_nat_mul, ← Complex.exp_int_mul]
    congr 1
    push_cast
    ring
  rw [hs.tsum_eq, mul_add, mul_add, Finset.mul_sum, Complex.exp_add, Complex.exp_add, Complex.exp_sum, h_le_hyp_12202, h_le_hyp_12202, h_step_hyp_40278,
    matrix_linear_prop_of_norm_sum_lem hw', mul_div_cancel_left₀ _ (pow_ne_zero _ val_fld_2864)]
  congr 2
  refine Finset.prod_congr rfl fun κ _ => ?_
  rw [h_le_hyp_12202, matrix_linear_prop_of_norm_sum_lem (hw1 κ), mul_right_comm, mul_div_cancel_right₀ _ val_fld_2864, mul_zpow, hz, one_mul]

end AbelianHeightsNs304.E
