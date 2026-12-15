import Proofs.PolynomialRings.MatrixLinearNs826Iff160
import Proofs.MatrixLinear.MatrixLinearNs1796MvpolyPolyTot
import Proofs.CoreArithmetic.LPolyCoeffNat
import Proofs.CoreArithmetic.CoreArithmeticNs1438Sum340

set_option autoImplicit false
noncomputable section
namespace PureShimura.MatrixLinearNs826.MatrixLinearNs1796
open Matrix Complex Filter Topology PureShimura.L
open NormedSpace (exp)
variable {D : PolynomialRingsNs280} {e : CoreArithmeticNs1920 D.n ℝ} {y : IsPolynomialRingsEqPred490 D.n ℝ}

theorem matrix_linear_iff_of_mvpoly_poly_lem_2 (a w : IsPolynomialRingsEqPred490 D.n ℂ) : (ad D.L ℂ a * ad D.L ℂ a * ad D.L ℂ w).trace = 0 := by
  have u := (det_ne_zero_lem_14 (R := ℂ) D.mem).isUnit
  have := congrArg (fun M => (M * (matrix_linear_mem_lem_2370 D.L ℂ)⁻¹).trace) (show (ad D.L ℂ a * ad D.L ℂ a * ad D.L ℂ w)ᵀ * matrix_linear_mem_lem_2370 D.L ℂ =
      matrix_linear_mem_lem_2370 D.L ℂ * -(ad D.L ℂ w * (ad D.L ℂ a * ad D.L ℂ a)) by
    rw [transpose_mul, transpose_mul]
    linear_combination (norm := noncomm_ring) (ad D.L ℂ w)ᵀ * (ad D.L ℂ a)ᵀ * matrix_linear_eq_lem_290 (L := D.L) a -
      (ad D.L ℂ w)ᵀ * matrix_linear_eq_lem_290 (L := D.L) a * ad D.L ℂ a + matrix_linear_eq_lem_290 (L := D.L) w * ad D.L ℂ a * ad D.L ℂ a)
  simp only [mul_nonsing_inv_cancel_right _ _ u, trace_transpose] at this
  rw [trace_mul_cycle (matrix_linear_mem_lem_2370 D.L ℂ), nonsing_inv_mul _ u, one_mul, trace_neg, trace_mul_comm (ad D.L ℂ w)] at this
  linear_combination this / 2
theorem has_deriv_eq_lem_108 {n : ℕ} (i : Fin n) : (Pi.single i 1 : IsPolynomialRingsEqPred490 n ℂ) = mvpoly_poly_eq_lem_10 (Pi.single i 1) := funext fun j => by
  simp [mvpoly_poly_eq_lem_10, Pi.single_apply, apply_ite ofReal]
theorem submodule_le_lem_64 {u v : ℝ → IsPolynomialRingsEqPred490 D.n ℂ} {u' v' : IsPolynomialRingsEqPred490 D.n ℂ} (a : HasDerivAt u u' 0) (b : HasDerivAt v v' 0) :
    HasDerivAt (fun t => ad D.L ℂ (u t) *ᵥ v t) (ad D.L ℂ u' *ᵥ v 0 + ad D.L ℂ (u 0) *ᵥ v') 0 := hasDerivAt_pi.2 fun i => by
  simp only [ad, mulVec, dotProduct, Matrix.sum_apply, Matrix.smul_apply, smul_eq_mul, Pi.add_apply, ← Finset.sum_add_distrib]
  exact HasDerivAt.fun_sum fun j _ => (HasDerivAt.fun_sum fun k _ => (hasDerivAt_pi.1 a k).mul_const _).fun_mul (hasDerivAt_pi.1 b j)
theorem core_arithmetic_eq_lem_236 {P : IsPolynomialRingsEqPred490 D.n ℂ → Prop} (k : ∀ᶠ x in 𝓝[D.X] y, P (mvpoly_poly_eq_lem_10 x)) (Z : IsPolynomialRingsEqPred490 D.n ℝ) : ∀ᶠ x in 𝓝[D.X] y, x ∈ D.X ∧
    ∃ u : ℝ → IsPolynomialRingsEqPred490 D.n ℂ, u 0 = mvpoly_poly_eq_lem_10 x ∧ HasDerivAt u (ad D.L ℂ (mvpoly_poly_eq_lem_10 Z) *ᵥ mvpoly_poly_eq_lem_10 x) 0 ∧ ∀ᶠ t in 𝓝 0, P (u t) :=
  (Eventually.and self_mem_nhdsWithin (eventually_eventually_nhdsWithin.2 k)).mono fun x m =>
    ⟨m.1, fun t => mvpoly_poly_eq_lem_10 (exp (t • ad D.L ℝ Z) *ᵥ x), by simp, (derivDef_58 _ x (matrixLinearDef_406 _)).congr_deriv (matrix_linear_mem_lem_1208 Z x).symm,
      (tendsto_nhdsWithin_iff.2 ⟨((core_arithmetic_eq_of_cont_lem_30 _).matrix_mulVec continuous_const).tendsto' 0 x (by simp),
        .of_forall fun t => by rw [← matrix_linear_eq_zero_lem_1314]; exact cont_mem_lem_18 _ m.1⟩).eventually m.2⟩
variable (y) in
def coreArithmeticDef_664 : Set (IsPolynomialRingsEqPred490 D.n ℂ) := {w | ∀ᶠ x in 𝓝[D.X] y, -I • ad D.L ℂ (mvpoly_poly_eq_lem_10 x) *ᵥ w + ad D.L ℂ (mvpoly_poly_eq_lem_10 x) *ᵥ ad D.L ℂ (mvpoly_poly_eq_lem_10 x) *ᵥ w = 0}
theorem matrix_linear_mem_lem_1326 (Z : IsPolynomialRingsEqPred490 D.n ℝ) : ∀ w ∈ coreArithmeticDef_664 y, ad D.L ℂ (mvpoly_poly_eq_lem_10 Z) *ᵥ w ∈ coreArithmeticDef_664 y := fun w m =>
  (core_arithmetic_eq_lem_236 (P := fun u => -I • ad D.L ℂ u *ᵥ w + ad D.L ℂ u *ᵥ ad D.L ℂ u *ᵥ w = 0) m Z).mono fun x ⟨_, u, u0, d, k⟩ => by
    have d1 := submodule_le_lem_64 d (hasDerivAt_const 0 w)
    have := ((d1.fun_const_smul (-I)).fun_add (submodule_le_lem_64 d d1)).unique ((hasDerivAt_const 0 0).congr_of_eventuallyEq k)
    have z := congrArg (ad D.L ℂ (mvpoly_poly_eq_lem_10 Z) *ᵥ ·) k.self_of_nhds
    simp only [u0, matrix_linear_eq_lem_4996, sub_mulVec, ← mulVec_mulVec, mulVec_zero, add_zero, mulVec_sub, mulVec_add, mulVec_smul] at this z
    linear_combination (norm := module) z - this
theorem matrix_linear_mem_lem_1248 {g : CoreArithmeticNs1920 D.n ℂ} (a : N.MatrixLinearNs34 D g) (k : ∀ᶠ x in 𝓝[D.X] y, N.IsTensorLiouvilleMemPred2 D g x x) (Z : IsPolynomialRingsEqPred490 D.n ℝ) :
    g *ᵥ mvpoly_poly_eq_lem_10 Z - mvpoly_poly_eq_lem_10 Z ∈ coreArithmeticDef_664 y := by
  refine (core_arithmetic_eq_lem_236 (P := fun u => I • ad D.L ℂ u *ᵥ (u - g *ᵥ u) = -(u - g *ᵥ u)) (k.mono fun x m => ?_) Z).mono
    fun x ⟨m, u, u0, d, k⟩ => ?_
  · rw [← smul_mulVec]
    exact CoreArithmeticNs3786.wt (core_arithmetic_eq_lem_23454 (matrix_linear_mem_lem_2604 m.1)) (by rw [CoreArithmeticNs3786, ← core_arithmetic_iff_lem_1020]; exact m.2)
  have d1 : HasDerivAt (fun t => u t - g *ᵥ u t) (_ - g *ᵥ ad D.L ℂ (mvpoly_poly_eq_lem_10 Z) *ᵥ mvpoly_poly_eq_lem_10 x) 0 :=
    d.fun_sub (hasDerivAt_pi.2 fun i => HasDerivAt.fun_sum (u := Finset.univ) fun j _ => (hasDerivAt_pi.1 d j).const_mul (g i j))
  have t := ((submodule_le_lem_64 d d1).fun_const_smul I).unique (d1.fun_neg.congr_of_eventuallyEq k)
  have z := k.self_of_nhds
  rw [u0] at z t
  have l := congrArg (· *ᵥ (g *ᵥ mvpoly_poly_eq_lem_10 Z - mvpoly_poly_eq_lem_10 Z)) (sum_le_lem_4 (core_arithmetic_eq_lem_23454 (matrix_linear_mem_lem_2604 m)) (W := ad D.L ℂ (mvpoly_poly_eq_lem_10 x - g *ᵥ mvpoly_poly_eq_lem_10 x)) (by
    rw [← core_arithmetic_eq_lem_17396, IsPolyCoeffNatDegNeZeroPred, smul_mulVec, z, matrix_linear_eq_lem_11984])).2.1
  have r : I • ad D.L ℂ (mvpoly_poly_eq_lem_10 x) *ᵥ ad D.L ℂ (g *ᵥ mvpoly_poly_eq_lem_10 Z - mvpoly_poly_eq_lem_10 Z) *ᵥ g *ᵥ mvpoly_poly_eq_lem_10 x = -(ad D.L ℂ (g *ᵥ mvpoly_poly_eq_lem_10 Z - mvpoly_poly_eq_lem_10 Z) *ᵥ g *ᵥ mvpoly_poly_eq_lem_10 x) := by
    have z := congrArg (ad D.L ℂ (mvpoly_poly_eq_lem_10 Z) *ᵥ ·) z
    simp only [matrix_linear_eq_lem_4996, matrix_linear_eq_lem_7996, MatrixLinearNs2814.matrix_linear_le_of_matrix_lem_2 a.2, sub_mulVec, ← mulVec_mulVec, mulVec_sub, mulVec_smul, mulVec_neg] at t z ⊢
    linear_combination (norm := module) z - t
  generalize g *ᵥ mvpoly_poly_eq_lem_10 Z - mvpoly_poly_eq_lem_10 Z = w at l r ⊢
  rw [show ad D.L ℂ w *ᵥ g *ᵥ mvpoly_poly_eq_lem_10 x = ad D.L ℂ (mvpoly_poly_eq_lem_10 x - g *ᵥ mvpoly_poly_eq_lem_10 x) *ᵥ w - ad D.L ℂ (mvpoly_poly_eq_lem_10 x) *ᵥ w by
    rw [matrix_linear_eq_lem_7996, sub_mulVec, matrix_eq_lem_1910 w]; abel] at r
  have r := congrArg (ad D.L ℂ (mvpoly_poly_eq_lem_10 x) *ᵥ ·) r
  have c := congrArg (· *ᵥ w) (matrix_linear_eq_lem_2648 (matrix_linear_mem_lem_2604 m))
  simp only [coreArithmeticDef_1290, IsPolyCoeffNatDegNeZeroPred, smul_mulVec, add_mulVec, ← mulVec_mulVec, mulVec_smul, zero_mulVec, mulVec_sub, mulVec_neg, pow_three,
    neg_mulVec] at l r c
  generalize ad D.L ℂ (mvpoly_poly_eq_lem_10 x - g *ᵥ mvpoly_poly_eq_lem_10 x) *ᵥ w = q at l r
  have l' := (smul_eq_zero.1 (show (2⁻¹ * I) • (ad D.L ℂ (mvpoly_poly_eq_lem_10 x) *ᵥ q + I • ad D.L ℂ (mvpoly_poly_eq_lem_10 x) *ᵥ ad D.L ℂ (mvpoly_poly_eq_lem_10 x) *ᵥ q) = 0 by
    linear_combination (norm := module) l)).resolve_left (by simp)
  linear_combination (norm := module) l' - r - I • c

variable (h : IsSubmoduleEqZeroPred6 D e)
include h
theorem IsSumEqPred54 : LinearRecurrenceNs142 D (e.map ofReal) := (combinatoricsGraphDef_12 h).map ofRealHom
theorem polyIdealPrimeDef (hy : y ∈ D.X) {s : ℂ} (s0 : s ≠ 0) {W : Set (IsPolynomialRingsEqPred490 D.n ℂ)} (c : ∀ Z, ∀ w ∈ W, ad D.L ℂ (mvpoly_poly_eq_lem_10 Z) *ᵥ w ∈ W)
    (k : ∀ w ∈ W, s • ad D.L ℂ (mvpoly_poly_eq_lem_10 y) *ᵥ w + ad D.L ℂ (mvpoly_poly_eq_lem_10 y) *ᵥ ad D.L ℂ (mvpoly_poly_eq_lem_10 y) *ᵥ w = 0) : ∀ w ∈ W, e.map ofReal *ᵥ w = 0 := by
  let S : Submodule ℝ (IsPolynomialRingsEqPred490 D.n ℝ) :=
    { carrier := {v | ∀ w ∈ W, matrixLinearDef_406 _ v ⬝ᵥ matrix_linear_mem_lem_2370 D.L ℂ *ᵥ w = 0}
      add_mem' := fun a b w p => by rw [map_add, add_dotProduct, a w p, b w p, add_zero]
      zero_mem' := fun w _ => by rw [map_zero, zero_dotProduct]
      smul_mem' := fun r a b w p => by rw [map_smul, smul_dotProduct, b w p, smul_zero] }
  have m : y ∈ S := fun w p => by
    have := congrArg trace (ext_of_mulVec_single (M := s • (ad D.L ℂ (mvpoly_poly_eq_lem_10 y) * ad D.L ℂ w) +
      ad D.L ℂ (mvpoly_poly_eq_lem_10 y) * ad D.L ℂ (mvpoly_poly_eq_lem_10 y) * ad D.L ℂ w) (N := 0) fun i => by
        simp only [add_mulVec, smul_mulVec, ← mulVec_mulVec, zero_mulVec, matrix_eq_lem_1910 w, has_deriv_eq_lem_108, mulVec_neg, smul_neg, ← neg_add, neg_eq_zero]
        exact k _ (c _ w p))
    rw [trace_add, matrix_linear_iff_of_mvpoly_poly_lem_2, add_zero, trace_smul, trace_zero, ← matrix_linear_eq_lem_12614] at this
    exact (smul_eq_zero.1 this).resolve_left s0
  have le : mvpolyPolySumDef D ≤ S := Submodule.span_le.2 fun x p => by
    obtain ⟨b, q, rfl⟩ := (closed_eq_lem_2 (matrix_linear_mem_lem_2604 hy)).1.le ((matrix_linear_iff_lem_1008 hy).ge p)
    obtain ⟨Y, -, r, -⟩ := matrix_linear_exists_lem_1332 (matrix_linear_mem_lem_2604 hy) q
    exact r ▸ (N.CoreArithmeticNs1438.core_arithmetic_eq_lem_16762.1 _ _).2.1 S (fun v a w p => by
      rw [← matrix_linear_eq_lem_11858, ← matrix_linear_mem_lem_1208, PolynomialRingsNs280.artinGaloisDef_152, matrix_eq_lem_1636, neg_eq_zero]; exact a _ (c Y w p)) y m
  refine fun w p => eq_zero_of_mulVec_eq_zero (det_ne_zero_lem_14 D.mem) (funext fun i => ?_)
  have := le (h.2 (Pi.single i 1)).1 w p
  rw [mulVec_single_one] at this
  rwa [mulVec_mulVec, ← (IsSumEqPred54 h).matrix_linear_mem_lem_2370, ← mulVec_mulVec]
theorem matrix_linear_mem_lem_260 (hy : y ∈ D.X) : e.map ofReal *ᵥ mvpoly_poly_eq_lem_10 y = mvpoly_poly_eq_lem_10 y := by rw [← matrix_linear_eq_of_matrix_lem_1158, h.1 y hy]
theorem matrix_linear_eq_lem_6418 (hy : y ∈ D.X) : e.map ofReal * D.mvpoly_poly_coeff_ne_zero_lem y = D.mvpoly_poly_coeff_ne_zero_lem y := by
  rw [PolynomialRingsNs280.mvpoly_poly_coeff_ne_zero_lem, mul_neg, mul_smul_comm, mul_add, mul_smul_comm, pow_two, ← mul_assoc, PolynomialRingsNs280.artinGaloisDef_152, ← (IsSumEqPred54 h).ad, matrix_linear_mem_lem_260 h hy]
theorem val_lt_lem_128 (c : CoreArithmeticNs3204 D) (s : ∀ i j, c.σ (e i j) = e i j) : c.h * e.map ofReal = e.map ofReal * c.h := by
  obtain ⟨m, m', a, -, o⟩ := c.ok
  have i := mul_nonsing_inv _ a.1
  have i' := mul_eq_one_comm.1 i
  have p := matrix_linear_eq_lem_6418 h m'
  have IsSumEqPred54 := IsSumEqPred54 h
  have artinGaloisDef_678 : c.σ.mapMatrix (e.map ofReal) = e.map ofReal := Matrix.ext s
  have q : e.map ofReal * e.map ofReal = e.map ofReal := (Matrix.map_mul (f := ofRealHom)).symm.trans (by rw [cont_measurable_norm_eq_lem h]; rfl)
  have id := fun W => polyIdealPrimeDef h m I_ne_zero (W := W)
  generalize c.h⁻¹ = g at i i'
  generalize e.map ofReal = E at *
  have c1 : LinearRecurrenceNs142 D (1 - g * E * c.h) := fun x => by
    linear_combination (norm := noncomm_ring) i' * ad D.L ℂ x * g * E * c.h - g * a.2 x * g * E * c.h -
      g * ad D.L ℂ (c.h *ᵥ x) * i * E * c.h - g * IsSumEqPred54 (c.h *ᵥ x) * c.h + g * E * a.2 x
  have c2 : LinearRecurrenceNs142 D (c.σ.mapMatrix.symm (1 - g * E * c.h)) := c1.map c.σ.symm.toRingHom
  have z : c.σ.mapMatrix.symm (1 - g * E * c.h) * D.mvpoly_poly_coeff_ne_zero_lem c.y = 0 := c.σ.mapMatrix.injective (by
    rw [map_mul, RingEquiv.apply_symm_apply, map_zero, RingEquiv.mapMatrix_apply]
    linear_combination (norm := noncomm_ring) g * E * o - g * p * c.h * (D.mvpoly_poly_coeff_ne_zero_lem c.y).map c.σ - g * o - i' * (D.mvpoly_poly_coeff_ne_zero_lem c.y).map c.σ)
  have z' := congrArg c.σ.mapMatrix (show E * c.σ.mapMatrix.symm (1 - g * E * c.h) = 0 from mulVec_injective (funext fun v => (mulVec_mulVec v E _).symm.trans
    ((id (Set.range (c.σ.mapMatrix.symm (1 - g * E * c.h)).mulVec) (by
      rintro Z _ ⟨v, rfl⟩; exact ⟨ad D.L ℂ (mvpoly_poly_eq_lem_10 Z) *ᵥ v, by rw [mulVec_mulVec, mulVec_mulVec, c2]⟩) (by
      rintro _ ⟨v, rfl⟩
      rw [PolynomialRingsNs280.mvpoly_poly_coeff_ne_zero_lem, mul_neg, neg_eq_zero, mul_smul_comm, smul_eq_zero_iff_right (inv_ne_zero (two_ne_zero' ℂ)), mul_add, mul_smul_comm, pow_two, ← mul_assoc,
        PolynomialRingsNs280.artinGaloisDef_152, ← c2, mul_assoc (ad _ _ _), ← c2] at z
      simpa only [add_mulVec, smul_mulVec, ← mulVec_mulVec, zero_mulVec] using congrArg (· *ᵥ v) z) _ ⟨v, rfl⟩).trans
        (zero_mulVec v).symm)))
  rw [map_mul, RingEquiv.apply_symm_apply, map_zero, artinGaloisDef_678] at z'
  have d := toLin'.map_eq_zero_iff.1 ((LinearMap.IsIdempotentElem.trace_eq_zero_iff (e := toLin' (g * E * c.h - E)) (by
    rw [IsIdempotentElem, Module.End.mul_eq_comp, ← toLin'_mul]
    congr 1
    linear_combination (norm := noncomm_ring) g * E * i * E * c.h + g * q * c.h + q + z' + z' - IsSumEqPred54.matrix_linear_mem_lem_14 c1)).1 (by
    rw [trace_toLin'_eq, trace_sub, trace_mul_cycle, i, one_mul, sub_self]))
  linear_combination (norm := noncomm_ring) i * E * c.h - c.h * d
omit h
theorem matrix_linear_eq_lem_10350 : IsPolynomialRingsEventuallyPred8 := fun D e h => ⟨cont_measurable_norm_eq_lem h, fun x => ⟨((IsSumEqPred54 h).ad x).symm, (IsSumEqPred54 h x).trans ((IsSumEqPred54 h).ad x).symm⟩, val_lt_lem_128 h,
  fun y hy => ⟨fun g g' q => ⟨congrArg Classical.epsilon (funext fun x => by
    rw [N.IsTensorLiouvilleMemPred2, N.IsTensorLiouvilleMemPred2, ← matrix_linear_mem_lem_260 h hy, mulVec_mulVec, mulVec_mulVec, q]), by
    have c : D.e2 (D.co D.y₀ y) * e.map ofReal = e.map ofReal * D.e2 (D.co D.y₀ y) :=
      ((Commute.one_left _).add_left (IsSumEqPred54 h _)).add_left ((Commute.pow_left (IsSumEqPred54 h _) 2).smul_left _)
    have k : ∀ g, D.mvpoly_poly_coeff_ne_zero_lem D.y₀ * g * D.e2 (D.co D.y₀ y) * D.mvpoly_poly_coeff_ne_zero_lem D.y₀ =
        D.mvpoly_poly_coeff_ne_zero_lem D.y₀ * (g * e.map ofReal) * D.e2 (D.co D.y₀ y) * D.mvpoly_poly_coeff_ne_zero_lem D.y₀ := fun g => by
      linear_combination (norm := noncomm_ring) D.mvpoly_poly_coeff_ne_zero_lem D.y₀ * g * c * D.mvpoly_poly_coeff_ne_zero_lem D.y₀ - D.mvpoly_poly_coeff_ne_zero_lem D.y₀ * g * D.e2 (D.co D.y₀ y) * matrix_linear_eq_lem_6418 h matrix_linear_mem_lem_1022
    rw [PolynomialRingsNs280.detDef_26, PolynomialRingsNs280.detDef_26, k g, k g', q]⟩, fun g a k => by
    have z : e.map ofReal * g = e.map ofReal := ext_of_mulVec_single fun i => by
      rw [← mulVec_mulVec, ← sub_eq_zero, ← mulVec_sub, has_deriv_eq_lem_108]
      exact polyIdealPrimeDef h hy (neg_ne_zero.2 I_ne_zero) matrix_linear_mem_lem_1326 (fun w m => m.self_of_nhdsWithin hy) _ (matrix_linear_mem_lem_1248 a k _)
    refine ((isUnit_iff_isUnit_det (gᵀ * matrix_linear_mem_lem_2370 D.L ℂ)).2 (by
      rw [det_mul, det_transpose]; exact a.1.mul (det_ne_zero_lem_14 D.mem).isUnit)).mul_left_cancel ?_
    rw [← mul_assoc, MatrixLinearNs2814.matrix_linear_mem_lem_2370 a.2 (mul_nonsing_inv g a.1), mul_assoc, ← (IsSumEqPred54 h).matrix_linear_mem_lem_2370, ← mul_assoc, ← transpose_mul, z]⟩⟩

end PureShimura.MatrixLinearNs826.MatrixLinearNs1796
