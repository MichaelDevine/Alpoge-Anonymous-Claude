import Proofs.MatrixLinear.MatrixLinearNs1444SumEq1124
import Proofs.MatrixLinear.MatrixLinearNs1452Std
import Proofs.MatrixLinear.LMvpolyPolyCoeff
set_option autoImplicit false
noncomputable section
namespace PureShimura.MatrixLinearNs1452.MatrixLinearNs1444
open Matrix PureShimura.L
variable {n : ℕ} {L : MatrixMatrixSumStruct n} {K : Type} [Field K] [CharZero K]
section
variable (u : (matrix_linear_mem_lem_2370 L K).det ≠ 0)
include u
theorem rep (φ : IsPolynomialRingsEqPred490 n K →ₗ[K] K) : ∃ y, ∀ x, x ⬝ᵥ matrix_linear_mem_lem_2370 L K *ᵥ y = φ x := ⟨(matrix_linear_mem_lem_2370 L K)⁻¹ *ᵥ fun i => φ (Pi.single i 1), fun x => by
  rw [mulVec_mulVec, mul_nonsing_inv _ u.isUnit, one_mulVec]
  exact ((congrArg φ (pi_eq_sum_univ' x)).trans (by simp only [map_sum, map_smul]; rfl)).symm⟩
theorem polynomial_rings_dvd_of_mvpoly_poly_lem {y : IsPolynomialRingsEqPred490 n K} (h : ∀ x, x ⬝ᵥ matrix_linear_mem_lem_2370 L K *ᵥ y = 0) : y = 0 :=
  eq_zero_of_mulVec_eq_zero u (funext fun i => by simpa using h (Pi.single i 1))
theorem matrix_sum_eq_zero_lem_8 {y : IsPolynomialRingsEqPred490 n K} (h : ad L K y = 0) : y = 0 := polynomial_rings_dvd_of_mvpoly_poly_lem u fun x => by rw [matrix_linear_eq_lem_12614, h, mul_zero, trace_zero]
theorem tot_deg_ne_zero_lem_2 {δ : CoreArithmeticNs1920 n K} (d : ∀ x, ad L K (δ *ᵥ x) = δ * ad L K x - ad L K x * δ) : ∃ y, δ = ad L K y := by
  obtain ⟨y, e⟩ := rep u (traceLinearMap _ K K ∘ₗ LinearMap.mulRight K δ ∘ₗ matrixDef_478 L K)
  refine ⟨y, ((isUnit_iff_isUnit_det _).2 u.isUnit).mul_left_cancel (mvpoly_poly_coeff_eq_lem_76 fun a b => ?_)⟩
  have : _ = (ad L K (ad L K b *ᵥ a) * δ).trace := e (ad L K b *ᵥ a)
  rw [matrix_linear_eq_lem_12614, matrix_linear_eq_lem_4996] at this
  rw [← mulVec_mulVec, ← mulVec_mulVec, matrix_linear_eq_lem_12614, matrix_linear_eq_lem_12614, d, matrix_linear_eq_lem_4996]
  simp only [mul_sub, sub_mul, trace_sub, ← mul_assoc, trace_mul_cycle (ad L K a) _ (ad L K b)] at this ⊢
  exact this.symm
theorem matrix_linear_exists_lem_1440 {e : IsPolynomialRingsEqPred490 n K} (h : IsNilpotent (ad L K e)) : ∃ z, (ad L K e * ad L K e) *ᵥ z = e := by
  by_contra f
  obtain ⟨φ, p, q⟩ := Submodule.exists_dual_map_eq_bot_of_notMem (p := LinearMap.range (ad L K e * ad L K e).mulVecLin) f inferInstance
  obtain ⟨y, hy⟩ := rep u φ
  have z : ad L K e *ᵥ ad L K e *ᵥ y = 0 := polynomial_rings_dvd_of_mvpoly_poly_lem u fun x => by
    have : φ ((ad L K e * ad L K e) *ᵥ x) = 0 := (Submodule.eq_bot_iff _).1 q _ ⟨_, ⟨x, rfl⟩, rfl⟩
    rwa [← hy, ← mulVec_mulVec, matrix_eq_lem_1636, matrix_eq_lem_1636, neg_neg] at this
  refine p ?_
  rw [← hy, matrix_linear_eq_lem_12614, trace_mul_comm]
  exact (isNilpotent_trace_of_isNilpotent (matrix_linear_eq_zero_lem_1668 K (Y := ad L K (ad L K e *ᵥ y)) h (by rw [matrix_linear_eq_lem_4996, add_sub_cancel])
    (sub_eq_zero.1 (by rw [← matrix_linear_eq_lem_4996, z, sum_eq_zero_lem_176])))).eq_zero
end
theorem idealDef (u : (matrix_linear_mem_lem_2370 L K).det ≠ 0) {e : IsPolynomialRingsEqPred490 n K} (h : IsNilpotent (ad L K e)) {s : CoreArithmeticNs1920 n K} (hs : MatrixLinearNs2814 L s)
    (matrixLinearDef_1370 : Module.End.IsSemisimple (toLin' s)) (polynomial_rings_eq_lem_2330 : s *ᵥ e = e) : ∃ h f, s *ᵥ f = f ∧ ad L K e *ᵥ f = h ∧ ad L K h *ᵥ e = (2 : K) • e ∧
      ad L K h *ᵥ f = -((2 : K) • f) := by
  have c : ∀ v, s *ᵥ ad L K e *ᵥ v = ad L K e *ᵥ s *ᵥ v := fun v => by rw [hs.matrix_linear_le_of_matrix_lem_2, polynomial_rings_eq_lem_2330]
  obtain ⟨z, matrix_linear_mem_lem_1776, matrix_linear_ne_zero_lem_38⟩ : ∃ z, ad L K e *ᵥ ad L K e *ᵥ z = -((2 : K) • e) ∧ s *ᵥ z = z := by
    obtain ⟨z, hz⟩ := matrix_linear_exists_lem_1440 u h
    have m : ∀ v, toLin' (ad L K e * ad L K e) v = ad L K e *ᵥ ad L K e *ᵥ v := fun v => by rw [toLin'_apply, mulVec_mulVec]
    obtain ⟨q, witt_subspace_eq_lem_336, core_arithmetic_exists_lem_182, matrix_linear_ne_zero_lem_334⟩ := submodule_exists_lem_6 matrixLinearDef_1370 (toLin' (ad L K e * ad L K e)) fun v f => by
      rw [m] at f ⊢; rw [toLin'_apply, ← c, ← c, f, mulVec_zero]
    obtain ⟨w, a, b⟩ := matrix_linear_ne_zero_lem_334 (-((2 : K) • z))
    rw [m, map_neg, map_smul, toLin'_apply, hz] at b
    exact ⟨w, b, sub_eq_zero.1 (core_arithmetic_exists_lem_182 _ (sub_mem (witt_subspace_eq_lem_336 w a) a) (by
      rw [map_sub, m, m, ← c, ← c, b, mulVec_neg, mulVec_smul, polynomial_rings_eq_lem_2330, sub_self]))⟩
  obtain ⟨t, ht⟩ : ∃ t, ad L K e *ᵥ z = t := ⟨_, rfl⟩
  have st : s *ᵥ t = t := by rw [← ht, c, matrix_linear_ne_zero_lem_38]
  have r1 : ad L K e * ad L K z = ad L K z * ad L K e + ad L K t := by rw [← ht, matrix_linear_eq_lem_4996, add_sub_cancel]
  rw [ht] at matrix_linear_mem_lem_1776
  have r2 : ad L K e * ad L K t = ad L K t * ad L K e - (2 : K) • ad L K e := by
    rw [← matrix_linear_eq_zero_lem_1314, sub_eq_add_neg, ← matrix_linear_eq_lem_11984, ← matrix_linear_mem_lem_1776, matrix_linear_eq_lem_4996, add_sub_cancel]
  have matrix_linear_le_lem_238 : ∀ v, ad L K e *ᵥ (ad L K t *ᵥ v + (2 : K) • v) = ad L K t *ᵥ ad L K e *ᵥ v := fun v => by
    rw [mulVec_add, mulVec_mulVec, r2, sub_mulVec, smul_mulVec, mulVec_smul, sub_add_cancel, mulVec_mulVec]
  have inj : ∀ v, ad L K e *ᵥ v = 0 → ad L K t *ᵥ v + (2 : K) • v = 0 → v = 0 := fun v a b => by
    have : ∀ i : ℕ, ∃ w, ad L K e ^ i *ᵥ w = v := fun i => by
      induction i with
      | zero => exact ⟨v, by simp⟩
      | succ i ih =>
        obtain ⟨w, hw⟩ := ih
        have := congrArg (· *ᵥ w) (matrix_linear_eq_lem_2618 r1 r2 i)
        have a' : ad L K e ^ (i + 1) *ᵥ w = 0 := by rw [pow_succ', ← mulVec_mulVec, hw, a]
        simp only [sub_mulVec, add_mulVec, smul_mulVec, ← mulVec_mulVec, a', hw, mulVec_zero, eq_neg_of_add_eq_zero_left b] at this
        have p : (i + 1 : K) ≠ 0 := by exact_mod_cast i.succ_ne_zero
        have p' : (i + 2 : K) ≠ 0 := by exact_mod_cast (i + 1).succ_ne_zero
        refine ⟨(-((i + 1) * (i + 2) : K)⁻¹) • ad L K z *ᵥ w, ?_⟩
        rw [mulVec_smul, this]
        match_scalars; field_simp; ring
    obtain ⟨k, hk⟩ := h
    obtain ⟨w, hw⟩ := this k
    rw [← hw, hk, zero_mulVec]
  obtain ⟨⟨y, core_arithmetic_le_lem_1694⟩, y2⟩ := (LinearMap.injective_iff_surjective (f := ((ad L K t).mulVecLin + (2 : K) • LinearMap.id).restrict
    (p := LinearMap.ker (ad L K e).mulVecLin) (q := LinearMap.ker (ad L K e).mulVecLin) fun v a =>
      show ad L K e *ᵥ (ad L K t *ᵥ v + (2 : K) • v) = 0 by rw [matrix_linear_le_lem_238, show ad L K e *ᵥ v = 0 from a, mulVec_zero])).1
    ((injective_iff_map_eq_zero _).2 fun v a => Subtype.ext (inj v.1 v.2 (congrArg Subtype.val a)))
    ⟨ad L K t *ᵥ z + (2 : K) • z, show ad L K e *ᵥ _ = 0 by rw [matrix_linear_le_lem_238, ht, matrix_linear_eq_zero_lem_986]⟩
  have core_arithmetic_le_lem_1694 : ad L K e *ᵥ y = 0 := core_arithmetic_le_lem_1694
  have y2 : ad L K t *ᵥ y + (2 : K) • y = ad L K t *ᵥ z + (2 : K) • z := congrArg Subtype.val y2
  have f1 : ad L K e *ᵥ (z - y) = t := by rw [mulVec_sub, core_arithmetic_le_lem_1694, ht, sub_zero]
  have f2 : ad L K t *ᵥ (z - y) = -((2 : K) • (z - y)) := by rw [mulVec_sub]; linear_combination (norm := module) -y2
  refine ⟨t, z - y, sub_eq_zero.1 (inj _ ?_ ?_), f1, by rw [matrix_eq_lem_1910, matrix_linear_mem_lem_1776, neg_neg], f2⟩
  · rw [mulVec_sub, ← c, f1, st, sub_self]
  · have := hs.matrix_linear_le_of_matrix_lem_2 t (z - y)
    rw [st, f2, mulVec_neg, mulVec_smul] at this
    rw [mulVec_sub, ← this, f2]; module
abbrev CoreArithmeticNs632 (n : ℕ) (K : Type) [Field K] := IsPolynomialRingsEqPred490 n K →ₗ[K] CoreArithmeticNs1920 n K
def matrixLinearDef_444 : CoreArithmeticNs1920 n K →ₗ[K] Module.End K (CoreArithmeticNs632 n K) := LinearMap.mk₂ K (fun A β => LinearMap.mulLeft K A ∘ₗ β)
  (fun _ _ _ => LinearMap.ext fun _ => add_mul _ _ _) (fun _ _ _ => LinearMap.ext fun _ => smul_mul_assoc _ _ _)
  (fun _ _ _ => LinearMap.ext fun _ => mul_add _ _ _) fun _ _ _ => LinearMap.comp_smul _ _ _
def submodule_iff_lem_122 : CoreArithmeticNs1920 n K →ₗ[K] Module.End K (CoreArithmeticNs632 n K) := LinearMap.mk₂ K (fun A β => LinearMap.mulRight K A ∘ₗ β)
  (fun _ _ _ => LinearMap.ext fun _ => mul_add _ _ _) (fun _ _ _ => LinearMap.ext fun _ => mul_smul_comm _ _ _)
  (fun _ _ _ => LinearMap.ext fun _ => add_mul _ _ _) fun _ _ _ => LinearMap.comp_smul _ _ _
def matrix_linear_mem_lem_2048 : CoreArithmeticNs1920 n K →ₗ[K] Module.End K (CoreArithmeticNs632 n K) := LinearMap.mk₂ K (fun A β => β ∘ₗ toLin' A)
  (fun _ _ _ => by rw [map_add, LinearMap.comp_add]) (fun _ _ _ => by rw [map_smul, LinearMap.comp_smul])
  (fun _ _ _ => rfl) fun _ _ _ => rfl
theorem matrix_linear_eq_lem_11476 (A : CoreArithmeticNs1920 n K) (β x) : matrixLinearDef_444 A β x = A * β x := rfl
theorem matrix_linear_eq_lem_4584 (A : CoreArithmeticNs1920 n K) (β x) : submodule_iff_lem_122 A β x = β x * A := rfl
theorem matrix_linear_eq_lem_1124 (A : CoreArithmeticNs1920 n K) (β x) : matrix_linear_mem_lem_2048 A β x = β (A *ᵥ x) := congrArg β (toLin'_apply A x)
theorem matrix_linear_eq_lem_4300 {a b : Module.End K (CoreArithmeticNs632 n K)} (h : ∀ β x, a β x = b β x) : a = b := LinearMap.ext fun β => LinearMap.ext (h β)
theorem combinatoricsGraphDef_230 : MatrixLinearNs476 (matrixLinearDef_444 (n := n) (K := K)) := ⟨matrix_linear_eq_lem_4300 fun _ _ => by rw [matrix_linear_eq_lem_11476, one_mul]; rfl, fun _ => matrix_linear_eq_lem_4300 fun _ _ => by
  simp only [Module.End.mul_apply, matrix_linear_eq_lem_11476, mul_assoc]⟩
theorem matrix_linear_eq_lem_12936 : MatrixLinearNs476 (submodule_iff_lem_122 (n := n) (K := K)) := ⟨matrix_linear_eq_lem_4300 fun _ _ => by rw [matrix_linear_eq_lem_4584, mul_one]; rfl, fun c => matrix_linear_eq_lem_4300 fun _ _ => by
  rw [c.eq]; simp only [Module.End.mul_apply, matrix_linear_eq_lem_4584, mul_assoc]⟩
theorem matrix_linear_eq_lem_5414 : MatrixLinearNs476 (matrix_linear_mem_lem_2048 (n := n) (K := K)) := ⟨matrix_linear_eq_lem_4300 fun _ _ => by rw [matrix_linear_eq_lem_1124, one_mulVec]; rfl, fun c => matrix_linear_eq_lem_4300 fun _ _ => by
  rw [c.eq]; simp only [Module.End.mul_apply, matrix_linear_eq_lem_1124, mulVec_mulVec]⟩
theorem matrix_linear_eq_lem_11604 (a b : CoreArithmeticNs1920 n K) : Commute (matrixLinearDef_444 a) (matrix_linear_mem_lem_2048 b) :=
  show matrixLinearDef_444 a * matrix_linear_mem_lem_2048 b = matrix_linear_mem_lem_2048 b * matrixLinearDef_444 a from matrix_linear_eq_lem_4300 fun _ _ => by simp only [Module.End.mul_apply, matrix_linear_eq_lem_11476, matrix_linear_eq_lem_1124]
theorem matrix_linear_eq_lem_10508 (a b : CoreArithmeticNs1920 n K) : Commute (matrixLinearDef_444 a) (submodule_iff_lem_122 b) :=
  show matrixLinearDef_444 a * submodule_iff_lem_122 b = submodule_iff_lem_122 b * matrixLinearDef_444 a from matrix_linear_eq_lem_4300 fun _ _ => by simp only [Module.End.mul_apply, matrix_linear_eq_lem_11476, matrix_linear_eq_lem_4584, mul_assoc]
theorem det_exists_lem_38 (a b : CoreArithmeticNs1920 n K) : Commute (matrix_linear_mem_lem_2048 a) (submodule_iff_lem_122 b) :=
  show matrix_linear_mem_lem_2048 a * submodule_iff_lem_122 b = submodule_iff_lem_122 b * matrix_linear_mem_lem_2048 a from matrix_linear_eq_lem_4300 fun _ _ => by simp only [Module.End.mul_apply, matrix_linear_eq_lem_4584, matrix_linear_eq_lem_1124]
theorem matrix_linear_eq_lem_10618 {g : CoreArithmeticNs1920 n K} (hg : Lie.MatrixLinearNs34 L g) : ∃ s N : CoreArithmeticNs1920 n K, Lie.MatrixLinearNs34 L s ∧ Module.End.IsSemisimple (toLin' s) ∧
    s ∈ Algebra.adjoin K {g} ∧ IsNilpotent N ∧ g = s * IsNilpotent.exp N ∧ Commute s N ∧
      ∀ x, ad L K (N *ᵥ x) = N * ad L K x - ad L K x * N := by
  obtain ⟨m, m1, s, s1, log_sum_prod_exists_lem, s2, e⟩ := Module.End.exists_isNilpotent_isSemisimple (f := toLinAlgEquiv' g)
  rw [Algebra.adjoin_singleton_eq_range_aeval] at m1 s1
  have k : ∀ a ∈ (Polynomial.aeval (R := K) (toLinAlgEquiv' g)).range, ∃ b ∈ Algebra.adjoin K {g}, toLinAlgEquiv' b = a := by
    rintro _ ⟨p, rfl⟩; exact ⟨_, Polynomial.aeval_mem_adjoin_singleton K g, (Polynomial.aeval_algHom_apply _ g p).symm⟩
  obtain ⟨m, abelian_heights_eq_lem_2914, rfl⟩ := k m m1
  obtain ⟨s, witt_subspace_eq_lem_2272, rfl⟩ := k s s1
  rw [← map_add, EmbeddingLike.apply_eq_iff_eq] at e
  obtain ⟨j, hj⟩ := log_sum_prod_exists_lem
  rw [← map_pow, EmbeddingLike.map_eq_zero_iff] at hj
  have c0 := Algebra.commute_of_mem_adjoin_self abelian_heights_eq_lem_2914
  have c1 := Algebra.commute_of_mem_adjoin_singleton_of_commute witt_subspace_eq_lem_2272 c0.symm
  have us : IsUnit s := by
    convert IsNilpotent.isUnit_add_left_of_commute (IsNilpotent.neg ⟨j, hj⟩) hg.1 c0.symm.neg_left using 1
    rw [e]; abel
  obtain ⟨s, rfl⟩ := us
  obtain ⟨N, n1, polynomial_rings_not_lem_24, convexMeasureDef_106⟩ := abs_exists_lem_232 j (s⁻¹.1 * m) (by rw [c1.units_inv_right.symm.mul_pow, pow_succ m, hj, zero_mul, mul_zero])
  have e1 : g = s * IsNilpotent.exp N := by rw [polynomial_rings_not_lem_24, mul_add, mul_one, Units.mul_inv_cancel_left, e, add_comm]
  have c2 := convexMeasureDef_106 s ((Commute.refl s.1).units_inv_right.mul_right c1.symm)
  obtain ⟨p, q⟩ := core_arithmetic_eq_lem_304 (combinatoricsGraphDef_230 (n := n) (K := K)) matrix_linear_eq_lem_5414 matrix_linear_eq_lem_12936
    matrix_linear_eq_lem_11604
    matrix_linear_eq_lem_10508
    det_exists_lem_38 s.inv_mul s.mul_inv c2 n1 s2.minpoly_squarefree
    (toLinAlgEquiv'.injective (by rw [← Polynomial.aeval_algHom_apply, minpoly.aeval, map_zero])) (β := matrixDef_478 L K)
    (LinearMap.ext fun x => by rw [← e1, Module.End.mul_apply, matrix_linear_eq_lem_11476, matrix_linear_eq_lem_1124, matrix_linear_eq_lem_4584]; exact hg.2 x)
  refine ⟨s, N, ⟨s.isUnit, fun x => ?_⟩, s2, witt_subspace_eq_lem_2272, n1, e1, c2, fun x => eq_sub_of_add_eq ?_⟩
  · have := LinearMap.congr_fun p x
    rwa [Module.End.mul_apply, matrix_linear_eq_lem_11476, matrix_linear_eq_lem_1124, matrix_linear_eq_lem_4584] at this
  · have := (LinearMap.congr_fun q x).symm
    rwa [LinearMap.add_apply, LinearMap.add_apply, matrix_linear_eq_lem_11476, matrix_linear_eq_lem_1124, matrix_linear_eq_lem_4584] at this

theorem det_eq_lem_128 : IsAbsLePred72 := fun n L K _ _ u g hg => by
  have e : ∀ (S : Type) [CommRing S], (matrix_linear_mem_lem_2370 L S).det = ((matrix_linear_mem_lem_2370 L ℤ).det : ℤ) := fun S _ => (Int.cast_det (matrix_linear_mem_lem_2370 L ℤ)).symm
  have u : (matrix_linear_mem_lem_2370 L K).det ≠ 0 := by rw [e] at u ⊢; exact Int.cast_ne_zero.2 (Int.cast_ne_zero.1 u)
  obtain ⟨s, N, a1, a2, a3, polynomial_rings_le_lem_1128, polynomial_rings_le_lem_1056, polynomial_rings_exists_lem_148, a7⟩ := matrix_linear_eq_lem_10618 hg
  obtain ⟨y, rfl⟩ := tot_deg_ne_zero_lem_2 u a7
  have IsMatrixSumEqPred2 : s *ᵥ y = y := sub_eq_zero.1 (matrix_sum_eq_zero_lem_8 u (by rw [matrix_linear_eq_lem_7996, sub_eq_zero]; exact a1.1.mul_right_cancel ((a1.2 y).symm.trans polynomial_rings_exists_lem_148)))
  obtain ⟨h, f, r⟩ := idealDef u polynomial_rings_le_lem_1128 a1.2 a2 IsMatrixSumEqPred2
  exact ⟨s, y, h, f, a1, a2, a3, polynomial_rings_le_lem_1128, polynomial_rings_le_lem_1056, IsMatrixSumEqPred2, r⟩

end PureShimura.MatrixLinearNs1452.MatrixLinearNs1444
