import Proofs.MatrixLinear.MatrixLinearNs600MatrixLinearEqPart2
import Proofs.ArtinGalois.CoreArithmeticNs3740LogCardExists
import Proofs.CoreArithmetic.MatrixLinearNs600SumMemPrime

set_option synthInstance.maxSize 9999
set_option synthInstance.maxHeartbeats 200000
open PureShimuraBounds.X
set_option autoImplicit false
noncomputable section
namespace PureShimura.CoreArithmeticNs2568.MatrixLinearNs600
open Matrix Finset PureShimura.L MatrixLinearNs1282 CoreArithmeticNs3380
theorem matrix_linear_eq_lem_12752 [PureShimuraBounds.T.Sc] (de : PureShimura.CoreArithmeticNs2568.T.IsMatrixExistsPred16) (core_arithmetic_exists_lem_338 : PureShimura.CoreArithmeticNs2568.T.IsArtinGaloisExistsPred356) (convexMeasureDef_422 : PureShimura.CoreArithmeticNs2568.T.IsFinrankEqPred26) : PureShimura.CoreArithmeticNs2568.T.IsArtinGaloisExistsPred96 := by
  intro c
  obtain ⟨C₀, de⟩ := de c
  obtain ⟨LinearRecurrenceNs142, polynomial_rings_exists_lem_676⟩ := prime_mem_lem_44 core_arithmetic_exists_lem_338 c
  obtain ⟨MatrixLinearNs774, sum_mem_of_prime_lem_40⟩ := sum_mem_of_prime_lem_10 convexMeasureDef_422 c
  refine ⟨C₀ + 2 * (LinearRecurrenceNs142 + MatrixLinearNs774 + 2), fun C hC => ?_⟩
  obtain ⟨_, de⟩ := de C (by omega)
  refine ⟨LinearRecurrenceNs142 + C + 4 + MatrixLinearNs774, fun n L l _ a β B δ w t d hB => ?_⟩
  replace de := de n L l a β B δ w t d
  obtain ⟨val_lt_lem_128, polynomial_rings_exists_lem_676⟩ := polynomial_rings_exists_lem_676 d.ok.1
  obtain ⟨π, p1, p2⟩ := sum_mem_of_prime_lem_40 d
  obtain ⟨s, j₀, e1, e2⟩ := matrix_linear_exists_lem_928 (polynomialRingsDef_1212 l) d.ty.1.mem.2.2.2.2.2
  have schemesCurvesDef_258 : d.e *ᵥ s • d.E = s • d.E := by rw [mulVec_smul, d.ty.1.mem.2.1]
  have h_mvpoly_poly_hyp_118 := (wt L d.h 0).smul_mem s d.ty.1.sum_prop_of_coeff_lem.2.2.2.1
  have CoreArithmeticNs3744 := (wt L d.x 1).smul_mem s (d.ty.1.one hB)
  generalize s • d.E = E at e1 e2 schemesCurvesDef_258 h_mvpoly_poly_hyp_118 CoreArithmeticNs3744
  obtain ⟨X, hX⟩ := matrix_linear_eq_of_matrix_lem_4 (matrix_linear_mem_lem_2638 d.ty.1.sum_prop_of_coeff_lem.2.1 CoreArithmeticNs3744 one_ne_zero)
  have l1 : (1 : ℝ) ≤ l := pow_one (l : ℝ) ▸ artinGaloisDef 1
  have matrix_linear_eq_lem_4104 : (0 : ℝ) ≤ l ^ β := by positivity
  obtain ⟨hb, be, -, TensorLiouvilleStruct34⟩ := d.IsMvpolyPolyCardExistsPred10
  have K' : ∀ g ∈ PolynomialRingsNs1298 L l, g ∈ abs_exists_lem d.h' → g ∈ d.K' := fun g m f => ⟨m, abs_exists_lem_154 (norm_nonneg _) m f⟩
  have MatrixLinearNs2232 : ∀ j : ℕ, X (j * l ^ (LinearRecurrenceNs142 * β + C * β)) ∈ d.P C := fun j => by
    obtain ⟨v1, v2, v3, matrix_linear_le_lem_1238⟩ := artin_galois_iff_of_mvpoly_poly_lem_62 d (hX (j * l ^ (LinearRecurrenceNs142 * β + C * β))).1 (by rw [mulVec_smul, schemesCurvesDef_258])
    have := polynomial_rings_exists_lem_676 _ _ (C * β) (hX (j * l ^ (LinearRecurrenceNs142 * β + C * β))).1 (mul_one ((l : ℝ) ^ (LinearRecurrenceNs142 * β + C * β))⁻¹ ▸ matrix_linear_le_lem_958 (by
      rw [map_mul, ← zpow_natCast, matrixLinearDef_216, _root_.zpow_neg, zpow_natCast]
      exact mul_le_of_le_one_left (by positivity) (abs_le_lem_2350 _ j)) e2)
    exact ⟨⟨⟨⟨this, v1⟩, v2⟩, abs_exists_lem_154 (by positivity) this (matrix_linear_le_lem_1238 (Submodule.smul_mem _ _ h_mvpoly_poly_hyp_118)).1⟩, abs_exists_lem_154 (by positivity) this v3⟩
  have z := d.ty.1.mem.2.2.2.1
  have complexAnalyticDef_42 : d.e *ᵥ d.e *ᵥ d.x = d.e *ᵥ d.x := by rw [mulVec_mulVec, d.ty.1.ideal_mem_of_mvpoly_poly_lem_26.1]
  have x0 : d.e *ᵥ d.x ∈ wt L d.x 0 := matrix_linear_iff_lem_1094.2 (by
    rw [mulVec_mulVec, ← coreArithmeticDef_1180, ← mulVec_mulVec, matrix_linear_eq_zero_lem_986, mulVec_zero, Int.cast_zero, zero_smul])
  have h_step_hyp_57306 : ∀ s, (X s).1 *ᵥ d.e *ᵥ d.x = d.e *ᵥ d.x - s • E := fun s => by
    have : ad L _ (s • E) *ᵥ d.e *ᵥ d.x = -(s • E) := by
      rw [matrix_linear_eq_zero_lem_1314, smul_mulVec, mulVec_mulVec, (d.ty.1.ideal_mem_of_mvpoly_poly_lem_26.2.2 E schemesCurvesDef_258).1, ← mulVec_mulVec, matrix_eq_lem_1910, matrix_linear_iff_lem_1094.1 CoreArithmeticNs3744, Int.cast_one, one_smul,
        mulVec_neg, schemesCurvesDef_258, smul_neg]
    rw [matrix_linear_eq_zero_lem_568 (hX s).1 (by rw [this, mulVec_neg, matrix_linear_eq_zero_lem_986, neg_zero]), this, sub_eq_add_neg]
  have sep : ∀ j ∈ range (l ^ (a - (LinearRecurrenceNs142 + C + 4 + MatrixLinearNs774) * β)), ∀ j' ∈ range (l ^ (a - (LinearRecurrenceNs142 + C + 4 + MatrixLinearNs774) * β)), ∀ g : PolynomialRingsNs2040 n l,
      g.1 * d.e = d.e → (X (j' * l ^ (LinearRecurrenceNs142 * β + C * β)) * t)⁻¹ * g * (X (j * l ^ (LinearRecurrenceNs142 * β + C * β)) * t) ∈ PolynomialRingsNs1298 L l → j = j' :=
    fun j m j' m' g ge k => by
    have := (norm_le_lem_362 (norm_le_lem_362 TensorLiouvilleStruct34 ((core_arithmetic_iff_lem_560 (norm_nonneg _)).1 k).2.1 matrix_linear_eq_lem_4104 one_pos.le) ⟨TensorLiouvilleStruct34.2, TensorLiouvilleStruct34.1⟩ (by positivity) matrix_linear_eq_lem_4104).1.suppCoeffDef
      (be.suppCoeffDef (hb d.x (by simp)) matrix_linear_eq_lem_4104 matrix_linear_eq_lem_4104) (by positivity) (by positivity)
    rw [show ∀ t₀ A A' : PolynomialRingsNs2040 n l, t₀⁻¹ * t * ((A' * t)⁻¹ * g * (A * t)) * (t₀⁻¹ * t)⁻¹ = t₀⁻¹ * (A'⁻¹ * (g * (A * t₀))) from
      fun _ _ _ => by group] at this
    simp only [Units.val_mul, ← mulVec_mulVec, d.tt.2.2 0 _ x0, mul_zero, zpow_zero, one_smul] at this
    rw [show g.1 *ᵥ (X _).1 *ᵥ d.e *ᵥ d.x = (X _).1 *ᵥ d.e *ᵥ d.x by
      rw [h_step_hyp_57306, ← schemesCurvesDef_258, ← mulVec_smul, ← mulVec_sub, mulVec_mulVec, ge], mulVec_mulVec _ (X _)⁻¹.1, ← Units.val_mul, (hX _).2, h_step_hyp_57306,
      mulVec_sub, mulVec_smul, prime_eq_lem_196 d x0, prime_eq_lem_196 d CoreArithmeticNs3744, mul_zero, neg_zero, zpow_zero, one_smul, smul_smul] at this
    have := (matrix_linear_eq_lem_10578 (be.suppCoeffDef (hb d.x (by simp)) matrix_linear_eq_lem_4104 matrix_linear_eq_lem_4104) (le_mul_of_one_le_left (by positivity) (by
      rw [mul_one, ← pow_add]; exact artinGaloisDef _))).add (matrix_linear_exists_lem_1228 this) j₀
    rw [← sub_eq_add_neg, sub_sub_cancel, Pi.smul_apply, e1, smul_eq_mul, mul_one, mul_one, ← sub_mul, map_mul, map_mul,
      ← zpow_natCast (l : ℚ_[l]), matrixLinearDef_216, matrixLinearDef_216, neg_neg, _root_.zpow_neg, zpow_natCast, zpow_natCast, mul_right_comm,
      mul_inv_le_iff₀ (by positivity)] at this
    exact matrix_linear_eq_of_prime_norm_lem (mem_range.1 m) (mem_range.1 m') (p := (LinearRecurrenceNs142 + C + 4) * β) (Nat.mul_le_mul_right _ (Nat.le_add_right _ _))
      (this.trans_eq (by ring))
  have tb : ∀ (M : CoreArithmeticNs1920 n ℚ_[l]) (f : ℤ → ℤ), (∀ k ∈ Icc (-2 : ℤ) 2, -f k ≤ (2 * a : ℕ)) → (∀ i, ∀ y ∈ wt L d.x i, M *ᵥ y =
      (l : ℚ_[l]) ^ f i • y) → MatrixLinearNs2280 (polynomialRingsDef_1212 l) (l ^ (2 * a) * l ^ (MatrixLinearNs774 * β)) M := fun M f h k i j => by
    rw [← mul_one M, ← p1, mul_sum, Matrix.sum_apply]
    refine sum_le_lem_10 _ (by positivity) fun q m => ?_
    rw [show M * π q = (l : ℚ_[l]) ^ f q • π q from matrix_eq_lem_776 fun y => by rw [← mulVec_mulVec, k q _ ((p2 q).2 y).1, smul_mulVec]]
    exact matrix_linear_le_lem_958 (x := π q i) (by rw [matrixLinearDef_216, ← zpow_natCast]; exact zpow_le_zpow_right₀ l1 (h q m)) ((p2 q).1 i) j
  have matrix_linear_mem_lem_432 := matrix_linear_mem_lem_1698 d d.tt.1.1 d.tt.1.2
  classical
  refine ⟨l ^ (a - (LinearRecurrenceNs142 + C + 4 + MatrixLinearNs774) * β), ⟨⟨inf_le_left, fun g m => linear_recurrence_eq_lem_320 d (Nat.le_mul_of_pos_left _ (by omega)) m.1.1.1.1,
    fun g m => ⟨linear_recurrence_eq_lem_320 d (le_add_left (Nat.le_mul_of_pos_left _ (by omega))) m, abs_exists_lem_106 (by positivity)
      (core_arithmetic_le_lem_3772 (by positivity) (matrix_linear_le_lem_564 (by omega)) m)⟩, d.tt.1.1, ?_⟩, ⟨{↑(1 : PolynomialRingsNs2040 n l)}, (card_singleton _).le, fun k m o ho =>
      mem_singleton.2 ((congrArg (k • ·) (mem_singleton.1 ho)).trans (QuotientGroup.eq.2 (by
        simpa using K' k m.1 (matrix_linear_mem_lem_1698 d m.1.1 m.2).2))), fun k m => ?_⟩, (range _).image fun j : ℕ => X (j * l ^ (LinearRecurrenceNs142 * β + C * β)),
    (card_image_of_injOn fun j m j' m' e => sep j m j' m' 1 (one_mul _) (by
      rw [show X _ = X _ from e, mul_one, inv_mul_cancel]; exact one_mem _)).trans (card_range _), forall_mem_image.2 fun j m =>
    ⟨MatrixLinearNs2232 j, ⟨_, inv_mem (Subgroup.subset_closure ⟨_, (hX _).1⟩), by
      rw [inv_mul_cancel_right, inv_mul_cancel]; exact one_mem _⟩, forall_mem_image.2 fun j' m' g _ ge k => by
        rw [sep j m j' m' g ge k]⟩⟩, by rw [← pow_add]; exact Nat.pow_le_pow_right (Fact.out : l.Prime).pos (by omega)⟩
  · have := norm_le_lem_362 (g := d.t₀) ⟨tb _ _ (fun k m => by push_cast; nlinarith [mem_Icc.1 m]) d.tt.2.2,
      tb _ _ (fun k m => by push_cast; nlinarith [mem_Icc.1 m]) fun _ _ => prime_eq_lem_196 d⟩ TensorLiouvilleStruct34 (by positivity) matrix_linear_eq_lem_4104
    rw [mul_inv_cancel_left, ← pow_add, ← pow_add] at this
    exact CoreArithmeticNs3164.artin_galois_le_lem_50 this (prime_le_lem_54 (by nlinarith only [Nat.zero_le ((LinearRecurrenceNs142 + C + 3) * β)]))
  obtain ⟨m, hm, u, ⟨sl, -, rfl, hs⟩, linear_recurrence_eq_lem_486⟩ := de k m
  have : t⁻¹ * sl.prod * t ∈ d.K' := by
    refine (fun h : sl.prod ∈ d.K'.comap (MulAut.conj t⁻¹).toMonoidHom => by simpa using h) (list_prod_mem fun g q => ?_)
    obtain ⟨y, ⟨⟨y, rfl⟩, core_arithmetic_le_lem_1694⟩, y2, h_val_hyp_172⟩ := hs g q
    rw [neg_neg] at core_arithmetic_le_lem_1694
    change d.e *ᵥ y ∈ _ at core_arithmetic_le_lem_1694
    have mvpolyPolyMvpolyDef_202 : ∀ y, d.e *ᵥ d.e *ᵥ y = d.e *ᵥ y := fun y => by rw [mulVec_mulVec, d.ty.1.ideal_mem_of_mvpoly_poly_lem_26.1]
    have : t⁻¹ * g * t ∈ d.K' := K' _ (linear_recurrence_eq_lem_320 d le_rfl (polynomial_rings_exists_lem_676 _ _ β (val_lt_lem_128 _ g t d.tt.1.1 h_val_hyp_172) (by
      have : ConvexMeasureSitesNs (polynomialRingsDef_1212 l) (1 * (l ^ (MatrixLinearNs774 * β) * ((l : ℝ) ^ (C / 2 * β))⁻¹)) (d.t₀⁻¹.1 *ᵥ d.e *ᵥ y) := fun i => by
        rw [← one_mulVec (d.e *ᵥ y), ← p1, sum_mulVec, mulVec_sum, Finset.sum_apply]
        refine sum_le_lem_10 _ (by positivity) fun q _ => ?_
        rw [prime_eq_lem_196 d ((p2 q).2 _).1]
        rcases le_or_gt q 0 with o | o
        · exact matrix_linear_le_lem_958 (by rw [matrixLinearDef_216]; exact zpow_le_one_of_nonpos₀ l1 (by nlinarith)) ((p2 q).1.suppCoeffDef y2 (by positivity) (by positivity)) i
        · rw [← mvpolyPolyMvpolyDef_202, matrix_linear_prop_lem_12 (fun y => π q *ᵥ d.e *ᵥ y = 0) (by simp) (fun x y p p' => by rw [mulVec_add, mulVec_add, p, p', add_zero])
            (fun j o' y m => by_contra fun z => by
              obtain ⟨r1, r2, matrix_linear_le_lem_238⟩ := (p2 q).2 (d.e *ᵥ y)
              have := (d.ty.1.IsConvexMeasureLtPred44 _ j q (r2 (mvpolyPolyMvpolyDef_202 y)) (matrix_linear_le_lem_238 j (matrix_linear_mem_of_matrix_lem_32 (d.ty.1.ideal_mem_of_mvpoly_poly_lem_26.2.2 _ d.ty.1.mem.1).1.symm m)) r1 z (by omega)).2 hB
              nlinarith) core_arithmetic_le_lem_1694]
          simp; positivity
      have := TensorLiouvilleStruct34.2.suppCoeffDef this matrix_linear_eq_lem_4104 (by positivity)
      rw [mulVec_mulVec, ← Units.val_mul, _root_.mul_inv_rev, inv_inv, mul_inv_cancel_right] at this
      refine matrix_linear_eq_lem_10578 this ?_
      rw [one_mul, ← mul_assoc, ← pow_add, mul_inv_le_iff₀ (by positivity), le_inv_mul_iff₀ (by positivity), ← pow_add]
      exact prime_le_lem_54 (by nlinarith only [Nat.mul_le_mul_right β (by omega : LinearRecurrenceNs142 + MatrixLinearNs774 + 2 ≤ C / 2)]))))
      (mul_mem (mul_mem (inv_mem matrix_linear_mem_lem_432.2) (artin_galois_iff_of_mvpoly_poly_lem_62 d h_val_hyp_172 (mvpolyPolyMvpolyDef_202 y)).2.2.1) matrix_linear_mem_lem_432.2)
    simpa using this
  have := mul_mem this linear_recurrence_eq_lem_486
  rw [show t⁻¹ * sl.prod * t * ((m * sl.prod * t)⁻¹ * (k * t)) = (m * t)⁻¹ * k * t by group] at this
  exact ⟨m * t, mul_mem ⟨hm.1.1, hm.2⟩ d.tt.1, mem_singleton.2 (QuotientGroup.eq.2 (by rw [mul_one]; exact inv_mem this)), 1,
    one_mem _, by rw [mul_one]; exact this.1⟩
end PureShimura.CoreArithmeticNs2568.MatrixLinearNs600
