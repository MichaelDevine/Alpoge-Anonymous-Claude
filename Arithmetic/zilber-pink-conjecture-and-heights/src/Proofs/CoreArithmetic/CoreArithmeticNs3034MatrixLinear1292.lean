import Proofs.SchemesCurves.ArtinGaloisNs1838PolynomialRingsEq
import Proofs.CoreArithmetic.CoreArithmeticNs2402PolynomialRingsMvpoly

set_option autoImplicit false
noncomputable section
namespace PureShimura.CoreArithmeticNs3034
open Matrix PureShimura.CoreArithmeticNs1734 PureShimura.CoreArithmeticNs1734.CoreArithmeticNs2402
open PolynomialRingsNs1684 (ArtinGaloisNs1828)
variable {n l p N : ℕ} {H : ArtinGaloisNs1828 n l} {μ : Fin l → ℤ} {A : Type} [CommRing A] {φ : A →+* A} {g g' u G' Γ : CoreArithmeticNs1920 n A} {Z x : IsPolynomialRingsEqPred490 n A}
variable (H μ) in
def matrixLinearDef_1292 (g : CoreArithmeticNs1920 n A) : CoreArithmeticNs1920 n A := of fun i j => if H.wt i ⬝ᵥ μ = H.wt j ⬝ᵥ μ then g i j else 0
variable (H μ) in
def PolynomialRingsNs712 (g : CoreArithmeticNs1920 n A) : Prop := ∀ i j, H.wt i ⬝ᵥ μ ≠ H.wt j ⬝ᵥ μ → g i j = 0
theorem core_arithmetic_iff_lem_502 : CoreArithmeticNs3732 H (-μ) g ↔ ∀ i j, H.wt j ⬝ᵥ μ < H.wt i ⬝ᵥ μ → g i j = 0 := by simp only [CoreArithmeticNs3732, dotProduct_neg, neg_lt_neg_iff]
theorem matrix_linear_mem_of_mvpoly_poly_lem_34 (a : CoreArithmeticNs3732 H (-μ) g) (b : CoreArithmeticNs3732 H (-μ) g') : matrixLinearDef_1292 H μ (g * g') = matrixLinearDef_1292 H μ g * matrixLinearDef_1292 H μ g' := by
  ext i j
  rw [core_arithmetic_iff_lem_502] at a b
  simp only [matrixLinearDef_1292, of_apply, Matrix.mul_apply]
  split_ifs with h
  · refine Finset.sum_congr rfl fun m _ => ?_
    rcases lt_trichotomy (H.wt m ⬝ᵥ μ) (H.wt i ⬝ᵥ μ) with c | c | c
    · simp [a i m c]
    · rw [if_pos c.symm, if_pos (c.trans h)]
    · simp [b m j (h ▸ c)]
  · exact (Finset.sum_eq_zero fun m _ => by
      split_ifs with c d
      exacts [absurd (c.trans d) h, mul_zero _, zero_mul _, zero_mul _]).symm
theorem PolynomialRingsNs712.eq (a : PolynomialRingsNs712 H μ g) : matrixLinearDef_1292 H μ g = g := Matrix.ext fun i j => by
  rw [matrixLinearDef_1292, of_apply]; split_ifs with h
  exacts [rfl, (a i j h).symm]
theorem PolynomialRingsNs712.lo (a : PolynomialRingsNs712 H μ g) : CoreArithmeticNs3732 H (-μ) g := core_arithmetic_iff_lem_502.2 fun i j h => a i j h.ne'
theorem abs_mem_lem_260 : PolynomialRingsNs712 H μ (matrixLinearDef_1292 H μ g) := fun _ _ h => if_neg h
theorem core_arithmetic_eq_lem_11918 (d : Fin n → A) : PolynomialRingsNs712 H μ (diagonal d) := fun _ _ h => diagonal_apply_ne _ fun e => h (e ▸ rfl)
theorem matrix_linear_mem_of_mvpoly_poly_lem_200 : matrixLinearDef_1292 H μ (g.map φ) = (matrixLinearDef_1292 H μ g).map φ := Matrix.ext fun i j => by simp [matrixLinearDef_1292, apply_ite φ]
theorem supp_iff_of_mvpoly_poly_lem_2 : PolynomialRingsNs712 H μ g ↔ ∀ i j, g i j ≠ 0 → H.wt i - H.wt j ∈ MatrixLinearNs1452.polynomial_rings_eq_lem_776 ⊤ μ := forall₂_congr fun i j =>
  not_imp_comm.trans (imp_congr_right fun _ => by
    rw [← sub_eq_zero, ← sub_dotProduct]; exact ⟨fun h => ⟨trivial, h⟩, fun h => h.2⟩)
theorem PolynomialRingsNs712.coeffDef_30 (a : PolynomialRingsNs712 H μ g) : Commute g (coeffDef_30 p H μ A) := Matrix.ext fun i j => by
  rw [CoreArithmeticNs1734.coeffDef_30, mul_diagonal, diagonal_mul, mul_comm]
  by_cases c : H.wt i ⬝ᵥ μ = H.wt j ⬝ᵥ μ
  · rw [c]
  · rw [a i j c, mul_zero, mul_zero]
theorem core_arithmetic_eq_zero_lem_872 {s : ℕ} (h : ∀ i, x i ≠ 0 → H.wt i ⬝ᵥ μ + s = 1) : (coeffDef_30 p H μ A ^ N) *ᵥ x = (p : A) ^ (s * N) • x := funext fun i => by
  rw [coeffDef_30, diagonal_pow, mulVec_diagonal, Pi.smul_apply, smul_eq_mul, Pi.pow_apply, pow_mul]
  by_cases c : x i = 0
  · rw [c, mul_zero, mul_zero]
  · rw [show (1 - H.wt i ⬝ᵥ μ).toNat = s by have := h i c; omega]
variable (E : CoreArithmeticNs2402.ArtinGaloisNs636 H μ A)
include E
omit E in
theorem combinatorics_graph_eq_lem_158 (z : AbelianHeightsNs112 H μ ⊤ Z) : CoreArithmeticNs3732 H (-μ) (ex H Z) ∧ matrixLinearDef_1292 H μ (ex H Z) = 1 := by
  have a := CoreArithmeticNs2402.ArtinGaloisNs636.lo z
  have b := a.mul (U := {s | s ⬝ᵥ μ = -2}) a fun s (c : _ = _) t (d : _ = _) => by rw [Set.mem_setOf, add_dotProduct, c, d]; rfl
  have q : ∀ i j, H.wt j ⬝ᵥ μ ≤ H.wt i ⬝ᵥ μ → ex H Z i j = (1 : CoreArithmeticNs1920 n A) i j := fun i j h => by
    rw [ex, Matrix.add_apply, Matrix.add_apply, Matrix.smul_apply, pow_two,
      not_not.1 (mt (a i j) (by rw [Set.mem_setOf, sub_dotProduct]; omega)),
      not_not.1 (mt (b i j) (by rw [Set.mem_setOf, sub_dotProduct]; omega)), smul_zero, add_zero, add_zero]
  refine ⟨core_arithmetic_iff_lem_502.2 fun i j h => (q i j h.le).trans (one_apply_ne fun e => h.ne (e ▸ rfl)), Matrix.ext fun i j => ?_⟩
  rw [matrixLinearDef_1292, of_apply]; split_ifs with h
  exacts [q i j h.ge, (one_apply_ne fun e : i = j => h (e ▸ rfl)).symm]
variable (r : IsRegular (p : A))
include r
theorem zmodZmodDef_258 (N : ℕ) : ∀ g, IsArtinGaloisNeZeroPred6 H ⊤ g → CoreArithmeticNs3732 H (-μ) g → ∃ g', IsArtinGaloisNeZeroPred6 H ⊤ g' ∧ coeffDef_30 p H μ A ^ N * g = g' * coeffDef_30 p H μ A ^ N := by
  induction N with
  | zero => exact fun g a _ => ⟨g, a, by simp⟩
  | succ N ih =>
    intro g a b
    have e := E.mvpoly_poly_eq_lem_14.witt_subspace_eq_lem_622 (p := p) b
    obtain ⟨g', c, d⟩ := ih _ (E.mvpoly_poly_eq_lem_14.matrix_linear_eq_lem_12074 r a e) (matrix_linear_iff_of_matrix_lem_60.2 (det_eq_lem_188 (matrix_linear_iff_of_matrix_lem_60.1 b)))
    have f : coeffDef_30 p H μ A * g = mvpolyPolyDef_12 p H (-μ) g * coeffDef_30 p H μ A := matrix_eq_lem_2352 (r.pow 2) (by
      have h := E.matrix_linear_eq_lem_506 (p := p)
      have h' := (core_arithmetic_eq_lem_11918 _).coeffDef_30.eq.trans h
      rw [← mul_one (_ * g), ← mul_smul_comm, ← h', ← one_mul (mvpolyPolyDef_12 p H (-μ) g * _), ← smul_mul_assoc, ← h, mul_assoc, mul_assoc,
        ← mul_assoc g, ← mul_assoc (coeffDef_30 p H (-μ) A), ← e]
      rfl)
    exact ⟨g', c, by rw [pow_succ, mul_assoc, f, ← mul_assoc, d, mul_assoc]⟩
theorem abs_eq_lem_1568 (a : IsArtinGaloisNeZeroPred6 H ⊤ g) (b : CoreArithmeticNs3732 H (-μ) g) (N : ℕ) : ∃ k, IsArtinGaloisNeZeroPred6 H ⊤ k ∧ IsAbsPropPred12 φ (coeffDef_30 p H μ A * g) N = k * coeffDef_30 p H μ A ^ N := by
  induction N with
  | zero => exact ⟨1, linear_recurrence_eq_lem_854, by simp [IsAbsPropPred12]⟩
  | succ N ih =>
    obtain ⟨k, c, d⟩ := ih
    obtain ⟨g', e, f⟩ := zmodZmodDef_258 E r (N + 1) g a b
    exact ⟨_, linear_recurrence_eq_lem_954 (polynomial_rings_prop_lem_392 c φ) e, by
      rw [IsAbsPropPred12, d, Matrix.map_mul, Matrix.map_pow, linear_recurrence_eq_lem_474, mul_assoc, ← mul_assoc _ _ g, ← pow_succ, f, mul_assoc]⟩
theorem split (a : CoreArithmeticNs3786 p H ⊤ N Γ) (b : CoreArithmeticNs3732 H (-μ) Γ) : CoreArithmeticNs3786 p H (MatrixLinearNs1452.polynomial_rings_eq_lem_776 ⊤ μ) N (matrixLinearDef_1292 H μ Γ) ∧
    ∃ k, IsArtinGaloisNeZeroPred6 H ⊤ k ∧ coeffDef_30 p H μ A ^ N * Γ = k * (coeffDef_30 p H μ A ^ N * matrixLinearDef_1292 H μ Γ) := by
  have y := E.core_arithmetic_eq_lem_24080 r a b
  generalize hY : Γ *ᵥ E.h - (p : A) ^ N • E.h = Y at y
  have y' : AbelianHeightsNs112 H μ ⊤ (-Y) := fun i h => y i (neg_ne_zero.1 h)
  have d : ∀ N, CoreArithmeticNs3786 p H ⊤ N (coeffDef_30 p H μ A ^ N) := fun N => by
    induction N with
    | zero => exact core_arithmetic_eq_lem_7518 linear_recurrence_eq_lem_854
    | succ N ih => exact pow_succ (coeffDef_30 p H μ A) N ▸ schemes_curves_eq_lem_1120 ih (E.core_arithmetic_eq_lem_14526 ⟨1, linear_recurrence_eq_lem_854, (mul_one _).symm⟩)
  have dg : PolynomialRingsNs712 H μ (coeffDef_30 p H μ A ^ N) := by rw [coeffDef_30, diagonal_pow]; exact core_arithmetic_eq_lem_11918 _
  have t := (schemes_curves_eq_lem_1120 (core_arithmetic_eq_lem_7518 (p := p) (E.linear_recurrence_eq_lem_116 y')) (schemes_curves_eq_lem_1120 (d N) a)).1
  have t1 := t E.h
  rw [← mulVec_mulVec, ← mulVec_mulVec, eq_add_of_sub_eq hY, mulVec_add, mulVec_smul, core_arithmetic_eq_zero_lem_872 (s := 2) fun i h => by rw [(y i h).1]; rfl,
    core_arithmetic_eq_zero_lem_872 (s := 1) fun i h => by rw [show H.wt i = 0 from E.linear_recurrence_eq_lem_362 i h, zero_dotProduct]; rfl, smul_smul, ← pow_add, one_mul, two_mul,
    ← smul_add, mulVec_smul, mulVec_add, E.combinatorics_graph_eq_lem_158 y' y, E.linear_recurrence_eq_lem_610 y', add_comm E.h, add_neg_cancel_left, L.matrix_linear_eq_zero_lem_1314, smul_mul_assoc,
    zero_add, E.linear_recurrence_eq_lem_392] at t1
  have t2 : PolynomialRingsNs712 H μ (ex H (-Y) * (coeffDef_30 p H μ A ^ N * Γ)) := fun i j h => by
    have := congrFun (congrFun (matrix_eq_lem_2352 (r.pow _) t1) i) j
    rw [PolynomialRingsNs1498, mul_diagonal, diagonal_mul, mul_comm, ← sub_eq_zero, ← sub_mul, ← Int.cast_sub] at this
    refine (isUnit_of_dvd_unit ?_ E.complex_analytic_ne_zero_lem_6).mul_right_eq_zero.1 this
    have := abs_le.1 (E.w i); have := abs_le.1 (E.w j)
    have : H.wt j ⬝ᵥ μ - H.wt i ⬝ᵥ μ ∣ 6 := by
      generalize hz : H.wt j ⬝ᵥ μ - H.wt i ⬝ᵥ μ = z
      obtain rfl | rfl | rfl | rfl : z = -2 ∨ z = -1 ∨ z = 1 ∨ z = 2 := by omega
      all_goals decide
    exact_mod_cast Int.cast_dvd_cast (α := A) _ _ this
  have matrix_linear_le_lem_2088 := t2.eq
  rw [matrix_linear_mem_of_mvpoly_poly_lem_34 (combinatorics_graph_eq_lem_158 y').1 (matrix_linear_le_lem_816 dg.lo b), matrix_linear_mem_of_mvpoly_poly_lem_34 dg.lo b, (combinatorics_graph_eq_lem_158 y').2, one_mul, dg.eq] at matrix_linear_le_lem_2088
  obtain ⟨Γ', e⟩ := a.2.1
  have polynomial_rings_eq_lem_3886 := isRegular_of_isLeftRegular_det (det_eq_lem_190 r a).left
  have s : PolynomialRingsNs712 H μ ((p : A) ^ (2 * N) • (1 : CoreArithmeticNs1920 n A)) := by rw [smul_one_eq_diagonal]; exact core_arithmetic_eq_lem_11918 _
  have b' : CoreArithmeticNs3732 H (-μ) Γ' := linear_recurrence_eq_of_det_lem_2 b (det_eq_lem_190 r a) (by
    rw [show Γ' * Γ = (p : A) ^ (2 * N) • 1 from polynomial_rings_eq_lem_3886.left (by
      dsimp only; rw [← mul_assoc, e, smul_mul_assoc, mul_smul_comm, one_mul, mul_one])]
    exact s.lo)
  refine ⟨⟨fun x => (isRegular_of_isLeftRegular_det (det_eq_lem_190 r (d N)).left).left (matrix_eq_lem_2352 (r.pow N) ?_),
    ⟨matrixLinearDef_1292 H μ Γ', by rw [← matrix_linear_mem_of_mvpoly_poly_lem_34 b b', e, s.eq]⟩, supp_iff_of_mvpoly_poly_lem_2.1 abs_mem_lem_260⟩, _, E.linear_recurrence_eq_lem_116 y, by
      rw [matrix_linear_le_lem_2088, ← mul_assoc, mul_eq_one_comm.1 (E.core_arithmetic_eq_lem_22888 y), one_mul]⟩
  have := t x
  rw [← matrix_linear_le_lem_2088, ← mulVec_mulVec, ← mul_assoc (ad _ _ _), ← (d N).1, zero_add, pow_add, mul_smul, mul_assoc, smul_mul_assoc, mul_assoc] at this
  dsimp only
  rw [mul_smul_comm, this]
omit r in
theorem zmodZmodDef (P : MatrixLinearNs1720 p A) (z : AbelianHeightsNs112 H μ ⊤ Z) (hu : IsArtinGaloisNeZeroPred6 H (MatrixLinearNs1452.polynomial_rings_eq_lem_776 ⊤ μ) u) (h : IsUnit (artin_galois_exists_of_poly_lem H μ G'))
    (q : Pair p H μ ⊤ φ N (coeffDef_30 p H μ A * ex H Z * u) G' Γ) : ∃ Γ₀ w k, CoreArithmeticNs3786 p H (MatrixLinearNs1452.polynomial_rings_eq_lem_776 ⊤ μ) N Γ₀ ∧ Γ₀.map φ * u = w * Γ₀ ∧
      IsArtinGaloisNeZeroPred6 H ⊤ k ∧ abelianHeightsDef_598 φ (coeffDef_30 p H μ A * ex H Z * u) Γ N = k * (Γ₀ * coeffDef_30 p H μ A ^ N) := by
  rw [mul_assoc] at q ⊢
  obtain ⟨k, g, linear_recurrence_eq_lem_486, -, g1, g2, c⟩ := E.expDef_2 P φ q.wn.2 h
  have u1 := supp_iff_of_mvpoly_poly_lem_2.2 hu.2
  have c1 := matrix_det_eq_zero_lem_2 q.polynomialRingsDef_124 c
  have matrix_linear_eq_lem_4104 := matrix_linear_le_lem_816 (combinatorics_graph_eq_lem_158 z).1 u1.lo
  have b := E.sum_le_lem_4 P g1 matrix_linear_eq_lem_4104 g2 c1 (det_eq_of_matrix_lem_126 (linear_recurrence_eq_lem_954 (E.linear_recurrence_eq_lem_116 z) ⟨hu.1, fun _ _ _ => trivial⟩))
  obtain ⟨a, k', linear_recurrence_eq_lem_500, e⟩ := split E P.1 (N := N) (by simpa using schemes_curves_eq_lem_1120 (core_arithmetic_eq_lem_7518 (p := p) linear_recurrence_eq_lem_486) q.up) b
  obtain ⟨k'', linear_recurrence_eq_lem_320, e'⟩ := abs_eq_lem_1568 (φ := φ) E P.1 g1 g2 N
  have dg : PolynomialRingsNs712 H μ (coeffDef_30 p H μ A) := core_arithmetic_eq_lem_11918 _
  have c2 := congrArg (matrixLinearDef_1292 H μ) c1
  rw [matrix_linear_mem_of_mvpoly_poly_lem_34 (matrix_linear_le_lem_816 dg.lo g2) b, matrix_linear_mem_of_mvpoly_poly_lem_34 dg.lo g2, matrix_linear_mem_of_mvpoly_poly_lem_34 (IsCoreArithmeticEqPred1214 b φ) (matrix_linear_le_lem_816 dg.lo matrix_linear_eq_lem_4104), matrix_linear_mem_of_mvpoly_poly_lem_34 dg.lo matrix_linear_eq_lem_4104, matrix_linear_mem_of_mvpoly_poly_lem_34 (combinatorics_graph_eq_lem_158 z).1 u1.lo,
    (combinatorics_graph_eq_lem_158 z).2, one_mul, dg.eq, u1.eq, ← mul_assoc (matrixLinearDef_1292 H μ _), abs_mem_lem_260.coeffDef_30.eq, matrix_linear_mem_of_mvpoly_poly_lem_200, mul_assoc, mul_assoc] at c2
  have linear_recurrence_eq_lem_844 := polynomial_rings_prop_lem_392 linear_recurrence_eq_lem_486 (φ ^ N : A →+* A)
  refine ⟨_, _, _, a, (matrix_eq_lem_2368 P.1 c2).symm, linear_recurrence_eq_lem_954 (linear_recurrence_eq_lem_872 linear_recurrence_eq_lem_844) (linear_recurrence_eq_lem_954 linear_recurrence_eq_lem_320 linear_recurrence_eq_lem_500), ?_⟩
  rw [(abs_mem_lem_260.coeffDef_30.pow_right N).eq, mul_assoc, mul_assoc, ← e, ← mul_assoc k'', ← e', matrix_abs_eq_lem_48 c1, Matrix.map_mul, mul_assoc,
    nonsing_inv_mul_cancel_left _ _ (det_eq_of_matrix_lem_126 linear_recurrence_eq_lem_844), abelianHeightsDef_598]
end PureShimura.CoreArithmeticNs3034
