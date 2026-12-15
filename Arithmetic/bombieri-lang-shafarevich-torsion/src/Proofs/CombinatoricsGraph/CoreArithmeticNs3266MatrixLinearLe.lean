import Proofs.MatrixLinear.CanonicalHeightsWittSubspaceNs1120
import Proofs.CoreArithmetic.CoreArithmeticNs3266CombinatoricsGraph634
import Proofs.PolynomialRings.PolynomialRingsNs2200ConvexMeasureMem
import Proofs.CoreArithmetic.CoreArithmeticNs2794MatrixLinearEq
import Proofs.PolynomialRings.PolynomialRingsNs410PolynomialRings94
import Proofs.PolynomialRings.PolynomialRingsNs410SumProdEq
import Proofs.CoreArithmetic.CoreArithmeticNs896ArtinGaloisNs394
set_option autoImplicit false

namespace CanonicalHeights.P.CoreArithmeticNs3266
open PolynomialRingsNs410 Matrix
open CoreArithmeticNs1168.K (MatrixLinearNs1568)
variable {n k : Type} [Fintype n] [DecidableEq n] [Field k] {r : ℕ} {e : ℚ → k} {θ : PolynomialRingsStruct384 n → k} (h : PolynomialRingsNs1700 r e θ)
theorem matrix_linear_le_lem_512 (b : MatrixLinearNs1568 n 4) : 4 • polynomialRingsDef_1072 b ∈ MatrixLinearNs2444 n := PolynomialRingsNs2200.polynomial_rings_ne_zero_lem_242 (by norm_num) b
theorem tensorLiouvilleDef_20 : polynomialRingsDef_1072 (0 : MatrixLinearNs1568 n 4) = 0 := by ext <;> simp [polynomialRingsDef_1072]
theorem coreArithmeticDef_32 (x : PolynomialRingsStruct384 n) : IsMatrixSumEqPred2 0 x = 0 := by simp [IsMatrixSumEqPred2]
include h
theorem ev {s t : ℚ} (z : ℤ) (q : s = t + 2 * z) : e s = e t := by rw [q, h.add, PolynomialRingsNs458.polynomial_rings_eq_lem_2226 h, mul_one]
theorem polynomial_rings_eq_lem_4466 (t : ℚ) : IsOfFinOrder (e t) := isOfFinOrder_iff_pow_eq_one.2 ⟨2 * t.den, Nat.mul_pos two_pos t.den_pos, by
  rw [← zpow_natCast, ← (PolynomialRingsNs2200.polynomial_rings_ne_zero_lem_312 h _ t).1, ← PolynomialRingsNs458.polynomial_rings_eq_lem_2226 h t.num, Int.cast_natCast, Nat.cast_mul, mul_assoc, Rat.den_mul_eq_num, Nat.cast_two]⟩
theorem shift {c : PolynomialRingsStruct384 n} (m : 4 • c ∈ MatrixLinearNs2444 n) (a : PolynomialRingsStruct384 n) (b : MatrixLinearNs1568 n 4) :
    polynomialRingsDef_1212 4 e θ (a + c) b = e ((4 • c).1 ⬝ᵥ (4 • c).2 + IsMatrixSumEqPred2 (4 • a) (4 • c) + 2 * IsMatrixSumEqPred2 (polynomialRingsDef_1072 b) (4 • c)) * polynomialRingsDef_1212 4 e θ a b := by
  unfold polynomialRingsDef_1212
  rw [smul_add, add_right_comm (4 • a), h.convex_measure_exists_lem_240 _ _ m, ← mul_assoc, ← mul_assoc, ← h.add, ← h.add]
  refine congrArg (fun t => e t * θ (4 • a + polynomialRingsDef_1072 b)) ?_
  simp only [PolynomialRingsNs458.polynomial_rings_eq_lem_4414, map_add, LinearMap.add_apply]
  ring
theorem card_prod_le_lem_40 {a : PolynomialRingsStruct384 n} {N : ℕ} (u : N • a ∈ MatrixLinearNs2444 n) (m : ℕ) : polynomialRingsDef_1212 4 e θ ((m + N) • a) = polynomialRingsDef_1212 4 e θ (m • a) := funext fun b => by
  obtain ⟨z, hz⟩ := PolynomialRingsNs2200.polynomial_rings_eq_lem_2782 (PolynomialRingsNs2200.convex_measure_mem_lem_12.1 u).1 (PolynomialRingsNs2200.convex_measure_mem_lem_12.1 u).2
  obtain ⟨y, hy⟩ := PolynomialRingsNs2200.polynomial_rings_eq_lem_4696 (matrix_linear_le_lem_512 b) u
  have w := PolynomialRingsNs458.polynomial_rings_eq_lem_3086 a a
  have q : (4 • N • a).1 ⬝ᵥ (4 • N • a).2 + IsMatrixSumEqPred2 (4 • m • a) (4 • N • a) + 2 * IsMatrixSumEqPred2 (polynomialRingsDef_1072 b) (4 • N • a) = 0 + 2 * (8 * z + y : ℤ) := by
    simp only [PolynomialRingsNs458.polynomial_rings_eq_lem_4414, map_add, map_sub, map_nsmul, LinearMap.add_apply, LinearMap.smul_apply, Prod.smul_fst, Prod.smul_snd, smul_dotProduct,
      dotProduct_smul] at hz hy ⊢
    push_cast
    linear_combination 16 * hz + 2 * hy + 8 * m * N * w
  rw [add_smul, shift h (nsmul_mem u 4), ev h _ q, PolynomialRingsNs458.supp_coeff_eq_zero_of_mvpoly_poly_lem h, one_mul]
theorem arithmeticAction {g : k → k} (artinGaloisDef_1108 : ∀ x y, g (x * y) = g x * g y) {N : ℕ} {U : PolynomialRingsStruct384 n →ₗ[ℚ] PolynomialRingsStruct384 n} (A : SchemesCurvesNs286.IsCoreArithmeticPropPred12 e θ g (32 * N) U)
    (f : ∀ a, 32 • a ∈ MatrixLinearNs2444 n → U a - a ∈ MatrixLinearNs2444 n) {a : PolynomialRingsStruct384 n} (u : N • a ∈ MatrixLinearNs2444 n) : g ∘ polynomialRingsDef_1212 4 e θ a = polynomialRingsDef_1212 4 e θ (U a) := funext fun b => by
  have pb : (32 * N) • polynomialRingsDef_1072 b ∈ MatrixLinearNs2444 n := PolynomialRingsNs2200.up (Dvd.dvd.mul_right (by norm_num) N) (matrix_linear_le_lem_512 b)
  have pa : (32 * N) • 4 • a ∈ MatrixLinearNs2444 n := by
    rw [smul_comm]
    exact nsmul_mem (PolynomialRingsNs2200.up (dvd_mul_left N 32) u) 4
  have pc : (32 * N) • (4 • a + polynomialRingsDef_1072 b) ∈ MatrixLinearNs2444 n := by
    rw [smul_add]
    exact add_mem pa pb
  obtain ⟨l, m, q⟩ : ∃ l ∈ MatrixLinearNs2444 n, U (polynomialRingsDef_1072 b) = polynomialRingsDef_1072 b + 8 • l :=
    ⟨_, f ((8 : ℚ)⁻¹ • polynomialRingsDef_1072 b) (by rw [show 32 • (8 : ℚ)⁻¹ • polynomialRingsDef_1072 b = 4 • polynomialRingsDef_1072 b by module]; exact matrix_linear_le_lem_512 b), by rw [map_smul]; module⟩
  obtain ⟨z, hz⟩ := PolynomialRingsNs2200.polynomial_rings_eq_lem_2782 (PolynomialRingsNs2200.convex_measure_mem_lem_12.1 m).1 (PolynomialRingsNs2200.convex_measure_mem_lem_12.1 m).2
  obtain ⟨y, hy⟩ := PolynomialRingsNs2200.polynomial_rings_eq_lem_4696 (matrix_linear_le_lem_512 b) m
  have w := PolynomialRingsNs458.polynomial_rings_eq_lem_3086 l (U a)
  rw [Function.comp_apply]
  unfold polynomialRingsDef_1212
  rw [artinGaloisDef_1108, (A.2 _ pb).2 _ pa, (A.2 _ pc).1, map_add U, map_nsmul U, q, ← add_assoc (4 • U a), h.convex_measure_exists_lem_240 _ _ (nsmul_mem m 8), ← mul_assoc, ← h.add]
  refine congrArg (· * θ (4 • U a + polynomialRingsDef_1072 b)) (ev h (32 * z + y) ?_)
  · simp only [PolynomialRingsNs458.polynomial_rings_eq_lem_4414, map_add, map_sub, map_nsmul, LinearMap.add_apply, LinearMap.smul_apply, Prod.smul_fst, Prod.smul_snd, smul_dotProduct,
      dotProduct_smul] at hy ⊢
    push_cast
    linear_combination 64 * hz + 2 * hy + 32 * w
theorem matrix_linear_eventually_lem_106 [CharZero k] {i : MatrixLinearNs1568 n 4} (i0 : i ≠ 0) : ∑ j : MatrixLinearNs1568 n 4, e (2 * IsMatrixSumEqPred2 (polynomialRingsDef_1072 i) (4 • polynomialRingsDef_1072 j)) = 0 := by
  obtain ⟨j, q⟩ : ∃ j : MatrixLinearNs1568 n 4, e (2 * IsMatrixSumEqPred2 (polynomialRingsDef_1072 i) (4 • polynomialRingsDef_1072 j)) ≠ 1 := by
    by_contra! q
    have d := fun x => sum_eq_lem_42 (polynomialRingsDef_1072 i).1 (polynomialRingsDef_1072 i).2 x (f := fun c y => ((c y : ℕ) : ℚ) / (4 : ℕ)) fun _ _ => rfl
    refine i0 (Prod.ext (funext fun x => not_not.1 fun m => det_eq_lem_278 h.add h.one m ?_) (funext fun x => not_not.1 fun m => det_eq_lem_278 h.add h.one m ?_))
    · exact (congrArg e ((d x).1.trans (core_arithmetic_eq_lem_856 _)).symm).trans (q (0, Pi.single x 1))
    · have a : e (-((i.2 x : ℕ) / 2)) = 1 := (congrArg e ((d x).2.trans (congrArg Neg.neg (core_arithmetic_eq_lem_856 _))).symm).trans (q (Pi.single x 1, 0))
      rw [← mul_one (e _), ← a, ← h.add, add_neg_cancel, PolynomialRingsNs458.supp_coeff_eq_zero_of_mvpoly_poly_lem h, a]
  refine sum_eq_zero_lem_46 (χ := fun j : MatrixLinearNs1568 n 4 => e (2 * IsMatrixSumEqPred2 (polynomialRingsDef_1072 i) (4 • polynomialRingsDef_1072 j))) (fun a b => ?_) q
  have m : polynomialRingsDef_1072 (a + b) - (polynomialRingsDef_1072 a + polynomialRingsDef_1072 b) ∈ MatrixLinearNs2444 n := PolynomialRingsNs2200.convex_measure_mem_lem_12.2 ⟨fun x => combinatoricsGraphDef_634 (a.1 x) (b.1 x), fun x => combinatoricsGraphDef_634 (a.2 x) (b.2 x)⟩
  obtain ⟨y, hy⟩ := PolynomialRingsNs2200.polynomial_rings_eq_lem_4696 (matrix_linear_le_lem_512 i) m
  refine (ev h y ?_).trans (h.add _ _)
  · simp only [PolynomialRingsNs458.polynomial_rings_eq_lem_4414, map_add, map_sub, map_nsmul, LinearMap.smul_apply] at hy ⊢
    linear_combination 2 * hy
end CanonicalHeights.P.CoreArithmeticNs3266

open CanonicalHeights.P.CoreArithmeticNs3266 PolynomialRingsNs410 Matrix in
theorem CanonicalHeights.P.combinatorics_graph_ne_zero_lem_162 (matrix_linear_nonempty_lem_12 : CanonicalHeights.IsPolynomialRingsExistsPred100) : CanonicalHeights.IsMatrixNeZeroPred16 := by
  intro g e W c ε θ finrankDef_12 k lv
  have c0 : c ≠ 0 := fun z => finrankDef_12.sg.abelian_heights_ne_zero_lem_360 (m := 4) (by decide) (by norm_num) (linear_recurrence_eq_of_computable_lem 0) (funext fun b => by rw [CoreArithmeticNs1650.CoreArithmeticNs896.core_arithmetic_eq_lem_1276 finrankDef_12, z, zero_mul]; rfl)
  have h : PolynomialRingsNs1700 2 ε θ := PolynomialRingsNs1700.matrix_linear_prop_of_mvpoly_poly_lem e.injective (RingHom.id _) c0 (by simpa only [finrankDef_12.ex, ← finrankDef_12.mvpolyPolyDef_720] using polynomial_rings_eq_lem_4538 finrankDef_12.sg two_ne_zero)
  refine ⟨⟨(matrix_linear_nonempty_lem_12 g e W c ε θ finrankDef_12).1, fun a => ?_, fun s a b => ?_, 0, _, fun j => polynomialRingsDef_1072 ((Fintype.equivFin (CoreArithmeticNs1168.K.MatrixLinearNs1568 (Fin g) 4)).symm j), Fintype.card_pos,
    by convert diff_deriv_eq_lem g, fun a i => ⟨a + (4 : ℚ)⁻¹ • polynomialRingsDef_1072 i, _, polynomial_rings_eq_lem_4466 h (IsMatrixSumEqPred2 (polynomialRingsDef_1072 i) (4 • a)), ?_⟩, fun a => ?_⟩, fun s N U a _ A f u => arithmeticAction h (map_mul s) A f u⟩
  · obtain ⟨N, n, u⟩ := CoreArithmeticNs2794.core_arithmetic_ne_zero_lem_692 a
    exact CoreArithmeticNs3266.fin n (card_prod_le_lem_40 h u)
  · obtain ⟨N, n, u⟩ := CoreArithmeticNs2794.core_arithmetic_ne_zero_lem_692 a
    obtain ⟨M, m, v⟩ := CoreArithmeticNs2794.core_arithmetic_ne_zero_lem_692 b
    obtain ⟨U, A, f, -⟩ := lv s (N * M) (mul_ne_zero n m)
    refine ⟨U.toAddMonoidHom, fun x y => arithmeticAction h (map_mul s) A f ?_⟩
    rw [smul_add, smul_comm _ x, smul_comm _ y]
    exact add_mem (zsmul_mem (PolynomialRingsNs2200.up (dvd_mul_right N M) u) x) (zsmul_mem (PolynomialRingsNs2200.up (dvd_mul_left M N) v) y)
  · unfold polynomialRingsDef_1212
    rw [tensorLiouvilleDef_20, show 4 • (a + (4 : ℚ)⁻¹ • polynomialRingsDef_1072 i) = 4 • a + polynomialRingsDef_1072 i by module, add_zero, coreArithmeticDef_32, PolynomialRingsNs458.supp_coeff_eq_zero_of_mvpoly_poly_lem h, one_mul]
  · generalize (Fintype.equivFin (CoreArithmeticNs1168.K.MatrixLinearNs1568 (Fin g) 4)).symm = E
    have key : ∀ i, ∑ j, ε (-((4 • polynomialRingsDef_1072 (E j)).1 ⬝ᵥ (4 • polynomialRingsDef_1072 (E j)).2 + IsMatrixSumEqPred2 (4 • a) (4 • polynomialRingsDef_1072 (E j)))) * polynomialRingsDef_1212 4 ε θ (a + polynomialRingsDef_1072 (E j)) i =
        (∑ j : CoreArithmeticNs1168.K.MatrixLinearNs1568 (Fin g) 4, ε (2 * IsMatrixSumEqPred2 (polynomialRingsDef_1072 i) (4 • polynomialRingsDef_1072 j))) * polynomialRingsDef_1212 4 ε θ a i := fun i =>
      (Finset.sum_congr rfl fun j _ => by rw [shift h (matrix_linear_le_lem_512 _), ← mul_assoc, ← h.add, neg_add_cancel_left]).trans
        ((E.sum_comp fun j => ε (2 * IsMatrixSumEqPred2 (polynomialRingsDef_1072 i) (4 • polynomialRingsDef_1072 j)) * polynomialRingsDef_1212 4 ε θ a i).trans (Finset.sum_mul _ _ _).symm)
    refine ⟨_, fun j => polynomial_rings_eq_lem_4466 h _, (key 0).trans ?_, fun i n => (key i).trans (by rw [matrix_linear_eventually_lem_106 h n, zero_mul])⟩
    simp only [tensorLiouvilleDef_20, coreArithmeticDef_32, mul_zero, PolynomialRingsNs458.supp_coeff_eq_zero_of_mvpoly_poly_lem h, Finset.sum_const, Finset.card_univ, nsmul_one]
