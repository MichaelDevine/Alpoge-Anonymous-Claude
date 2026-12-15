import Proofs.MatrixLinear.ArtinGaloisNs1886MatrixLinearEq
import Proofs.MatrixLinear.LMatrixLinearNs1762

set_option autoImplicit false
noncomputable section
namespace PureShimura.MatrixLinearNs806.ArtinGaloisNs1886
open Matrix Module PureShimura.L PureShimura.PolynomialRingsNs280
open MatrixLinearNs2372 (ConvexMeasureNs1122)

section
variable {n : ℕ} {N : ℕ} {A B : CoreArithmeticNs1920 n ℤ}
def matrix_linear_exists_lem_470 (N : ℕ) : CoreArithmeticNs1920 n ℤ →+* CoreArithmeticNs1920 n (ZMod N) := (Int.castRingHom (ZMod N)).mapMatrix
theorem matrix_zmod_iff_lem_18 : MatrixLinearNs774 N A B ↔ matrix_linear_exists_lem_470 N A = matrix_linear_exists_lem_470 N B := by
  rw [← sub_eq_zero, ← map_sub, ← Matrix.ext_iff]
  exact forall₂_congr fun i j => (ZMod.intCast_zmod_eq_zero_iff_dvd _ N).symm
theorem polynomial_rings_eq_zero_of_mvpoly_poly_lem {a : ℤ} (h : ∀ N : ℕ, 0 < N → (N : ℤ) ∣ a) : a = 0 :=
  Int.eq_zero_of_dvd_of_natAbs_lt_natAbs (h _ (Nat.succ_pos a.natAbs)) (Nat.lt_succ_self _)
theorem prime_spectrum_fin_place_log_height_ne_zero_lem (h : ∀ N, 0 < N → MatrixLinearNs774 N A B) : A = B :=
  sub_eq_zero.1 (Matrix.ext fun i j => polynomial_rings_eq_zero_of_mvpoly_poly_lem fun N a => h N a i j)
theorem matrix_linear_ne_zero_lem_432 (A : CoreArithmeticNs1920 n ℤ) : (matrix_linear_exists_lem_470 N A).trace = (A.trace : ℤ) := by simp [matrix_linear_exists_lem_470, trace]

theorem matrix_linear_lt_of_matrix_lem_10 {Q T : CoreArithmeticNs1920 n ℝ} (h : Q.PosDef) (s : Tᵀ * Q = Q * T) (z : T ≠ 0) : 0 < (T * T).trace := by
  obtain ⟨P, P', d, e, -, rfl⟩ := matrix_exists_lem_154 h s
  rw [mul_assoc, ← mul_assoc P', ← mul_assoc P', mul_eq_one_comm.1 e, one_mul, ← mul_assoc, trace_mul_comm, ← mul_assoc,
    ← mul_assoc, mul_eq_one_comm.1 e, one_mul, diagonal_mul_diagonal, trace_diagonal]
  obtain ⟨i, hi⟩ := Function.ne_iff.1 (show d ≠ 0 by rintro rfl; exact z (by simp))
  exact Finset.sum_pos' (fun j _ => mul_self_nonneg _) ⟨i, Finset.mem_univ i, mul_self_pos.2 hi⟩
end

variable {D : PolynomialRingsNs280} {u u' : ℕ → CoreArithmeticNs1920 D.n ℤ} {y : IsPolynomialRingsEqPred490 D.n ℝ}

theorem matrix_linear_eq_lem_3186 (w : CoreArithmeticNs2910 D u u') {A B : CoreArithmeticNs1920 D.n ℤ} (h : ∀ N, 0 < N → matrix_linear_exists_lem_470 N A * matrix_linear_exists_lem_470 N (u N) = matrix_linear_exists_lem_470 N B * matrix_linear_exists_lem_470 N (u N)) : A = B :=
  prime_spectrum_fin_place_log_height_ne_zero_lem fun N a => matrix_zmod_iff_lem_18.2 (by
    have e := matrix_zmod_iff_lem_18.1 (w.inv N a).2
    rw [map_mul, map_one] at e
    rw [← mul_one (matrix_linear_exists_lem_470 N A), ← e, ← mul_assoc, h N a, mul_assoc, e, mul_one])

theorem polynomial_rings_exists_lem (linear_recurrence_eq_lem_228 : PolynomialRingsNs2176) (w : CoreArithmeticNs2910 D u u') (wittMvpolyPolyDef_84 : MatrixLinearNs774 3 (u 3) 1) {Q : CoreArithmeticNs1920 D.n ℝ} (hQ : Q.PosDef) (S : Set (CoreArithmeticNs1920 D.n ℤ))
    (h : ∀ z ∈ S, (z.map Int.cast)ᵀ * Q = Q * z.map Int.cast ∧ ∃ z' ∈ S, ∀ M, 0 < M → MatrixLinearNs774 M (u M * z) (z' * u M)) :
    ∀ z ∈ S, ∀ M, 0 < M → MatrixLinearNs774 M (u M * z) (z * u M) := by
  let c : CoreArithmeticNs1920 D.n ℤ →+* CoreArithmeticNs1920 D.n ℝ := (Int.castRingHom ℝ).mapMatrix
  let A : AddSubgroup (ℕ → CoreArithmeticNs1920 D.n ℤ) :=
    { carrier := {z | ∀ j, (c (z j))ᵀ * Q = Q * c (z j) ∧
        ∀ M, 0 < M → matrix_linear_exists_lem_470 M (u M) * matrix_linear_exists_lem_470 M (z j) = matrix_linear_exists_lem_470 M (z (j + 1)) * matrix_linear_exists_lem_470 M (u M)}
      add_mem' := fun a b j => ⟨by rw [Pi.add_apply, map_add, transpose_add, add_mul, mul_add, (a j).1, (b j).1],
        fun M m => by rw [Pi.add_apply, Pi.add_apply, map_add, map_add, add_mul, mul_add, (a j).2 M m, (b j).2 M m]⟩
      zero_mem' := fun j => ⟨by simp, fun M m => by simp⟩
      neg_mem' := fun a j => ⟨by rw [Pi.neg_apply, map_neg, transpose_neg, neg_mul, mul_neg, (a j).1],
        fun M m => by rw [Pi.neg_apply, Pi.neg_apply, map_neg, map_neg, neg_mul, mul_neg, (a j).2 M m]⟩ }
  have key := linear_recurrence_eq_lem_228 A (AddMonoidHom.mk' (fun a => AddMonoidHom.mk' (fun b => (a.1 0 * b.1 0).trace) fun b b' => by
      rw [← trace_add, ← mul_add]; rfl) fun a a' => AddMonoidHom.ext fun b =>
        show ((a.1 0 + a'.1 0) * b.1 0).trace = _ + _ by rw [add_mul, trace_add]; rfl)
    (fun a => ⟨fun j => a.1 (j + 1), fun j => a.2 (j + 1)⟩) (fun a b => trace_mul_comm (a.1 0) (b.1 0)) (fun a ne => by
      have z : c (a.1 0) ≠ 0 := fun e => ne (Subtype.ext (funext fun j => by
        induction j with
        | zero => exact Matrix.ext fun p q => Int.cast_eq_zero.1 (congrFun (congrFun e p) q)
        | succ j ih =>
          refine matrix_linear_eq_lem_3186 w fun M m => ?_
          rw [← (a.2 j).2 M m, show a.1 j = 0 from ih]
          simp))
      have := matrix_linear_lt_of_matrix_lem_10 hQ (a.2 0).1 z
      rw [← map_mul, show (c (a.1 0 * a.1 0)).trace = ((a.1 0 * a.1 0).trace : ℤ) by simp [c, trace, mul_apply]] at this
      exact_mod_cast this) (fun a b => sub_eq_zero.1 (polynomial_rings_eq_zero_of_mvpoly_poly_lem fun M m => by
      have e := matrix_zmod_iff_lem_18.1 (w.inv M m).2
      rw [map_mul, map_one] at e
      refine (ZMod.intCast_zmod_eq_zero_iff_dvd _ M).1 ?_
      change (((a.1 1 * b.1 1).trace - (a.1 0 * b.1 0).trace : ℤ) : ZMod M) = 0
      rw [Int.cast_sub, ← matrix_linear_ne_zero_lem_432, ← matrix_linear_ne_zero_lem_432, map_mul, map_mul, ← mul_one (matrix_linear_exists_lem_470 M (b.1 1)), ← e, ← mul_assoc (matrix_linear_exists_lem_470 M (b.1 1)),
        ← (b.2 0).2 M m, ← mul_assoc, ← mul_assoc, ← (a.2 0).2 M m, trace_mul_comm, ← mul_assoc, ← mul_assoc,
        mul_eq_one_comm.1 e, one_mul, sub_self])) (fun a => by
      have e : ∀ j, MatrixLinearNs774 3 (a.1 (j + 1)) (a.1 j) := fun j => matrix_zmod_iff_lem_18.2 (by
        have := (a.2 j).2 3 three_pos
        rw [matrix_zmod_iff_lem_18.1 wittMvpolyPolyDef_84, map_one, one_mul, mul_one] at this
        exact this.symm)
      choose b hb using e
      obtain ⟨b, hb⟩ : ∃ b : ℕ → CoreArithmeticNs1920 D.n ℤ, ∀ j, a.1 (j + 1) - a.1 j = 3 • b j :=
        ⟨fun j => Matrix.of (b j), fun j => Matrix.ext fun p q => (hb j p q).trans (nsmul_eq_mul 3 _).symm⟩
      refine ⟨⟨b, fun j => ⟨?_, fun M m => ?_⟩⟩, Subtype.ext (funext hb)⟩
      · have hc : (3 : ℝ) • c (b j) = c (a.1 (j + 1)) - c (a.1 j) := by
          rw [← map_sub, hb, map_nsmul, ← Nat.cast_smul_eq_nsmul ℝ, Nat.cast_ofNat]
        refine smul_right_injective _ (three_ne_zero (α := ℝ)) (show (3 : ℝ) • (_ * Q) = (3 : ℝ) • (Q * _) from ?_)
        rw [← smul_mul_assoc, ← transpose_smul, ← mul_smul_comm, hc, transpose_sub, sub_mul, mul_sub, (a.2 j).1, (a.2 (j + 1)).1]
      · have abelian_heights_eq_lem_2914 := Nat.mul_pos three_pos m
        have e : MatrixLinearNs774 (3 * M) (u (3 * M) * 3 • b j) (3 • b (j + 1) * u (3 * M)) := matrix_zmod_iff_lem_18.2 (by
          rw [← hb, ← hb, map_mul, map_mul, map_sub, map_sub, mul_sub, sub_mul, (a.2 j).2 _ abelian_heights_eq_lem_2914, (a.2 (j + 1)).2 _ abelian_heights_eq_lem_2914])
        rw [matrix_zmod_iff_lem_18.1 (w.core_arithmetic_ne_zero_lem_468 M _ abelian_heights_eq_lem_2914 (Dvd.intro_left 3 rfl)).1, ← map_mul, ← map_mul]
        refine matrix_zmod_iff_lem_18.1 fun p q => (mul_dvd_mul_iff_left (three_ne_zero (α := ℤ))).1 ?_
        have := e p q
        rwa [mul_smul_comm, smul_mul_assoc, ← smul_sub, Nat.cast_mul, Matrix.smul_apply, nsmul_eq_mul] at this)
  choose! f f1 f2 using fun z a => (h z a).2
  intro z hz M m
  have s : ∀ j, f^[j] z ∈ S := fun j => Function.Iterate.rec (· ∈ S) hz f1 j
  have := congrFun (congrArg Subtype.val (key ⟨fun j => f^[j] z, fun j => ⟨(h _ (s j)).1, fun M m => by
    simp only [← map_mul, Function.iterate_succ_apply']
    exact matrix_zmod_iff_lem_18.1 (f2 _ (s j) M m)⟩⟩)) 0
  have e := f2 z hz M m
  rwa [show f z = z from this] at e

theorem matrix_linear_eq_lem_5908 {U : MatrixLinearNs1520 D.n} {N : ℕ} {v : CoreArithmeticNs1920 D.n ℤ} (h : D.ArtinGaloisNs1668 U y) (p : D.MatrixLinearNs80 U N v) :
    (v.map Int.cast)ᵀ * D.exp_norm_exists_lem_6 y = D.exp_norm_exists_lem_6 y * v.map Int.cast := by
  have e : ((N : ℝ) • 1 - v.map Int.cast)ᵀ * D.exp_norm_exists_lem_6 y * v.map Int.cast = 0 := Matrix.ext fun i j => by
    have a := matrix_linear_eq_zero_lem_390 (p.2 (Pi.single i 1)).2 (WittSubspaceNs26.submodule_mem_lem_222 h (submodule_iff_lem_144 (p.2 (Pi.single j 1)).1))
    rw [matrixLinearDef_2, ← neg_eq_zero, ← WittSubspaceNs26.matrix_linear_mem_lem_2632] at a
    rw [mul_assoc, Matrix.zero_apply, ← a, mul_apply, dotProduct]
    refine Finset.sum_congr rfl fun k _ => ?_
    congr 1
    · simp [matrix_linear_prop_of_prime_lem_26, submoduleDef_248, one_apply, Pi.single_apply, apply_ite]
    · simp [matrix_linear_prop_of_prime_lem_26, submoduleDef_248, mul_apply, mulVec, dotProduct, Pi.single_apply]
  have s : (D.exp_norm_exists_lem_6 y)ᵀ = D.exp_norm_exists_lem_6 y := (WittSubspaceNs26.matrix_linear_eq_zero_lem_1240 h.1).isHermitian
  have e' := congrArg transpose e
  rw [transpose_mul, transpose_mul, transpose_transpose, s, transpose_zero, mul_sub, mul_sub, sub_eq_zero] at e'
  rw [transpose_sub, sub_mul, sub_mul, sub_eq_zero, mul_assoc _ᵀ, mul_assoc _ᵀ, ← e'] at e
  refine smul_right_injective _ (Nat.cast_ne_zero.2 p.1.ne' : (N : ℝ) ≠ 0) ?_
  simpa using e.symm

theorem matrix_linear_prop_lem_760 (linear_recurrence_eq_lem_228 : PolynomialRingsNs2176) (core_arithmetic_le_lem_6338 : F.MatrixLinearNs992) (m0 : MatrixLinearNs14) (k : K) (matrix_linear_le_lem_368 : IsMatrixLinearEqPred1664) {C : MatrixLinearNs1490 D} (c1 : MatrixLinearNs510 C) {σ : ℂ ≃+* ℂ} {U : MatrixLinearNs1520 D.n}
    (m : C.SchemesCurvesNs244 σ y y u) (convexMeasureDef_126 : D.CoreArithmeticNs236 U y) : CombinatoricsGraphNs26 u U U := by
  obtain ⟨u', w, -⟩ := (m0 D C σ y y u m).1
  have st : ∀ N U v, D.CoreArithmeticNs236 U y → D.MatrixLinearNs80 U N v → ∃ U' v', D.CoreArithmeticNs236 U' y ∧ D.MatrixLinearNs80 U' N v' ∧ CombinatoricsGraphNs26 u U U' ∧
      ∀ M, 0 < M → MatrixLinearNs774 M (u M * v) (v' * u M) := fun N U v t p => by
    obtain ⟨U', t', a1, a2, -⟩ := matrix_linear_le_lem_368 D C σ y y u U c1 m t
    obtain ⟨N', d⟩ := (core_arithmetic_le_lem_6338 D U' y t'.1).1
    obtain ⟨v', mvpoly_poly_eq_lem_1986, polynomial_rings_eq_lem_4406⟩ := ((k D u u' w U U' a1).2.2.2.2 a2.le).2 N v N' p d
    exact ⟨U', v', t', mvpoly_poly_eq_lem_1986, a1, polynomial_rings_eq_lem_4406⟩
  obtain ⟨N, d⟩ := (core_arithmetic_le_lem_6338 D U y convexMeasureDef_126.1).1
  obtain ⟨v, p⟩ := ((core_arithmetic_le_lem_6338 D U y convexMeasureDef_126.1).2.1 N).1 d
  have fx := polynomial_rings_exists_lem linear_recurrence_eq_lem_228 w (C.wf _ _ _ _ m).2.2.1 (WittSubspaceNs26.matrix_linear_eq_zero_lem_1240 convexMeasureDef_126.1.1) {v | ∃ U, D.CoreArithmeticNs236 U y ∧ D.MatrixLinearNs80 U N v}
    (fun v ⟨U, t, p⟩ => ⟨matrix_linear_eq_lem_5908 t.1 p, (st N U v t p).elim fun U' ⟨v', a⟩ => ⟨v', ⟨U', a.1, a.2.1⟩, a.2.2.2⟩⟩) v ⟨U, convexMeasureDef_126, p⟩
  obtain ⟨U', v', t', p', a1, a2⟩ := st N U v convexMeasureDef_126 p
  obtain rfl : v = v' := matrix_linear_eq_lem_3186 w fun M a => by
    rw [← map_mul, ← map_mul, ← matrix_zmod_iff_lem_18.1 (fx M a), matrix_zmod_iff_lem_18.1 (a2 M a)]
  refine fun M a x hx => (a1 M a x hx).imp fun b hb => ⟨?_, hb.2⟩
  have e := WittSubspaceNs26.matrix_linear_eq_zero_lem_812 t'.1 (sub_mem (U'.smul_mem (N : ℚ) hb.1) (p'.2 b).1) (p'.2 b).2
  rw [← U.smul_mem_iff (Nat.cast_ne_zero.2 p.1.ne' : (N : ℚ) ≠ 0), sub_eq_zero.1 e]
  exact (p.2 b).1

theorem matrix_linear_eq_lem_11420 (linear_recurrence_eq_lem_228 : PolynomialRingsNs2176) (core_arithmetic_le_lem_6338 : F.MatrixLinearNs992) (m0 : MatrixLinearNs14) (k : K) (c1 : SchemesCurvesNs34) (matrix_linear_le_lem_368 : IsMatrixLinearEqPred1664) : IsMatrixLinearEqPred1416 :=
  fun D C _ _ _ _ m convexMeasureDef_126 => matrix_linear_prop_lem_760 linear_recurrence_eq_lem_228 core_arithmetic_le_lem_6338 m0 k matrix_linear_le_lem_368 (c1 D C) m convexMeasureDef_126

end PureShimura.MatrixLinearNs806.ArtinGaloisNs1886
