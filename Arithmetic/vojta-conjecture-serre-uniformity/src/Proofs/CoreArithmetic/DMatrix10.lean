module
public import Proofs.MatrixLinear.HMatrixLinearIff
public import Proofs.CoreArithmetic.CorollariesCoreArithmeticEqPart26
public import Proofs.CoreArithmetic.CorollariesCoreArithmeticEqPart33

@[expose] public section

open Corollaries UpperHalfPlane Matrix
open scoped MatrixGroups Classical

namespace AbelianHeightsNs304.D
open H
variable {X Y B : MatrixLinearNs2774} {s t s' t' : ℍ} {σ : ℂ ≃+* ℂ}

theorem matrixDef_10 (t : ℍ) : ∃ P : MatrixLinearNs718, P.τ = t :=
  let ⟨u, h⟩ := IsAlgClosed.exists_pow_nat_eq (abelianHeightsDef_74 t) (n := 6) (by norm_num); ⟨⟨t, u, h⟩, rfl⟩

theorem core_arithmetic_eq_lem_22910 (P : MatrixLinearNs718) : P.c₄ ^ 3 = discrMatrixDef P.τ := by
  rw [← core_arithmetic_ne_zero_lem_430, zmodDef_170, ← P.matrix_linear_eq_lem_10600, MatrixLinearNs718.c₄]; ring

theorem core_arithmetic_eq_lem_7016 (P : MatrixLinearNs718) : P.c₆ ^ 2 = discrMatrixDef P.τ - 1728 := by
  have := discr_ne_zero_lem_16 P.τ
  rw [← core_arithmetic_ne_zero_lem_430, zmodDef_170, MatrixLinearNs718.c₆, div_pow, ← pow_mul, P.matrix_linear_eq_lem_10600, div_sub' this]
  rw [abelianHeightsDef_74]; ring

theorem matrix_linear_exists_of_poly_lem {a b : ℂ} {n : ℕ} (h : a ^ (n + 1) = b ^ (n + 1)) : ∃ w, w ^ (n + 1) = 1 ∧ a = b / w := by
  rcases eq_or_ne a 0 with rfl | z
  · exact ⟨1, by simp, by simp [pow_eq_zero_iff n.succ_ne_zero |>.1 (h.symm.trans (by simp))]⟩
  have z' := pow_ne_zero (n + 1) z
  have : b ≠ 0 := fun e => z' (by simp [h, e])
  exact ⟨b / a, by rw [div_pow, ← h, div_self z'], by field_simp⟩

theorem submoduleDef_50 (P : MatrixLinearNs718) (h : σ (discrMatrixDef P.τ) = discrMatrixDef t) : ∃ Q : MatrixLinearNs718, Q.τ = t ∧ σ P.c₄ = Q.c₄ ∧ σ P.c₆ = Q.c₆ := by
  obtain ⟨Q, rfl⟩ := matrixDef_10 t
  obtain ⟨w, abelianHeightsDef_260, complexAnalyticDef_38⟩ := matrix_linear_exists_of_poly_lem (n := 2) (a := σ P.c₄) (b := Q.c₄) (by rw [← map_pow, core_arithmetic_eq_lem_22910, core_arithmetic_eq_lem_22910, h])
  obtain ⟨e, e1, e2⟩ := matrix_linear_exists_of_poly_lem (n := 1) (a := σ P.c₆) (b := Q.c₆) (by
    rw [← map_pow, core_arithmetic_eq_lem_7016, core_arithmetic_eq_lem_7016, map_sub, h, map_ofNat])
  refine ⟨⟨Q.τ, Q.u * (e * w ^ 2), ?_⟩, rfl, complexAnalyticDef_38.trans ?_, e2.trans ?_⟩
  · rw [← Q.matrix_linear_eq_lem_10600]; grind
  · rw [MatrixLinearNs718.c₄, MatrixLinearNs718.c₄, div_div]; grind
  · rw [MatrixLinearNs718.c₆, MatrixLinearNs718.c₆, div_div]; grind

theorem IsAbsExistsPred156 (s : ℍ) (h : 0 < X.det) : ∃ t, CoreArithmeticNs3616 X s t := by
  have z : (X 1 0 : ℂ) * s + X 1 1 ≠ 0 := fun z => by
    have a : X 1 0 = 0 := by simpa [s.im_ne_zero] using congrArg Complex.im z
    have b : X 1 1 = 0 := by simpa [a] using z
    simp [det_fin_two, a, b] at h
  refine ⟨⟨(X 0 0 * s + X 0 1) / (X 1 0 * s + X 1 1), ?_⟩, h, (mul_div_cancel₀ _ z).symm⟩
  rw [Complex.div_im, ← sub_div]
  refine div_pos ((mul_pos (Int.cast_pos.2 h : (0 : ℝ) < _) s.im_pos).trans_eq ?_) (Complex.normSq_pos.2 z)
  simp [det_fin_two]; ring

theorem artin_galois_eq_lem_82 (h : CoreArithmeticNs3616 X s t) (e : X.det = 1) : discrMatrixDef s = discrMatrixDef t :=
  (core_arithmetic_eq_lem_5572.2 _ _).2 ⟨⟨X, e⟩, matrix_linear_eq_zero_lem_1588 (MatrixLinearNs458.matrix_prop_lem_64 ⟨X, e⟩ s) h⟩

theorem _root_.Corollaries.CoreArithmeticNs3616.val_mem_lem (h : CoreArithmeticNs3616 X t t') (h' : CoreArithmeticNs3616 Y s t) : CoreArithmeticNs3616 (X * Y) s t' :=
  MatrixLinearNs458.CoreArithmeticNs3616.mul h h'

theorem det_card_eq_lem_2 (k : ℤ) (X : MatrixLinearNs2774) : (k • X).det = k ^ 2 * X.det := by rw [det_smul, Fintype.card_fin]

theorem core_arithmetic_eq_lem_4742 (s : ℍ) : CoreArithmeticNs3616 1 s s := ⟨by simp, by simp⟩

theorem core_arithmetic_eq_lem_17518 (c : WithoutComplexMultiplication s) (h : CoreArithmeticNs3616 X s t) : WithoutComplexMultiplication t := fun Y y => by
  obtain ⟨k, e⟩ := c _ ((det_eq_lem_244 h).val_mem_lem (y.val_mem_lem h))
  have e2 : X.det ^ 2 • Y = (X.det * k) • (1 : MatrixLinearNs2774) := by
    have := congrArg (fun Z => X * Z * X.adjugate) e
    simp only [← Matrix.mul_assoc, mul_adjugate, Matrix.mul_assoc _ X, Matrix.mul_smul, Matrix.smul_mul,
      Matrix.mul_one, Matrix.one_mul, smul_smul] at this
    rw [sq, this, mul_comm]
  have d := pow_ne_zero 2 h.1.ne'
  have a := congrFun (congrFun e2 0) 0
  exact ⟨Y 0 0, smul_right_injective _ d (by
    simp only [Matrix.smul_apply, smul_eq_mul, one_apply_eq, mul_one] at a
    simp only [e2, smul_smul, a])⟩

theorem det_eq_lem_34 (c : WithoutComplexMultiplication s) (pr : MatrixLinearNs120 X) (h : CoreArithmeticNs3616 X s t) (h' : CoreArithmeticNs3616 Y s t) :
    ∃ k : ℤ, Y = k • X ∧ Y.det = k ^ 2 * X.det :=
  let ⟨k, _, e⟩ := matrix_linear_ne_zero_lem_644 c pr h h'; ⟨k, e, e ▸ det_card_eq_lem_2 _ _⟩

theorem matrix_det_deriv_dvd_lem (c : WithoutComplexMultiplication s) (pr : MatrixLinearNs120 X) (h : CoreArithmeticNs3616 X s t) (h' : CoreArithmeticNs3616 Y s t) : X.det ∣ Y.det :=
  let ⟨_, _, e⟩ := det_eq_lem_34 c pr h h'; e ▸ dvd_mul_left _ _

theorem core_arithmetic_eq_lem_140 (c : WithoutComplexMultiplication s) (pr : MatrixLinearNs120 X) (h : CoreArithmeticNs3616 X s t) (h' : CoreArithmeticNs3616 Y s t) (d : Y.det = X.det) :
    Y = X ∨ Y = -X := by
  obtain ⟨k, e, f⟩ := det_eq_lem_34 c pr h h'
  rw [d, eq_comm, mul_eq_right₀ h.1.ne', sq_eq_one_iff] at f
  exact f.imp (by simp [e, ·]) (by simp [e, ·])

theorem core_arithmetic_exists_lem_1060 (h : CoreArithmeticNs3616 X s t) : ∃ Y, MatrixLinearNs120 Y ∧ CoreArithmeticNs3616 Y s t := by
  obtain ⟨k, Y, a, b, rfl⟩ := coeff_exists_lem_34 h.1.ne'
  exact ⟨Y, b, (matrix_linear_iff_lem_126 a).1 h⟩

theorem det_eq_of_matrix_lem_74 {R : Type} [CommRing R] (A : Matrix (Fin 2) (Fin 2) R) : A.adjugate.adjugate = A := by
  simp [adjugate_adjugate']

theorem det_eq_lem_62 : X.adjugate.det = X.det := by simp [det_adjugate]

theorem det_eq_lem_290 (h : MatrixLinearNs120 X) : MatrixLinearNs120 X.adjugate := fun k Y e =>
  h k Y.adjugate (by rw [← det_eq_of_matrix_lem_74 X, e, adjugate_smul]; simp)

theorem det_eq_lem_88 (h : Squarefree X.det) : MatrixLinearNs120 X := fun k Y e => h k ⟨Y.det, by rw [e, det_card_eq_lem_2, sq]⟩

theorem core_arithmetic_eq_lem_13136 (hC : ArtinGaloisNs4) (c : WithoutComplexMultiplication s) (h : σ (discrMatrixDef s) = discrMatrixDef t) : WithoutComplexMultiplication t := by
  obtain ⟨P, rfl⟩ := matrixDef_10 s
  obtain ⟨Q, rfl, a, b⟩ := submoduleDef_50 P h
  exact ((hC σ P).2 Q c a b).1

theorem move (hI : IsDetExistsPred22) (c : WithoutComplexMultiplication s) (h : CoreArithmeticNs3616 X s t) (a : σ (discrMatrixDef s) = discrMatrixDef s') (b : σ (discrMatrixDef t) = discrMatrixDef t') :
    ∃ Y, CoreArithmeticNs3616 Y s' t' ∧ Y.det = X.det ∧ (MatrixLinearNs120 X → MatrixLinearNs120 Y) := by
  obtain ⟨P, rfl⟩ := matrixDef_10 s
  obtain ⟨Q, rfl⟩ := matrixDef_10 t
  obtain ⟨P', rfl⟩ := matrixDef_10 s'
  obtain ⟨Q', rfl⟩ := matrixDef_10 t'
  exact (hI σ P Q P' Q' X c h a b).imp fun _ h => ⟨h.1, h.2.1, h.2.2.1⟩

theorem prime_ne_zero_lem_6 {P P' : MatrixLinearNs718} {N : ℕ} {M : matrixZmodDef_32 N} (h : MatrixLinearNs100 σ P P' N M) : σ (discrMatrixDef P.τ) = discrMatrixDef P'.τ := by
  rw [← core_arithmetic_eq_lem_22910, map_pow, h.1, core_arithmetic_eq_lem_22910]

variable {l : ℕ} [Fact l.Prime]

theorem statement_type_bridge {A U V : matrixZmodDef_32 l} (a : A ≠ 0) (u : U * A = 0) (v : V * A = 0) : U * V.adjugate = 0 := by
  obtain ⟨i, j, n⟩ : ∃ i j, A i j ≠ 0 := by
    by_contra! z
    exact a (ext z)
  have u0 := congrFun (congrFun u 0) j
  have u1 := congrFun (congrFun u 1) j
  have v0 := congrFun (congrFun v 0) j
  have v1 := congrFun (congrFun v 1) j
  simp only [mul_apply, Fin.sum_univ_two, Matrix.zero_apply] at u0 u1 v0 v1
  ext x y
  refine (mul_eq_zero_iff_left n).1 ?_
  fin_cases i <;> fin_cases x <;> fin_cases y <;> simp [adjugate_fin_two, mul_apply, -mul_eq_zero] <;> grind

theorem core_arithmetic_eq_zero_lem_196 : zmodZmodDef l X = 0 ↔ ∃ W, X = (l : ℤ) • W :=
  ⟨fun h => ⟨fun i j => X i j / l, ext fun i j => (Int.mul_ediv_cancel'
    ((ZMod.intCast_zmod_eq_zero_iff_dvd _ l).1 (congrFun (congrFun h i) j))).symm⟩,
    by rintro ⟨W, rfl⟩; rw [matrix_linear_eq_lem_886]; simp⟩

theorem artinGaloisDef (l : ℕ) [h : Fact l.Prime] : Prime (l : ℤ) := Nat.prime_iff_prime_int.1 h.out

theorem abelian_heights_ne_zero_lem_304 (h : MatrixLinearNs120 X) : zmodZmodDef l X ≠ 0 := fun z => let ⟨W, e⟩ := core_arithmetic_eq_zero_lem_196.1 z; (artinGaloisDef l).not_isUnit (h _ W e)

theorem coreArithmeticDef_68 (h : CoreArithmeticNs3616 X s t) (z : zmodZmodDef l X = 0) :
    ∃ W, CoreArithmeticNs3616 W s t ∧ X = (l : ℤ) • W ∧ X.det = l ^ 2 * W.det := by
  obtain ⟨W, rfl⟩ := core_arithmetic_eq_zero_lem_196.1 z
  exact ⟨W, (matrix_linear_iff_lem_126 (artinGaloisDef l).ne_zero).1 h, rfl, det_card_eq_lem_2 _ _⟩

theorem det_zmod_exists_lem (h : (l : ℤ) ∣ X.det) : zmodZmodDef l X * (zmodZmodDef l X).adjugate = 0 := by
  rw [mul_adjugate, det_zmod_eq_lem, (ZMod.intCast_zmod_eq_zero_iff_dvd _ l).2 h, zero_smul]

theorem matrix_linear_eq_lem_192 {A : matrixZmodDef_32 l} (h : A.det = 0) : ∃ B : MatrixLinearNs2774, B.det = l ∧ zmodZmodDef l B 0 = 0 ∧ zmodZmodDef l B * A = 0 := by
  obtain ⟨w, n, e⟩ := exists_vecMul_eq_zero_iff.2 h
  have e := congrFun e
  simp only [vecMul, dotProduct, Fin.sum_univ_two, Pi.zero_apply] at e
  by_cases z : w 1 = 0
  · have : w 0 ≠ 0 := fun y => n (by ext i; fin_cases i <;> assumption)
    refine ⟨!![0, -l; 1, 0], by simp, by ext i; fin_cases i <;> simp, ext fun i j => ?_⟩
    have := e j
    fin_cases i <;> simp_all [mul_apply]
  · refine ⟨!![l, 0; (w 0 / w 1).val, 1], by simp, by ext i; fin_cases i <;> simp, ext fun i j => ?_⟩
    have := e j
    fin_cases i <;> simp [mul_apply]
    grind

theorem zmodZmodDef_6 (hC : ArtinGaloisNs4) (hI : IsDetExistsPred22) {P P' : MatrixLinearNs718} {M : matrixZmodDef_32 l} (c : WithoutComplexMultiplication P.τ) (h : CoreArithmeticNs3616 X P.τ t)
    (r : MatrixLinearNs100 σ P P' l M) (e : σ (discrMatrixDef t) = discrMatrixDef t') : ∃ (Q Q' : MatrixLinearNs718) (M' : matrixZmodDef_32 l) (Y : MatrixLinearNs2774) (k : ZMod l), Q.τ = t ∧
      Q'.τ = t' ∧ MatrixLinearNs100 σ Q Q' l M' ∧ CoreArithmeticNs3616 Y P'.τ t' ∧ Y.det = X.det ∧ k ≠ 0 ∧ M' * zmodZmodDef l X = k • (zmodZmodDef l Y * M) := by
  obtain ⟨Q, rfl⟩ := matrixDef_10 t
  obtain ⟨Q', rfl, a, b⟩ := submoduleDef_50 Q e
  obtain ⟨M', r', -⟩ := ((hC σ Q).2 Q' (core_arithmetic_eq_lem_17518 c h) a b).2 l Fact.out
  obtain ⟨Y, y, d, -, f⟩ := hI σ P Q P' Q' X c h (prime_ne_zero_lem_6 r) e
  rcases f l M M' Fact.out r r' with f | f
  · exact ⟨Q, Q', M', Y, 1, rfl, rfl, r', y, d, by simp, by simp [f]⟩
  · exact ⟨Q, Q', M', Y, -1, rfl, rfl, r', y, d, by simp, by simp [f]⟩

theorem zmod_exists_lem_50 (hC : ArtinGaloisNs4) (hI : IsDetExistsPred22) {P P' : MatrixLinearNs718} {M : matrixZmodDef_32 l} (c : WithoutComplexMultiplication P.τ) (h : CoreArithmeticNs3616 X P.τ t)
    (pr : MatrixLinearNs120 X) (u : P'.τ = P.τ) (r : MatrixLinearNs100 σ P P' l M) (e : σ (discrMatrixDef t) = discrMatrixDef t) :
    ∃ (Q Q' : MatrixLinearNs718) (M' : matrixZmodDef_32 l) (k : ZMod l), Q.τ = t ∧ Q'.τ = t ∧ MatrixLinearNs100 σ Q Q' l M' ∧
      M' * zmodZmodDef l X = k • (zmodZmodDef l X * M) := by
  obtain ⟨Q, Q', M', Y, k, a, b, r', y, -, -, f⟩ := zmodZmodDef_6 hC hI c h r e
  obtain ⟨n, -, rfl⟩ := matrix_linear_ne_zero_lem_644 c pr h (u ▸ y)
  exact ⟨Q, Q', M', k * n, a, b, r', by rw [f, matrix_linear_eq_lem_886, Matrix.smul_mul, smul_smul]⟩

end AbelianHeightsNs304.D
