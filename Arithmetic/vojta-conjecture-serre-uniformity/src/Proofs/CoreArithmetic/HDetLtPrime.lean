module
public import Proofs.CoreArithmetic.HCoreArithmeticNe

@[expose] public section

open Corollaries UpperHalfPlane Matrix Module
open scoped MatrixGroups Classical

namespace AbelianHeightsNs304.H
variable {P Q : MatrixLinearNs718} {σ ρ : ℂ ≃+* ℂ} {p N : ℕ} {O : ValuationSubring ℂ} {X Y Z : MatrixLinearNs2774} {τ : ℍ}

theorem det_lt_of_prime_lem (hp : p.Prime) {a n : ℕ} (h : X.det = (p ^ a * n : ℕ)) (hn : ¬p ∣ n) : matrix_linear_le_lem_12 p X = n := by
  rw [matrix_linear_le_lem_12, h, Int.natAbs_natCast, Nat.ordCompl_pow_mul_of_not_dvd a hp hn]

theorem core_arithmetic_eq_lem_76 (p : ℕ) (h : 0 < X.det) : X.det = (p ^ X.det.natAbs.factorization p * matrix_linear_le_lem_12 p X : ℕ) := by
  rw [matrix_linear_le_lem_12, Nat.ordProj_mul_ordCompl_eq_self, Int.natAbs_of_nonneg h.le]

theorem IsCoreArithmeticEqPred2 (hp : p.Prime) (c : IsCardLePred12 p τ) {t : Fin 3 → ℍ} (ht : ∀ k, ∃ σ : ℂ ≃+* ℂ, σ (discrMatrixDef τ) = discrMatrixDef (t k))
    (a : MatrixLinearNs120 X) (b : MatrixLinearNs120 Y) (hX : CoreArithmeticNs3616 X (t 0) (t 1)) (hY : CoreArithmeticNs3616 Y (t 1) (t 2)) (e : Y.det = X.det)
    (k : ¬(p : ℤ) ∣ X.det ∨ ¬(p : ℤ) ^ 2 ∣ X.det ∧ zmodZmodDef p (Y * X) = 0) :
    ∃ g : SL(2, ℤ), Y * X = X.det • g.1 ∧ t 2 = g • t 0 := by
  have m := det_eq_lem_206 hY hX
  obtain ⟨l, Z, convexMeasureDef_642, pr, z⟩ := coeff_exists_lem_34 m.1.ne'
  have IsConvexMeasureExistsPred82 := (matrix_linear_iff_lem_126 convexMeasureDef_642).1 (z ▸ m)
  have d := congrArg det z
  rw [det_mul, e, det_smul, Fintype.card_fin] at d
  have q := (c t X Y Z ht a b pr hX hY IsConvexMeasureExistsPred82).2
  rw [show matrix_linear_le_lem_12 p Y = matrix_linear_le_lem_12 p X by rw [matrix_linear_le_lem_12, matrix_linear_le_lem_12, e], Nat.gcd_self, sq, mul_eq_right₀ (mul_self_ne_zero.2
    (show matrix_linear_le_lem_12 p X ≠ 0 from (Nat.ordCompl_pos p (Int.natAbs_ne_zero.2 hX.1.ne')).ne'))] at q
  have pi := Nat.prime_iff_prime_int.1 hp
  have matrix_linear_mem_lem_1776 : Z.det = 1 := by
    have f := core_arithmetic_eq_lem_76 p IsConvexMeasureExistsPred82.1
    rw [q, mul_one] at f
    by_contra n
    have val_iff_lem_160 : (p : ℤ) ∣ Z.det := f ▸ Int.natCast_dvd_natCast.2 (dvd_pow_self p fun z => n (by simpa [z] using f))
    have derivDef_58 := (pi.dvd_or_dvd (d ▸ val_iff_lem_160.mul_left _)).elim id id
    obtain ⟨linear_recurrence_eq_lem_486, linear_recurrence_eq_lem_500⟩ := k.resolve_left (not_not.2 derivDef_58)
    have := Fact.mk hp
    rw [z, matrix_linear_eq_lem_886, smul_eq_zero] at linear_recurrence_eq_lem_500
    rcases linear_recurrence_eq_lem_500 with linear_recurrence_eq_lem_500 | linear_recurrence_eq_lem_500
    · obtain ⟨l, rfl⟩ := (ZMod.intCast_zmod_eq_zero_iff_dvd _ _).1 linear_recurrence_eq_lem_500
      obtain ⟨x, hx⟩ := derivDef_58
      rw [hx] at d linear_recurrence_eq_lem_486
      have : x * x = l ^ 2 * Z.det := mul_left_cancel₀ (pow_ne_zero 2 pi.ne_zero) (by linear_combination d)
      exact linear_recurrence_eq_lem_486 (sq (p : ℤ) ▸ mul_dvd_mul_left _ ((pi.dvd_or_dvd (this ▸ val_iff_lem_160.mul_left _)).elim id id))
    · exact pi.not_unit (pr p (Z.map (· / (p : ℤ))) (Matrix.ext fun i j => (Int.mul_ediv_cancel'
        ((ZMod.intCast_zmod_eq_zero_iff_dvd _ _).1 (congrFun (congrFun linear_recurrence_eq_lem_500 i) j))).symm))
  rw [matrix_linear_mem_lem_1776, mul_one, sq] at d
  obtain ⟨g, rfl⟩ : ∃ g : SL(2, ℤ), g.1 = Z := ⟨⟨Z, matrix_linear_mem_lem_1776⟩, rfl⟩
  have := matrix_linear_eq_zero_lem_1588 IsConvexMeasureExistsPred82 (matrix_linear_eq_lem_12986 g _)
  rcases mul_self_eq_mul_self_iff.1 d with d | d
  · exact ⟨g, d ▸ z, this⟩
  · exact ⟨-g, by rw [d, z, SpecialLinearGroup.coe_neg, neg_smul_neg], by rwa [ModularGroup.SL_neg_smul]⟩

theorem abs_le_of_sum_lem (n : 1 < N) {M : matrixZmodDef_32 N} (h : MatrixLinearNs100 σ P Q N M) {g : SL(2, ℤ)} (e : Q.τ = g • τ) :
    ∃ R : MatrixLinearNs718, R.τ = τ ∧ R.c₄ = Q.c₄ ∧ R.c₆ = Q.c₆ ∧ ∀ N M, 1 < N → MatrixLinearNs100 σ P Q N M → MatrixLinearNs100 σ P R N (zmodZmodDef N g.1.adjugate * M) := by
  obtain ⟨R, a, b⟩ := artin_galois_ne_zero_lem_280 g⁻¹ Q
  exact ⟨R, by rw [a, e, inv_smul_smul], (b N n).1.symm, (b N n).2.1.symm, fun N M n h => det_eq_lem_20 h (b N n)⟩

variable (S : CoreArithmeticNs82) (C : ArtinGaloisNs4) (I : IsDetExistsPred22) (hp : p.Prime) (c : IsCardLePred12 p P.τ) (cm : WithoutComplexMultiplication P.τ) (pr : MatrixLinearNs120 X)
  (hX : CoreArithmeticNs3616 X P.τ Q.τ) (d : ¬(p : ℤ) ∣ X.det)
include C I hp c cm pr hX d

theorem sumProdDef (h4 : σ P.c₄ = Q.c₄) (core_arithmetic_eq_lem_23628 : σ P.c₆ = Q.c₆) : ∃ R : MatrixLinearNs718, R.τ = P.τ ∧ ∀ N M, 1 < N → IsUnit (X.det : ZMod N) →
    MatrixLinearNs100 σ P Q N M → ∃ B, MatrixLinearNs100 (σ.trans σ) P R N B ∧ ((zmodZmodDef N X.adjugate * M) ^ 2 = (X.det : ZMod N) • B ∨
      (zmodZmodDef N X.adjugate * M) ^ 2 = -((X.det : ZMod N) • B)) := by
  obtain ⟨Q', core_arithmetic_exists_lem_1208, core_arithmetic_eq_lem_8902⟩ := (C σ Q).1
  have j : σ (discrMatrixDef P.τ) = discrMatrixDef Q.τ := by rw [artin_galois_eq_lem_82, artin_galois_eq_lem_82, map_pow, h4]
  have j' : σ (discrMatrixDef Q.τ) = discrMatrixDef Q'.τ := by rw [artin_galois_eq_lem_82, artin_galois_eq_lem_82, map_pow, core_arithmetic_exists_lem_1208]
  obtain ⟨Y, hY, e, polynomial_rings_eq_lem_6492, k⟩ := I σ P Q Q Q' X cm hX j j'
  obtain ⟨g, g1, g2⟩ := IsCoreArithmeticEqPred2 hp c (t := ![P.τ, Q.τ, Q'.τ]) (Fin.forall_fin_succ.2 ⟨⟨.refl _, rfl⟩,
    Fin.forall_fin_two.2 ⟨⟨σ, j⟩, σ.trans σ, (congrArg σ j).trans j'⟩⟩) pr (polynomial_rings_eq_lem_6492 pr) hX hY e (.inl d)
  obtain ⟨R, a, b⟩ := artin_galois_ne_zero_lem_280 g⁻¹ Q'
  refine ⟨R, by rw [a, show Q'.τ = g • P.τ from g2, inv_smul_smul], fun N M n u h => ?_⟩
  have : NeZero N := ⟨by omega⟩
  obtain ⟨M', h', -⟩ := ((C σ Q).2 Q' ((C σ P).2 Q cm h4 core_arithmetic_eq_lem_23628).1 core_arithmetic_exists_lem_1208 core_arithmetic_eq_lem_8902).2 N n
  refine ⟨zmodZmodDef N (g⁻¹).1 * (M' * M), (det_eq_lem_20 (det_eq_lem_20 h h') (b N n) :), ?_⟩
  have a1 : (zmodZmodDef N X).adjugate * (zmodZmodDef N Y).adjugate = (X.det : ZMod N) • zmodZmodDef N (g⁻¹).1 := by
    rw [← adjugate_mul_distrib, ← zmod_le_lem_74, g1, matrix_linear_eq_lem_886, adjugate_smul, ← sum_zmod_le_lem_14]; simp
  have a2 : (X.det : ZMod N) • (zmodZmodDef N X.adjugate * M) ^ 2 =
      (X.det : ZMod N) • (zmodZmodDef N (g⁻¹).1 * (zmodZmodDef N Y * M) * (zmodZmodDef N X).adjugate * M) := by
    rw [← smul_mul_assoc, ← smul_mul_assoc, ← smul_mul_assoc, ← a1, mul_assoc _ _ (_ * M), ← mul_assoc _ _ M,
      adjugate_mul, det_zmod_eq_lem, e, sum_zmod_le_lem_14, sq]
    simp only [smul_mul_assoc, mul_smul_comm, one_mul, mul_assoc]
  rw [u.smul_left_cancel] at a2
  refine (k N M M' n h h').imp (fun k => ?_) fun k => ?_ <;>
    simp only [a2, k, mul_neg, neg_mul, mul_assoc, ← mul_assoc (zmodZmodDef N X), mul_adjugate, det_zmod_eq_lem, smul_mul_assoc,
      mul_smul_comm, one_mul]

include S

theorem absDef_14 [Fact p.Prime] {q : ℕ} [Fact q.Prime] (core_arithmetic_exists_lem_182 : (2 : ZMod q) ≠ 0) (p2 : (2 : ZMod p) ≠ 0)
    (hq : X.det = 1 ∨ ¬IsSquare (X.det : ZMod q)) (o : (6 * (p * q : ℕ) : ℂ)⁻¹ ∈ O) (op : (6 * p : ℂ)⁻¹ ∈ O)
    (co : P.c₄ ∈ O) {M : matrixZmodDef_32 p} {M' : matrixZmodDef_32 (p * q)} (h : MatrixLinearNs100 σ P Q p M) (h' : MatrixLinearNs100 σ P Q _ M') (m : M'.det = 1)
    (core_arithmetic_le_lem_4728 : IsCoreArithmeticIffPred42 O σ P p) (core_arithmetic_le_lem_2850 : IsCoreArithmeticIffPred42 O (σ.trans σ) P p) (core_arithmetic_le_lem_3670 : IsCoreArithmeticIffPred42 O (σ.trans σ) P (p * q))
    (ne : (Q.c₄, Q.c₆) ≠ (P.c₄, P.c₆)) :
    (zmodZmodDef p X.adjugate * M) ^ 24 = (X.det : ZMod p) ^ 12 • 1 ∧ ∀ k : ZMod p, zmodZmodDef p X.adjugate * M ≠ k • 1 := by
  have p1 := hp.one_lt
  have q0 := (Fact.out : q.Prime)
  have n1 : 1 < p * q := one_lt_mul'' p1 q0.one_lt
  have u : (X.det : ZMod p) ≠ 0 := mt (ZMod.intCast_zmod_eq_zero_iff_dvd _ _).1 d
  obtain ⟨R, r, k⟩ := sumProdDef C I hp c cm pr hX d h.1 h.2.1
  obtain ⟨B, mvpoly_poly_eq_lem_1986, polynomial_rings_eq_lem_4406⟩ := k p M p1 u.isUnit h
  obtain ⟨s1, s2⟩ := statement_type_bridge S p1 op co r mvpoly_poly_eq_lem_1986 core_arithmetic_le_lem_2850
  have mm := core_arithmetic_eq_lem_19122 S p1 h (zmod_prop_lem_32 hp.pos q0.pos h')
  have finrankDef_12 : M.det = 1 := by
    have := (ZMod.castHom (dvd_mul_right p q) (ZMod p)).map_det M'
    rw [m, map_one] at this
    rcases mm with e | e <;> rw [e] <;> simpa [det_neg] using this.symm
  refine ⟨?_, fun t e => ?_⟩
  · have : B ^ 12 = 1 := by rw [show 12 = 6 * 2 from rfl, pow_mul]; rcases s1 with e | e <;> simp [e]
    rw [show 24 = 2 * 12 from rfl, pow_mul]
    rcases polynomial_rings_eq_lem_4406 with e | e <;> simp only [e, Even.neg_pow (n := 12) (by decide), smul_pow, this]
  have t2 : (X.det : ZMod p) = t ^ 2 := by simpa [sum_zmod_le_lem_14, det_zmod_eq_lem, finrankDef_12, det_adjugate] using congrArg det e
  rcases hq with hq | hq
  · obtain ⟨R, a, b, f, g⟩ := abs_le_of_sum_lem p1 h (matrix_linear_eq_zero_lem_1588 hX (matrix_linear_eq_lem_12986 ⟨X, hq⟩ _))
    rw [hq, Int.cast_one, eq_comm, sq_eq_one_iff] at t2
    obtain rfl := (statement_type_bridge S p1 op co a (g p M p1 h) core_arithmetic_le_lem_4728).2.2 (t2.imp (fun t => e.trans (by simp [t]))
      fun t => e.trans (by simp [t]))
    exact ne (Prod.ext b.symm f.symm)
  have e2 : (zmodZmodDef p X.adjugate * M) ^ 2 = (X.det : ZMod p) • 1 := by rw [e, smul_pow, one_pow, t2]
  obtain rfl := s2.2 (polynomial_rings_eq_lem_4406.imp (fun b => (smul_right_injective _ u (e2.symm.trans b)).symm) fun b =>
    neg_eq_iff_eq_neg.1 (smul_right_injective _ u ((smul_neg _ _).trans (b.symm.trans e2))))
  have cont_eq_zero_lem : (X.det : ZMod q) ≠ 0 := fun z => hq (z ▸ IsSquare.zero)
  obtain ⟨B', c1, c2⟩ := k _ M' n1 ((ZMod.coe_int_isUnit_iff_isCoprime _ _).2 (by
    push_cast
    exact ((Nat.prime_iff_prime_int.1 hp).coprime_iff_not_dvd.2 d).mul_left
      ((Nat.prime_iff_prime_int.1 q0).coprime_iff_not_dvd.2 (mt (ZMod.intCast_zmod_eq_zero_iff_dvd _ _).2 cont_eq_zero_lem)))) h'
  have matrix_linear_eq_lem_12938 := (statement_type_bridge S n1 o co rfl c1 core_arithmetic_le_lem_3670).2.1 rfl
  have mp : ∀ {r : ℕ} (f : ZMod (p * q) →+* ZMod r) (s : ℤ), (zmodZmodDef _ X.adjugate * M') ^ 2 = (s : ZMod (p * q)) • 1 →
      (zmodZmodDef r X.adjugate * M'.map f) ^ 2 = (s : ZMod r) • 1 := fun f s e => by
    have := congrArg f.mapMatrix e
    rw [map_pow, map_mul, Int.cast_smul_eq_zsmul, map_zsmul, map_one] at this
    rw [Int.cast_smul_eq_zsmul, ← this]
    congr 2; ext; simp
  have : (zmodZmodDef _ X.adjugate * M') ^ 2 = (X.det : ZMod (p * q)) • 1 ∨
      (zmodZmodDef _ X.adjugate * M') ^ 2 = ((-X.det : ℤ) : ZMod (p * q)) • 1 := by
    rcases c2 with a | a <;> rcases matrix_linear_eq_lem_12938 with b | b <;> simp [a, b]
  rcases this with a | a
  · have a1 := mp (ZMod.castHom (dvd_mul_left q p) (ZMod q)) _ a
    have a2 : (zmodZmodDef q X.adjugate * M'.map (ZMod.castHom (dvd_mul_left q p) (ZMod q))).det = X.det := by
      have := (ZMod.castHom (dvd_mul_left q p) (ZMod q)).map_det M'
      rw [m, map_one, RingHom.mapMatrix_apply] at this
      simp [sum_zmod_le_lem_14, det_zmod_eq_lem, ← this, det_adjugate]
    generalize zmodZmodDef q X.adjugate * _ = A at a1 a2
    rw [det_fin_two] at a2
    simp [sq, artinGaloisDef_934, mul_apply] at a1
    exact hq ⟨(A 0 0 + A 1 1) / 2, by field_simp; linear_combination -a1.1 - a1.2.2.2 - 2 * a2⟩
  · have a1 := mp (ZMod.castHom (dvd_mul_right p q) (ZMod p)) _ a
    have : (X.det : ZMod p) • (1 : matrixZmodDef_32 p) = ((-X.det : ℤ) : ZMod p) • 1 := by
      rw [← a1, ← e2]; rcases mm with e | e <;> simp [e]
    have := (artinGaloisDef_934.1 this).1
    simp only [Matrix.smul_apply, one_apply_eq, smul_eq_mul, mul_one, Int.cast_neg] at this
    exact mul_ne_zero p2 u (by linear_combination this)

end AbelianHeightsNs304.H
