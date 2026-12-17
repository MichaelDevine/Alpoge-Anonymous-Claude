module
public import Proofs.Matrix.MatrixDetSubmoduleIff3
public import Proofs.Topology.ComplexFilter4
public import Proofs.Complex.ComplexEq2

@[expose] public section

open AuxNs3019 UpperHalfPlane Matrix
open scoped MatrixGroups Classical

namespace AuxNs3512.D
open H
variable {X Y B : aux_sym_10380} {s t s' t' : ℍ} {σ : ℂ ≃+* ℂ}

theorem aux_sym_288 (t : ℍ) : ∃ P : aux_sym_2504, P.τ = t :=
  let ⟨u, h⟩ := IsAlgClosed.exists_pow_nat_eq (complexDef_55 t) (n := 6) (by norm_num); ⟨⟨t, u, h⟩, rfl⟩

theorem aux_eq_lem_14767 (P : aux_sym_2504) : P.c₄ ^ 3 = aux_sym_10519 P.τ := by
  rw [← aux_lem_17339, aux_sym_4549, ← P.aux_sym_8326, aux_sym_2504.c₄]; ring

theorem aux_eq_lem_4556 (P : aux_sym_2504) : P.c₆ ^ 2 = aux_sym_10519 P.τ - 1728 := by
  have := aux_ne_zero_lem_948 P.τ
  rw [← aux_lem_17339, aux_sym_4549, aux_sym_2504.c₆, div_pow, ← pow_mul, P.aux_sym_8326, div_sub' this]
  rw [complexDef_55]; ring

theorem aux_sym_196 {a b : ℂ} {n : ℕ} (h : a ^ (n + 1) = b ^ (n + 1)) : ∃ w, w ^ (n + 1) = 1 ∧ a = b / w := by
  rcases eq_or_ne a 0 with rfl | z
  · exact ⟨1, by simp, by simp [pow_eq_zero_iff n.succ_ne_zero |>.1 (h.symm.trans (by simp))]⟩
  have z' := pow_ne_zero (n + 1) z
  have : b ≠ 0 := fun e => z' (by simp [h, e])
  exact ⟨b / a, by rw [div_pow, ← h, div_self z'], by field_simp⟩

theorem aux_sym_1480 (P : aux_sym_2504) (h : σ (aux_sym_10519 P.τ) = aux_sym_10519 t) : ∃ Q : aux_sym_2504, Q.τ = t ∧ σ P.c₄ = Q.c₄ ∧ σ P.c₆ = Q.c₆ := by
  obtain ⟨Q, rfl⟩ := aux_sym_288 t
  obtain ⟨w, aux_sym_3055, aux_sym_2416⟩ := aux_sym_196 (n := 2) (a := σ P.c₄) (b := Q.c₄) (by rw [← map_pow, aux_eq_lem_14767, aux_eq_lem_14767, h])
  obtain ⟨e, e1, e2⟩ := aux_sym_196 (n := 1) (a := σ P.c₆) (b := Q.c₆) (by
    rw [← map_pow, aux_eq_lem_4556, aux_eq_lem_4556, map_sub, h, map_ofNat])
  refine ⟨⟨Q.τ, Q.u * (e * w ^ 2), ?_⟩, rfl, aux_sym_2416.trans ?_, e2.trans ?_⟩
  · rw [← Q.aux_sym_8326]; grind
  · rw [aux_sym_2504.c₄, aux_sym_2504.c₄, div_div]; grind
  · rw [aux_sym_2504.c₆, aux_sym_2504.c₆, div_div]; grind

theorem aux_sym_4418 (s : ℍ) (h : 0 < X.det) : ∃ t, aux_sym_9908 X s t := by
  have z : (X 1 0 : ℂ) * s + X 1 1 ≠ 0 := fun z => by
    have a : X 1 0 = 0 := by simpa [s.im_ne_zero] using congrArg Complex.im z
    have b : X 1 1 = 0 := by simpa [a] using z
    simp [det_fin_two, a, b] at h
  refine ⟨⟨(X 0 0 * s + X 0 1) / (X 1 0 * s + X 1 1), ?_⟩, h, (mul_div_cancel₀ _ z).symm⟩
  rw [Complex.div_im, ← sub_div]
  refine div_pos ((mul_pos (Int.cast_pos.2 h : (0 : ℝ) < _) s.im_pos).trans_eq ?_) (Complex.normSq_pos.2 z)
  simp [det_fin_two]; ring

theorem aux_eq_lem_175 (h : aux_sym_9908 X s t) (e : X.det = 1) : aux_sym_10519 s = aux_sym_10519 t :=
  (aux_lem_7194.2 _ _).2 ⟨⟨X, e⟩, aux_eq_lem_15645 (AuxNs1262.matrix_lem_116 ⟨X, e⟩ s) h⟩

theorem _root_.AuxNs3019.aux_sym_9908.aux_sym_158 (h : aux_sym_9908 X t t') (h' : aux_sym_9908 Y s t) : aux_sym_9908 (X * Y) s t' :=
  AuxNs1262.aux_sym_9908.mul h h'

theorem det_eq_lem_10 (k : ℤ) (X : aux_sym_10380) : (k • X).det = k ^ 2 * X.det := by rw [det_smul, Fintype.card_fin]

theorem aux_sym_2244 (s : ℍ) : aux_sym_9908 1 s s := ⟨by simp, by simp⟩

theorem aux_sym_7545 (c : auxDef_3070 s) (h : aux_sym_9908 X s t) : auxDef_3070 t := fun Y y => by
  obtain ⟨k, e⟩ := c _ ((aux_sym_7197 h).aux_sym_158 (y.aux_sym_158 h))
  have e2 : X.det ^ 2 • Y = (X.det * k) • (1 : aux_sym_10380) := by
    have := congrArg (fun Z => X * Z * X.adjugate) e
    simp only [← Matrix.mul_assoc, mul_adjugate, Matrix.mul_assoc _ X, Matrix.mul_smul, Matrix.smul_mul,
      Matrix.mul_one, Matrix.one_mul, smul_smul] at this
    rw [sq, this, mul_comm]
  have d := pow_ne_zero 2 h.1.ne'
  have a := congrFun (congrFun e2 0) 0
  exact ⟨Y 0 0, smul_right_injective _ d (by
    simp only [Matrix.smul_apply, smul_eq_mul, one_apply_eq, mul_one] at a
    simp only [e2, smul_smul, a])⟩

theorem det_eq_lem_5 (c : auxDef_3070 s) (pr : AuxNs369 X) (h : aux_sym_9908 X s t) (h' : aux_sym_9908 Y s t) :
    ∃ k : ℤ, Y = k • X ∧ Y.det = k ^ 2 * X.det :=
  let ⟨k, _, e⟩ := aux_ne_zero_lem_896 c pr h h'; ⟨k, e, e ▸ det_eq_lem_10 _ _⟩

theorem det_lem_2 (c : auxDef_3070 s) (pr : AuxNs369 X) (h : aux_sym_9908 X s t) (h' : aux_sym_9908 Y s t) : X.det ∣ Y.det :=
  let ⟨_, _, e⟩ := det_eq_lem_5 c pr h h'; e ▸ dvd_mul_left _ _

theorem aux_sym_194 (c : auxDef_3070 s) (pr : AuxNs369 X) (h : aux_sym_9908 X s t) (h' : aux_sym_9908 Y s t) (d : Y.det = X.det) :
    Y = X ∨ Y = -X := by
  obtain ⟨k, e, f⟩ := det_eq_lem_5 c pr h h'
  rw [d, eq_comm, mul_eq_right₀ h.1.ne', sq_eq_one_iff] at f
  exact f.imp (by simp [e, ·]) (by simp [e, ·])

theorem aux_exists_lem_453 (h : aux_sym_9908 X s t) : ∃ Y, AuxNs369 Y ∧ aux_sym_9908 Y s t := by
  obtain ⟨k, Y, a, b, rfl⟩ := aux_lem_10096 h.1.ne'
  exact ⟨Y, b, (aux_iff_lem_215 a).1 h⟩

theorem aux_lem_10580 {R : Type} [CommRing R] (A : Matrix (Fin 2) (Fin 2) R) : A.adjugate.adjugate = A := by
  simp [adjugate_adjugate']

theorem matrix_det_eq_lem_23 : X.adjugate.det = X.det := by simp [det_adjugate]

theorem aux_sym_8849 (h : AuxNs369 X) : AuxNs369 X.adjugate := fun k Y e =>
  h k Y.adjugate (by rw [← aux_lem_10580 X, e, adjugate_smul]; simp)

theorem aux_sym_2612 (h : Squarefree X.det) : AuxNs369 X := fun k Y e => h k ⟨Y.det, by rw [e, det_eq_lem_10, sq]⟩

theorem aux_sym_5766 (hC : AuxNs39) (c : auxDef_3070 s) (h : σ (aux_sym_10519 s) = aux_sym_10519 t) : auxDef_3070 t := by
  obtain ⟨P, rfl⟩ := aux_sym_288 s
  obtain ⟨Q, rfl, a, b⟩ := aux_sym_1480 P h
  exact ((hC σ P).2 Q c a b).1

theorem move (hI : detRingHomComplexDef_2) (c : auxDef_3070 s) (h : aux_sym_9908 X s t) (a : σ (aux_sym_10519 s) = aux_sym_10519 s') (b : σ (aux_sym_10519 t) = aux_sym_10519 t') :
    ∃ Y, aux_sym_9908 Y s' t' ∧ Y.det = X.det ∧ (AuxNs369 X → AuxNs369 Y) := by
  obtain ⟨P, rfl⟩ := aux_sym_288 s
  obtain ⟨Q, rfl⟩ := aux_sym_288 t
  obtain ⟨P', rfl⟩ := aux_sym_288 s'
  obtain ⟨Q', rfl⟩ := aux_sym_288 t'
  exact (hI σ P Q P' Q' X c h a b).imp fun _ h => ⟨h.1, h.2.1, h.2.2.1⟩

theorem aux_sym_1468 {P P' : aux_sym_2504} {N : ℕ} {M : matrixZmodDef_42 N} (h : AuxNs297 σ P P' N M) : σ (aux_sym_10519 P.τ) = aux_sym_10519 P'.τ := by
  rw [← aux_eq_lem_14767, map_pow, h.1, aux_eq_lem_14767]

variable {l : ℕ} [Fact l.Prime]

theorem aux_sym_1626 {A U V : matrixZmodDef_42 l} (a : A ≠ 0) (u : U * A = 0) (v : V * A = 0) : U * V.adjugate = 0 := by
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

theorem aux_sym_2057 : aux_sym_27 l X = 0 ↔ ∃ W, X = (l : ℤ) • W :=
  ⟨fun h => ⟨fun i j => X i j / l, ext fun i j => (Int.mul_ediv_cancel'
    ((ZMod.intCast_zmod_eq_zero_iff_dvd _ l).1 (congrFun (congrFun h i) j))).symm⟩,
    by rintro ⟨W, rfl⟩; rw [aux_sym_925]; simp⟩

theorem aux_sym_17 (l : ℕ) [h : Fact l.Prime] : Prime (l : ℤ) := Nat.prime_iff_prime_int.1 h.out

theorem aux_ne_zero_lem_928 (h : AuxNs369 X) : aux_sym_27 l X ≠ 0 := fun z => let ⟨W, e⟩ := aux_sym_2057.1 z; (aux_sym_17 l).not_isUnit (h _ W e)

theorem aux_decl_310 (h : aux_sym_9908 X s t) (z : aux_sym_27 l X = 0) :
    ∃ W, aux_sym_9908 W s t ∧ X = (l : ℤ) • W ∧ X.det = l ^ 2 * W.det := by
  obtain ⟨W, rfl⟩ := aux_sym_2057.1 z
  exact ⟨W, (aux_iff_lem_215 (aux_sym_17 l).ne_zero).1 h, rfl, det_eq_lem_10 _ _⟩

theorem matrix_eq_zero_of_det_lem_2 (h : (l : ℤ) ∣ X.det) : aux_sym_27 l X * (aux_sym_27 l X).adjugate = 0 := by
  rw [mul_adjugate, aux_sym_615, (ZMod.intCast_zmod_eq_zero_iff_dvd _ l).2 h, zero_smul]

theorem aux_sym_302 {A : matrixZmodDef_42 l} (h : A.det = 0) : ∃ B : aux_sym_10380, B.det = l ∧ aux_sym_27 l B 0 = 0 ∧ aux_sym_27 l B * A = 0 := by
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

theorem zmod_aux (hC : AuxNs39) (hI : detRingHomComplexDef_2) {P P' : aux_sym_2504} {M : matrixZmodDef_42 l} (c : auxDef_3070 P.τ) (h : aux_sym_9908 X P.τ t)
    (r : AuxNs297 σ P P' l M) (e : σ (aux_sym_10519 t) = aux_sym_10519 t') : ∃ (Q Q' : aux_sym_2504) (M' : matrixZmodDef_42 l) (Y : aux_sym_10380) (k : ZMod l), Q.τ = t ∧
      Q'.τ = t' ∧ AuxNs297 σ Q Q' l M' ∧ aux_sym_9908 Y P'.τ t' ∧ Y.det = X.det ∧ k ≠ 0 ∧ M' * aux_sym_27 l X = k • (aux_sym_27 l Y * M) := by
  obtain ⟨Q, rfl⟩ := aux_sym_288 t
  obtain ⟨Q', rfl, a, b⟩ := aux_sym_1480 Q e
  obtain ⟨M', r', -⟩ := ((hC σ Q).2 Q' (aux_sym_7545 c h) a b).2 l Fact.out
  obtain ⟨Y, y, d, -, f⟩ := hI σ P Q P' Q' X c h (aux_sym_1468 r) e
  rcases f l M M' Fact.out r r' with f | f
  · exact ⟨Q, Q', M', Y, 1, rfl, rfl, r', y, d, by simp, by simp [f]⟩
  · exact ⟨Q, Q', M', Y, -1, rfl, rfl, r', y, d, by simp, by simp [f]⟩

theorem zmod_eq_lem_148 (hC : AuxNs39) (hI : detRingHomComplexDef_2) {P P' : aux_sym_2504} {M : matrixZmodDef_42 l} (c : auxDef_3070 P.τ) (h : aux_sym_9908 X P.τ t)
    (pr : AuxNs369 X) (u : P'.τ = P.τ) (r : AuxNs297 σ P P' l M) (e : σ (aux_sym_10519 t) = aux_sym_10519 t) :
    ∃ (Q Q' : aux_sym_2504) (M' : matrixZmodDef_42 l) (k : ZMod l), Q.τ = t ∧ Q'.τ = t ∧ AuxNs297 σ Q Q' l M' ∧
      M' * aux_sym_27 l X = k • (aux_sym_27 l X * M) := by
  obtain ⟨Q, Q', M', Y, k, a, b, r', y, -, -, f⟩ := zmod_aux hC hI c h r e
  obtain ⟨n, -, rfl⟩ := aux_ne_zero_lem_896 c pr h (u ▸ y)
  exact ⟨Q, Q', M', k * n, a, b, r', by rw [f, aux_sym_925, Matrix.smul_mul, smul_smul]⟩

end AuxNs3512.D
