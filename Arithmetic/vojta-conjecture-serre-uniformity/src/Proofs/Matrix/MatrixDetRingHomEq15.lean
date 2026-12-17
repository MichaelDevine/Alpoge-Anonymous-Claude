module
public import Proofs.Matrix.MatrixDetRingHomNeZero3

@[expose] public section

open AuxNs3019 UpperHalfPlane Matrix Module
open scoped MatrixGroups Classical

namespace AuxNs3512.H
variable {P Q : aux_sym_2504} {σ ρ : ℂ ≃+* ℂ} {p N : ℕ} {O : ValuationSubring ℂ} {X Y Z : aux_sym_10380} {τ : ℍ}

theorem aux_lem_15505 (hp : p.Prime) {a n : ℕ} (h : X.det = (p ^ a * n : ℕ)) (hn : ¬p ∣ n) : aux_sym_92 p X = n := by
  rw [aux_sym_92, h, Int.natAbs_natCast, Nat.ordCompl_pow_mul_of_not_dvd a hp hn]

theorem aux_lem_137 (p : ℕ) (h : 0 < X.det) : X.det = (p ^ X.det.natAbs.factorization p * aux_sym_92 p X : ℕ) := by
  rw [aux_sym_92, Nat.ordProj_mul_ordCompl_eq_self, Int.natAbs_of_nonneg h.le]

theorem aux_sym_105 (hp : p.Prime) (c : auxDef_1821 p τ) {t : Fin 3 → ℍ} (ht : ∀ k, ∃ σ : ℂ ≃+* ℂ, σ (aux_sym_10519 τ) = aux_sym_10519 (t k))
    (a : AuxNs369 X) (b : AuxNs369 Y) (hX : aux_sym_9908 X (t 0) (t 1)) (hY : aux_sym_9908 Y (t 1) (t 2)) (e : Y.det = X.det)
    (k : ¬(p : ℤ) ∣ X.det ∨ ¬(p : ℤ) ^ 2 ∣ X.det ∧ aux_sym_27 p (Y * X) = 0) :
    ∃ g : SL(2, ℤ), Y * X = X.det • g.1 ∧ t 2 = g • t 0 := by
  have m := aux_lem_18088 hY hX
  obtain ⟨l, Z, aux_sym_7933, pr, z⟩ := aux_lem_10096 m.1.ne'
  have aux_sym_5944 := (aux_iff_lem_215 aux_sym_7933).1 (z ▸ m)
  have d := congrArg det z
  rw [det_mul, e, det_smul, Fintype.card_fin] at d
  have q := (c t X Y Z ht a b pr hX hY aux_sym_5944).2
  rw [show aux_sym_92 p Y = aux_sym_92 p X by rw [aux_sym_92, aux_sym_92, e], Nat.gcd_self, sq, mul_eq_right₀ (mul_self_ne_zero.2
    (show aux_sym_92 p X ≠ 0 from (Nat.ordCompl_pos p (Int.natAbs_ne_zero.2 hX.1.ne')).ne'))] at q
  have pi := Nat.prime_iff_prime_int.1 hp
  have aux_sym_7014 : Z.det = 1 := by
    have f := aux_lem_137 p aux_sym_5944.1
    rw [q, mul_one] at f
    by_contra n
    have aux_sym_3308 : (p : ℤ) ∣ Z.det := f ▸ Int.natCast_dvd_natCast.2 (dvd_pow_self p fun z => n (by simpa [z] using f))
    have aux_sym_3501 := (pi.dvd_or_dvd (d ▸ aux_sym_3308.mul_left _)).elim id id
    obtain ⟨aux_sym_5336, aux_sym_5555⟩ := k.resolve_left (not_not.2 aux_sym_3501)
    have := Fact.mk hp
    rw [z, aux_sym_925, smul_eq_zero] at aux_sym_5555
    rcases aux_sym_5555 with aux_sym_5555 | aux_sym_5555
    · obtain ⟨l, rfl⟩ := (ZMod.intCast_zmod_eq_zero_iff_dvd _ _).1 aux_sym_5555
      obtain ⟨x, hx⟩ := aux_sym_3501
      rw [hx] at d aux_sym_5336
      have : x * x = l ^ 2 * Z.det := mul_left_cancel₀ (pow_ne_zero 2 pi.ne_zero) (by linear_combination d)
      exact aux_sym_5336 (sq (p : ℤ) ▸ mul_dvd_mul_left _ ((pi.dvd_or_dvd (this ▸ aux_sym_3308.mul_left _)).elim id id))
    · exact pi.not_unit (pr p (Z.map (· / (p : ℤ))) (Matrix.ext fun i j => (Int.mul_ediv_cancel'
        ((ZMod.intCast_zmod_eq_zero_iff_dvd _ _).1 (congrFun (congrFun aux_sym_5555 i) j))).symm))
  rw [aux_sym_7014, mul_one, sq] at d
  obtain ⟨g, rfl⟩ : ∃ g : SL(2, ℤ), g.1 = Z := ⟨⟨Z, aux_sym_7014⟩, rfl⟩
  have := aux_eq_lem_15645 aux_sym_5944 (aux_lem_30797 g _)
  rcases mul_self_eq_mul_self_iff.1 d with d | d
  · exact ⟨g, d ▸ z, this⟩
  · exact ⟨-g, by rw [d, z, SpecialLinearGroup.coe_neg, neg_smul_neg], by rwa [ModularGroup.SL_neg_smul]⟩

theorem aux_decl_16 (n : 1 < N) {M : matrixZmodDef_42 N} (h : AuxNs297 σ P Q N M) {g : SL(2, ℤ)} (e : Q.τ = g • τ) :
    ∃ R : aux_sym_2504, R.τ = τ ∧ R.c₄ = Q.c₄ ∧ R.c₆ = Q.c₆ ∧ ∀ N M, 1 < N → AuxNs297 σ P Q N M → AuxNs297 σ P R N (aux_sym_27 N g.1.adjugate * M) := by
  obtain ⟨R, a, b⟩ := aux_lem_11091 g⁻¹ Q
  exact ⟨R, by rw [a, e, inv_smul_smul], (b N n).1.symm, (b N n).2.1.symm, fun N M n h => aux_lem_2665 h (b N n)⟩

variable (S : AuxNs163) (C : AuxNs39) (I : detRingHomComplexDef_2) (hp : p.Prime) (c : auxDef_1821 p P.τ) (cm : auxDef_3070 P.τ) (pr : AuxNs369 X)
  (hX : aux_sym_9908 X P.τ Q.τ) (d : ¬(p : ℤ) ∣ X.det)
include C I hp c cm pr hX d

theorem aux_decl_437 (h4 : σ P.c₄ = Q.c₄) (aux_sym_10106 : σ P.c₆ = Q.c₆) : ∃ R : aux_sym_2504, R.τ = P.τ ∧ ∀ N M, 1 < N → IsUnit (X.det : ZMod N) →
    AuxNs297 σ P Q N M → ∃ B, AuxNs297 (σ.trans σ) P R N B ∧ ((aux_sym_27 N X.adjugate * M) ^ 2 = (X.det : ZMod N) • B ∨
      (aux_sym_27 N X.adjugate * M) ^ 2 = -((X.det : ZMod N) • B)) := by
  obtain ⟨Q', aux_sym_9620, aux_sym_3922⟩ := (C σ Q).1
  have j : σ (aux_sym_10519 P.τ) = aux_sym_10519 Q.τ := by rw [aux_eq_lem_175, aux_eq_lem_175, map_pow, h4]
  have j' : σ (aux_sym_10519 Q.τ) = aux_sym_10519 Q'.τ := by rw [aux_eq_lem_175, aux_eq_lem_175, map_pow, aux_sym_9620]
  obtain ⟨Y, hY, e, aux_sym_9633, k⟩ := I σ P Q Q Q' X cm hX j j'
  obtain ⟨g, g1, g2⟩ := aux_sym_105 hp c (t := ![P.τ, Q.τ, Q'.τ]) (Fin.forall_fin_succ.2 ⟨⟨.refl _, rfl⟩,
    Fin.forall_fin_two.2 ⟨⟨σ, j⟩, σ.trans σ, (congrArg σ j).trans j'⟩⟩) pr (aux_sym_9633 pr) hX hY e (.inl d)
  obtain ⟨R, a, b⟩ := aux_lem_11091 g⁻¹ Q'
  refine ⟨R, by rw [a, show Q'.τ = g • P.τ from g2, inv_smul_smul], fun N M n u h => ?_⟩
  have : NeZero N := ⟨by omega⟩
  obtain ⟨M', h', -⟩ := ((C σ Q).2 Q' ((C σ P).2 Q cm h4 aux_sym_10106).1 aux_sym_9620 aux_sym_3922).2 N n
  refine ⟨aux_sym_27 N (g⁻¹).1 * (M' * M), (aux_lem_2665 (aux_lem_2665 h h') (b N n) :), ?_⟩
  have a1 : (aux_sym_27 N X).adjugate * (aux_sym_27 N Y).adjugate = (X.det : ZMod N) • aux_sym_27 N (g⁻¹).1 := by
    rw [← adjugate_mul_distrib, ← aux_sym_6601, g1, aux_sym_925, adjugate_smul, ← matrix_eq_lem_332]; simp
  have a2 : (X.det : ZMod N) • (aux_sym_27 N X.adjugate * M) ^ 2 =
      (X.det : ZMod N) • (aux_sym_27 N (g⁻¹).1 * (aux_sym_27 N Y * M) * (aux_sym_27 N X).adjugate * M) := by
    rw [← smul_mul_assoc, ← smul_mul_assoc, ← smul_mul_assoc, ← a1, mul_assoc _ _ (_ * M), ← mul_assoc _ _ M,
      adjugate_mul, aux_sym_615, e, matrix_eq_lem_332, sq]
    simp only [smul_mul_assoc, mul_smul_comm, one_mul, mul_assoc]
  rw [u.smul_left_cancel] at a2
  refine (k N M M' n h h').imp (fun k => ?_) fun k => ?_ <;>
    simp only [a2, k, mul_neg, neg_mul, mul_assoc, ← mul_assoc (aux_sym_27 N X), mul_adjugate, aux_sym_615, smul_mul_assoc,
      mul_smul_comm, one_mul]

include S

theorem aux_decl_181 [Fact p.Prime] {q : ℕ} [Fact q.Prime] (aux_sym_1492 : (2 : ZMod q) ≠ 0) (p2 : (2 : ZMod p) ≠ 0)
    (hq : X.det = 1 ∨ ¬IsSquare (X.det : ZMod q)) (o : (6 * (p * q : ℕ) : ℂ)⁻¹ ∈ O) (op : (6 * p : ℂ)⁻¹ ∈ O)
    (co : P.c₄ ∈ O) {M : matrixZmodDef_42 p} {M' : matrixZmodDef_42 (p * q)} (h : AuxNs297 σ P Q p M) (h' : AuxNs297 σ P Q _ M') (m : M'.det = 1)
    (aux_sym_7635 : ringHomDef_52 O σ P p) (aux_sym_4725 : ringHomDef_52 O (σ.trans σ) P p) (aux_sym_5959 : ringHomDef_52 O (σ.trans σ) P (p * q))
    (ne : (Q.c₄, Q.c₆) ≠ (P.c₄, P.c₆)) :
    (aux_sym_27 p X.adjugate * M) ^ 24 = (X.det : ZMod p) ^ 12 • 1 ∧ ∀ k : ZMod p, aux_sym_27 p X.adjugate * M ≠ k • 1 := by
  have p1 := hp.one_lt
  have q0 := (Fact.out : q.Prime)
  have n1 : 1 < p * q := one_lt_mul'' p1 q0.one_lt
  have u : (X.det : ZMod p) ≠ 0 := mt (ZMod.intCast_zmod_eq_zero_iff_dvd _ _).1 d
  obtain ⟨R, r, k⟩ := aux_decl_437 C I hp c cm pr hX d h.1 h.2.1
  obtain ⟨B, aux_sym_8407, aux_sym_6691⟩ := k p M p1 u.isUnit h
  obtain ⟨s1, s2⟩ := aux_sym_1626 S p1 op co r aux_sym_8407 aux_sym_4725
  have mm := aux_sym_8259 S p1 h (zmod_lem_63 hp.pos q0.pos h')
  have aux_sym_5355 : M.det = 1 := by
    have := (ZMod.castHom (dvd_mul_right p q) (ZMod p)).map_det M'
    rw [m, map_one] at this
    rcases mm with e | e <;> rw [e] <;> simpa [det_neg] using this.symm
  refine ⟨?_, fun t e => ?_⟩
  · have : B ^ 12 = 1 := by rw [show 12 = 6 * 2 from rfl, pow_mul]; rcases s1 with e | e <;> simp [e]
    rw [show 24 = 2 * 12 from rfl, pow_mul]
    rcases aux_sym_6691 with e | e <;> simp only [e, Even.neg_pow (n := 12) (by decide), smul_pow, this]
  have t2 : (X.det : ZMod p) = t ^ 2 := by simpa [matrix_eq_lem_332, aux_sym_615, aux_sym_5355, det_adjugate] using congrArg det e
  rcases hq with hq | hq
  · obtain ⟨R, a, b, f, g⟩ := aux_decl_16 p1 h (aux_eq_lem_15645 hX (aux_lem_30797 ⟨X, hq⟩ _))
    rw [hq, Int.cast_one, eq_comm, sq_eq_one_iff] at t2
    obtain rfl := (aux_sym_1626 S p1 op co a (g p M p1 h) aux_sym_7635).2.2 (t2.imp (fun t => e.trans (by simp [t]))
      fun t => e.trans (by simp [t]))
    exact ne (Prod.ext b.symm f.symm)
  have e2 : (aux_sym_27 p X.adjugate * M) ^ 2 = (X.det : ZMod p) • 1 := by rw [e, smul_pow, one_pow, t2]
  obtain rfl := s2.2 (aux_sym_6691.imp (fun b => (smul_right_injective _ u (e2.symm.trans b)).symm) fun b =>
    neg_eq_iff_eq_neg.1 (smul_right_injective _ u ((smul_neg _ _).trans (b.symm.trans e2))))
  have aux_sym_1952 : (X.det : ZMod q) ≠ 0 := fun z => hq (z ▸ IsSquare.zero)
  obtain ⟨B', c1, c2⟩ := k _ M' n1 ((ZMod.coe_int_isUnit_iff_isCoprime _ _).2 (by
    push_cast
    exact ((Nat.prime_iff_prime_int.1 hp).coprime_iff_not_dvd.2 d).mul_left
      ((Nat.prime_iff_prime_int.1 q0).coprime_iff_not_dvd.2 (mt (ZMod.intCast_zmod_eq_zero_iff_dvd _ _).2 aux_sym_1952)))) h'
  have aux_sym_10146 := (aux_sym_1626 S n1 o co rfl c1 aux_sym_5959).2.1 rfl
  have mp : ∀ {r : ℕ} (f : ZMod (p * q) →+* ZMod r) (s : ℤ), (aux_sym_27 _ X.adjugate * M') ^ 2 = (s : ZMod (p * q)) • 1 →
      (aux_sym_27 r X.adjugate * M'.map f) ^ 2 = (s : ZMod r) • 1 := fun f s e => by
    have := congrArg f.mapMatrix e
    rw [map_pow, map_mul, Int.cast_smul_eq_zsmul, map_zsmul, map_one] at this
    rw [Int.cast_smul_eq_zsmul, ← this]
    congr 2; ext; simp
  have : (aux_sym_27 _ X.adjugate * M') ^ 2 = (X.det : ZMod (p * q)) • 1 ∨
      (aux_sym_27 _ X.adjugate * M') ^ 2 = ((-X.det : ℤ) : ZMod (p * q)) • 1 := by
    rcases c2 with a | a <;> rcases aux_sym_10146 with b | b <;> simp [a, b]
  rcases this with a | a
  · have a1 := mp (ZMod.castHom (dvd_mul_left q p) (ZMod q)) _ a
    have a2 : (aux_sym_27 q X.adjugate * M'.map (ZMod.castHom (dvd_mul_left q p) (ZMod q))).det = X.det := by
      have := (ZMod.castHom (dvd_mul_left q p) (ZMod q)).map_det M'
      rw [m, map_one, RingHom.mapMatrix_apply] at this
      simp [matrix_eq_lem_332, aux_sym_615, ← this, det_adjugate]
    generalize aux_sym_27 q X.adjugate * _ = A at a1 a2
    rw [det_fin_two] at a2
    simp [sq, aux_sym_6188, mul_apply] at a1
    exact hq ⟨(A 0 0 + A 1 1) / 2, by field_simp; linear_combination -a1.1 - a1.2.2.2 - 2 * a2⟩
  · have a1 := mp (ZMod.castHom (dvd_mul_right p q) (ZMod p)) _ a
    have : (X.det : ZMod p) • (1 : matrixZmodDef_42 p) = ((-X.det : ℤ) : ZMod p) • 1 := by
      rw [← a1, ← e2]; rcases mm with e | e <;> simp [e]
    have := (aux_sym_6188.1 this).1
    simp only [Matrix.smul_apply, one_apply_eq, smul_eq_mul, mul_one, Int.cast_neg] at this
    exact mul_ne_zero p2 u (by linear_combination this)

end AuxNs3512.H
