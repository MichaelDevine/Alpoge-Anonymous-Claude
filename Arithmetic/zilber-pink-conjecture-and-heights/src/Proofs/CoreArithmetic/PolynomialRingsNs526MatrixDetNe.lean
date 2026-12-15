import Proofs.CoreArithmetic.PolynomialRingsNs526MatrixEq2266

set_option autoImplicit false
noncomputable section
namespace PureShimura.PolynomialRingsNs526
open Matrix PureShimura.CoreArithmeticNs3762
open L (matrix_eq_lem_1910 matrix_eq_lem_2154 matrix_eq_lem_1592 matrix_eq_lem_2850)
namespace PolynomialRingsNs1846
variable {D : PolynomialRingsNs280} {C : D.LinearRecurrenceNs6} {d M N n : ℕ} {α β β' : CoreArithmeticNs1920 D.n ℚ} {σ : ℂ ≃+* ℂ} {y y' x x' : IsPolynomialRingsEqPred490 D.n ℝ} {u v : ℕ → CoreArithmeticNs1920 D.n ℤ}
def r (N : ℕ) : CoreArithmeticNs1920 n ℤ →+* CoreArithmeticNs1920 n (ZMod N) := (Int.castRingHom (ZMod N)).mapMatrix
def IsMatrixDetNeZeroPred8 (N : ℕ) (a : IsPolynomialRingsEqPred490 n ℤ) : IsPolynomialRingsEqPred490 n (ZMod N) := fun i => a i
theorem matrix_norm_iff_of_prime_lem {A B : CoreArithmeticNs1920 n ℤ} : MatrixLinearNs774 N A B ↔ r N A = r N B :=
  (forall₂_congr fun _ _ => (ZMod.intCast_eq_intCast_iff_dvd_sub _ _ _).symm.trans eq_comm).trans Matrix.ext_iff
theorem zmod_iff_lem_50 {a b : IsPolynomialRingsEqPred490 n ℤ} : (∀ i, (N : ℤ) ∣ (a - b) i) ↔ IsMatrixDetNeZeroPred8 N a = IsMatrixDetNeZeroPred8 N b :=
  (forall_congr' fun _ => (ZMod.intCast_eq_intCast_iff_dvd_sub _ _ _).symm.trans eq_comm).trans funext_iff.symm
theorem core_arithmetic_eq_lem_13226 (A : CoreArithmeticNs1920 n ℤ) (a : IsPolynomialRingsEqPred490 n ℤ) : IsMatrixDetNeZeroPred8 N (A *ᵥ a) = r N A *ᵥ IsMatrixDetNeZeroPred8 N a := funext fun i => (Int.castRingHom _).map_mulVec A a i
theorem core_arithmetic_eq_zero_lem_178 {a : ℤ} (h : ∀ N : ℕ, 0 < N → (N : ℤ) ∣ a) : a = 0 :=
  Int.eq_zero_of_dvd_of_natAbs_lt_natAbs (h (a.natAbs + 1) (Nat.succ_pos _)) (by rw [Int.natAbs_natCast]; omega)
theorem matrix_linear_exists_of_matrix_lem_56 {A B : CoreArithmeticNs1920 n ℤ} (h : ∀ N, 0 < N → r N A = r N B) : A = B :=
  Matrix.ext fun i j => sub_eq_zero.1 (core_arithmetic_eq_zero_lem_178 fun N p => matrix_norm_iff_of_prime_lem.2 (h N p) i j)
theorem core_arithmetic_eq_lem_90 (m : C.SchemesCurvesNs244 σ y y' u) : ∃ u', C.SchemesCurvesNs244 σ.symm y' y u' ∧ ∀ N, 0 < N → r N (u' N) * r N (u N) = 1 ∧ r N (u N) * r N (u' N) = 1 :=
  (C.inv _ _ _ _ m).imp fun _ h => ⟨h.1, fun N p => by
    have := matrix_norm_iff_of_prime_lem.1 (h.2 N p)
    rw [map_mul, map_one] at this
    exact ⟨this, mul_eq_one_comm.1 this⟩⟩
theorem core_arithmetic_eq_of_zmod_lem_148 (m : C.SchemesCurvesNs244 σ y y' u) (p : 0 < N) {A B : CoreArithmeticNs1920 D.n (ZMod N)} (h : A * r N (u N) = B * r N (u N)) : A = B := by
  obtain ⟨u', -, i⟩ := core_arithmetic_eq_lem_90 m
  rw [← mul_one A, ← (i N p).2, ← mul_assoc, h, mul_assoc, (i N p).2, mul_one]
theorem ideal_prime_eq_zero_lem {τ} (m : C.SchemesCurvesNs244 σ y y' u) (m' : C.SchemesCurvesNs244 τ x x' v) (p : 0 < N) (l : M ∣ N) (c : MatrixLinearNs774 N (u N) (v N)) : MatrixLinearNs774 M (u M) (v M) :=
  core_arithmetic_dvd_lem_168 (core_arithmetic_eq_lem_17568 m p l) (core_arithmetic_dvd_lem_168 (core_arithmetic_eq_lem_21510 l c) (matrix_eq_lem_450 (core_arithmetic_eq_lem_17568 m' p l)))
theorem tensorLiouvilleDef_8 {e : ℕ} {A A₀ : CoreArithmeticNs1920 D.n ℤ} (a : matrixMatrixDef_106 A = (d : ℚ) • α) (a₀ : matrixMatrixDef_106 A₀ = (e : ℚ) • α) : (e : ℤ) • A = (d : ℤ) • A₀ :=
  matrix_eq_lem_362 (by rw [matrix_eq_lem_944, matrix_eq_lem_944, a, a₀, smul_comm])
variable (m : C.SchemesCurvesNs244 σ y y' u) {A B : CoreArithmeticNs1920 D.n ℤ}
include m
theorem artin_galois_exists_lem_18 (l : CoreArithmeticNs2200 u v α β) (a : matrixMatrixDef_106 A = (d : ℚ) • α) : ∃ B, matrixMatrixDef_106 B = (d : ℚ) • β := by
  obtain ⟨e, A₀, B₀, p, a₀, b₀, l⟩ := l
  obtain ⟨X, h⟩ := matrix_eq_lem_2266.1 (matrix_norm_iff_of_prime_lem.2 (core_arithmetic_eq_of_zmod_lem_148 m p (A := r e ((d : ℤ) • B₀)) (B := r e 0) (by
    rw [← map_mul, smul_mul_assoc, map_zsmul, ← matrix_norm_iff_of_prime_lem.1 (l e p), ← map_zsmul, ← mul_smul_comm, ← tensorLiouvilleDef_8 a a₀, mul_smul_comm, ← map_mul,
      zero_mul]
    exact matrix_norm_iff_of_prime_lem.1 (matrix_eq_lem_2266.2 ⟨_, (zero_add _).symm⟩))))
  exact ⟨X, matrix_linear_eq_of_ideal_lem (K := ℚ) p (by rw [← matrix_eq_lem_944, ← zero_add ((e : ℤ) • X), ← h, matrix_eq_lem_944, show matrixMatrixDef_106 B₀ = _ from b₀, smul_comm])⟩
theorem core_arithmetic_eq_lem_15250 (m' : C.SchemesCurvesNs244 σ x x' v) (l : CoreArithmeticNs2200 u v α β) (a : matrixMatrixDef_106 A = (d : ℚ) • α) (b : matrixMatrixDef_106 B = (d : ℚ) • β) (M : ℕ) (q : 0 < M) :
    r M (v M) * r M A = r M B * r M (u M) := by
  obtain ⟨e, A₀, B₀, p, a₀, b₀, l⟩ := l
  have t := mul_pos q p
  have k : MatrixLinearNs774 (M * e) ((e : ℤ) • (v (M * e) * A)) ((e : ℤ) • (B * u (M * e))) := matrix_norm_iff_of_prime_lem.2 (by
    rw [← mul_smul_comm, ← smul_mul_assoc, tensorLiouvilleDef_8 a a₀, tensorLiouvilleDef_8 b b₀, mul_smul_comm, smul_mul_assoc, map_zsmul, map_zsmul, matrix_norm_iff_of_prime_lem.1 (l _ t)])
  rw [matrix_norm_iff_of_prime_lem.1 (core_arithmetic_eq_lem_17568 m t (dvd_mul_right M e)), matrix_norm_iff_of_prime_lem.1 (core_arithmetic_eq_lem_17568 m' t (dvd_mul_right M e)), ← map_mul, ← map_mul]
  refine matrix_norm_iff_of_prime_lem.1 fun i j => Int.dvd_of_mul_dvd_mul_left (Int.natCast_ne_zero.2 p.ne') ?_
  have := k i j
  rwa [← smul_sub, Nat.cast_mul, mul_comm] at this
theorem schemes_curves_exists_lem_62 (fn : IsZetaLseriesExistsPred2) (h : ArtinGaloisNs3002 D D d α) (m' : C.SchemesCurvesNs244 σ (mvpoly_poly_eq_lem_4 α y) x' v) : ∃ β, ArtinGaloisNs3002 D D d β ∧ CoreArithmeticNs2200 u v α β ∧ x' = mvpoly_poly_eq_lem_4 β y' := by
  obtain ⟨p, -, -, hi, ⟨A, a⟩, A', a'⟩ := complex_analytic_iff_lem_66.1 h
  obtain ⟨β, mvpoly_poly_eq_lem_1986, l, e⟩ := fn D D C C σ α y y' x' u v h.2.1 m m'
  obtain ⟨β', polynomial_rings_eq_lem_4406, l', -⟩ := fn D D C C σ α⁻¹ _ x' y' v u hi m' (show C.SchemesCurvesNs244 σ (mvpoly_poly_eq_lem_4 α⁻¹ (mvpoly_poly_eq_lem_4 α y)) y' u by rwa [← core_arithmetic_eq_lem_9512, core_arithmetic_eq_lem_21856 h, matrix_linear_ne_zero_lem_240])
  obtain ⟨B, b⟩ := artin_galois_exists_lem_18 m l a
  obtain ⟨B', b'⟩ := artin_galois_exists_lem_18 m' l' a'
  have k : A' * A = (d : ℤ) • (d : ℤ) • 1 := matrix_eq_lem_362 (by rw [matrix_eq_lem_1324, matrix_eq_lem_944, matrix_eq_lem_944, a, a', smul_mul_assoc, mul_smul_comm, core_arithmetic_eq_lem_21856 h, matrix_eq_lem_350])
  have i : β' * β = 1 := matrix_linear_eq_of_ideal_lem (K := ℚ) p (matrix_linear_eq_of_ideal_lem (K := ℚ) p (by
    rw [← mul_smul_comm, ← smul_mul_assoc, ← b, ← b', ← matrix_eq_lem_1324, ← matrix_eq_lem_350, ← matrix_eq_lem_944, ← matrix_eq_lem_944]
    refine congrArg _ (matrix_linear_exists_of_matrix_lem_56 fun N q => core_arithmetic_eq_of_zmod_lem_148 m q ?_)
    rw [map_mul, mul_assoc, ← core_arithmetic_eq_lem_15250 m m' l a b N q, ← mul_assoc, ← core_arithmetic_eq_lem_15250 m' m l' a' b' N q, mul_assoc, ← map_mul, k]
    simp only [map_zsmul, map_one, mul_smul_comm, smul_mul_assoc, mul_one, one_mul]))
  exact ⟨β, ⟨p, mvpoly_poly_eq_lem_1986, β', polynomial_rings_eq_lem_4406, i, mul_eq_one_comm.1 i, fun i j => ⟨artin_galois_iff_lem_806.2 ⟨B, b⟩ i j, artin_galois_iff_lem_806.2 ⟨B', b'⟩ j i⟩⟩, l, e⟩
omit m
theorem matrix_linear_exists_lem_198 (h : ArtinGaloisNs3002 D D d α) {a : IsPolynomialRingsEqPred490 D.n ℚ} (c : ∀ x ∈ D.X, MatrixLinearNs806.CoreArithmeticNs3214 D x a) : ∀ x ∈ D.X, MatrixLinearNs806.CoreArithmeticNs3214 D x (α *ᵥ a) := fun x m => by
  have e : x = submoduleMatrixMatrixDef_2 α *ᵥ mvpoly_poly_eq_lem_4 α⁻¹ x := show x = mvpoly_poly_eq_lem_4 α (mvpoly_poly_eq_lem_4 α⁻¹ x) by rw [← core_arithmetic_eq_lem_9512, core_arithmetic_eq_lem_13728 h, matrix_linear_ne_zero_lem_240]
  have k := c _ (core_arithmetic_mem_lem_966 (core_arithmetic_eq_lem_25606 h) m)
  rw [MatrixLinearNs806.CoreArithmeticNs3214, matrix_eq_lem_1910, matrix_eq_lem_2154, neg_eq_zero] at k ⊢
  rw [e, mulVec_mulVec, ← matrix_eq_lem_2850, ← h.2.1.1, matrix_eq_lem_2850, ← mulVec_mulVec, k, mulVec_zero]
theorem core_arithmetic_eq_lem_1302 (c : ℚ) {a : IsPolynomialRingsEqPred490 D.n ℚ} (h : MatrixLinearNs806.CoreArithmeticNs3214 D x a) : MatrixLinearNs806.CoreArithmeticNs3214 D x (c • a) := by
  rw [MatrixLinearNs806.CoreArithmeticNs3214, show matrix_linear_prop_of_prime_lem_26 (c • a) = (c : ℝ) • matrix_linear_prop_of_prime_lem_26 a from funext fun _ => Rat.cast_mul _ _, mulVec_smul, h, smul_zero]
theorem matrix_linear_eq_of_matrix_lem_974 (A : CoreArithmeticNs1920 n ℤ) (a : IsPolynomialRingsEqPred490 n ℤ) : submoduleDef_248 (A *ᵥ a) = matrixMatrixDef_106 A *ᵥ submoduleDef_248 a := funext fun i => (Int.castRingHom ℚ).map_mulVec A a i
theorem den {ι κ : Type} [Fintype ι] [Fintype κ] (a : Matrix ι κ ℚ) : ∃ e : ℕ, 0 < e ∧ ∃ A : Matrix ι κ ℤ, ∀ i j, (A i j : ℚ) = e * a i j :=
  ⟨a.den, Nat.pos_of_ne_zero a.den_ne_zero, a.num, fun i j => by
    rw [← a.num_div_den i j, mul_div_cancel₀ _ (Nat.cast_ne_zero.2 a.den_ne_zero)]⟩
end PolynomialRingsNs1846
open PolynomialRingsNs1846
theorem polynomial_rings_eq_lem_5700 (fn : IsZetaLseriesExistsPred2) : IsArtinGaloisExistsPred218 := fun D C σ d α y y' u h m => by
  obtain ⟨A, a⟩ := (complex_analytic_iff_lem_66.1 h).2.2.2.2.1
  refine ⟨fun _ _ => schemes_curves_exists_lem_62 m fn h, fun y'' y₁ v β m' l => ?_, fun β A B w M h' a b l matrix_linear_eq_lem_12938 c => ?_⟩
  · obtain ⟨B, b⟩ := artin_galois_exists_lem_18 m l a
    have k := core_arithmetic_eq_lem_15250 m m' l a b
    refine ⟨fun β' l' => ?_, fun x c => ?_, fun p j M e _ q c c' => ?_, fun A B a b M q => matrix_norm_iff_of_prime_lem.2 (by
      rw [map_mul, map_mul, core_arithmetic_eq_lem_15250 m m' l a b M q])⟩
    · obtain ⟨B', b'⟩ := artin_galois_exists_lem_18 m l' a
      exact matrix_linear_eq_of_ideal_lem (K := ℚ) h.1 (by rw [← b, ← b', matrix_linear_exists_of_matrix_lem_56 fun N q => core_arithmetic_eq_of_zmod_lem_148 m q ((k N q).symm.trans (core_arithmetic_eq_lem_15250 m m' l' a b' N q))])
    · obtain ⟨e, p, X, hx⟩ := den (of fun _ : Unit => x)
      have hx : submoduleDef_248 (X ()) = (e : ℚ) • x := funext (hx ())
      have : B *ᵥ X () = A *ᵥ X () := funext fun i => sub_eq_zero.1 (core_arithmetic_eq_zero_lem_178 fun N q => zmod_iff_lem_50.2 ?_ i)
      · refine matrix_linear_eq_of_ideal_lem (K := ℚ) p (matrix_linear_eq_of_ideal_lem (K := ℚ) h.1 ?_)
        rw [← mulVec_smul β, ← mulVec_smul α, ← smul_mulVec, ← smul_mulVec, ← hx, ← a, ← b, ← matrix_linear_eq_of_matrix_lem_974, ← matrix_linear_eq_of_matrix_lem_974, this]
      have linear_recurrence_eq_lem_486 := zmod_iff_lem_50.1 (((C.wf _ _ _ _ m).2.2.2.2 N q (X ())).2 fun z t => hx ▸ core_arithmetic_eq_lem_1302 e (c z t))
      have linear_recurrence_eq_lem_500 := zmod_iff_lem_50.1 (((C.wf _ _ _ _ m').2.2.2.2 N q (A *ᵥ X ())).2 fun z t => by
        rw [matrix_linear_eq_of_matrix_lem_974, a, hx, smul_mulVec, mulVec_smul]
        exact core_arithmetic_eq_lem_1302 _ (core_arithmetic_eq_lem_1302 _ (matrix_linear_exists_lem_198 h c z t)))
      rw [← linear_recurrence_eq_lem_500, core_arithmetic_eq_lem_13226, core_arithmetic_eq_lem_13226, core_arithmetic_eq_lem_13226, mulVec_mulVec, k N q, ← mulVec_mulVec, ← core_arithmetic_eq_lem_13226 (u N), linear_recurrence_eq_lem_486]
    · have := k M q
      rw [matrix_norm_iff_of_prime_lem.1 c, matrix_norm_iff_of_prime_lem.1 c', map_one, one_mul, mul_one] at this
      obtain ⟨X, t⟩ := matrix_eq_lem_2266.1 (matrix_norm_iff_of_prime_lem.2 this.symm)
      exact ⟨j, X, by rw [← Nat.cast_pow, ← e, smul_sub, ← a, ← b, t, matrix_eq_lem_684, matrix_eq_lem_944, add_sub_cancel_left]⟩
  · obtain ⟨x', v, m', -⟩ := core_arithmetic_exists_lem_286 m three_pos dvd_rfl (core_arithmetic_mem_lem_966 h (C.wf _ _ _ _ m).1)
    obtain ⟨β₁, h₁, l₁, rfl⟩ := schemes_curves_exists_lem_62 m fn h m'
    obtain ⟨B₁, b₁⟩ := artin_galois_exists_lem_18 m l₁ a
    obtain ⟨v', mv, i⟩ := core_arithmetic_eq_lem_90 m'
    have t := mul_pos l.1 (pow_pos h.1 2)
    obtain ⟨G, g, cG⟩ := coreArithmeticDef_68 (M := M) (W := w * v' (M * d ^ 2)) h₁ b b₁ (matrix_norm_iff_of_prime_lem.2 (core_arithmetic_eq_of_zmod_lem_148 m t (by
      rw [← map_mul, ← matrix_norm_iff_of_prime_lem.1 c, map_mul, map_mul, map_mul, mul_assoc, ← core_arithmetic_eq_lem_15250 m m' l₁ a b₁ _ t, mul_assoc, ← mul_assoc (r _ (v' _)),
        (i _ t).1, one_mul])))
    obtain ⟨γ, coreArithmeticDef_2204, rfl⟩ := artin_galois_le_lem_2804 (M := 3) (complex_analytic_prop_lem_10 h' (core_arithmetic_eq_lem_25606 h₁)) g (core_arithmetic_dvd_lem_168 (core_arithmetic_eq_lem_21510 l.2 cG) (one_mul (1 : CoreArithmeticNs1920 D.n ℤ) ▸ artin_galois_prop_lem_720 matrix_linear_eq_lem_12938
      (core_arithmetic_dvd_lem_168 (matrix_eq_lem_450 (core_arithmetic_eq_lem_17568 mv t (l.2.mul_right _))) (C.wf _ _ _ _ mv).2.2.1)))
    have e : matrixMatrixDef_106 γ.1 * β₁ = β := by rw [g, mul_assoc, core_arithmetic_eq_lem_21856 h₁, mul_one]
    refine ⟨fun N => γ.1 * v N, ?_, ⟨d, A, B, h.1, a, b, fun N q => matrix_norm_iff_of_prime_lem.2 ?_⟩, matrix_norm_iff_of_prime_lem.2 ?_⟩
    · rw [← e, core_arithmetic_eq_lem_9512, core_arithmetic_eq_lem_4192]
      exact core_arithmetic_mem_lem_16 m' coreArithmeticDef_2204
    · rw [map_mul, map_mul, mul_assoc, core_arithmetic_eq_lem_15250 m m' l₁ a b₁ N q, ← mul_assoc, ← map_mul, ← map_mul,
        show γ.1 * B₁ = B from matrix_eq_lem_362 (by rw [matrix_eq_lem_1324, b₁, b, mul_smul_comm, e])]
    · rw [map_mul, matrix_norm_iff_of_prime_lem.1 cG, map_mul, ← matrix_norm_iff_of_prime_lem.1 (core_arithmetic_eq_lem_17568 mv t (dvd_mul_right _ _)), mul_assoc, (i M l.1).1, mul_one]
end PureShimura.PolynomialRingsNs526
