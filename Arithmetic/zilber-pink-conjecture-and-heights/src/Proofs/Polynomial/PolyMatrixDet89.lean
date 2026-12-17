import Proofs.Polynomial.PolyMatrixDet90
set_option autoImplicit false
noncomputable section
namespace aux_sym_6671.aux_sym_6529.AuxNs644
open Matrix Finset Polynomial

variable {n n' : Type} [Fintype n] [DecidableEq n] [Fintype n'] [DecidableEq n'] {W d : ℕ} {a ψ e e' π π' s s' : Matrix n n ℚ}
  {χ : Matrix n' n' ℚ} {Q j : Matrix n n ℝ} {U U' : Matrix n' n' ℝ}
def AuxStruct21 (W : ℕ) (ψ e e' : Matrix n n ℚ) (χ : Matrix n' n' ℚ) (j : Matrix n n ℝ) (U U' : Matrix n' n' ℝ) : Prop :=
  ∃ φ φ' : Matrix (n ⊕ n') (n ⊕ n') ℚ, aux_sym_9049 W φ ∧ φ' * φ = fromBlocks e 0 0 1 ∧ φ = fromBlocks e' 0 0 1 * φ * fromBlocks e 0 0 1 ∧
    R φ * fromBlocks j 0 0 U = fromBlocks j 0 0 U' * R φ ∧ ((fromBlocks ψ 0 0 χ)⁻¹ * φᵀ * fromBlocks ψ 0 0 χ * φ).trace ≤ W
theorem aux_sym_249 (u : IsUnit ψ.det) (u' : IsUnit χ.det) (aux_sym_10278 : 2 ≤ W) {A A' : Matrix n n ℚ} {B B' : Matrix n n' ℚ} {C C' : Matrix n' n ℚ}
    {D D' : Matrix n' n' ℚ} (aux_sym_572 : aux_sym_9049 W A) (aux_sym_3338 : aux_sym_9049 W B) (aux_sym_7769 : aux_sym_9049 W C) (aux_sym_4684 : aux_sym_9049 W D)
    (i : A' * A + B' * C = e ∧ A' * B + B' * D = 0 ∧ C' * A + D' * C = 0 ∧ C' * B + D' * D = 1) (p : e' * A * e = A ∧ e' * B = B ∧ C * e = C)
    (r : R A * j = j * R A ∧ R B * U = j * R B ∧ R C * j = U' * R C ∧ R D * U = U' * R D) (ta : (ψ⁻¹ * Aᵀ * ψ * A).trace ≤ W)
    (tb : (χ⁻¹ * Bᵀ * ψ * B).trace ≤ W) (aux_sym_6077 : (ψ⁻¹ * Cᵀ * χ * C).trace ≤ W) (aux_sym_7125 : (χ⁻¹ * Dᵀ * χ * D).trace ≤ W) :
    AuxStruct21 (W ^ 4) ψ e e' χ j U U' := by
  refine ⟨fromBlocks A B C D, fromBlocks A' B' C' D', ?_, by simp [fromBlocks_multiply, i], by simp [fromBlocks_multiply, p],
    by rw [show R (fromBlocks A B C D) = fromBlocks (R A) (R B) (R C) (R D) from fromBlocks_map ..]; simp [fromBlocks_multiply, r], ?_⟩
  · obtain ⟨⟨a, a0, a1, a2⟩, ⟨b, aux_sym_3389, aux_sym_8407, aux_sym_6691⟩, ⟨c, c0, c1, c2⟩, ⟨d, d0, d1, d2⟩⟩ := And.intro aux_sym_572 (And.intro aux_sym_3338 (And.intro aux_sym_7769 aux_sym_4684))
    refine ⟨a * b * (c * d), by positivity, (show _ ≤ W * W * (W * W) by gcongr).trans_eq (by ring), ?_⟩
    rintro (i | i) (j | j)
    exacts [((a2 i j).mul_right _).mul_right _, ((aux_sym_6691 i j).mul_left _).mul_right _, ((c2 i j).mul_right _).mul_left _, ((d2 i j).mul_left _).mul_left _]
  have t : ∀ (A : Matrix n n ℚ) B C (D : Matrix n' n' ℚ), (fromBlocks A B C D).trace = A.trace + D.trace := fun _ _ _ _ => by
    simp [trace, Fintype.sum_sum_type]
  have w : (2 : ℚ) ≤ W := by exact_mod_cast aux_sym_10278
  rw [inv_eq_left_inv (B := fromBlocks ψ⁻¹ 0 0 χ⁻¹) (by simp [fromBlocks_multiply, nonsing_inv_mul _ u, nonsing_inv_mul _ u']), fromBlocks_transpose]
  simp only [fromBlocks_multiply, Matrix.zero_mul, Matrix.mul_zero, add_zero, zero_add, t, trace_add, Nat.cast_pow]
  nlinarith [mul_le_mul w w zero_le_two (by linarith), sq_nonneg (W * W - 4 : ℚ)]
omit [DecidableEq n] in
theorem aux_lem_4573 {s s' P E E' z : Matrix n n ℝ} (a : s * P = E) (b : P * s' = E') (c : P * E = P) (c' : E' * P = P) (m : z * P = P * z) :
    (z * E).trace = (z * E').trace := by
  rw [show z * E = z * E * s' * P by rw [mul_assoc z, mul_assoc z, ← a, mul_assoc s, b, mul_assoc s, c'], trace_mul_comm, ← mul_assoc,
    ← mul_assoc, ← m, mul_assoc z, c, mul_assoc, b]
theorem aux_sym_5109.aux_sym_8905 {K : Matrix n (Fin d) ℚ} {Y : Matrix (Fin d) n ℚ} (x : aux_sym_5109 W ψ π K Y) : π * K = K ∧ Y * π = Y := by
  rw [← x.aux_sym_10871, Matrix.mul_assoc, ← Matrix.mul_assoc Y, x.aux_sym_7281]; simp

theorem aux_sym_216 [NeZero d] {B T : ℕ} {C : Matrix (Fin d) (Fin d) ℚ} {G : Matrix (Fin d) (Fin d) ℝ} (aux_sym_1371 : aux_sym_1921 (R C)) (hG : aux_sym_6279 G) (b : aux_sym_3866 G (R C) (-R C))
    (k : ψᵀ = -ψ) (u : IsUnit ψ.det) (u' : IsUnit χ.det) (aux_sym_10278 : 2 ≤ W) (P P' : ℝ[X]) {σ τ : Matrix n' (Fin d) ℚ} {σ' τ' : Matrix (Fin d) n' ℚ}
    (m : aux_sym_5109 W χ 1 σ σ') (m' : aux_sym_5109 W χ 1 τ τ') (l1 : 4 * Fintype.card n ≤ T) (aux_sym_1247 : B * B ≤ T) (T1 : 1 ≤ T) (aux_sym_2187 : T ≤ W) (aux_sym_3490 : d ≤ W)
    (aux_sym_10256 : Fintype.card n' ≤ W) (h : aux_sym_6279 Q) (sj : aux_sym_3866 (R ψ) j (-j)) (x : AuxNs176 ψ a Q j B e) (x' : AuxNs176 ψ a Q j B e')
    (ln : ∀ π, AuxNs176 ψ a Q j ((T ^ 2 * 2) ^ Fintype.card n) π → 0 < π.rank → π.rank ≤ d → ∃ (K : Matrix n (Fin d) ℚ) (Y : Matrix (Fin d) n ℚ)
      (t : Matrix (Fin d) (Fin d) ℝ), aux_sym_5109 W ψ π K Y ∧ a * K = K * C ∧
      Commute t (R C) ∧ j * R K = R K * t ∧ R Y * j = t * R Y) (r : e.rank = e'.rank) (r' : e.rank ≤ (e' * e).rank + d)
    (ty : (U = U' ∧ ∀ k : ℕ, (R (a ^ k * (e - e')) * j).trace = 0) ∨ (e' * e).rank < e.rank ∧
      (∀ v, R e *ᵥ v = v → R e' *ᵥ v = 0 → j *ᵥ v = aeval (R a) P' *ᵥ v) ∧ ∀ v, R e' *ᵥ v = v → R e *ᵥ v = 0 → j *ᵥ v = aeval (R a) P *ᵥ v)
    (hU : U = R σ * aeval (R C) P * R σ') (hU' : U' = R τ * aeval (R C) P' * R τ') : AuxStruct21 ((W ^ 5) ^ 4) ψ e e' χ j U U' := by
  obtain ⟨π, s, p0, p1, p2, aux_sym_838, -, aux_sym_7726, -, aux_sym_9678, -⟩ := aux_sym_297 h k ((isUnit_iff_isUnit_det ψ).2 u) sj x x' T1 l1 aux_sym_1247
  obtain ⟨π', s', q0, aux_sym_1323, aux_sym_1492, aux_sym_4257, aux_sym_9620, -, aux_sym_3922, -, aux_sym_1366⟩ := aux_sym_297 h k ((isUnit_iff_isUnit_det ψ).2 u) sj x' x T1 l1 aux_sym_1247
  have w : (2 : ℚ) ≤ W := by exact_mod_cast aux_sym_10278
  have aux_sym_3055 : W ≤ W ^ 5 := Nat.le_self_pow (by omega) W
  have aux_sym_9490 : W * (W * W) ≤ W ^ 5 := (by ring : _ = W ^ 3).trans_le (Nat.pow_le_pow_right (by omega) (by omega))
  have aux_sym_2416 : W * W ≤ W ^ 5 := (Nat.le_mul_of_pos_left _ (by omega)).trans aux_sym_9490
  have aux_sym_4648 : (W + d * (d * (W * W)) : ℚ) ≤ (W ^ 5 : ℕ) := by
    push_cast
    calc _ ≤ (W ^ 4 + W * (W * (W * W)) : ℚ) := by gcongr; exact le_self_pow₀ (by linarith) (by omega)
      _ = 2 * W ^ 4 := by ring
      _ ≤ _ := by rw [pow_succ' _ 4]; gcongr
  have aux_sym_2935 := (x'.d.mul x.d).mono (aux_sym_1247.trans aux_sym_2187)
  have d0 : ∀ {a b : Type}, aux_sym_9049 (W ^ 5) (0 : Matrix a b ℚ) := (subring_iff_lem_5.2 fun _ _ => zero_mem _).mono (by omega)
  have aux_sym_7430 : ψ⁻¹ * (e' * e)ᵀ * ψ = e * e' := by rw [mul_assoc, x'.s.mul x.s, nonsing_inv_mul_cancel_left _ _ u]
  have aux_sym_8983 : (ψ⁻¹ * (e' * e)ᵀ * ψ * (e' * e)).trace ≤ W := by
    have := (aux_decl_110 h (x.aux_sym_273 h k sj) (x'.aux_sym_273 h k sj) (aux_lem_500.symm.trans (congrArg R x.i)) (aux_lem_500.symm.trans (congrArg R x'.i))).1
    rw [← aux_lem_500, trace_eq_lem] at this
    rw [aux_sym_7430, ← mul_assoc, mul_assoc e, x'.i, trace_mul_cycle, x.i]
    exact (by exact_mod_cast this : _ ≤ (Fintype.card n : ℚ)).trans (Nat.cast_le.2 (by omega))
  have h_step_20903 : e' * (e' * e) * e = e' * e := by rw [← mul_assoc, x'.i, mul_assoc, x.i]
  have aux_sym_4410 : R (e' * e) * j = j * R (e' * e) := by rw [aux_lem_500]; exact (Commute.mul_right x'.aux_sym_4629 x.aux_sym_4629).symm
  have dg : ∀ A A' : Matrix n n ℚ, aux_sym_9049 (W ^ 5) A → A' * A = e → e' * A * e = A → R A * j = j * R A → (ψ⁻¹ * Aᵀ * ψ * A).trace ≤ (W ^ 5 : ℕ) →
      AuxStruct21 ((W ^ 5) ^ 4) ψ e e' χ j U U := fun A A' a1 a2 a3 aux_sym_6438 aux_sym_6135 => aux_sym_249 u u' (by omega) (A' := A') (B' := 0) (C' := 0) (D' := 1) a1 d0 d0
    (aux_sym_10179.mono (by omega)) (by simp [a2]) (by simp [a3]) (by simp [aux_sym_6438]) aux_sym_6135 (by simp) (by simp) (by
      simpa [nonsing_inv_mul _ u'] using (Nat.cast_le (α := ℚ)).2 (aux_sym_10256.trans aux_sym_3055))
  rcases Nat.eq_zero_or_pos π.rank with z | z
  · obtain ⟨rfl, -⟩ := ty.resolve_right fun c => by omega
    exact dg _ s (aux_sym_2935.mono aux_sym_3055) (by rw [aux_sym_7726, aux_sym_5170 z, sub_zero]) h_step_20903 aux_sym_4410 (aux_sym_8983.trans (Nat.cast_le.2 aux_sym_3055))
  obtain ⟨K, Y, t, y, aux_sym_2778, y2, h_step_28263, aux_sym_9215⟩ := ln π p0 z (by omega)
  obtain ⟨K', Y', t', y', aux_sym_7014, aux_sym_619, aux_sym_2634, -⟩ := ln π' q0 (by omega) (by omega)
  have f : ∀ {A B π : Matrix n n ℚ} {K : Matrix n (Fin d) ℚ} {Y}, aux_sym_5109 W ψ π K Y → A * π = B → A * K = B * K := fun y e => by rw [← e, Matrix.mul_assoc, y.aux_sym_8905.1]
  have f1 := (f y p1).trans y.aux_sym_8905.1
  have f2 := (f y aux_sym_838).trans (Matrix.zero_mul _)
  have aux_sym_2616 := (f y' aux_sym_1323).trans y'.aux_sym_8905.1
  have aux_sym_9157 := (f y' aux_sym_4257).trans (Matrix.zero_mul _)
  have aux_sym_3991 : Y * e = Y := by rw [← y.aux_sym_8905.2, Matrix.mul_assoc, p2]
  have aux_sym_2362 : π' * (e' * e) = 0 := by rw [← mul_assoc, aux_sym_1492, aux_sym_9620]
  have aux_sym_6272 : Y' * (e' * e) = 0 := by rw [← y'.aux_sym_8905.2, Matrix.mul_assoc, aux_sym_2362, Matrix.mul_zero]
  have aux_sym_1203 : s * (1 - π') * (e' * e) = e - π := by rw [mul_assoc, sub_mul, aux_sym_2362, sub_zero, one_mul, aux_sym_7726]
  have aux_sym_8625 : s * (1 - π') * K' = 0 := by rw [Matrix.mul_assoc, Matrix.sub_mul, y'.aux_sym_8905.1, Matrix.one_mul, sub_self, Matrix.mul_zero]
  have aux_sym_5026 : ∀ {K : Matrix n (Fin d) ℚ}, a * K = K * C → ∀ p : ℝ[X], aeval (R a) p * R K = R K * aeval (R C) p := fun e =>
    aux_sym_1933 (by simpa using congrArg R e)
  rcases ty with ⟨rfl, ty⟩ | ⟨-, ty, ty'⟩
  · obtain rfl : t = t' := sub_eq_zero.1 (aux_sym_1371.aux_sym_310 hG b (y2.sub_left aux_sym_619) fun i => by
      have g : ∀ {K : Matrix n (Fin d) ℚ} {Y π} {t : Matrix (Fin d) (Fin d) ℝ}, aux_sym_5109 W ψ π K Y → a * K = K * C → j * R K = R K * t → (R a ^ i * j * R π).trace = (R C ^ i * t).trace :=
        fun {K Y π t} y c e => by
          rw [← y.aux_sym_10871, aux_lem_500, ← Matrix.mul_assoc, Matrix.mul_assoc _ j, e, ← Matrix.mul_assoc, show R a ^ i * R K = R K * R C ^ i by
            simpa using aux_sym_5026 c (X ^ i), trace_mul_comm, ← Matrix.mul_assoc, ← Matrix.mul_assoc, aux_sym_6736 y.aux_sym_7281, Matrix.one_mul]
      have c := aux_lem_4573 (z := R a ^ i * j) (aux_lem_500.symm.trans (congrArg R aux_sym_7726)) (aux_lem_500.symm.trans (congrArg R aux_sym_3922))
        (aux_lem_500.symm.trans (congrArg R (by rw [mul_sub, mul_assoc, x.i, mul_assoc, p1, aux_sym_838, sub_zero])))
        (aux_lem_500.symm.trans (congrArg R (by rw [sub_mul, aux_sym_2362, ← mul_assoc, x'.i, sub_zero])))
        ((Commute.pow_left (aux_lem_500.symm.trans ((congrArg R (Commute.mul_right x'.c x.c)).trans aux_lem_500)) i).mul_left aux_sym_4410.symm)
      have := ty i
      simp only [aux_lem_500, aux_eq_lem_11643, aux_lem_26723, mul_sub, sub_mul, trace_sub, mul_assoc _ _ j, ← x.aux_sym_4629, ← x'.aux_sym_4629, g y aux_sym_2778 h_step_28263, g y' aux_sym_7014 aux_sym_2634] at c this ⊢
      simp only [mul_assoc] at c
      linarith)
    refine dg (e' * e + K' * Y) (s * (1 - π') + K * Y') ((aux_sym_2935.add (y'.aux_sym_6987.mul y.aux_sym_8322)).mono aux_sym_9490) ?_ ?_ ?_ (.trans ?_ aux_sym_4648)
    · rw [add_mul, mul_add, mul_add, aux_sym_1203, ← Matrix.mul_assoc _ K', aux_sym_8625, Matrix.mul_assoc K, aux_sym_6272, Matrix.mul_assoc K, ← Matrix.mul_assoc Y', y'.aux_sym_7281]
      simp [y.aux_sym_10871]
    · rw [mul_add, add_mul, h_step_20903, ← Matrix.mul_assoc, aux_sym_2616, Matrix.mul_assoc, aux_sym_3991]
    · rw [aux_eq_lem_11255, add_mul, mul_add, aux_sym_4410, aux_lem_500 (A := K'), Matrix.mul_assoc, aux_sym_9215, ← Matrix.mul_assoc, ← aux_sym_2634, Matrix.mul_assoc]
    have c : e * e' * (K' * Y) = 0 := by rw [← Matrix.mul_assoc, Matrix.mul_assoc e, aux_sym_2616, aux_sym_9157, Matrix.zero_mul]
    rw [transpose_add, mul_add ψ⁻¹, add_mul, add_mul, mul_add, mul_add, trace_add, trace_add, trace_add, mul_assoc (_ * (K' * Y)ᵀ) ψ (e' * e),
      ← x.s.mul x'.s, ← mul_assoc _ _ ψ, mul_assoc _ _ (e * e')ᵀ, ← transpose_mul, c]
    have := y.aux_decl_777 y'
    rw [aux_sym_7430] at aux_sym_8983 ⊢
    simpa [c] using add_le_add aux_sym_8983 this
  have g : ∀ {K : Matrix n (Fin d) ℚ} {e e' : Matrix n n ℚ} {u : Matrix n n ℝ}, e * K = K → e' * K = 0 → (∀ v, R e *ᵥ v = v → R e' *ᵥ v = 0 → j *ᵥ v = u *ᵥ v) →
      j * R K = u * R K := fun a b c => Matrix.ext fun i l => congrFun (c _ (funext fun i => congrFun₂ (aux_lem_500.symm.trans (congrArg R a)) i l)
        (funext fun i => congrFun₂ (aux_lem_500.symm.trans ((congrArg R b).trans aux_sym_8734)) i l)) i
  obtain rfl := aux_decl_336 (aux_sym_6736 y.aux_sym_7281) (h_step_28263.symm.trans ((g f1 f2 ty).trans (aux_sym_5026 aux_sym_2778 _)))
  obtain rfl := aux_decl_336 (aux_sym_6736 y'.aux_sym_7281) (aux_sym_2634.symm.trans ((g aux_sym_2616 aux_sym_9157 ty').trans (aux_sym_5026 aux_sym_7014 _)))
  have h_step_39768 : (d * (d * (W * W)) : ℚ) ≤ (W ^ 5 : ℕ) := by linarith
  refine aux_sym_249 u u' (by omega) (A' := s * (1 - π')) (B' := K * τ') (C' := σ * Y') (D' := 0) (aux_sym_2935.mono aux_sym_3055) ((y'.aux_sym_6987.mul m.aux_sym_8322).mono aux_sym_2416)
    ((m'.aux_sym_6987.mul y.aux_sym_8322).mono aux_sym_2416) d0 ⟨?_, ?_, ?_, ?_⟩ ⟨h_step_20903, by rw [← Matrix.mul_assoc, aux_sym_2616], by rw [Matrix.mul_assoc, aux_sym_3991]⟩ ⟨aux_sym_4410, ?_, ?_, by simp⟩
    (aux_sym_8983.trans (Nat.cast_le.2 aux_sym_3055)) ((m.aux_decl_777 y').trans h_step_39768) ((y.aux_decl_777 m').trans h_step_39768) (by simp)
  · rw [aux_sym_1203, Matrix.mul_assoc K, ← Matrix.mul_assoc τ', m'.aux_sym_7281]; simp [y.aux_sym_10871]
  · rw [← Matrix.mul_assoc, aux_sym_8625]; simp
  · rw [Matrix.mul_assoc, aux_sym_6272]; simp
  · rw [Matrix.mul_assoc, ← Matrix.mul_assoc Y', y'.aux_sym_7281]; simp [m.aux_sym_10871]
  · simp only [hU, aux_lem_500, ← Matrix.mul_assoc, aux_sym_2634, Matrix.mul_assoc _ (R σ') (R σ), aux_sym_6736 m.aux_sym_7281, Matrix.mul_one]
  · simp only [hU', aux_lem_500, Matrix.mul_assoc, aux_sym_9215, ← Matrix.mul_assoc (R τ') (R τ), aux_sym_6736 m'.aux_sym_7281, Matrix.one_mul]
end aux_sym_6671.aux_sym_6529.AuxNs644
