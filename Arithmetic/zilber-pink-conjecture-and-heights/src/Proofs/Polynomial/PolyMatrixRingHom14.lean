import Proofs.Measure.MeasureIntegrableIntegral114
import Proofs.Integration.IntegralComplexDerivLe2
import Proofs.Polynomial.PolyMatrixDetEq61
import Proofs.MvPolynomial.MvpolyPolyMatrix85

set_option autoImplicit false
noncomputable section
namespace aux_sym_4729.AuxNs915
open Matrix aux_sym_6671 aux_sym_6671.aux_sym_10278 AuxNs924

theorem aux_sym_7138 : AuxNs3054 := fun e _ Ψ b h d => aux_sym_10471.aux_sym_7138 e d Ψ b h
theorem aux_lem_7842 : matrixDef_258 := fun _ _ _ _ _ _ _ _ hQ hA r aux_sym_8380 hT hu _ h => PolyMatrixNs20.aux_lem_7842 hQ hA r aux_sym_8380 hT hu h
theorem aux_sym_1457 : auxDef_1838 := fun n Q K ρ ε v hQ hK b aux_sym_6612 r1 h p hp q hq => by
  obtain ⟨T, U, o, c, s, l⟩ := PolyMatrixNs20.AuxNs334 hQ aux_sym_6612 r1
  obtain ⟨i, -, m⟩ := c p (b p hp)
  have e0 : 0 ≤ ε := (norm_nonneg _).trans (h p hp p hp (s i p m p m))
  exact (aux_sym_10471.aux_decl_49 hK T U o (fun x u => c x (b x u)) e0 (fun i _ x u y w => h y w.1 x u.1 (s i y w.2 x u.2)) q hq p hp).trans
    (mul_le_mul_of_nonneg_right l e0)

theorem aux_le_lem_3538 {k R : ℕ} (h : 4 * k ≤ R) : aux_sym_9569^[k] R ≤ A 1 R := (aux_lem_28344 h).trans (ack_mono_left R (by norm_num : 4 ≤ 6))
theorem aux_sym_998.mono {n R R' : ℕ} {K : Type} [CommRing K] {T : aux_sym_5046 n K} (h : aux_sym_998 R T) (l : R ≤ R') : aux_sym_998 R' T :=
  h.imp fun _ h => ⟨h.1, h.2.1.trans l, fun i => (h.2.2.1 i).trans (Nat.cast_le.2 l), h.2.2.2⟩
theorem aux_sym_4667 {n R S : ℕ} (T : aux_sym_5046 n ℚ) (b : aux_sym_4729.aux_sym_6058 R) (l : n ≤ S) (s : S ≤ aux_sym_9569 (aux_sym_9569 R)) (aux_sym_7098 : 3 ≤ S)
    (h : ∀ i j, (T i j).den ≤ S ∧ |(T i j).num| ≤ S) : aux_sym_998 (A 1 R) T := by
  have a : 3 * S ≤ aux_sym_9569 (aux_sym_9569 S) := (aux_sym_351 aux_sym_7098 le_rfl).trans (aux_le_lem_10351 _)
  obtain ⟨P, p0, d, c, e⟩ := PolyMatrixNs20.aux_lem_32914 (M := aux_sym_9569 (aux_sym_9569 S)) T l (by omega) h (aux_sym_351 (aux_sym_351 le_rfl le_rfl) (aux_lem_14268 S)) (by omega)
  have aux_sym_8537 := aux_le_lem_3538 (k := 5) (R := R) (le_trans (by norm_num) b)
  simp only [Function.iterate_succ_apply', Function.iterate_zero_apply] at aux_sym_8537
  refine aux_sym_998.mono ⟨P, p0, d.trans (le_trans (by omega) (aux_le_lem_10351 _)), fun i => (c i).trans (Nat.cast_le.2 (aux_sym_32 (by omega) (by omega))), ?_⟩
    ((aux_sym_4375 (aux_sym_4375 (aux_sym_4375 s))).trans aux_sym_8537)
  exact (Polynomial.aeval_def _ _).trans ((congrArg (fun f => P.eval₂ f T) (RingHom.eq_intCast' _)).trans e)
theorem aux_lem_32914 : auxDef_10836 := fun _ _ T b l h => aux_sym_4667 T b l ((aux_le_lem_10351 _).trans (aux_le_lem_10351 _)) (le_trans (by norm_num) b) h

theorem ht {R : ℕ} {a x y : ℚ} (a1 : a.den = 1) (a2 : |a| ≤ 1) (r : 1 ≤ R) (hx : x.den ≤ R ∧ |x.num| ≤ R) (hy : y.den ≤ R ∧ |y.num| ≤ R) :
    (a + x + (a + y)).den ≤ 4 * R * (R * R) ∧ |(a + x + (a + y)).num| ≤ (4 * R * (R * R) : ℕ) := by
  have e : ∀ q : ℚ, ((|q.num| : ℤ) : ℚ) = |q| * q.den := fun q => by
    rw [Int.cast_abs, ← Rat.mul_den_eq_num, abs_mul, Nat.abs_cast]
  have f : ∀ q : ℚ, |q.num| ≤ R → |q| ≤ R := fun q h => (le_mul_of_one_le_right (abs_nonneg q) (Nat.one_le_cast.2 q.den_pos)).trans
    ((e q).ge.trans (by exact_mod_cast h))
  have d := (Rat.add_den_dvd _ _).trans (mul_dvd_mul (Rat.add_den_dvd a x) (Rat.add_den_dvd a y))
  rw [a1, one_mul, one_mul] at d
  replace d := (Nat.le_of_dvd (Nat.mul_pos x.den_pos y.den_pos) d).trans (Nat.mul_le_mul hx.1 hy.1)
  refine ⟨d.trans (Nat.le_mul_of_pos_left _ (by omega)), Int.cast_le (R := ℚ).1 ?_⟩
  have r' : (1 : ℚ) ≤ R := Nat.one_le_cast.2 r
  rw [e]
  push_cast
  refine mul_le_mul ?_ (by exact_mod_cast d) (Nat.cast_nonneg _) (by positivity)
  linarith [abs_add_le (a + x) (a + y), abs_add_le a x, abs_add_le a y, f x hx.2, f y hy.2]
theorem aux_lem_31432 {n R : ℕ} (t : Fin 2 → aux_sym_5046 n ℚ) (b : aux_sym_4729.aux_sym_6058 R) (l : n ≤ R) (h : ∀ k i j, (t k i j).den ≤ R ∧ |(t k i j).num| ≤ R) :
    aux_sym_998 (A 1 R) (1 + t 0 + (1 + t 1)) := by
  have r : 4 ≤ R := le_trans (by norm_num) b
  have u : 4 * R ≤ 4 * R * (R * R) := Nat.le_mul_of_pos_right _ (Nat.mul_pos (by omega) (by omega))
  refine aux_sym_4667 (S := 4 * R * (R * R)) _ b (by omega) (aux_sym_351 (aux_sym_351 r le_rfl) (aux_sym_351 le_rfl le_rfl)) (by omega) fun i j =>
    ht (a := (1 : aux_sym_5046 n ℚ) i j) ?_ ?_ (by omega) (h 0 i j) (h 1 i j) <;> rw [one_apply] <;> split_ifs <;> simp

theorem aux_mono_lem_130 (k : ℕ) : Monotone (X k) := Real.exp_monotone.iterate k
theorem aux_le_lem_2455 (k R : ℕ) : X k R ≤ (aux_sym_9569^[k] R : ℕ) := by
  induction k with
  | zero => exact le_rfl
  | succ k ih =>
    rw [X, Function.iterate_succ_apply', Function.iterate_succ_apply']
    refine (Real.exp_le_exp.2 ih).trans ?_
    generalize aux_sym_9569^[k] R = m
    have : 3 ^ m ≤ aux_sym_9569 m := by
      cases m with
      | zero => simp [aux_sym_9569]
      | succ m => exact aux_sym_32 (by omega) (by omega)
    rw [← Real.exp_one_pow]
    exact (pow_le_pow_left₀ (Real.exp_pos 1).le Real.exp_one_lt_three.le m).trans (by exact_mod_cast this)
theorem aux_le_lem_10473 {k R : ℕ} (h : 4 * k ≤ R) : X k R ≤ (A 1 R : ℕ) := (aux_le_lem_2455 k R).trans (Nat.cast_le.2 (aux_le_lem_3538 h))
theorem aux_sym_7276.mono {b b' : ℝ} {D : AuxStruct54} {y t P} (h : aux_sym_7276 b D y t P) (aux_sym_3389 : 0 ≤ b) (l : b ≤ b') : aux_sym_7276 b' D y t P := fun W w k => by
  obtain ⟨v, a, c, d, x, e, f, g⟩ := h W w k
  exact ⟨v, a, c, d, x, e, f, fun z m => (g z m).trans (mul_le_mul_of_nonneg_right l
    (not_lt.1 fun o => by nlinarith [g z m]))⟩

end aux_sym_4729.AuxNs915
