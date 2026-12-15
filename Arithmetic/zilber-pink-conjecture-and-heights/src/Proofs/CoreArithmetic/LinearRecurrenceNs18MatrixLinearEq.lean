import Proofs.MatrixLinear.LinearRecurrenceNs18MatrixLinearNs1610
set_option autoImplicit false
noncomputable section
namespace PureShimura.MatrixLinearNs1676.LinearRecurrenceNs18
open Matrix Finset

section
variable {F n : Type} [CommRing F] [Fintype n] [DecidableEq n] {d : ℕ} {G c u : Matrix n n F}
def matrix_linear_eq_zero_of_norm_lem_2 (c : Matrix (Fin d) (Fin d) F) : Matrix (Fin d) (Fin d) F := of fun k l => ((-c) ^ k.1 * c ^ l.1).trace
def CoreArithmeticNs16 (c : Matrix n n F) (k : ℕ) : Matrix n n F := if Odd k then c ^ k else 0
theorem core_arithmetic_eq_lem_18850 (a : MatrixLinearNs1012 G c (-c)) (k : ℕ) : MatrixLinearNs1012 G (CoreArithmeticNs16 c k) (-CoreArithmeticNs16 c k) := by
  unfold CoreArithmeticNs16
  split_ifs with h
  exacts [h.neg_pow c ▸ a.pow k, by simp [MatrixLinearNs1012]]
theorem matrix_eq_lem_1426 (e : Commute u c) (k : ℕ) : Commute u (CoreArithmeticNs16 c k) := by
  unfold CoreArithmeticNs16
  split_ifs
  exacts [e.pow_right k, Commute.zero_right u]
end
variable {d : ℕ} [NeZero d] {G c u D M M' : Matrix (Fin d) (Fin d) ℝ} {T : ℝ}
def CombinatoricsGraphNs194 (c : Matrix (Fin d) (Fin d) ℝ) : Prop := ∀ k : Fin d, c ^ k.1 *ᵥ Pi.single 0 1 = Pi.single k 1
def ev (c : Matrix (Fin d) (Fin d) ℝ) (x : Fin d → ℝ) : Matrix (Fin d) (Fin d) ℝ := ∑ k, x k • c ^ k.1
omit [NeZero d] in
theorem core_arithmetic_eq_lem_25826 (e : Commute D c) (x : Fin d → ℝ) : Commute D (ev c x) := Commute.sum_right _ _ _ fun k _ => (e.pow_right _).smul_right _
omit [NeZero d] in
theorem core_arithmetic_eq_lem_16884 (a : MatrixLinearNs1012 G c (-c)) (x : Fin d → ℝ) : MatrixLinearNs1012 G (ev c x) (ev (-c) x) := MatrixLinearNs1012.core_arithmetic_prop_lem_8 fun k => (a.pow k).smul _
omit [NeZero d] in
theorem core_arithmetic_eq_lem_3192 (x y : Fin d → ℝ) : x ⬝ᵥ matrix_linear_eq_zero_of_norm_lem_2 c *ᵥ y = (ev (-c) x * ev c y).trace := by
  rw [ev, ev, Finset.sum_mul_sum]
  simp only [trace_sum, smul_mul_smul_comm, trace_smul, dotProduct, mulVec, matrix_linear_eq_zero_of_norm_lem_2, of_apply, Finset.mul_sum, smul_eq_mul]
  exact sum_congr rfl fun _ _ => sum_congr rfl fun _ _ => by ring
variable (y : CombinatoricsGraphNs194 c)
include y
theorem CombinatoricsGraphNs194.wittWittMvpolyDef_10 (x : Fin d → ℝ) : ev c x *ᵥ Pi.single 0 1 = x := by
  rw [ev, sum_mulVec, sum_congr rfl fun k _ => by rw [smul_mulVec, y k]]
  exact (pi_eq_sum_univ' x).symm
theorem CombinatoricsGraphNs194.artin_galois_eq_zero_of_matrix_lem_8 (e : Commute D c) : D = ev c (D *ᵥ Pi.single 0 1) := Matrix.ext fun i l => by
  have k : ∀ D, Commute D c → D i l = (c ^ l.1 *ᵥ D *ᵥ Pi.single 0 1) i := fun D e => by
    rw [mulVec_mulVec, ← (e.pow_right _).eq, ← mulVec_mulVec, y l]; simp
  rw [k D e, k _ (core_arithmetic_eq_lem_25826 (Commute.refl c) _).symm, y.wittWittMvpolyDef_10]
variable (h : MatrixLinearNs1610 G) (a : MatrixLinearNs1012 G c (-c))
include h a
theorem CombinatoricsGraphNs194.matrix_linear_eq_zero_of_norm_lem_2 : MatrixLinearNs1610 (matrix_linear_eq_zero_of_norm_lem_2 c) ∧ MatrixLinearNs1012 (matrix_linear_eq_zero_of_norm_lem_2 c) c (-c) := by
  have e : ∀ x, ev c (c *ᵥ x) = c * ev c x := fun x => by
    rw [y.artin_galois_eq_zero_of_matrix_lem_8 ((Commute.refl c).mul_left (core_arithmetic_eq_lem_25826 (Commute.refl c) x).symm), ← mulVec_mulVec, y.wittWittMvpolyDef_10]
  refine ⟨⟨Matrix.ext fun k l => h.matrix_eq_lem_1842 (((a.symm h.1).pow k).mul (a.pow l)), fun x z => not_le.1 fun k => z ?_⟩, Matrix.ext fun i j => ?_⟩
  · rw [← y.wittWittMvpolyDef_10 x, h.IsAbsMvpolyPolyEqZeroPred (core_arithmetic_eq_lem_16884 a x) ((core_arithmetic_eq_lem_3192 x x).symm.trans_le k), zero_mulVec]
  · rw [artinGaloisDef_934 (_ * _), artinGaloisDef_934 (_ * -c), ← mulVec_mulVec, dotProduct_mulVec, vecMul_transpose, ← mulVec_mulVec, neg_mulVec, mulVec_neg,
      dotProduct_neg, core_arithmetic_eq_lem_3192, core_arithmetic_eq_lem_3192, e, h.matrix_eq_lem_2824 (core_arithmetic_eq_lem_16884 a _) ((e _).symm ▸ a.mul (core_arithmetic_eq_lem_16884 a _)), mul_neg, neg_mul, trace_neg, mul_assoc]
theorem CombinatoricsGraphNs194.derivDef_8 (e : Commute D c) (t : ∀ k : ℕ, (c ^ k * D).trace = 0) : D = 0 :=
  h.IsAbsMvpolyPolyEqZeroPred (M' := ev (-c) (D *ᵥ Pi.single 0 1)) (by have := core_arithmetic_eq_lem_16884 a (D *ᵥ Pi.single 0 1); rwa [← y.artin_galois_eq_zero_of_matrix_lem_8 e] at this) (by
    rw [ev, Finset.sum_mul, trace_sum, sum_eq_zero fun k _ => by
      rw [← neg_one_smul ℝ c, smul_pow, smul_mul_assoc, smul_mul_assoc, trace_smul, trace_smul, t, smul_zero, smul_zero]])
theorem CombinatoricsGraphNs194.matrix_linear_mem_lem_8 (e : Commute u c) (s : u * u = -1) : MatrixLinearNs1012 G u (-u) ∧ ∃ x : Fin d → ℝ, u = ∑ k, x k • CoreArithmeticNs16 c k := by
  obtain ⟨x, rfl⟩ : ∃ x, u = ev c x := ⟨_, y.artin_galois_eq_zero_of_matrix_lem_8 e⟩
  have o := h.matrix_linear_mem_lem_8 (core_arithmetic_eq_lem_16884 a x) (core_arithmetic_eq_lem_25826 e.neg_right x).symm s
  refine ⟨o ▸ core_arithmetic_eq_lem_16884 a x, x, smul_right_injective _ (two_ne_zero' ℝ) ?_⟩
  show (2 : ℝ) • _ = (2 : ℝ) • _
  rw [two_smul, ← sub_neg_eq_add, ← o, ev, ev, ← sum_sub_distrib, smul_sum]
  refine sum_congr rfl fun k _ => ?_
  unfold CoreArithmeticNs16
  split_ifs with i
  · rw [i.neg_pow]; module
  · rw [(Nat.not_odd_iff_even.1 i).neg_pow]; simp
variable (T1 : 1 ≤ T) (t : -(c * c).trace ≤ T)
include T1 t
omit [NeZero d] y in
theorem mvpoly_poly_tot_deg_le_lem_2 (k : Fin d) : CoreArithmeticNs112 G (c ^ k.1) (T ^ d) :=
  (((h.mvpoly_poly_lin_indep_le_lem a).2.mono h (by rwa [neg_mul, trace_neg])).pow (by linarith) k).mono h (pow_le_pow_right₀ T1 k.2.le)
omit [NeZero d] y in
theorem abs_le_lem_2452 (k : Fin d) : CoreArithmeticNs112 G (CoreArithmeticNs16 c k) (T ^ d) := by
  unfold CoreArithmeticNs16
  split_ifs
  exacts [mvpoly_poly_tot_deg_le_lem_2 h a T1 t k, fun x => by simpa [q] using mul_nonneg (by positivity) (h.polynomial_rings_eq_lem_2 x)]
theorem CombinatoricsGraphNs194.artinGaloisDef_934 {E s : ℝ} (o : CoreArithmeticNs112 G M s) (s0 : 0 ≤ s) (l : G 0 0 ≤ E) (i j : Fin d) : |(G * M) i j| ≤ (1 + s) * (T ^ d * E) := by
  have : ∀ k, G k k ≤ T ^ d * E := fun k => by
    have := mvpoly_poly_tot_deg_le_lem_2 h a T1 t k (Pi.single 0 1)
    rw [y k, q, q, ← LinearRecurrenceNs18.artinGaloisDef_934, ← LinearRecurrenceNs18.artinGaloisDef_934] at this
    exact this.trans (by gcongr)
  nlinarith [h.artinGaloisDef_934 o i j, this i, this j]
theorem CombinatoricsGraphNs194.det_exists_lem_6 (MatrixLinearNs352 : 2 ≤ T) (deriv_coeff_nat_deg_le_lem_2 : d ≤ T) (e : Commute u c) (s : u * u = -1) : ∃ z : Fin d → ℤ,
    MatrixLinearNs1610 (-(LinearRecurrenceNs18.matrix_linear_eq_zero_of_norm_lem_2 c * (∑ k, (z k : ℝ) • CoreArithmeticNs16 c k) * u)) ∧ ∀ i j, |(LinearRecurrenceNs18.matrix_linear_eq_zero_of_norm_lem_2 c * ∑ k, (z k : ℝ) • CoreArithmeticNs16 c k) i j| ≤ (T ^ d) ^ 7 := by
  obtain ⟨h, a⟩ := y.matrix_linear_eq_zero_of_norm_lem_2 h a
  obtain ⟨o, x, hx⟩ := y.matrix_linear_mem_lem_8 h a e s
  have l : T ≤ T ^ d := le_self_pow₀ T1 (NeZero.ne d)
  have b := abs_le_lem_2452 h a T1 t
  have g := fun {M s} o s0 => y.artinGaloisDef_934 (M := M) (s := s) h a T1 t o s0 ((by simp [LinearRecurrenceNs18.matrix_linear_eq_zero_of_norm_lem_2] : _ = (d : ℝ)).trans_le (deriv_coeff_nat_deg_le_lem_2.trans l))
  generalize T ^ d = E at l b g
  generalize LinearRecurrenceNs18.matrix_linear_eq_zero_of_norm_lem_2 c = G at *
  have E2 := MatrixLinearNs352.trans l
  have f : ∑ k, (⌊E ^ 3 * x k⌋ : ℝ) • CoreArithmeticNs16 c k = E ^ 3 • u - ∑ k, Int.fract (E ^ 3 * x k) • CoreArithmeticNs16 c k := by
    rw [hx, smul_sum, ← sum_sub_distrib]
    exact sum_congr rfl fun k _ => by rw [smul_smul, ← sub_smul, Int.self_sub_fract]
  have matrix_linear_le_lem_2338 : ∀ (w : Fin d → ℝ) B, (∀ k, |w k| ≤ B) → |∑ k, Int.fract (E ^ 3 * x k) * w k| ≤ E * B := fun w B k =>
    (abs_sum_le_sum_abs _ _).trans ((sum_le_card_nsmul _ _ B fun i _ => by
      rw [abs_mul, Int.abs_fract]; exact (mul_le_of_le_one_left (abs_nonneg _) (Int.fract_lt_one _).le).trans (k i)).trans (by
        simpa using mul_le_mul_of_nonneg_right (deriv_coeff_nat_deg_le_lem_2.trans l) ((abs_nonneg _).trans (k 0))))
  refine ⟨fun k => ⌊E ^ 3 * x k⌋, ⟨?_, fun v z => ?_⟩, fun i j => ?_⟩
  · have := (MatrixLinearNs1012.core_arithmetic_prop_lem_8 fun k : Fin d => (core_arithmetic_eq_lem_18850 a k).smul (⌊E ^ 3 * x k⌋ : ℝ)).mul o
    rw [transpose_neg, mul_assoc, transpose_mul G, h.1, this, ← (Commute.sum_right _ _ _ fun (k : Fin d) _ => (matrix_eq_lem_1426 e k).smul_right _).eq]
    simp
  · have := matrix_linear_le_lem_2338 (fun k => v ⬝ᵥ (G * (CoreArithmeticNs16 c k * u)) *ᵥ v) ((1 + E) * q G v) fun k => by
      rw [← mulVec_mulVec]
      exact (h.polynomial_rings_eq_lem_24 _ _).trans (by linarith [(b k).mul (MatrixLinearNs1610.prime_spectrum_ideal_norm_ideal_le_lem_2 o s) (by linarith) v])
    have p := h.2 v z
    simp only [f, q, mul_sub, sub_mul, Finset.mul_sum, Finset.sum_mul, mul_smul_comm, smul_mul_assoc, mul_assoc, s, neg_sub, sub_mulVec,
      sum_mulVec, smul_mulVec, dotProduct_sub, dotProduct_sum, dotProduct_smul, smul_eq_mul, mul_neg, mul_one, neg_mulVec,
      dotProduct_neg, smul_neg] at this p ⊢
    nlinarith [(abs_le.1 this).1, mul_pos p (by nlinarith [mul_pos (by linarith : 0 < E) (by nlinarith : 0 < E * E - (1 + E))] :
      0 < E ^ 3 - E * (1 + E))]
  · have := matrix_linear_le_lem_2338 (fun k => (G * CoreArithmeticNs16 c k) i j) _ fun k => g (b k) (by linarith) i j
    have p := g (MatrixLinearNs1610.prime_spectrum_ideal_norm_ideal_le_lem_2 o s) zero_le_one i j
    simp only [f, mul_sub, Finset.mul_sum, mul_smul_comm, Matrix.sub_apply, Matrix.sum_apply, Matrix.smul_apply, smul_eq_mul]
    refine (abs_sub _ _).trans ?_
    rw [abs_mul, abs_of_nonneg (by positivity : 0 ≤ E ^ 3)]
    calc _ ≤ E ^ 3 * ((1 + 1) * (E * E)) + E * ((E * E + E * E) * (E * E)) := by gcongr; exact this.trans (by gcongr <;> nlinarith)
      _ = 2 * 2 * E ^ 5 := by ring
      _ ≤ E * E * E ^ 5 := by gcongr
      _ = _ := by ring
end PureShimura.MatrixLinearNs1676.LinearRecurrenceNs18
