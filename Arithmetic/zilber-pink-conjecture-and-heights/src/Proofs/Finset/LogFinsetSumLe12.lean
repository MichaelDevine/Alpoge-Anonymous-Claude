module

public import Proofs.Measure.MeasureRingHomEventually
public import Proofs.Matrix.MatrixLogEnnreal9
import Proofs.Polynomial.PolyMatrixFinset17
import Proofs.Matrix.MatrixEnnrealEqZero2

@[expose] public section

open scoped BigOperators
noncomputable section
namespace aux_sym_4249
namespace AuxNs2280
open aux_sym_279 aux_sym_10033

theorem aux_le_lem_5963 {n H m : ℕ} (hn : n ≤ 4 * m ^ 2) (hm : 1 ≤ m) (hH : 1 ≤ H) :
    aux_sym_9945 n ≤ 12 * m ^ 2 * Real.log (2 * H * m) := by
  have hm' : (1 : ℝ) ≤ m := by exact_mod_cast hm
  have h1 : Real.log (2 * (4 * m ^ 2 : ℕ)) ≤ Real.log ((2 * m) ^ 3) :=
    Real.log_le_log (by positivity) (by push_cast; nlinarith)
  have h2 : Real.log (2 * m) ≤ Real.log (2 * H * m) :=
    Real.log_le_log (by positivity) (by nlinarith [(by exact_mod_cast hH : (1 : ℝ) ≤ H)])
  rw [Real.log_pow] at h1
  refine (aux_lem_27594 hn).trans ?_
  unfold aux_sym_9945
  push_cast at h1 ⊢
  nlinarith [mul_le_mul_of_nonneg_left h1 (sq_nonneg (m : ℝ)),
    mul_le_mul_of_nonneg_left h2 (sq_nonneg (m : ℝ))]
theorem aux_sym_6339 (p : ℤ × ℤ) : 0 ≤ ht p := by
  exact Real.log_natCast_nonneg _
theorem aux_le_lem_7453 {j R H : ℕ} (hj : j < 2 * R) (hH : 1 ≤ H) (p : ℤ × ℤ) :
    aux_sym_7170 ((j + 1) * (j + 1 + 2 * R - (j + 1) + 1)) (j + 1 + 2 * R) 1 +
        aux_sym_7170 (j + 1 + (j + 1 + 2 * R)) (j + 1 + 2 * R) ((2 * H) ^ (2 * R)) +
        aux_sym_7170 (j + 1 + (j + 1 + 2 * R)) (j + 1) 1 +
        aux_sym_7170 (j + 1) 1 ((max p.1.natAbs p.2.natAbs : ℕ) ^ j) ≤
      104 * (R + 1) ^ 2 * Real.log (2 * H * (R + 1)) + 2 * (R + 1) * ht p := by
  have key := fun n (hn : n ≤ 4 * (R + 1) ^ 2) => aux_le_lem_5963 hn (by omega) hH
  have e1 := key ((j + 1) * (j + 1 + 2 * R - (j + 1) + 1) + (j + 1 + 2 * R))
    (by rw [Nat.add_sub_cancel_left]; nlinarith)
  have e2 := key (j + 1 + (j + 1 + 2 * R) + (j + 1 + 2 * R)) (by nlinarith)
  have aux_sym_7858 := key (j + 1 + (j + 1 + 2 * R) + (j + 1)) (by nlinarith)
  have aux_sym_755 := key (j + 1 + 1) (by nlinarith)
  have h_step_43670 := aux_sym_6339 p
  have h_step_47210 : (1 : ℝ) ≤ H := by exact_mod_cast hH
  have h_step_17229 : 0 ≤ Real.log (2 * H) := Real.log_nonneg (by linarith)
  have aux_sym_2961 : Real.log (2 * H) ≤ Real.log (2 * H * ((R : ℝ) + 1)) :=
    Real.log_le_log (by positivity) (by nlinarith)
  have hc : ((j + 1 + 2 * R : ℕ) : ℝ) * (2 * R) ≤ 8 * ((R : ℝ) + 1) ^ 2 := by
    exact_mod_cast (by nlinarith : (j + 1 + 2 * R) * (2 * R) ≤ 8 * (R + 1) ^ 2)
  have t2 := mul_le_mul hc aux_sym_2961 h_step_17229 (by positivity)
  have aux_sym_8421 := mul_le_mul_of_nonneg_right (by exact_mod_cast (by omega : j ≤ 2 * (R + 1)) :
    (j : ℝ) ≤ 2 * ((R : ℝ) + 1)) h_step_43670
  simp only [aux_sym_7170, Real.log_one, mul_zero, zero_add, Nat.cast_pow, Real.log_pow, Nat.cast_one,
    one_mul]
  unfold ht at h_step_43670 aux_sym_8421 ⊢
  push_cast at e1 e2 aux_sym_7858 aux_sym_755 hc t2 aux_sym_8421 h_step_43670 ⊢
  nlinarith
variable {A : aux_sym_279} (d : AuxNs273 A) {k : ℕ} (E : AuxNs3693 A k)

abbrev aux_sym_22 (P : Nat.Primes) : Type := {E' : AuxStruct29 (A.res P).M k // E.AuxNs3959 P E'}

def aux_sym_363 (C : ℝ) : ℝ := ∑ v, d.D (E.z v) + C * E.aux_sym_5734 ^ 2 * Real.log (2 * E.H * E.aux_sym_5734)

theorem aux_exists_lem_89 {C : ℝ} (hC : d.logFinsetSumDef_20 C) {e : ℕ} (he : e ≤ 2 * E.aux_sym_5734 + 1) (hR : 1 ≤ E.aux_sym_5734) :
    ∃ ε, AuxNs2630 d (E.aux_decl_973 e) (fun P (E' : aux_sym_22 E P) => E'.1.aux_decl_973 e) ε (2 * aux_sym_363 d E C) := by
  obtain ⟨aux_sym_8921, δ, aux_sym_6035, h_step_353, hδ⟩ := hC E e he hR
  refine ⟨δ, aux_lem_26930 E.toAuxStruct29 E.fin e, aux_sym_6035, fun s => ?_, fun P E' => ?_⟩
  · have := h_step_353 s
    rw [Finset.sum_neg_distrib] at aux_sym_8921
    unfold aux_sym_363
    linarith
  · have le := aux_le_lem_9334 E P E'.1 E'.2 e
    simp only [AuxStruct315.aux_decl_247, aux_sym_3844.aux_eq_lem_4150, sup_eq_right.2 le, inf_eq_left.2 le, A.aux_sym_9838]
    linarith [hδ P E'.1 E'.2, aux_sym_6035 P]
theorem aux_ne_zero_lem_7 (K : Type) [Field K] {p : ℤ × ℤ} (hp : IsCoprime p.1 p.2) :
    ((p.1 : K), (p.2 : K)) ≠ 0 := by
  intro h
  simp only [Prod.mk_eq_zero] at h
  obtain ⟨a, b, hab⟩ := hp
  simpa [h] using congrArg (Int.cast : ℤ → K) hab
theorem aux_eq_lem_6193 {P : Nat.Primes} (E' : aux_sym_22 E P) : E'.1.aux_sym_5734 = E.aux_sym_5734 := by
  simp only [aux_sym_10033.AuxStruct29.aux_sym_5734, E'.2.2.2]
def aux_sym_217 (C : ℝ) (p : ℤ × ℤ) : ℝ := (2 * E.aux_sym_5734 + 1) * (2 * aux_sym_363 d E C) +
  (104 * (E.aux_sym_5734 + 1) ^ 2 * Real.log (2 * E.H * (E.aux_sym_5734 + 1)) + 2 * (E.aux_sym_5734 + 1) * ht p)

theorem aux_exists_lem_309 {C : ℝ} (hC : d.logFinsetSumDef_20 C) {p : ℤ × ℤ} (hp : IsCoprime p.1 p.2) {j : ℕ}
    (hj : j < 2 * E.aux_sym_5734) :
    ∃ ε, AuxNs2630 d ((E.aux_sym_228.aux_sym_347 (aux_sym_154 p)).step (E.aux_sym_5734 - j))
      (fun P (E' : aux_sym_22 E P) => (E'.1.aux_sym_228.aux_sym_347 (p.1, p.2)).step (E.aux_sym_5734 - j)) ε (aux_sym_217 d E C p) := by
  have hR : 1 ≤ E.aux_sym_5734 := by omega
  have hH := AuxNs6798.aux_sym_6723 E hR
  have hM : (1 : ℝ) ≤ ((max p.1.natAbs p.2.natAbs : ℕ) : ℝ) ^ j :=
    one_le_pow₀ (Nat.one_le_cast.2 (Nat.pos_of_ne_zero fun h => by
      simp_all [not_isCoprime_zero_zero]))
  obtain ⟨ε, h0⟩ := aux_exists_lem_89 d E hC (e := j + 1) (by omega) hR
  obtain ⟨ε', h2⟩ := ((h0.aux_sym_5050 _).aux_sym_4418 (aux_sym_595 (j + 1) (j + 1 + 2 * E.aux_sym_5734)) le_rfl
    (aux_lem_20370 _ _)).aux_sym_254 (polyMatrixCoeffDef_3 (polyMatrixProdDef E.aux_sym_9587 E.R) (j + 1) (j + 1 + 2 * E.aux_sym_5734))
    (one_le_pow₀ (by norm_cast; omega)) (aux_lem_7593 E _ _)
  have L := aux_le_lem_7453 hj hH p
  rw [show aux_sym_154 p = ((p.1 : ℚ), (p.2 : ℚ)) from rfl,
    aux_lem_28348 E.toAuxStruct29 E.cast (AuxNs2280.aux_ne_zero_lem_7 ℚ hp) hj]
  refine ⟨_, ((h2.aux_sym_4418 (aux_sym_8762 p (j + 1)) hM (aux_lem_29607 p j)).mono ?_).congr fun P E' => ?_⟩
  · simp only [aux_sym_217, Fintype.card_prod, Fintype.card_fin, Fintype.card_unit,
      Nat.add_sub_cancel_left] at L ⊢
    push_cast at L ⊢
    linarith
  · have h_step_10213 := aux_eq_lem_6193 E E'
    have := aux_lem_28348 E'.1 E'.2.1 (AuxNs2280.aux_ne_zero_lem_7 _ hp) (h_step_10213 ▸ hj)
    rw [E'.2.2.2, h_step_10213] at this
    exact this
end AuxNs2280
end aux_sym_4249
