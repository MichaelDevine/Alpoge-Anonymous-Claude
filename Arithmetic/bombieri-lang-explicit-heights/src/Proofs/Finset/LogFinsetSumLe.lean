module

public import Proofs.Measure.MeasureEventuallyFilter10
public import Proofs.Matrix.MatrixLogEnnreal2
import Proofs.Polynomial.PolyMatrixSubmodule4
import Proofs.Matrix.MatrixEnnrealEqZero

@[expose] public section

open scoped BigOperators
noncomputable section
namespace aux_sym_4249
namespace AuxNs2280
open aux_sym_279 aux_sym_10033

theorem aux_le_lem_5963 {n H m : ℕ} (hn : n ≤ 4 * m ^ 2) (hm : 1 ≤ m) (hH : 1 ≤ H) :
    aux_sym_9945 n ≤ 12 * m ^ 2 * Real.log (2 * H * m) := by
  have hm' : (1 : ℝ) ≤ m := Nat.one_le_cast.2 hm
  have h_step_47210 : (1 : ℝ) ≤ H := Nat.one_le_cast.2 hH
  have aux_sym_7269 : (2 * m : ℝ) ≤ 2 * H * m := by nlinarith
  have log : Real.log (2 * (4 * m ^ 2 : ℕ)) ≤ 3 * Real.log (2 * H * m) := by
    rw [show (3 : ℝ) = (3 : ℕ) by norm_num, ← Real.log_pow]
    refine Real.log_le_log (by positivity) (le_trans ?_ (pow_le_pow_left₀ (by positivity) aux_sym_7269 3))
    rw [mul_pow]
    push_cast
    linarith [pow_le_pow_right₀ hm' (show 2 ≤ 3 by norm_num)]
  refine (aux_lem_27594 hn).trans ((mul_le_mul_of_nonneg_left log (Nat.cast_nonneg _)).trans_eq ?_)
  push_cast
  ring

theorem aux_sym_6339 (p : ℤ × ℤ) : 0 ≤ ht p := Real.log_natCast_nonneg _

theorem aux_le_lem_7453 {j R H : ℕ} (hj : j < 2 * R) (hH : 1 ≤ H) (p : ℤ × ℤ) :
    aux_sym_7170 ((j + 1) * (j + 1 + 2 * R - (j + 1) + 1)) (j + 1 + 2 * R) 1 +
        aux_sym_7170 (j + 1 + (j + 1 + 2 * R)) (j + 1 + 2 * R) ((2 * H) ^ (2 * R)) +
        aux_sym_7170 (j + 1 + (j + 1 + 2 * R)) (j + 1) 1 + aux_sym_7170 (j + 1) 1 ((max p.1.natAbs p.2.natAbs : ℕ) ^ j) ≤
      104 * (R + 1) ^ 2 * Real.log (2 * H * (R + 1)) + 2 * (R + 1) * ht p := by
  have h_step_47210 : (1 : ℝ) ≤ H := Nat.one_le_cast.2 hH
  have hR : (0 : ℝ) ≤ R := Nat.cast_nonneg R
  have hj' : (j : ℝ) + 1 ≤ 2 * R := by exact_mod_cast hj
  have aux_sym_2476 : ∀ n ≤ 4 * (R + 1) ^ 2, aux_sym_9945 n ≤ 12 * (R + 1) ^ 2 * Real.log (2 * H * (R + 1)) := fun n hn => by
    exact_mod_cast aux_le_lem_5963 hn (Nat.le_add_left 1 R) hH
  have sq : ∀ n : ℕ, n ≤ 10 * R → n ≤ 4 * (R + 1) ^ 2 := fun n hn => by nlinarith
  have m₁ := aux_sym_2476 ((j + 1) * (j + 1 + 2 * R - (j + 1) + 1) + (j + 1 + 2 * R)) (by
    rw [Nat.add_sub_cancel_left]
    nlinarith)
  have m₂ := aux_sym_2476 _ (sq (j + 1 + (j + 1 + 2 * R) + (j + 1 + 2 * R)) (by omega))
  have m₃ := aux_sym_2476 _ (sq (j + 1 + (j + 1 + 2 * R) + (j + 1)) (by omega))
  have m₄ := aux_sym_2476 _ (sq (j + 1 + 1) (by omega))
  have aux_sym_6066 : (j + 1 + 2 * R) * (2 * R) * Real.log (2 * H) ≤ 8 * (R + 1) ^ 2 * Real.log (2 * H * (R + 1)) :=
    mul_le_mul (by nlinarith) (Real.log_le_log (by positivity) (by nlinarith)) (Real.log_nonneg (by linarith))
      (by positivity)
  have ev : j * ht p ≤ 2 * (R + 1) * ht p := mul_le_mul_of_nonneg_right (by linarith) (aux_sym_6339 p)
  simp only [aux_sym_7170, Real.log_one, Real.log_pow, ← ht.eq_1]
  push_cast
  linarith

variable {A : aux_sym_279} (d : AuxNs273 A) {k : ℕ} (E : AuxNs3693 A k)

abbrev aux_sym_22 (P : Nat.Primes) : Type := {E' : AuxStruct29 (A.res P).M k // E.AuxNs3959 P E'}

def aux_sym_363 (C : ℝ) : ℝ := ∑ v, d.D (E.z v) + C * E.aux_sym_5734 ^ 2 * Real.log (2 * E.H * E.aux_sym_5734)

theorem aux_exists_lem_89 {C : ℝ} (hC : d.logFinsetSumDef_20 C) {e : ℕ} (he : e ≤ 2 * E.aux_sym_5734 + 1) (hR : 1 ≤ E.aux_sym_5734) :
    ∃ ε, AuxNs2630 d (E.aux_decl_973 e) (fun P (E' : aux_sym_22 E P) => E'.1.aux_decl_973 e) ε (2 * aux_sym_363 d E C) := by
  obtain ⟨deg, δ, nonneg, sum, aux_sym_3679⟩ := hC E e he hR
  rw [Finset.sum_neg_distrib] at deg
  refine ⟨δ, aux_lem_26930 E.toAuxStruct29 E.fin e, nonneg, fun s => ?_, fun P E' => ?_⟩
  · rw [aux_sym_363]
    linarith [sum s]
  · rw [AuxStruct315.aux_eq_lem_10867, aux_sym_3844.aux_eq_lem_3923 (aux_le_lem_9334 E P E'.1 E'.2 e), A.aux_sym_9838]
    linarith [aux_sym_3679 P E'.1 E'.2, nonneg P]

theorem aux_ne_zero_lem_7 (K : Type) [Field K] {p : ℤ × ℤ} (hp : IsCoprime p.1 p.2) : ((p.1 : K), (p.2 : K)) ≠ 0 :=
  fun h => (hp.map (Int.castRingHom K)).ne_zero_or_ne_zero.elim (· (congrArg Prod.fst h)) (· (congrArg Prod.snd h))

theorem aux_eq_lem_6193 {P : Nat.Primes} (E' : aux_sym_22 E P) : E'.1.aux_sym_5734 = E.aux_sym_5734 := by rw [AuxStruct29.aux_sym_5734, E'.2.2.2, AuxStruct29.aux_sym_5734]

def aux_sym_217 (C : ℝ) (p : ℤ × ℤ) : ℝ := (2 * E.aux_sym_5734 + 1) * (2 * aux_sym_363 d E C) +
  (104 * (E.aux_sym_5734 + 1) ^ 2 * Real.log (2 * E.H * (E.aux_sym_5734 + 1)) + 2 * (E.aux_sym_5734 + 1) * ht p)

theorem aux_exists_lem_309 {C : ℝ} (hC : d.logFinsetSumDef_20 C) {p : ℤ × ℤ} (hp : IsCoprime p.1 p.2) {j : ℕ} (hj : j < 2 * E.aux_sym_5734) :
    ∃ ε, AuxNs2630 d ((E.aux_sym_228.aux_sym_347 (aux_sym_154 p)).step (E.aux_sym_5734 - j))
      (fun P (E' : aux_sym_22 E P) => (E'.1.aux_sym_228.aux_sym_347 (p.1, p.2)).step (E.aux_sym_5734 - j)) ε (aux_sym_217 d E C p) := by
  have hR : 1 ≤ E.aux_sym_5734 := by omega
  have hH := AuxNs6798.aux_sym_6723 E hR
  have size : (1 : ℝ) ≤ (2 * E.H) ^ (2 * E.aux_sym_5734) := one_le_pow₀ (by linarith [(Nat.one_le_cast (α := ℝ)).2 hH])
  have height : (1 : ℝ) ≤ (max p.1.natAbs p.2.natAbs : ℕ) ^ j := one_le_pow₀ (Nat.one_le_cast.2 (by
    rcases hp.ne_zero_or_ne_zero with h | h
    exacts [le_max_of_le_left (Int.natAbs_pos.2 h), le_max_of_le_right (Int.natAbs_pos.2 h)]))
  obtain ⟨_, start⟩ := aux_exists_lem_89 d E hC (e := j + 1) (by omega) hR
  obtain ⟨_, middle⟩ := ((start.aux_sym_5050 _).aux_sym_4418 _ le_rfl (aux_lem_20370 (j + 1) (j + 1 + 2 * E.aux_sym_5734))).aux_sym_254 _ size
    (aux_lem_7593 E (j + 1) _)
  have aux_sym_3494 := middle.aux_sym_4418 _ height (aux_lem_29607 p j)
  rw [aux_sym_154, aux_lem_28348 E.toAuxStruct29 E.cast (aux_ne_zero_lem_7 ℚ hp) hj]
  refine ⟨_, (aux_sym_3494.congr fun P E' => ?_).mono ?_⟩
  · have step := aux_lem_28348 E'.1 E'.2.1 (aux_ne_zero_lem_7 _ hp) (j := j) (by rwa [aux_eq_lem_6193])
    rwa [E'.2.2.2, aux_eq_lem_6193] at step
  simp only [Fintype.card_prod, Fintype.card_fin, Fintype.card_unit]
  have count : ((j + 1 + 2 * E.aux_sym_5734 - (j + 1) + 1 : ℕ) : ℝ) = 2 * E.aux_sym_5734 + 1 := by
    rw [Nat.add_sub_cancel_left]
    push_cast
    rfl
  rw [aux_sym_217, count]
  linarith [aux_le_lem_7453 hj hH p]

end AuxNs2280
end aux_sym_4249
