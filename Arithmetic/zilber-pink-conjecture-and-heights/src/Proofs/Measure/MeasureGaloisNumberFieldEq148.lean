module
public import Proofs.Measure.MeasureGaloisNumberField375
public import Proofs.Measure.MeasureZmodNnrealEq11
public import Proofs.Measure.MeasureIntegrableIntegralEq77
public import Proofs.Measure.MeasureDistExpLe5
public import Proofs.Measure.MeasureZmodDistLe72
import Proofs.Prime.PrimeLogNnrealEq2
import Proofs.Measure.MeasureIntegrableGalois3
import Proofs.Ideal.IdealRingHomNnrealEq
import Proofs.Measure.MeasureMatrixDet34
import Proofs.Metric.DistNnrealEq8
import Proofs.Measure.MeasureZmodFilterLe30
import Proofs.Measure.MeasureMatrixEventuallyMem2
import Proofs.Measure.MeasurableMeasureIntegrableEq50

namespace aux_sym_4249.aux_sym_6157
end aux_sym_4249.aux_sym_6157
open aux_sym_4249.aux_sym_6157

@[expose] public section

open MeasureTheory
open scoped NNReal BigOperators NumberField
noncomputable section
namespace aux_sym_9833.Field.AuxNs305
open aux_sym_4249 aux_sym_4249.aux_sym_1256 aux_sym_10020 aux_sym_9833.Field

variable {L : Type} [Field L] [NumberField L] [IsGalois ℚ L]
variable {σ : Type} [Fintype σ] [DecidableEq σ]

private theorem aux_eq_lem_6042 (w : AuxNs1686 L) {P : Nat.Primes} (hP : P ∈ w.aux_sym_5458) (y : w.W.M.F) :
    w.aux_sym_27 P y = (w.res (w.auxDef_7721 P hP)).auxDef_6224 y := by
  unfold AuxNs1686.aux_sym_27
  rw [dif_pos hP]
  rfl

private theorem eq_of_nnreal_lem_10 (w : AuxNs1686 L) {P : Nat.Primes} (hP : P ∈ w.aux_sym_5458) (A : ℝ≥0) (y : w.W.M.F) :
    w.aux_sym_27 P (y.aux_decl_133 A) = (w.aux_sym_27 P y).aux_decl_133 A := by
  rw [aux_eq_lem_6042 w hP, aux_eq_lem_6042 w hP]
  exact aux_sym_5890.eq_of_nnreal_lem_417 _ A y

private theorem aux_eq_lem_9249 (w : AuxNs1686 L) {P : Nat.Primes} (hP : P ∈ w.aux_sym_5458) (y : w.W.M.F) :
    w.aux_sym_27 P y.aux_sym_2728 = (w.aux_sym_27 P y).aux_sym_2728 := by
  rw [aux_eq_lem_6042 w hP, aux_eq_lem_6042 w hP]
  exact aux_sym_5890.aux_eq_lem_12875 _ y

private theorem aux_eq_lem_5906 (w : AuxNs1686 L) {P : Nat.Primes} (hP : P ∈ w.aux_sym_5458) (y : w.W.M.F) :
    (w.aux_sym_27 P y).aux_sym_181 = y.aux_sym_181 ∧ aux_sym_2804 (w.aux_sym_27 P y) = aux_sym_2804 y := by
  rw [aux_eq_lem_6042 w hP]
  exact AuxStruct6.aux_eq_lem_3563 w.toAuxStruct6 (w.auxDef_7721 P hP) y

theorem le_of_zmod_lem_29 (w : AuxNs1686 L) {P : Nat.Primes} {n : ℕ} {τ₁ τ₂ : ℝ} {E E' : σ → aux_sym_1797 → ZMod ((P : ℕ) ^ n)}
    {V : σ → aux_sym_1797 → 𝓞 L} (hE : w.AuxNs1163 P n τ₁ E V) (h_step_42058 : w.AuxNs1163 P n τ₂ E' V) (α : σ) :
    aux_sym_297 (fun o => E α o ≠ E' α o) ≤ τ₁ + τ₂ := by
  have h := AuxNs1721.aux_le_lem_3054 (hE.2 α) (h_step_42058.2 α)
  refine le_trans (AuxNs1721.aux_le_lem_3747 fun o ho => ?_) h
  by_contra hc
  push_neg at hc
  exact ho (hc.1.trans hc.2.symm)

theorem AuxNs1686.log_sqrt_of_zmod_lem_3 (w : AuxNs1686 L) {ω : AuxNs26} {S G : ℝ} (hreg : w.AuxNs6363 ω S G) {n : ℕ}
    {a : Nat.Primes → σ → ℕ → ℝ → ℝ≥0} {V : σ → aux_sym_1797 → 𝓞 L} (ht : w.AuxNs5212 ω S n a V) {y : w.W.M.F} {R B : ℝ}
    (hy : w.IsRat y R B) {ν : ℝ} (hν : 1 ≤ ν) (h_step_27843 : ν ≤ S ^ 2)
    (h_step_14260 : ∀ P ∈ ω.S, ∀ E : σ → aux_sym_1797 → ZMod ((P : ℕ) ^ n), (AuxNs2909 fun o α => E α o) →
      aux_sym_2804 (w.aux_sym_345.aux_decl_413 P n (a P) E) ≤ ν)
    (E : (P : Nat.Primes) → σ → aux_sym_1797 → ZMod ((P : ℕ) ^ n)) (hE : ∀ P ∈ ω.S, w.AuxNs1163 P n (4 * aux_sym_358 S) (E P) V)
    {g : Nat.Primes → ℝ} (hg : ∀ P, 0 ≤ g P) {e : ℝ} (he : e ≤ S + 1) (aux_sym_1561 : ∑ P ∈ ω.S, ω.w P * g P ≤ e)
    (h_step_18966 : ω.AuxNs6603 (S⁻¹ ^ 9) fun P => dist (w.aux_sym_27 P y) (w.aux_sym_345.aux_decl_413 P n (a P) (E P)) ≤ g P + S⁻¹ ^ 2) :
    w.AuxNs524 ω S n a V (20 * ν * Real.sqrt (1 + Real.log (ν * S)) + (e * (1 + 1 / S) + 1 / S)) B (e + 1 / S) := by
  classical
  obtain ⟨⟨hS, -, -, -⟩, hIn, -⟩ := hreg
  have hS0 : 0 < S := by linarith
  obtain ⟨-, hcard, htP⟩ := ht
  have h7 : ∀ P ∈ ω.S, 7 ≤ (P : ℕ) := ω.aux_sym_9979
  have h_step_37854 : 0 ≤ 20 * ν * Real.sqrt (1 + Real.log (ν * S)) := by positivity
  have h_step_590 : 20 * ν * Real.sqrt (1 + Real.log (ν * S)) ≤ S ^ 3 - 2 * S ^ 2 := log_sqrt_le_lem_72 hS hν h_step_27843
  have htail : ∀ P ∈ ω.S, ∀ E' : σ → aux_sym_1797 → ZMod ((P : ℕ) ^ n), (AuxNs2909 fun o α => E' α o) →
      dist (w.aux_sym_345.aux_decl_413 P n (a P) E') ((w.aux_sym_345.aux_decl_413 P n (a P) E').aux_decl_133 (20 * ν * Real.sqrt (1 + Real.log (ν * S))).toNNReal) ≤
        1 / (3 * S) := fun P hP E' h_step_42058 =>
    dist_log_le_lem (fun k => w.aux_sym_345.integrable_integral_le_of_zmod_lem P (h7 P hP) (htP P hP).1 h_step_42058 k) hS hν h_step_27843 (h_step_14260 P hP E' h_step_42058)
  generalize h_step_53407 : 20 * ν * Real.sqrt (1 + Real.log (ν * S)) = A at h_step_37854 h_step_590 htail ⊢
  have ha0 : ((A.toNNReal : ℝ≥0) : ℝ) = A := Real.coe_toNNReal _ h_step_37854
  have he0 : 0 ≤ e := le_trans (Finset.sum_nonneg fun P _ => mul_nonneg (ω.nonneg P) (hg P)) aux_sym_1561
  have h_step_51323 : 0 < S⁻¹ := inv_pos.2 hS0
  have h_step_32981 : S⁻¹ ≤ 1 / 100 := by
    rw [inv_eq_one_div]; exact one_div_le_one_div_of_le (by norm_num) hS
  have hsS : S⁻¹ * S = 1 := inv_mul_cancel₀ hS0.ne'
  have h_step_46688 : 1 / S = S⁻¹ := one_div S
  have h_step_45310 : 1 / (3 * S) = S⁻¹ / 3 := by rw [one_div, mul_inv]; ring
  have h_step_47938 : ∀ P ∈ ω.S, ∀ E' : σ → aux_sym_1797 → ZMod ((P : ℕ) ^ n), (AuxNs2909 fun o α => E' α o) →
      (w.aux_sym_345.aux_decl_413 P n (a P) E').aux_sym_181 = 0 := fun P hP E' h_step_42058 => w.aux_sym_345.eq_zero_of_zmod_nnreal_lem_6 P (h7 P hP) (htP P hP).1 h_step_42058
  have h_step_23054 : ∀ P ∈ ω.S, ∀ E' : σ → aux_sym_1797 → ZMod ((P : ℕ) ^ n), (AuxNs2909 fun o α => E' α o) →
      dist ((w.aux_sym_27 P y).aux_decl_133 A.toNNReal) (w.aux_sym_345.aux_decl_413 P n (a P) E') ≤
        dist (w.aux_sym_27 P y) (w.aux_sym_345.aux_decl_413 P n (a P) E') + 1 / (3 * S) := by
    intro P hP E' h_step_42058
    have h1 : dist ((w.aux_sym_27 P y).aux_decl_133 A.toNNReal) ((w.aux_sym_345.aux_decl_413 P n (a P) E').aux_decl_133 A.toNNReal) ≤
        dist (w.aux_sym_27 P y) (w.aux_sym_345.aux_decl_413 P n (a P) E') := by
      simpa using (aux_sym_6440.of_nnreal_lem_366 A.toNNReal).dist_le_mul (w.aux_sym_27 P y) (w.aux_sym_345.aux_decl_413 P n (a P) E')
    have h2 := htail P hP E' h_step_42058
    rw [dist_comm] at h2
    exact (dist_triangle _ ((w.aux_sym_345.aux_decl_413 P n (a P) E').aux_decl_133 A.toNNReal) _).trans (add_le_add h1 h2)
  have aux_sym_3111 : S⁻¹ ^ 9 ≤ S⁻¹ / 2 := by
    have h_step_21241 : S⁻¹ ^ 8 ≤ 1 / 2 :=
      le_trans (pow_le_of_le_one h_step_51323.le (by linarith) (by norm_num)) (by linarith)
    calc S⁻¹ ^ 9 = S⁻¹ ^ 8 * S⁻¹ := pow_succ _ _
      _ ≤ 1 / 2 * S⁻¹ := by gcongr
      _ = S⁻¹ / 2 := by ring
  have hε : S⁻¹ ^ 9 < 1 := by linarith
  obtain ⟨P0, hP0, h_step_17208, hg0⟩ := AuxNs26.AuxNs6603.le_of_sum_lem_14 ω h_step_18966 hε g hg aux_sym_1561
  have h_step_12876 : g P0 ≤ e * (1 + 1 / S) := by
    refine hg0.trans ?_
    rw [div_le_iff₀ (by linarith), h_step_46688]
    have aux_sym_5336 : e * S⁻¹ ^ 9 ≤ e * (S⁻¹ / 2) := mul_le_mul_of_nonneg_left aux_sym_3111 he0
    have aux_sym_5555 : e * S⁻¹ * S⁻¹ ^ 9 ≤ e * S⁻¹ * (1 / 2) :=
      mul_le_mul_of_nonneg_left (by linarith) (mul_nonneg he0 h_step_51323.le)
    have : e * (1 + S⁻¹) * (1 - S⁻¹ ^ 9) = e + e * S⁻¹ - e * S⁻¹ ^ 9 - e * S⁻¹ * S⁻¹ ^ 9 := by ring
    rw [this]; linarith
  have h_step_9932 : |(y.aux_decl_133 A.toNNReal).aux_sym_181| ≤ e * (1 + 1 / S) + 1 / S := by
    have h_step_9832 : AuxNs2909 fun o α => E P0 α o := (hE P0 hP0).1
    have h1 := (aux_sym_4249.aux_sym_1256.dist_le_lem_184 (AuxNs57.aux_sym_1852 _) ((w.aux_sym_27 P0 y).aux_decl_133 A.toNNReal)
      (h_step_47938 P0 hP0 (E P0) h_step_9832)).2
    have hm : ((w.aux_sym_27 P0 y).aux_decl_133 A.toNNReal).aux_sym_181 = (y.aux_decl_133 A.toNNReal).aux_sym_181 := by
      rw [← eq_of_nnreal_lem_10 w (hIn hP0), (aux_eq_lem_5906 w (hIn hP0) _).1]
    rw [hm] at h1
    have h2 := h_step_23054 P0 hP0 (E P0) h_step_9832
    have aux_sym_4074 : S⁻¹ ^ 2 + 1 / (3 * S) ≤ 1 / S := by rw [h_step_45310, h_step_46688]; nlinarith
    linarith [h_step_17208]
  have hyr : w.IsRat (y.aux_decl_133 A.toNNReal).aux_sym_2728 (A + (e * (1 + 1 / S) + 1 / S)) B := by
    refine (hy.aux_decl_133 A.toNNReal).mono ?_ le_rfl
    rw [ha0]; linarith [h_step_9932]
  have h_step_44942 : A + (e * (1 + 1 / S) + 1 / S) ≤ S ^ 3 := by
    have h1 : e * (1 + 1 / S) ≤ (S + 1) * (1 + 1 / 100) :=
      mul_le_mul he (by rw [h_step_46688]; linarith) (by positivity) (by linarith)
    have h2 : 1 / S ≤ 1 / 100 := by rw [h_step_46688]; exact h_step_32981
    nlinarith
  set Q : Nat.Primes → Prop := fun P => dist (w.aux_sym_27 P y) (w.aux_sym_345.aux_decl_413 P n (a P) (E P)) ≤ g P + S⁻¹ ^ 2 with h_step_49587
  set c0 : ℝ := S⁻¹ ^ 2 + S⁻¹ ^ 4 + 1 / (3 * S) with hc0
  have h_step_34625 : 0 ≤ c0 := by positivity
  have h_step_51283 : 0 ≤ A + (e * (1 + 1 / S) + 1 / S) + ν := by positivity
  refine ⟨(y.aux_decl_133 A.toNNReal).aux_sym_2728, fun P => g P + c0 + (if ¬ Q P then A + (e * (1 + 1 / S) + 1 / S) + ν else 0),
    hyr, ?_, ?_, ?_⟩
  · intro P
    dsimp only
    split_ifs <;> linarith [hg P]
  · dsimp only
    have hw : ∀ P, ω.w P * (g P + c0 + (if ¬ Q P then A + (e * (1 + 1 / S) + 1 / S) + ν else 0)) =
        ω.w P * g P + ω.w P * c0 + (if ¬ Q P then ω.w P * (A + (e * (1 + 1 / S) + 1 / S) + ν) else 0) := by
      intro P; split_ifs <;> ring
    rw [Finset.sum_congr rfl (fun P _ => hw P), Finset.sum_add_distrib, Finset.sum_add_distrib, ← Finset.sum_mul,
      ω.aux_sym_7409, ← Finset.sum_filter, ← Finset.sum_mul]
    have h_step_21078 : ∑ P ∈ ω.S.filter (fun P => ¬ Q P), ω.w P ≤ S⁻¹ ^ 9 := by
      have h := h_step_18966
      unfold AuxNs26.AuxNs6603 at h
      convert h using 3
    have h_step_30082 : 0 ≤ ∑ P ∈ ω.S.filter (fun P => ¬ Q P), ω.w P := Finset.sum_nonneg fun P _ => ω.nonneg P
    have hb : (∑ P ∈ ω.S.filter (fun P => ¬ Q P), ω.w P) * (A + (e * (1 + 1 / S) + 1 / S) + ν) ≤
        S⁻¹ ^ 9 * (2 * S ^ 3) := by
      have : A + (e * (1 + 1 / S) + 1 / S) + ν ≤ 2 * S ^ 3 := by nlinarith
      exact mul_le_mul h_step_21078 this h_step_51283 (by positivity)
    have aux_sym_10106 : S⁻¹ ^ 9 * (2 * S ^ 3) = 2 * S⁻¹ ^ 6 := by
      rw [show S⁻¹ ^ 9 * (2 * S ^ 3) = 2 * S⁻¹ ^ 6 * (S⁻¹ * S) ^ 3 by ring, hsS]; ring
    have hfin : c0 + 2 * S⁻¹ ^ 6 ≤ 1 / S := by
      rw [hc0, h_step_45310, h_step_46688]
      have aux_sym_1492 : S⁻¹ ^ 2 ≤ S⁻¹ / 100 := by nlinarith
      have aux_sym_9620 : S⁻¹ ^ 4 ≤ S⁻¹ / 100 := by
        have : S⁻¹ ^ 4 ≤ S⁻¹ ^ 2 := pow_le_pow_of_le_one h_step_51323.le (by linarith) (by norm_num)
        linarith
      have aux_sym_3922 : S⁻¹ ^ 6 ≤ S⁻¹ / 100 := by
        have : S⁻¹ ^ 6 ≤ S⁻¹ ^ 2 := pow_le_pow_of_le_one h_step_51323.le (by linarith) (by norm_num)
        linarith
      linarith
    linarith
  · intro P hP E' h_step_42058
    dsimp only
    have h_step_23599 : w.aux_sym_27 P (y.aux_decl_133 A.toNNReal).aux_sym_2728 = ((w.aux_sym_27 P y).aux_decl_133 A.toNNReal).aux_sym_2728 := by
      rw [aux_eq_lem_9249 w (hIn hP), eq_of_nnreal_lem_10 w (hIn hP)]
    rw [h_step_23599]
    have h_step_44198 : AuxNs2909 fun o α => E' α o := h_step_42058.1
    by_cases hq : Q P
    · have h1 := (aux_sym_4249.aux_sym_1256.dist_le_lem_184 (AuxNs57.aux_sym_1852 _) ((w.aux_sym_27 P y).aux_decl_133 A.toNNReal)
        (h_step_47938 P hP E' h_step_44198)).1
      have h2 := h_step_23054 P hP E' h_step_44198
      have h_step_31128 : 0 ≤ 5 * aux_sym_358 S := by unfold aux_sym_358; positivity
      have hτ1 : 5 * aux_sym_358 S ≤ 1 := by
        unfold aux_sym_358
        have : S⁻¹ ^ 20 ≤ S⁻¹ := pow_le_of_le_one h_step_51323.le (by linarith) (by norm_num)
        linarith
      have hd := w.aux_sym_345.dist_log_le_of_zmod_lem P (htP P hP).1 (ϱ := S) (fun α m μ => (htP P hP).2.1 α m μ) (hE P hP).1 h_step_44198
        h_step_31128 hτ1 (fun α => by have := aux_sym_9833.Field.AuxNs305.le_of_zmod_lem_29 w (hE P hP) h_step_42058 α; linarith)
      have h_step_46413 : 0 ≤ (n : ℝ) * Real.log P := mul_nonneg (Nat.cast_nonneg _)
        (Real.log_nonneg (by exact_mod_cast (P.2.one_lt.le)))
      have hk := aux_le_lem_2922 hS h_step_31128 le_rfl h_step_46413 (htP P hP).2.2.1
      have hκ : 0 ≤ aux_sym_406 (5 * aux_sym_358 S) (n * Real.log P) := Real.sqrt_nonneg _
      have h3 : dist (w.aux_sym_345.aux_decl_413 P n (a P) (E P)) (w.aux_sym_345.aux_decl_413 P n (a P) E') ≤ S⁻¹ ^ 4 := by
        calc dist (w.aux_sym_345.aux_decl_413 P n (a P) (E P)) (w.aux_sym_345.aux_decl_413 P n (a P) E')
            ≤ 4 * S * Fintype.card σ * aux_sym_406 (5 * aux_sym_358 S) (n * Real.log P) := hd
          _ ≤ 4 * S * S * aux_sym_406 (5 * aux_sym_358 S) (n * Real.log P) := by gcongr
          _ ≤ S⁻¹ ^ 4 := hk
      have hq' : dist (w.aux_sym_27 P y) (w.aux_sym_345.aux_decl_413 P n (a P) (E P)) ≤ g P + S⁻¹ ^ 2 := hq
      have h4 : dist (w.aux_sym_27 P y) (w.aux_sym_345.aux_decl_413 P n (a P) E') ≤ g P + S⁻¹ ^ 2 + S⁻¹ ^ 4 :=
        (dist_triangle _ (w.aux_sym_345.aux_decl_413 P n (a P) (E P)) _).trans (add_le_add hq' h3)
      simp only [hq, not_true_eq_false, if_false, add_zero]
      rw [hc0]
      linarith
    · have hn1 : aux_sym_2804 (((w.aux_sym_27 P y).aux_decl_133 A.toNNReal).aux_sym_2728) ≤ A + (e * (1 + 1 / S) + 1 / S) := by
        rw [← h_step_23599, (aux_eq_lem_5906 w (hIn hP) _).2]
        exact (hyr.range.aux_sym_9458 w.W.mass).1
      have hn2 := h_step_14260 P hP E' h_step_44198
      have h5 := dist_le_lem_201 (((w.aux_sym_27 P y).aux_decl_133 A.toNNReal).aux_sym_2728) (w.aux_sym_345.aux_decl_413 P n (a P) E')
      have aux_sym_10106 : dist (((w.aux_sym_27 P y).aux_decl_133 A.toNNReal).aux_sym_2728) (w.aux_sym_345.aux_decl_413 P n (a P) E') ≤
          A + (e * (1 + 1 / S) + 1 / S) + ν := h5.trans (add_le_add hn1 hn2)
      simp only [hq, not_false_eq_true, if_true]
      linarith [hg P]

end aux_sym_9833.Field.AuxNs305
