module

public import Proofs.Integration.IntegralZmodPrime3
public import Proofs.Measure.MeasureMatrixDetEqZero8

namespace aux_sym_4249.aux_sym_6157
end aux_sym_4249.aux_sym_6157
open aux_sym_4249.aux_sym_6157

@[expose] public section

noncomputable section
open scoped NNReal
namespace aux_sym_9833
open aux_sym_4249 aux_sym_4249.aux_sym_1256 aux_sym_10020 aux_sym_10033

variable {A : aux_sym_279} {d : AuxNs273 A}


private theorem aux_ne_zero_lem_515 {K : Type} [Field K] (s : OnePoint K) : aux_sym_10033.aux_sym_283 s ≠ 0 := by
  induction s using OnePoint.rec with
  | infty => simp [aux_sym_10033.aux_sym_283]
  | coe a => simp [aux_sym_10033.aux_sym_283]

theorem aux_ne_zero_lem_278 {K : Type} [Field K] {s t : OnePoint K} (h : s ≠ t) :
    (aux_sym_10033.aux_sym_283 s).1 * (aux_sym_10033.aux_sym_283 t).2 - (aux_sym_10033.aux_sym_283 s).2 * (aux_sym_10033.aux_sym_283 t).1 ≠ 0 := by
  induction s using OnePoint.rec with
  | infty =>
    induction t using OnePoint.rec with
    | infty => exact absurd rfl h
    | coe b => simp [aux_sym_10033.aux_sym_283]
  | coe a =>
    induction t using OnePoint.rec with
    | infty => simp [aux_sym_10033.aux_sym_283]
    | coe b =>
      have hab : a ≠ b := fun e => h (by rw [e])
      simpa [aux_sym_10033.aux_sym_283, sub_eq_zero] using hab

theorem aux_lem_31450 {k : ℕ} (E : aux_sym_279.AuxNs3693 A k) (P : Nat.Primes) (nd : Fin k → OnePoint (aux_sym_7243 P))
    (hnd : Function.Injective nd) (aux_sym_10077 : ∀ v, aux_sym_4479 (E.aux_sym_9587 v) (aux_sym_10033.aux_sym_283 (nd v)) = 0) :
    Pairwise fun v w => ¬ ((P : ℕ) : ℤ) ∣ E.aux_sym_9587 v 0 0 * E.aux_sym_9587 w 0 1 - E.aux_sym_9587 v 0 1 * E.aux_sym_9587 w 0 0 := by
  intro v w hvw hdvd
  have hc : ((E.aux_sym_9587 v 0 0 * E.aux_sym_9587 w 0 1 - E.aux_sym_9587 v 0 1 * E.aux_sym_9587 w 0 0 : ℤ) : aux_sym_7243 P) = 0 :=
    (CharP.intCast_eq_zero_iff (aux_sym_7243 P) (P : ℕ) _).mpr hdvd
  push_cast at hc
  have aux_sym_6395 : ((E.aux_sym_9587 v).det : aux_sym_7243 P) = 1 := by rw [E.one v]; simp
  rw [Matrix.det_fin_two] at aux_sym_6395
  push_cast at aux_sym_6395
  have hx := aux_sym_10077 v
  have hy := aux_sym_10077 w
  simp only [aux_sym_4479] at hx hy
  set a0 : aux_sym_7243 P := (E.aux_sym_9587 v 0 0 : aux_sym_7243 P)
  set a1 : aux_sym_7243 P := (E.aux_sym_9587 v 0 1 : aux_sym_7243 P)
  set aux_sym_3389 : aux_sym_7243 P := (E.aux_sym_9587 w 0 0 : aux_sym_7243 P)
  set aux_sym_8407 : aux_sym_7243 P := (E.aux_sym_9587 w 0 1 : aux_sym_7243 P)
  set x := aux_sym_10033.aux_sym_283 (nd v)
  set y := aux_sym_10033.aux_sym_283 (nd w)
  have hb : aux_sym_3389 ≠ 0 ∨ aux_sym_8407 ≠ 0 := by
    by_contra hcon
    push_neg at hcon
    have h_step_54001 : ((E.aux_sym_9587 w).det : aux_sym_7243 P) = 1 := by rw [E.one w]; simp
    rw [Matrix.det_fin_two] at h_step_54001
    push_cast at h_step_54001
    have : (E.aux_sym_9587 w 0 0 : aux_sym_7243 P) = 0 := hcon.1
    have : (E.aux_sym_9587 w 0 1 : aux_sym_7243 P) = 0 := hcon.2
    simp_all
  have hay : a0 * y.1 + a1 * y.2 = 0 := by
    rcases hb with hb | hb
    · have : aux_sym_3389 * (a0 * y.1 + a1 * y.2) = 0 := by linear_combination a0 * hy - y.2 * hc
      exact (mul_eq_zero.mp this).resolve_left hb
    · have : aux_sym_8407 * (a0 * y.1 + a1 * y.2) = 0 := by linear_combination a1 * hy + y.1 * hc
      exact (mul_eq_zero.mp this).resolve_left hb
  have hD := aux_ne_zero_lem_278 (hnd.ne hvw)
  have h0 : a0 * (x.1 * y.2 - x.2 * y.1) = 0 := by linear_combination y.2 * hx - x.2 * hay
  have h1 : a1 * (x.1 * y.2 - x.2 * y.1) = 0 := by linear_combination x.1 * hay - y.1 * hx
  have ha0 : a0 = 0 := (mul_eq_zero.mp h0).resolve_right hD
  have aux_sym_4153 : a1 = 0 := (mul_eq_zero.mp h1).resolve_right hD
  rw [ha0, aux_sym_4153] at aux_sym_6395
  simp at aux_sym_6395

def logSumDef_7 {k : ℕ} (d : AuxNs273 A) (E : aux_sym_279.AuxNs3693 A k) : ℝ :=
  2 * E.aux_sym_5734 * (∑ v, d.D (E.z v) + 2000 * E.aux_sym_5734 ^ 2 * Real.log (2 * E.H * E.aux_sym_5734))

open Classical in
theorem finset_ne_zero_lem_10 (hA : d.aux_decl_646 2000) (ω : AuxNs26) {k : ℕ} (E : aux_sym_279.AuxNs3693 A k) :
    (∀ (P : Nat.Primes) (nd : Fin k → OnePoint (aux_sym_7243 P)), Function.Injective nd →
      (∀ v, aux_sym_4479 (E.aux_sym_9587 v) (aux_sym_10033.aux_sym_283 (nd v)) = 0) → ∀ (z : OnePoint (aux_sym_7243 P) → (A.res P).M.F),
      (∀ v, z (nd v) = A.auxDef_6224 P (E.z v)) → ∀ (s : OnePoint (aux_sym_7243 P)) (p : ℚ × ℚ), p ≠ 0 →
        aux_sym_2804 ((E.h A.mass).aux_sym_347 p) ^ 2 ≤ aux_sym_2804 (aux_sym_10283 (P : ℕ) (Finset.univ.image nd) z s) ^ 2) ∧
    ω.AuxNs6603 (2 * logSumDef_7 d E / ω.Λ) fun P => ∀ nd : Fin k → OnePoint (aux_sym_7243 P), Function.Injective nd →
      (∀ v, aux_sym_4479 (E.aux_sym_9587 v) (aux_sym_10033.aux_sym_283 (nd v)) = 0) → ∀ (z : OnePoint (aux_sym_7243 P) → (A.res P).M.F),
      (∀ v, z (nd v) = A.auxDef_6224 P (E.z v)) → ∀ (s : OnePoint (aux_sym_7243 P)) (p : ℚ × ℚ), p ≠ 0 →
        aux_sym_2804 (aux_sym_10283 (P : ℕ) (Finset.univ.image nd) z s) ^ 2 ≤ aux_sym_2804 ((E.h A.mass).aux_sym_347 p) ^ 2 + 1 := by
  obtain ⟨aux_sym_3986, h_step_10247, hsum, h_step_23599⟩ := hA.goodReduction E
  have key : ∀ (P : Nat.Primes) (nd : Fin k → OnePoint (aux_sym_7243 P)), Function.Injective nd →
      (∀ v, aux_sym_4479 (E.aux_sym_9587 v) (aux_sym_10033.aux_sym_283 (nd v)) = 0) → ∀ (z : OnePoint (aux_sym_7243 P) → (A.res P).M.F),
      (∀ v, z (nd v) = A.auxDef_6224 P (E.z v)) → ∀ (s : OnePoint (aux_sym_7243 P)) (p : ℚ × ℚ), p ≠ 0 →
        aux_sym_2804 (aux_sym_10283 (P : ℕ) (Finset.univ.image nd) z s) ^ 2 = aux_sym_2804 ((E.h A.mass).aux_sym_347 p) ^ 2 + 2 * aux_sym_3986 P := by
    intro P nd hnd aux_sym_10077 z hz s p hp
    obtain ⟨E', h_step_42058⟩ := E.aux_exists_lem_289 P (aux_lem_31450 E P nd hnd aux_sym_10077)
    have h1 : aux_sym_10283 (P : ℕ) (Finset.univ.image nd) z s = E'.aux_sym_228.aux_sym_347 (aux_sym_10033.aux_sym_283 s) := by
      refine aux_eq_lem_16461 (P : ℕ) (Finset.univ.image nd) z s E' nd ?_ ?_ ?_
      · intro v; simp
      · intro v
        have := aux_sym_10077 v
        simp only [aux_sym_4479] at this
        simp only [aux_sym_10033.AuxStruct29.aux_sym_378, h_step_42058.1 v, aux_sym_9362, Matrix.map_apply]
        exact this
      · intro v; rw [h_step_42058.2.1 v, hz v]
    rw [h1]
    exact (h_step_23599 P E' h_step_42058).1 p (aux_sym_10033.aux_sym_283 s) hp (aux_ne_zero_lem_515 s)
  refine ⟨fun P nd hnd aux_sym_10077 z hz s p hp => ?_, ?_⟩
  · rw [key P nd hnd aux_sym_10077 z hz s p hp]
    linarith [h_step_10247 P]
  · unfold AuxNs26.AuxNs6603
    set F := ω.S.filter fun P => ¬ ∀ nd : Fin k → OnePoint (aux_sym_7243 P), Function.Injective nd →
      (∀ v, aux_sym_4479 (E.aux_sym_9587 v) (aux_sym_10033.aux_sym_283 (nd v)) = 0) → ∀ (z : OnePoint (aux_sym_7243 P) → (A.res P).M.F),
      (∀ v, z (nd v) = A.auxDef_6224 P (E.z v)) → ∀ (s : OnePoint (aux_sym_7243 P)) (p : ℚ × ℚ), p ≠ 0 →
        aux_sym_2804 (aux_sym_10283 (P : ℕ) (Finset.univ.image nd) z s) ^ 2 ≤ aux_sym_2804 ((E.h A.mass).aux_sym_347 p) ^ 2 + 1 with hF
    have h_step_34892 : ∀ P ∈ F, 1 < 2 * aux_sym_3986 P := by
      intro P hP
      rw [hF, Finset.mem_filter] at hP
      by_contra hle
      push_neg at hle
      apply hP.2
      intro nd hnd aux_sym_10077 z hz s p hp
      rw [key P nd hnd aux_sym_10077 z hz s p hp]
      linarith
    have hΛ := ω.fld_258
    calc ∑ P ∈ F, ω.w P ≤ ∑ P ∈ F, 2 * aux_sym_3986 P * Real.log P / ω.Λ := by
          apply Finset.sum_le_sum
          intro P hP
          have hS : P ∈ ω.S := (Finset.mem_filter.mp (hF ▸ hP)).1
          have hl : 0 ≤ Real.log P := Real.log_nonneg (by exact_mod_cast P.2.one_lt.le)
          calc ω.w P ≤ Real.log P / ω.Λ := ω.aux_sym_8096 P hS
            _ ≤ 2 * aux_sym_3986 P * Real.log P / ω.Λ := by
              apply div_le_div_of_nonneg_right _ hΛ.le
              nlinarith [h_step_34892 P hP]
      _ = 2 * (∑ P ∈ F, aux_sym_3986 P * Real.log P) / ω.Λ := by
          rw [Finset.mul_sum, Finset.sum_div]
          apply Finset.sum_congr rfl; intro P _; ring
      _ ≤ 2 * logSumDef_7 d E / ω.Λ := by
          apply div_le_div_of_nonneg_right _ hΛ.le
          have := hsum F
          unfold logSumDef_7
          linarith


end aux_sym_9833
