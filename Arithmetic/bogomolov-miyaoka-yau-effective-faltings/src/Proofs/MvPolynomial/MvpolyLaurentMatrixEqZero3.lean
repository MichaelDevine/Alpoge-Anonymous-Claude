import Proofs.General.AuxDefs43

noncomputable section

open scoped LaurentSeries

namespace aux_sym_5167.aux_sym_7962.AuxNs3968.AuxNs204

open aux_sym_5167.aux_sym_7962.AuxNs3968

variable {R : Type} [CommRing R]

private theorem coeff_eq_zero_of_laurent_lem_5 {u v : R⸨X⸩} {p q : ℤ} (hu : ∀ m < p, u.coeff m = 0)
    (aux_sym_6589 : ∀ m < q, v.coeff m = 0) :
    (∀ m < p + q, (u * v).coeff m = 0) ∧ (u * v).coeff (p + q) = u.coeff p * v.coeff q := by
  have hle : ∀ {m : ℤ} {aux_sym_9412 : ℤ × ℤ},
      aux_sym_9412 ∈ Finset.antidiagonal u.isPWO_support v.isPWO_support m → p ≤ aux_sym_9412.1 ∧ q ≤ aux_sym_9412.2 ∧ aux_sym_9412.1 + aux_sym_9412.2 = m := by
    intro m aux_sym_9412 h
    rw [Finset.mem_antidiagonal] at h
    obtain ⟨h1, h2, h3⟩ := h
    exact ⟨not_lt.1 fun hlt => h1 (hu _ hlt), not_lt.1 fun hlt => h2 (aux_sym_6589 _ hlt), h3⟩
  refine ⟨fun m hm => ?_, ?_⟩
  · rw [HahnSeries.coeff_mul]
    refine Finset.sum_eq_zero fun aux_sym_9412 hij => ?_
    obtain ⟨h1, h2, h3⟩ := hle hij
    omega
  · rw [HahnSeries.coeff_mul]
    refine Finset.sum_eq_single (p, q) (fun aux_sym_9412 hij aux_sym_8036 => ?_) (fun hnot => ?_)
    · obtain ⟨h1, h2, h3⟩ := hle hij
      exact absurd (Prod.ext (by omega) (by omega)) aux_sym_8036
    · by_contra h
      apply hnot
      rw [Finset.mem_antidiagonal]
      exact ⟨left_ne_zero_of_mul h, right_ne_zero_of_mul h, rfl⟩

private theorem coeff_eq_zero_of_laurent_lem_8 {u : R⸨X⸩} {p : ℤ} (hu : ∀ m < p, u.coeff m = 0) (k : ℕ) :
    (∀ m < k * p, (u ^ k).coeff m = 0) ∧ (u ^ k).coeff (k * p) = u.coeff p ^ k := by
  induction k with
  | zero =>
    refine ⟨fun m hm => ?_, ?_⟩
    · simp only [Nat.cast_zero, zero_mul] at hm
      simp [HahnSeries.coeff_one, hm.ne]
    · simp [HahnSeries.coeff_one]
  | succ k ih =>
    have h := coeff_eq_zero_of_laurent_lem_5 ih.1 hu
    have e : ((k + 1 : ℕ) : ℤ) * p = k * p + p := by push_cast; ring
    rw [e, pow_succ, pow_succ, ← ih.2]
    exact h

private theorem finset_coeff_eq_zero_of_laurent_lem_2 {u v : R⸨X⸩} {p : ℤ} (hu : ∀ m < p, u.coeff m = 0)
    (aux_sym_6589 : ∀ m < p, v.coeff m = 0) (hu1 : u.coeff p = 1) (hv1 : v.coeff p = 1) (k : ℕ) :
    (∀ m < ((k : ℤ) - 1) * p, (∑ i ∈ Finset.range k, u ^ i * v ^ (k - 1 - i)).coeff m = 0) ∧
      (∑ i ∈ Finset.range k, u ^ i * v ^ (k - 1 - i)).coeff (((k : ℤ) - 1) * p) = k := by
  have h_step_12338 : ∀ i ∈ Finset.range k, (∀ m < ((k : ℤ) - 1) * p, (u ^ i * v ^ (k - 1 - i)).coeff m = 0) ∧
      (u ^ i * v ^ (k - 1 - i)).coeff (((k : ℤ) - 1) * p) = 1 := by
    intro i hi
    have hik : i < k := Finset.mem_range.1 hi
    have h := coeff_eq_zero_of_laurent_lem_5 (coeff_eq_zero_of_laurent_lem_8 hu i).1 (coeff_eq_zero_of_laurent_lem_8 aux_sym_6589 (k - 1 - i)).1
    have e : (i : ℤ) * p + ((k - 1 - i : ℕ) : ℤ) * p = ((k : ℤ) - 1) * p := by
      rw [Nat.cast_sub (by omega), Nat.cast_sub (by omega)]
      push_cast
      ring
    rw [e] at h
    refine ⟨h.1, ?_⟩
    rw [h.2, (coeff_eq_zero_of_laurent_lem_8 hu i).2, (coeff_eq_zero_of_laurent_lem_8 aux_sym_6589 (k - 1 - i)).2, hu1, hv1, one_pow, one_pow,
      one_mul]
  refine ⟨fun m hm => ?_, ?_⟩
  · rw [HahnSeries.coeff_sum]
    exact Finset.sum_eq_zero fun i hi => (h_step_12338 i hi).1 m hm
  · rw [HahnSeries.coeff_sum, Finset.sum_congr rfl fun i hi => (h_step_12338 i hi).2]
    simp

private def laurentSubringDef (S : Subring R) : Subring R⸨X⸩ where
  carrier := {u | AuxNs381 (S : Set R) u}
  mul_mem' {u v} hu aux_sym_6589 n := by
    rw [HahnSeries.coeff_mul]
    exact S.sum_mem fun aux_sym_9412 _ => S.mul_mem (hu _) (aux_sym_6589 _)
  one_mem' n := by
    rw [HahnSeries.coeff_one]
    split_ifs
    exacts [S.one_mem, S.zero_mem]
  add_mem' {u v} hu aux_sym_6589 n := by
    rw [HahnSeries.coeff_add]
    exact S.add_mem (hu n) (aux_sym_6589 n)
  zero_mem' n := S.zero_mem
  neg_mem' {u} hu n := by
    rw [HahnSeries.coeff_neg]
    exact S.neg_mem (hu n)

private theorem mvpoly_aeval_of_laurent_lem_5 {S : Subring R} {F : MvPolynomial (Fin 2) R} (hF : ∀ m, F.coeff m ∈ S)
    {y t : R⸨X⸩} (hy : AuxNs381 (S : Set R) y) (ht : AuxNs381 (S : Set R) t) :
    AuxNs381 (S : Set R) (MvPolynomial.aeval ![y, t] F) := by
  change MvPolynomial.aeval ![y, t] F ∈ laurentSubringDef S
  rw [MvPolynomial.aeval_def, MvPolynomial.eval₂_eq']
  refine Subring.sum_mem _ fun d _ => Subring.mul_mem _ ?_ (Subring.prod_mem _ fun i _ => Subring.pow_mem _ ?_ _)
  · intro n
    rw [laurent_alg_hom_eq_lem_28, HahnSeries.coeff_single]
    split_ifs
    exacts [hF d, S.zero_mem]
  · fin_cases i
    exacts [hy, ht]

private theorem coeff_finsupp_ne_zero_of_mvpoly_lem_4 {a b : ℕ} {y z : R⸨X⸩} {F : MvPolynomial (Fin 2) R} (ha : 0 < a)
    (hF : auxDef_10224 a b y z F) :
    F.coeff (Finsupp.single 1 a) = 1 ∧
      ∀ d ∈ F.support, d 1 ≠ 0 → d ≠ Finsupp.single 1 a → d 0 * a + d 1 * b < a * b := by
  classical
  have aux_sym_8036 : (Finsupp.single 0 b : Fin 2 →₀ ℕ) ≠ Finsupp.single 1 a := by
    intro h
    have := congrArg (fun d : Fin 2 →₀ ℕ => d 1) h
    simp at this
    omega
  refine ⟨?_, fun d hd aux_sym_1538 hda => ?_⟩
  · have h : Finsupp.single 1 a ∉ (F - MvPolynomial.X 1 ^ a + MvPolynomial.X 0 ^ b).support := by
      intro hmem
      have := hF.2 _ hmem
      simp at this
    rw [MvPolynomial.notMem_support_iff] at h
    simp [MvPolynomial.coeff_X_pow, aux_sym_8036] at h
    linear_combination h
  · apply hF.2
    have hdb : Finsupp.single 0 b ≠ d := by
      intro h
      apply aux_sym_1538
      rw [← h]
      simp
    rw [MvPolynomial.mem_support_iff]
    simpa [MvPolynomial.coeff_X_pow, Ne.symm hda, hdb] using MvPolynomial.mem_support_iff.1 hd

private theorem coeff_mem_of_mvpoly_laurent_lem_2 {S : Subring R} {a b : ℕ} {y z : R⸨X⸩} {F : MvPolynomial (Fin 2) R}
    (ha : 0 < a) (hy : AuxNs2916 a y) (hz : AuxNs2916 b z) (hF : auxDef_10224 a b y z F) (h_step_49295 : ∀ m, F.coeff m ∈ S)
    (hyS : AuxNs381 (S : Set R) y) {n : ℤ} (hn : -(b : ℤ) < n) (h_step_3067 : ∀ m < n, z.coeff m ∈ S) :
    (a : R) * z.coeff n ∈ S := by
  classical
  set t : R⸨X⸩ := HahnSeries.truncLT n z with ht
  have htS : AuxNs381 (S : Set R) t := by
    intro m
    rw [ht, HahnSeries.coeff_truncLT]
    split_ifs with h
    exacts [h_step_3067 m h, S.zero_mem]
  have htv : ∀ m < -(b : ℤ), t.coeff m = 0 := by
    intro m hm
    rw [ht, HahnSeries.coeff_truncLT]
    split_ifs
    exacts [hz.2 m hm, rfl]
  have aux_sym_799 : t.coeff (-(b : ℤ)) = 1 := by rw [ht, HahnSeries.coeff_truncLT_of_lt hn, hz.1]
  have aux_sym_398 : ∀ m < n, (z - t).coeff m = 0 := by
    intro m hm
    rw [HahnSeries.coeff_sub, ht, HahnSeries.coeff_truncLT_of_lt hm, sub_self]
  have aux_sym_9403 : (z - t).coeff n = z.coeff n := by
    rw [HahnSeries.coeff_sub, ht, HahnSeries.coeff_truncLT_of_le le_rfl, sub_zero]
  have hyv : ∀ m < -(a : ℤ), y.coeff m = 0 := hy.2
  let G : ℕ → R⸨X⸩ := fun k => ∑ i ∈ Finset.range k, z ^ i * t ^ (k - 1 - i)
  have hG := finset_coeff_eq_zero_of_laurent_lem_2 hz.2 htv hz.1 aux_sym_799
  have hdiff : MvPolynomial.aeval ![y, z] F - MvPolynomial.aeval ![y, t] F =
      ∑ d ∈ F.support, algebraMap R R⸨X⸩ (F.coeff d) * (y ^ d 0 * G (d 1) * (z - t)) := by
    simp only [MvPolynomial.aeval_def, MvPolynomial.eval₂_eq', Fin.prod_univ_two, Matrix.cons_val_zero,
      Matrix.cons_val_one, ← Finset.sum_sub_distrib]
    refine Finset.sum_congr rfl fun d _ => ?_
    rw [mul_assoc (y ^ d 0), geom_sum₂_mul]
    ring
  set N : ℤ := n - ((a : ℤ) - 1) * b with hN
  have hcoeff : (MvPolynomial.aeval ![y, z] F - MvPolynomial.aeval ![y, t] F).coeff N = a * z.coeff n := by
    obtain ⟨hFa, aux_sym_8976⟩ := coeff_finsupp_ne_zero_of_mvpoly_lem_4 ha hF
    rw [hdiff, HahnSeries.coeff_sum]
    simp only [laurent_alg_hom_eq_lem_28, HahnSeries.coeff_single_zero_mul]
    rw [Finset.sum_eq_single (Finsupp.single 1 a)]
    · have h := coeff_eq_zero_of_laurent_lem_5 (hG a).1 aux_sym_398
      have e : N = ((a : ℤ) - 1) * (-(b : ℤ)) + n := by rw [hN]; ring
      have h0 : (Finsupp.single 1 a : Fin 2 →₀ ℕ) 0 = 0 := by simp
      rw [hFa, one_mul, h0, pow_zero, one_mul, Finsupp.single_eq_same, e]
      exact h.2.trans (by rw [(hG a).2, aux_sym_9403])
    · intro d hd hda
      by_cases aux_sym_1538 : d 1 = 0
      · simp [G, aux_sym_1538]
      · have hw := aux_sym_8976 d hd aux_sym_1538 hda
        have h := coeff_eq_zero_of_laurent_lem_5
          (coeff_eq_zero_of_laurent_lem_5 (coeff_eq_zero_of_laurent_lem_8 hyv (d 0)).1 (hG (d 1)).1).1 aux_sym_398
        have hlt : N < (d 0 : ℤ) * -(a : ℤ) + ((d 1 : ℤ) - 1) * -(b : ℤ) + n := by
          have hw' : ((d 0 : ℤ) * a + (d 1 : ℤ) * b) < (a : ℤ) * b := by exact_mod_cast hw
          rw [hN]
          nlinarith
        rw [h.1 N hlt, mul_zero]
    · intro hnot
      rw [MvPolynomial.notMem_support_iff.1 hnot, zero_mul]
  have h0 : (MvPolynomial.aeval ![y, z] F).coeff N = 0 := by rw [hF.1]; rfl
  rw [← hcoeff, HahnSeries.coeff_sub, h0, zero_sub]
  exact S.neg_mem (mvpoly_aeval_of_laurent_lem_5 h_step_49295 hyS htS N)

theorem aux_lem_3408 : Pair := by
  intro R _ S a b y z F ha haS hy hz hF h_step_49295 hyS
  obtain ⟨u, hu⟩ := haS.exists_left_inv
  have hu' : (u : R) * a = 1 := by simpa using congrArg Subtype.val hu
  have key : ∀ k : ℕ, ∀ m < -(b : ℤ) + k, z.coeff m ∈ S := by
    intro k
    induction k with
    | zero =>
      intro m hm
      rw [hz.2 m (by simpa using hm)]
      exact S.zero_mem
    | succ k ih =>
      intro m hm
      have hm' : m < -(b : ℤ) + k + 1 := by push_cast at hm; omega
      rcases lt_or_eq_of_le (Int.lt_add_one_iff.1 hm') with h | h
      · exact ih m h
      · subst h
        rcases Nat.eq_zero_or_pos k with rfl | hk
        · simp [hz.1]
        · have hmem := coeff_mem_of_mvpoly_laurent_lem_2 ha hy hz hF h_step_49295 hyS (by omega) ih
          have e : z.coeff (-(b : ℤ) + k) = (u : R) * ((a : R) * z.coeff (-(b : ℤ) + k)) := by
            rw [← mul_assoc, hu', one_mul]
          rw [e]
          exact S.mul_mem u.2 hmem
  intro n
  exact key ((n + b).toNat + 1) n (by omega)

end aux_sym_5167.aux_sym_7962.AuxNs3968.AuxNs204
