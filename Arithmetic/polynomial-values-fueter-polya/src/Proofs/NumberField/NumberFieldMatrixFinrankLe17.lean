module
public import Proofs.NumberField.NumberFieldMatrixFinrankLe16
public import Proofs.NumberField.NumberFieldMatrixLogLe4

@[expose] public section

namespace AuxNs3019

open aux_sym_4157 IsDedekindDomain NumberField Real Module UpperHalfPlane Matrix
open scoped MatrixGroups

private lemma sum_le_of_finset_lem_40 (A B : Finset ℕ) {f : ℕ → ℝ} (hf : ∀ n, 0 ≤ f n) :
    ∑ n ∈ A ∪ B, f n ≤ ∑ n ∈ A, f n + ∑ n ∈ B, f n := by
  rw [← Finset.sum_union_inter]
  have := Finset.sum_nonneg (s := A ∩ B) (fun i _ => hf i)
  linarith

private lemma of_number_field_ideal_lem_6 {K : Type} [Field K] [NumberField K] {I : Ideal (𝓞 K)} (hI : I ≠ ⊤)
    {l l' : ℕ} (hl : l.Prime) (hl' : l'.Prime) (aux_sym_8036 : l ≠ l') (h : (l : 𝓞 K) ∈ I)
    (h' : (l' : 𝓞 K) ∈ I) : False := by
  have hc : IsCoprime (l : ℤ) (l' : ℤ) :=
    Nat.isCoprime_iff_coprime.2 ((Nat.coprime_primes hl hl').2 aux_sym_8036)
  obtain ⟨a, b, hab⟩ := hc.map (Int.castRingHom (𝓞 K))
  apply hI
  rw [Ideal.eq_top_iff_one, ← hab]
  simp only [eq_intCast, Int.cast_natCast]
  exact I.add_mem (I.mul_mem_left _ h) (I.mul_mem_left _ h')

private lemma log_le_lem_652 (d : ℝ) (hd : 1 ≤ d) :
    Real.log 2 + Real.log 3 + 8 * d * Real.log 3456 ≤ 72 * d := by
  have h2 := Real.log_two_lt_d9
  have aux_sym_7560 : 0 ≤ Real.log 2 := Real.log_nonneg (by norm_num)
  have h4 : Real.log 4 = 2 * Real.log 2 := by
    rw [show (4 : ℝ) = 2 ^ 2 by norm_num, Real.log_pow]; norm_num
  have h12 : Real.log 4096 = 12 * Real.log 2 := by
    rw [show (4096 : ℝ) = 2 ^ 12 by norm_num, Real.log_pow]; norm_num
  have h3 : Real.log 3 ≤ Real.log 4 := Real.log_le_log (by norm_num) (by norm_num)
  have hb : Real.log 3456 ≤ Real.log 4096 := Real.log_le_log (by norm_num) (by norm_num)
  have hm : 8 * d * Real.log 3456 ≤ 8 * d * (12 * Real.log 2) :=
    mul_le_mul_of_nonneg_left (h12 ▸ hb) (by linarith)
  have aux_sym_3668 : 3 * Real.log 2 ≤ 3 * d * Real.log 2 := by nlinarith
  nlinarith

theorem aux_sym_639 (h_step_15831 : numberFieldFinrankIdealDef_8) {K : Type} [Field K] [NumberField K] (x : Fin 4 → K) (hx : ∀ k, x k ≠ 0)
    (h : ℝ) (hh : 0 ≤ h) (hsum : ∑ k, ht (x k) ≤ 4 * h + 4 * Real.log 3456) (p : ℕ) :
    (p : ℝ) ≤ auxDef_7125 (finrank ℚ K) |(discr K : ℝ)| h ∨
    ∃ (l : ℕ) (q : HeightOneSpectrum (𝓞 K)), l.Prime ∧ 5 ≤ l ∧ l ≠ p ∧
      (l : ℝ) ≤ auxDef_7125 (finrank ℚ K) |(discr K : ℝ)| h ∧ Ideal.absNorm q.asIdeal = l ∧
      ∀ k, aux_sym_7900 q (x k) = 0 := by
  classical
  choose S hSp h_step_54617 h_step_54115 using fun k => finrank_prime_ne_zero_of_number_field_lem (x k) (hx k)
  set T : Finset ℕ := {2, 3} ∪ (S 0 ∪ S 1 ∪ S 2 ∪ S 3) with hT
  have hsub : ∀ k, S k ⊆ T := by
    intro k a ha
    fin_cases k <;> simp_all
  have h_step_18917 : ∀ l ∈ T, l.Prime := by
    intro l hl
    rw [hT, Finset.mem_union] at hl
    rcases hl with hl | hl
    · rcases Finset.mem_insert.1 hl with rfl | hl
      · exact Nat.prime_two
      · rw [Finset.mem_singleton.1 hl]; exact Nat.prime_three
    · simp only [Finset.mem_union] at hl
      rcases hl with ((hl | hl) | hl) | hl
      · exact hSp 0 l hl
      · exact hSp 1 l hl
      · exact hSp 2 l hl
      · exact hSp 3 l hl
  have aux_sym_1538 : (1 : ℝ) ≤ finrank ℚ K := by exact_mod_cast Module.finrank_pos
  have aux_sym_5417 : ∀ n : ℕ, 0 ≤ Real.log n := fun n => Real.log_natCast_nonneg n
  have h_step_31346 : ∑ l ∈ T, Real.log l ≤ 8 * finrank ℚ K * (h + 9) := by
    have h_step_23490 : ∑ l ∈ ({2, 3} : Finset ℕ), Real.log l = Real.log 2 + Real.log 3 := by
      rw [Finset.sum_pair (by norm_num)]; norm_num
    have hu := sum_le_of_finset_lem_40 {2, 3} (S 0 ∪ S 1 ∪ S 2 ∪ S 3) aux_sym_5417
    have hu1 := sum_le_of_finset_lem_40 (S 0 ∪ S 1 ∪ S 2) (S 3) aux_sym_5417
    have hu2 := sum_le_of_finset_lem_40 (S 0 ∪ S 1) (S 2) aux_sym_5417
    have hu3 := sum_le_of_finset_lem_40 (S 0) (S 1) aux_sym_5417
    have hs := hsum
    rw [Fin.sum_univ_four] at hs
    have hm := mul_le_mul_of_nonneg_left hs (by positivity : (0 : ℝ) ≤ 2 * finrank ℚ K)
    have hk := log_le_lem_652 (finrank ℚ K) aux_sym_1538
    have h0 := h_step_54115 0
    have h1 := h_step_54115 1
    have h2 := h_step_54115 2
    have h3 := h_step_54115 3
    rw [hT]
    linarith
  have hS0 : (1 : ℝ) ≤ 8 * finrank ℚ K * (h + 9) := by nlinarith
  obtain ⟨l, hl, h_step_10141, hlb, q, h_step_43181, hlq, aux_sym_5980⟩ :=
    h_step_15831 K T (8 * finrank ℚ K * (h + 9)) h_step_18917 hS0 h_step_31346
  have hD : 1 ≤ (discr K).natAbs := Int.natAbs_pos.2 (discr_ne_zero K)
  have hB := log_le_lem_457 (finrank ℚ K) (discr K).natAbs h Module.finrank_pos hD hh
  have hcast : (((discr K).natAbs : ℕ) : ℝ) = |(discr K : ℝ)| := by
    rw [Nat.cast_natAbs, Int.cast_abs]
  rw [hcast] at hB
  have h_step_50404 : (l : ℝ) ≤ auxDef_7125 (finrank ℚ K) |(discr K : ℝ)| h :=
    (Nat.cast_le.2 hlb).trans hB
  have aux_sym_7560 : l ≠ 2 := fun e => h_step_10141 (by rw [hT, e]; simp)
  have h_step_27671 : l ≠ 3 := fun e => h_step_10141 (by rw [hT, e]; simp)
  have h_step_20083 : 5 ≤ l := by
    by_contra hlt
    have h_step_7046 := hl.two_le
    interval_cases l
    · exact aux_sym_7560 rfl
    · exact h_step_27671 rfl
    · exact absurd hl (by norm_num)
  by_cases aux_sym_2101 : l = p
  · left
    rw [← aux_sym_2101]
    exact h_step_50404
  · right
    have h_step_2305 : q ≠ ⊥ := by
      intro e
      rw [e, Ideal.absNorm_bot] at aux_sym_5980
      exact hl.ne_zero aux_sym_5980.symm
    refine ⟨l, ⟨q, h_step_43181.isPrime, h_step_2305⟩, hl, h_step_20083, aux_sym_2101, h_step_50404, aux_sym_5980, fun k => ?_⟩
    by_contra hk
    obtain ⟨l', h_step_5082, h_step_8146⟩ := h_step_54617 k ⟨q, h_step_43181.isPrime, h_step_2305⟩ hk
    have h_step_20080 := hsub k h_step_5082
    exact of_number_field_ideal_lem_6 h_step_43181.ne_top hl (h_step_18917 l' h_step_20080) (fun e => h_step_10141 (e ▸ h_step_20080)) hlq h_step_8146

end AuxNs3019
