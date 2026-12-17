import Mathlib

open scoped LaurentSeries

namespace aux_sym_5167.aux_sym_7962.AuxNs1513.AuxNs3344.AuxNs4633.LaurentAlgHomNs

noncomputable def aux_sym_636 (y : ℂ⸨X⸩) (s : ℂ) : ℂ := ∑' n : ℤ, y.coeff n * s ^ n

def laurentComplexNormDef_2 (y : ℂ⸨X⸩) : Prop :=
  ∀ s : ℂ, s ≠ 0 → ‖s‖ < 1 → Summable fun n : ℤ => ‖y.coeff n * s ^ n‖

private lemma coeff_eq_zero_of_laurent_lem_13 (y : ℂ⸨X⸩) : ∃ N : ℤ, ∀ n < N, y.coeff n = 0 := by
  by_cases hy : y = 0
  · exact ⟨0, fun n _ => by simp [hy]⟩
  · exact ⟨y.order, fun n hn => HahnSeries.coeff_eq_zero_of_lt_order hn⟩

theorem of_laurent_complex_lem (y : ℂ⸨X⸩) (hy : ∀ n, ‖y.coeff n‖ ≤ 1) :
    laurentComplexNormDef_2 y := by
  intro s hs hs1
  obtain ⟨N, hN⟩ := coeff_eq_zero_of_laurent_lem_13 y
  rw [summable_int_iff_summable_nat_and_neg]
  constructor
  · refine Summable.of_nonneg_of_le (fun _ => norm_nonneg _) (fun n => ?_)
      (summable_geometric_of_lt_one (norm_nonneg s) hs1)
    rw [norm_mul, zpow_natCast, norm_pow]
    exact mul_le_of_le_one_left (pow_nonneg (norm_nonneg _) _) (hy _)
  · refine summable_of_ne_finset_zero (s := Finset.range (Int.toNat (-N) + 1)) (fun n hn => ?_)
    have hlt : -(n : ℤ) < N := by
      simp only [Finset.mem_range, not_lt] at hn
      omega
    simp [hN _ hlt]

private lemma aux_sym_7317 (a b : ℂ⸨X⸩) {s : ℂ} (hs : s ≠ 0) (n : ℤ) :
    HasSum (fun p : {p : ℤ × ℤ // p.1 + p.2 = n} =>
      (a.coeff p.1.1 * s ^ p.1.1) * (b.coeff p.1.2 * s ^ p.1.2)) ((a * b).coeff n * s ^ n) := by
  classical
  set S := Finset.antidiagonal a.isPWO_support b.isPWO_support n
  have aux_sym_6647 : ∀ p ∉ S.subtype (fun p : ℤ × ℤ => p.1 + p.2 = n),
      (a.coeff p.1.1 * s ^ p.1.1) * (b.coeff p.1.2 * s ^ p.1.2) = 0 := by
    rintro ⟨p, hp⟩ hpS
    simp only [Finset.mem_subtype, S, Finset.mem_antidiagonal, HahnSeries.mem_support,
      ne_eq, not_and] at hpS
    by_cases ha : a.coeff p.1 = 0
    · simp [ha]
    · have hb : b.coeff p.2 = 0 := by
        by_contra hb
        exact hpS ha hb hp
      simp [hb]
  convert hasSum_sum_of_ne_finset_zero aux_sym_6647 using 1
  swap
  · infer_instance
  rw [Finset.sum_subtype_eq_sum_filter
      (f := fun q : ℤ × ℤ => a.coeff q.1 * s ^ q.1 * (b.coeff q.2 * s ^ q.2)),
    Finset.filter_true_of_mem, HahnSeries.coeff_mul, Finset.sum_mul]
  · refine Finset.sum_congr rfl fun p hp => ?_
    have hp' := (Finset.mem_antidiagonal.mp hp).2.2
    rw [← hp', zpow_add₀ hs]
    ring
  · intro p hp
    exact (Finset.mem_antidiagonal.mp hp).2.2

private lemma norm_coeff_le_of_laurent_lem (a b : ℂ⸨X⸩) {s : ℂ} (hs : s ≠ 0) (n : ℤ) :
    ‖(a * b).coeff n * s ^ n‖ ≤ ∑' p : {p : ℤ × ℤ // p.1 + p.2 = n},
      ‖a.coeff p.1.1 * s ^ p.1.1‖ * ‖b.coeff p.1.2 * s ^ p.1.2‖ := by
  classical
  have h := aux_sym_7317 a b hs n
  rw [← h.tsum_eq]
  have hsum : Summable fun p : {p : ℤ × ℤ // p.1 + p.2 = n} =>
      ‖(a.coeff p.1.1 * s ^ p.1.1) * (b.coeff p.1.2 * s ^ p.1.2)‖ := by
    refine summable_of_ne_finset_zero
      (s := (Finset.antidiagonal a.isPWO_support b.isPWO_support n).subtype
        (fun p : ℤ × ℤ => p.1 + p.2 = n)) (fun p hpS => ?_)
    obtain ⟨p, hp⟩ := p
    simp only [Finset.mem_subtype, Finset.mem_antidiagonal, HahnSeries.mem_support,
      ne_eq, not_and] at hpS
    by_cases ha : a.coeff p.1 = 0
    · simp [ha]
    · have hb : b.coeff p.2 = 0 := by
        by_contra hb
        exact hpS ha hb hp
      simp [hb]
  refine (norm_tsum_le_tsum_norm hsum).trans (le_of_eq ?_)
  simp only [norm_mul]

private lemma norm_coeff_eq_of_laurent_lem {a b : ℂ⸨X⸩} {s : ℂ} (ha : Summable fun n : ℤ => ‖a.coeff n * s ^ n‖)
    (hb : Summable fun n : ℤ => ‖b.coeff n * s ^ n‖) :
    Summable fun n : ℤ => ∑' p : {p : ℤ × ℤ // p.1 + p.2 = n},
      ‖a.coeff p.1.1 * s ^ p.1.1‖ * ‖b.coeff p.1.2 * s ^ p.1.2‖ := by
  have aux_sym_8200 : Summable fun q : ℤ × ℤ => ‖a.coeff q.1 * s ^ q.1‖ * ‖b.coeff q.2 * s ^ q.2‖ :=
    ha.mul_of_nonneg hb (fun _ => norm_nonneg _) (fun _ => norm_nonneg _)
  have h_step_7331 := (Equiv.sigmaFiberEquiv (fun q : ℤ × ℤ => q.1 + q.2)).summable_iff.mpr aux_sym_8200
  exact h_step_7331.sigma

private lemma laurent_alg_hom_lem_7 (c : ℂ) (n : ℤ) :
    (algebraMap ℂ ℂ⸨X⸩ c).coeff n = if n = 0 then c else 0 := by
  rw [HahnSeries.algebraMap_apply']
  simp [HahnSeries.coeff_single]

def laurentSubalgebraComplexDef : Subalgebra ℂ ℂ⸨X⸩ where
  carrier := {y | laurentComplexNormDef_2 y}
  mul_mem' := by
    intro a b ha hb s hs hs1
    exact Summable.of_nonneg_of_le (fun _ => norm_nonneg _) (norm_coeff_le_of_laurent_lem a b hs)
      (norm_coeff_eq_of_laurent_lem (ha s hs hs1) (hb s hs hs1))
  add_mem' := by
    intro a b ha hb s hs hs1
    refine Summable.of_nonneg_of_le (fun _ => norm_nonneg _) (fun n => ?_)
      ((ha s hs hs1).add (hb s hs hs1))
    simp only [HahnSeries.coeff_add, add_mul]
    exact norm_add_le _ _
  algebraMap_mem' := by
    intro c s hs hs1
    refine summable_of_ne_finset_zero (s := {0}) (fun n hn => ?_)
    rw [Finset.mem_singleton] at hn
    simp [laurent_alg_hom_lem_7, hn]

theorem iff_of_laurent_complex_lem_2 {y : ℂ⸨X⸩} : y ∈ laurentSubalgebraComplexDef ↔ laurentComplexNormDef_2 y := Iff.rfl

private lemma coeff_of_laurent_complex_lem {y : ℂ⸨X⸩} (hy : y ∈ laurentSubalgebraComplexDef) {s : ℂ} (hs : s ≠ 0) (hs1 : ‖s‖ < 1) :
    HasSum (fun n : ℤ => y.coeff n * s ^ n) (aux_sym_636 y s) :=
  (hy s hs hs1).of_norm.hasSum

private lemma aux_eq_lem_3116 {a b : ℂ⸨X⸩} (ha : a ∈ laurentSubalgebraComplexDef) (hb : b ∈ laurentSubalgebraComplexDef) {s : ℂ} (hs : s ≠ 0)
    (hs1 : ‖s‖ < 1) : aux_sym_636 (a * b) s = aux_sym_636 a s * aux_sym_636 b s := by
  have aux_sym_8200 := tsum_mul_tsum_of_summable_norm (f := fun n : ℤ => a.coeff n * s ^ n)
    (g := fun n : ℤ => b.coeff n * s ^ n) (ha s hs hs1) (hb s hs hs1)
  unfold aux_sym_636
  rw [aux_sym_8200]
  have hsum : Summable fun q : ℤ × ℤ => (a.coeff q.1 * s ^ q.1) * (b.coeff q.2 * s ^ q.2) :=
    summable_mul_of_summable_norm (f := fun n : ℤ => a.coeff n * s ^ n)
      (g := fun n : ℤ => b.coeff n * s ^ n) (ha s hs hs1) (hb s hs hs1)
  have h_step_7331 := (Equiv.sigmaFiberEquiv (fun q : ℤ × ℤ => q.1 + q.2)).hasSum_iff.mpr hsum.hasSum
  exact (HasSum.sigma h_step_7331 (fun n => aux_sym_7317 a b hs n)).tsum_eq

noncomputable def aux_sym_6692 (s : ℂ) (hs : s ≠ 0) (hs1 : ‖s‖ < 1) : laurentSubalgebraComplexDef →ₐ[ℂ] ℂ where
  toFun y := aux_sym_636 y s
  map_one' := by
    change aux_sym_636 1 s = 1
    unfold aux_sym_636
    rw [tsum_eq_single 0]
    · simp
    · intro n hn
      simp [HahnSeries.coeff_one, hn]
  map_mul' a b := aux_eq_lem_3116 a.2 b.2 hs hs1
  map_zero' := by simp [aux_sym_636]
  map_add' a b := by
    change aux_sym_636 (a.1 + b.1) s = aux_sym_636 a.1 s + aux_sym_636 b.1 s
    unfold aux_sym_636
    simp only [HahnSeries.coeff_add, add_mul]
    exact ((coeff_of_laurent_complex_lem a.2 hs hs1).add (coeff_of_laurent_complex_lem b.2 hs hs1)).tsum_eq
  commutes' c := by
    change aux_sym_636 (algebraMap ℂ ℂ⸨X⸩ c) s = c
    unfold aux_sym_636
    rw [tsum_eq_single 0]
    · simp [laurent_alg_hom_lem_7]
    · intro n hn
      simp [laurent_alg_hom_lem_7, hn]

theorem eq_of_complex_norm_lem_4 (s : ℂ) (hs : s ≠ 0) (hs1 : ‖s‖ < 1) (y : laurentSubalgebraComplexDef) :
    aux_sym_6692 s hs hs1 y = aux_sym_636 y s := rfl

end aux_sym_5167.aux_sym_7962.AuxNs1513.AuxNs3344.AuxNs4633.LaurentAlgHomNs
