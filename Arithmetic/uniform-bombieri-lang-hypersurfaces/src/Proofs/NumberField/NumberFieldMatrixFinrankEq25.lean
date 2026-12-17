module
public import Proofs.Weierstrass.WeierstrassGaloisIntermediateField8

@[expose] public section

namespace AuxNs3019.AuxNs273

open aux_sym_4157 IsDedekindDomain NumberField Real Module UpperHalfPlane Matrix
open scoped MatrixGroups Classical

theorem log_sum_eq_lem_39 (n : ℕ) : log (aux_sym_9553 n) = ∑ l ∈ n.primeFactors, log l := by
  rw [aux_sym_9553, Nat.cast_prod,
    Real.log_prod fun l hl => Nat.cast_ne_zero.2 (Nat.prime_of_mem_primeFactors hl).ne_zero]

theorem log_sum_le_of_prime_lem_7 {m : ℕ} (hm : m ≠ 0) (P : Finset ℕ) (hP : ∀ l ∈ P, l.Prime ∧ l ∣ m) :
    ∑ l ∈ P, log l ≤ log m := by
  have hdvd : ∏ l ∈ P, l ∣ m :=
    Finset.prod_primes_dvd m (fun l hl => (hP l hl).1.prime) fun l hl => (hP l hl).2
  rw [← Real.log_prod fun l hl => Nat.cast_ne_zero.2 (hP l hl).1.ne_zero, ← Nat.cast_prod]
  refine Real.log_le_log ?_ ?_
  · exact_mod_cast Finset.prod_pos fun l hl => (hP l hl).1.pos
  · exact_mod_cast Nat.le_of_dvd (Nat.pos_of_ne_zero hm) hdvd

variable {F : Type} [Field F] [NumberField F]

private lemma ideal_log_le_lem_6 (v : HeightOneSpectrum (𝓞 F)) :
    0 ≤ log (Ideal.absNorm v.asIdeal : ℝ) :=
  Real.log_nonneg (by exact_mod_cast (NumberField.HeightOneSpectrum.one_lt_absNorm v).le)

theorem aux_le_lem_7202 (x : F) : 0 ≤ finrankIdealLogDef_4 x := by
  unfold finrankIdealLogDef_4
  exact div_nonneg (finsum_nonneg fun v => finsum_nonneg fun _ => ideal_log_le_lem_6 v)
    (Nat.cast_nonneg _)

private lemma finrank_ideal_eq_lem (n : ℕ) :
    Ideal.absNorm (Ideal.span {(n : 𝓞 F)}) = n ^ finrank ℚ F := by
  rw [Ideal.absNorm_span_singleton, ← map_natCast (algebraMap ℤ (𝓞 F)) n, Algebra.norm_algebraMap,
    RingOfIntegers.rank, Int.natAbs_pow, Int.natAbs_natCast]

private lemma ideal_lt_of_prime_lem {v : HeightOneSpectrum (𝓞 F)} {l : ℕ} (hl : l.Prime)
    (hlv : (l : 𝓞 F) ∈ v.asIdeal) : ∃ k, 0 < k ∧ Ideal.absNorm v.asIdeal = l ^ k := by
  have hdvd : Ideal.absNorm v.asIdeal ∣ l ^ finrank ℚ F := by
    rw [← finrank_ideal_eq_lem]
    exact map_dvd Ideal.absNorm (Ideal.dvd_span_singleton.mpr hlv)
  obtain ⟨k, -, hk⟩ := (Nat.dvd_prime_pow hl).mp hdvd
  refine ⟨k, Nat.pos_of_ne_zero fun aux_sym_6142 => ?_, hk⟩
  have h1 := NumberField.HeightOneSpectrum.one_lt_absNorm v
  rw [hk, aux_sym_6142, pow_zero] at h1
  exact lt_irrefl _ h1

theorem finrank_log_le_of_prime_lem (x : F) (P : Finset ℕ)
    (hP : ∀ l ∈ P, l.Prime ∧ ∃ v : HeightOneSpectrum (𝓞 F), (l : 𝓞 F) ∈ v.asIdeal ∧ 1 < v.valuation F x) :
    ∑ l ∈ P, log l ≤ finrank ℚ F * finrankIdealLogDef_4 x := by
  rcases P.eq_empty_or_nonempty with rfl | ⟨l₀, hl₀⟩
  · simpa using mul_nonneg (Nat.cast_nonneg (finrank ℚ F)) (aux_le_lem_7202 x)
  have : Nonempty (HeightOneSpectrum (𝓞 F)) := ⟨(hP l₀ hl₀).2.choose⟩
  choose! V h_step_31131 h_step_39780 using fun l hl => (hP l hl).2
  have hfin := HeightOneSpectrum.Support.finite (R := 𝓞 F) x
  have hd : (finrank ℚ F : ℝ) ≠ 0 := Nat.cast_ne_zero.2 Module.finrank_pos.ne'
  have h_step_3470 : (finrank ℚ F : ℝ) * finrankIdealLogDef_4 x =
      ∑ v ∈ hfin.toFinset, log (Ideal.absNorm v.asIdeal : ℝ) := by
    rw [finrankIdealLogDef_4, mul_div_cancel₀ _ hd]
    exact finsum_mem_eq_finite_toFinset_sum _ hfin
  rw [h_step_3470]
  have hinj : Set.InjOn V P := by
    intro l hl l' hl' h
    obtain ⟨k, hk, hkv⟩ := ideal_lt_of_prime_lem (hP l hl).1 (h_step_31131 l hl)
    obtain ⟨k', -, h_step_18339⟩ := ideal_lt_of_prime_lem (hP l' hl').1 (h_step_31131 l' hl')
    rw [h, h_step_18339] at hkv
    have hdvd : l ∣ l' ^ k' := hkv ▸ dvd_pow_self l hk.ne'
    exact (Nat.prime_dvd_prime_iff_eq (hP l hl).1 (hP l' hl').1).mp
      ((hP l hl).1.dvd_of_dvd_pow hdvd)
  calc ∑ l ∈ P, log (l : ℝ) ≤ ∑ l ∈ P, log (Ideal.absNorm (V l).asIdeal : ℝ) := by
        refine Finset.sum_le_sum fun l hl => ?_
        obtain ⟨k, hk, hkv⟩ := ideal_lt_of_prime_lem (hP l hl).1 (h_step_31131 l hl)
        refine Real.log_le_log (by exact_mod_cast (hP l hl).1.pos) ?_
        rw [hkv]
        exact_mod_cast Nat.le_self_pow hk.ne' l
    _ = ∑ v ∈ P.image V, log (Ideal.absNorm v.asIdeal : ℝ) := by
        rw [Finset.sum_image hinj]
    _ ≤ ∑ v ∈ hfin.toFinset, log (Ideal.absNorm v.asIdeal : ℝ) := by
        refine Finset.sum_le_sum_of_subset_of_nonneg (fun v aux_sym_6589 => ?_) fun v _ _ =>
          ideal_log_le_lem_6 v
        obtain ⟨l, hl, rfl⟩ := Finset.mem_image.1 aux_sym_6589
        exact hfin.mem_toFinset.2 (h_step_39780 l hl)

private lemma aux_iff_lem_1759 {L : Type} [Field L] [NumberField L] {w : HeightOneSpectrum (𝓞 L)}
    (y : L) : 0 ≤ aux_sym_7900 w y ↔ w.valuation L y ≤ 1 := by
  unfold aux_sym_7900
  by_cases hy : w.valuation L y = 0
  · simp [hy]
  · rw [neg_nonneg, WithZero.log_le_iff_le_exp hy, WithZero.exp_zero]

theorem le_of_number_field_ring_hom_lem_3 {L : Type} [Field L] [NumberField L] (a : F →+* L) {x : F}
    {w : HeightOneSpectrum (𝓞 L)} {l : ℕ} (hw : w.valuation L (l : L) < 1)
    (h : ∀ v : HeightOneSpectrum (𝓞 F), (l : 𝓞 F) ∈ v.asIdeal → v.valuation F x ≤ 1) :
    0 ≤ aux_sym_7900 w (a x) := by
  let _ : Algebra F L := a.toAlgebra
  let v : HeightOneSpectrum (𝓞 F) :=
    { asIdeal := Ideal.under (𝓞 F) w.asIdeal
      isPrime := inferInstance
      ne_bot := Ideal.under_ne_bot (𝓞 F) w.ne_bot }
  have : w.asIdeal.LiesOver v.asIdeal := ⟨rfl⟩
  have h_step_45958 : (l : 𝓞 L) ∈ w.asIdeal := by
    rw [← HeightOneSpectrum.valuation_lt_one_iff_mem (K := L)]
    exact_mod_cast hw
  have hlv : (l : 𝓞 F) ∈ v.asIdeal := by
    show (l : 𝓞 F) ∈ Ideal.comap (algebraMap (𝓞 F) (𝓞 L)) w.asIdeal
    rw [Ideal.mem_comap, map_natCast]
    exact h_step_45958
  rw [aux_iff_lem_1759, show a x = algebraMap F L x from rfl,
    ← HeightOneSpectrum.valuation_liesOver L v w x]
  exact pow_le_one' (h v hlv) _

end AuxNs3019.AuxNs273
