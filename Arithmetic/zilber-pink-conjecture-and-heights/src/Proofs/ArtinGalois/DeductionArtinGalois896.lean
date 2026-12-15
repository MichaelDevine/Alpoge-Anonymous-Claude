import Mathlib
import Proofs.ZetaLSeries.DeductionZetaLseriesEq
import Proofs.ArtinGalois.DeductionMatrixLinearNs1928
import Proofs.ZetaLSeries.DeductionLog58
import Proofs.ArtinGalois.DeductionGaloisFinrankLog
import Proofs.ArtinGalois.DeductionArtinGalois146
import Proofs.CoreArithmetic.DeductionDiscrLogAbs
import Proofs.ArtinGalois.DeductionNormEqZero
import Proofs.ArtinGalois.DeductionDiscrFinrankAbs
import Proofs.ArtinGalois.DeductionArtinGalois1438
import Proofs.ZetaLSeries.DeductionSum418
import Proofs.CoreArithmetic.DeductionCoreArithmeticLe
import Proofs.ZetaLSeries.DeductionZetaLseriesLog

namespace Deduction
namespace ConvexMeasureNs364

open NumberField IsDedekindDomain

theorem artin_galois_prop_lem_896 (hFE : DedekindZetaDiscrDiffStruct) (h_eq_hyp_6606 : Statement2) (hhk : DiffNormStruct)
    (h_step_hyp_30152 : DiffExpNormStruct) (hr : InfPlaceGaloisIdealStruct) : GaloisFinrankLogStruct (3 / 2) := by
  classical
  intro K L _ _ _ _ _ _ hab σ x hx
  obtain ⟨F, a, b, hF, hab', hsym⟩ := ArtinGaloisNs2122.discr_finrank_abs_exists_lem hFE h_eq_hyp_6606 hhk h_step_hyp_30152 hr hab
  have hg : (0 : ℝ) < (Nat.card Gal(L/K) : ℝ) := by exact_mod_cast Nat.card_pos
  have hN1 : (1 : ℝ) ≤ (Module.finrank ℚ L : ℝ) := Nat.one_le_cast.mpr Module.finrank_pos
  have hl : 0 ≤ discrLogAbsDef L := discr_log_abs_le_lem_20 L
  have h1 : (1 : Gal(L/K) →* ℂˣ) ∈ ArtinGaloisNs2122.card_sum_dvd_lem K L := by simp [ArtinGaloisNs2122.card_sum_dvd_lem]
  have hm : ∑ ψ ∈ ArtinGaloisNs2122.card_sum_dvd_lem K L, (starRingEnd ℂ) ((ψ σ : ℂˣ) : ℂ) *
      (((if ψ = 1 then 1 else 0 : ℕ)) : ℂ) = 1 := by
    rw [Finset.sum_eq_single_of_mem 1 h1 (fun ψ _ hψ => by simp [hψ])]
    simp
  have hQ : ∑ ψ ∈ ArtinGaloisNs2122.card_sum_dvd_lem K L, Real.log (if ψ = 1 then |(discr L : ℝ)| else 1) =
      discrLogAbsDef L := by
    rw [Finset.sum_eq_single_of_mem 1 h1 (fun ψ _ hψ => by simp [hψ])]
    simp [discrLogAbsDef]
  have hcard : (ArtinGaloisNs2122.card_sum_dvd_lem K L).card = Nat.card Gal(L/K) := by
    have e1 : (ArtinGaloisNs2122.card_sum_dvd_lem K L).card = Nat.card (Gal(L/K) →* ℂˣ) := by
      unfold ArtinGaloisNs2122.card_sum_dvd_lem
      rw [← Nat.card_eq_card_finite_toFinset, Nat.card_univ]
    rw [e1]
    let _ : CommGroup Gal(L/K) := { (inferInstance : Group Gal(L/K)) with mul_comm := hab }
    have _ : NeZero ((Monoid.exponent Gal(L/K) : ℕ) : ℂ) :=
      ⟨Nat.cast_ne_zero.mpr Monoid.exponent_ne_zero_of_finite⟩
    exact CommGroup.card_monoidHom_of_hasEnoughRootsOfUnity Gal(L/K) ℂ
  have IsPolyCoeffNatDegLePred6 : (Nat.card Gal(L/K) : ℝ) * Module.finrank ℚ K = Module.finrank ℚ L := by
    rw [IsGalois.card_aut_eq_finrank, ← Module.finrank_mul_finrank ℚ K L]
    push_cast
    ring
  have hA : ∑ ψ ∈ ArtinGaloisNs2122.card_sum_dvd_lem K L, ((a ψ + b ψ : ℕ) : ℝ) = (Module.finrank ℚ L : ℝ) := by
    have e : ∀ ψ, ((a ψ + b ψ : ℕ) : ℝ) = (Module.finrank ℚ K : ℝ) := by
      intro ψ
      rw [hab' ψ]
    rw [Finset.sum_congr rfl (fun ψ _ => e ψ), Finset.sum_const, nsmul_eq_mul, hcard, IsPolyCoeffNatDegLePred6]
  have hM : ∑ ψ ∈ ArtinGaloisNs2122.card_sum_dvd_lem K L, (((if ψ = 1 then 1 else 0 : ℕ)) : ℝ) = 1 := by
    rw [Finset.sum_eq_single_of_mem 1 h1 (fun ψ _ hψ => by simp [hψ])]
    simp
  have key : ∀ t : ℝ, 16 ≤ t →
      |∑ n ∈ Finset.Iic ⌊t⌋₊, (ArtinGaloisNs2122.combinatorics_graph_prop_of_prime_sum_lem_2 hr σ n).re - t| ≤
        logDef_72 (discrLogAbsDef L) (Module.finrank ℚ L) 1 t := by
    intro t ht
    have h0 := abs_sum_mem_of_norm_lem_4 (ArtinGaloisNs2122.card_sum_dvd_lem K L) F (fun ψ => (ArtinGaloisNs2122.artinGaloisDef_146 hr ψ).primeSpectrumIdealNormIdealDef)
      (fun ψ => if ψ = 1 then 1 else 0) a b (fun ψ => if ψ = 1 then |(discr L : ℝ)| else 1)
      hF hsym (fun ψ => (starRingEnd ℂ) ((ψ σ : ℂˣ) : ℂ)) 1
      (fun ψ _ => le_of_eq (by rw [Complex.norm_conj, ArtinGaloisNs2122.norm_eq_zero_lem_36]))
      (fun n => ⟨le_trans (mul_nonneg (Nat.cast_nonneg _) (ArtinGaloisNs2122.log_prime_le_lem_4 σ n))
        (ArtinGaloisNs2122.card_le_lem_966 hr hab σ n), ArtinGaloisNs2122.artin_galois_eq_zero_lem_810 hr hab σ n⟩)
      (by rw [hm]; simp) t ht
    beta_reduce at h0
    rw [hm, hQ, hA, hM, one_mul] at h0
    simp only [Complex.one_re, one_mul] at h0
    exact h0
  have hψ : ∀ t : ℝ, 16 ≤ t →
      |∑ k ∈ Finset.Iic ⌊t⌋₊, (Nat.card Gal(L/K) : ℝ) * ArtinGaloisNs2122.IsPrimeSpectrumIdealNormIdealExistsPred22 σ k - t| ≤
        logDef_72 (discrLogAbsDef L) (Module.finrank ℚ L) 1 t + 2 * discrLogAbsDef L * Real.log t := by
    intro t ht
    have polynomial_rings_eq_lem_2624 : (2 : ℝ) ≤ t := by linarith
    have h_step_hyp_14068 : 0 ≤ ∑ n ∈ Finset.Iic ⌊t⌋₊,
        ((ArtinGaloisNs2122.combinatorics_graph_prop_of_prime_sum_lem_2 hr σ n).re - (Nat.card Gal(L/K) : ℝ) * ArtinGaloisNs2122.IsPrimeSpectrumIdealNormIdealExistsPred22 σ n) :=
      Finset.sum_nonneg (fun n _ => sub_nonneg.mpr (ArtinGaloisNs2122.card_le_lem_966 hr hab σ n))
    have hR1 := ArtinGaloisNs2122.log_card_sum_le_lem_72 hr hab σ t polynomial_rings_eq_lem_2624
    have hsplit : ∑ n ∈ Finset.Iic ⌊t⌋₊, (Nat.card Gal(L/K) : ℝ) * ArtinGaloisNs2122.IsPrimeSpectrumIdealNormIdealExistsPred22 σ n =
        ∑ n ∈ Finset.Iic ⌊t⌋₊, (ArtinGaloisNs2122.combinatorics_graph_prop_of_prime_sum_lem_2 hr σ n).re - ∑ n ∈ Finset.Iic ⌊t⌋₊,
          ((ArtinGaloisNs2122.combinatorics_graph_prop_of_prime_sum_lem_2 hr σ n).re - (Nat.card Gal(L/K) : ℝ) * ArtinGaloisNs2122.IsPrimeSpectrumIdealNormIdealExistsPred22 σ n) := by
      rw [Finset.sum_sub_distrib]
      ring
    have hk := key t ht
    rw [hsplit]
    have := abs_sub (∑ n ∈ Finset.Iic ⌊t⌋₊, (ArtinGaloisNs2122.combinatorics_graph_prop_of_prime_sum_lem_2 hr σ n).re - t)
      (∑ n ∈ Finset.Iic ⌊t⌋₊,
        ((ArtinGaloisNs2122.combinatorics_graph_prop_of_prime_sum_lem_2 hr σ n).re - (Nat.card Gal(L/K) : ℝ) * ArtinGaloisNs2122.IsPrimeSpectrumIdealNormIdealExistsPred22 σ n))
    rw [abs_of_nonneg h_step_hyp_14068] at this
    calc _ = |∑ n ∈ Finset.Iic ⌊t⌋₊, (ArtinGaloisNs2122.combinatorics_graph_prop_of_prime_sum_lem_2 hr σ n).re - t - ∑ n ∈ Finset.Iic ⌊t⌋₊,
          ((ArtinGaloisNs2122.combinatorics_graph_prop_of_prime_sum_lem_2 hr σ n).re - (Nat.card Gal(L/K) : ℝ) * ArtinGaloisNs2122.IsPrimeSpectrumIdealNormIdealExistsPred22 σ n)| := by
          congr 1; ring
      _ ≤ _ := this
      _ ≤ _ := by linarith
  have h0 : ArtinGaloisNs2122.idealNormIdealNcardDef σ 0 = 0 := by
    unfold ArtinGaloisNs2122.idealNormIdealNcardDef
    have he : {v ∈ primeSpectrumGaloisDef σ | Ideal.absNorm v.asIdeal = 0} = ∅ := by
      refine Set.eq_empty_iff_forall_notMem.mpr ?_
      intro v core_arithmetic_eq_lem_15176
      exact v.ne_bot (Ideal.absNorm_eq_zero_iff.mp core_arithmetic_eq_lem_15176.2)
    rw [he, Set.ncard_empty]
  have h_eq_hyp_8490 : ArtinGaloisNs2122.idealNormIdealNcardDef σ 1 = 0 := by
    unfold ArtinGaloisNs2122.idealNormIdealNcardDef
    have he : {v ∈ primeSpectrumGaloisDef σ | Ideal.absNorm v.asIdeal = 1} = ∅ := by
      refine Set.eq_empty_iff_forall_notMem.mpr ?_
      intro v core_arithmetic_eq_lem_15176
      exact v.isPrime.ne_top (Ideal.absNorm_eq_one_iff.mp core_arithmetic_eq_lem_15176.2)
    rw [he, Set.ncard_empty]
  have h_eq_hyp_1326 := zeta_lseries_prop_of_log_prime_lem
    (fun n => (Nat.card Gal(L/K) : ℝ) * (ArtinGaloisNs2122.idealNormIdealNcardDef σ n : ℝ))
    (fun n => (Nat.card Gal(L/K) : ℝ) * ArtinGaloisNs2122.IsPrimeSpectrumIdealNormIdealExistsPred22 σ n)
    (discrLogAbsDef L) (Module.finrank ℚ L : ℝ) hl hN1
    (fun n => mul_nonneg hg.le (Nat.cast_nonneg _))
    (by simp only [h0, Nat.cast_zero, mul_zero])
    (by simp only [h_eq_hyp_8490, Nat.cast_zero, mul_zero])
    (by
      intro n
      have ha := ArtinGaloisNs2122.log_le_lem_752 σ n
      have hb := ArtinGaloisNs2122.finrank_card_le_lem_36 σ n
      have hc : 0 ≤ (Nat.card Gal(L/K) : ℝ) * (ArtinGaloisNs2122.idealNormIdealNcardDef σ n : ℝ) * Real.log n :=
        mul_nonneg (mul_nonneg hg.le (Nat.cast_nonneg _)) (Real.log_natCast_nonneg n)
      have he : 0 ≤ (Nat.card Gal(L/K) : ℝ) *
          (ArtinGaloisNs2122.IsPrimeSpectrumIdealNormIdealExistsPred22 σ n - (ArtinGaloisNs2122.idealNormIdealNcardDef σ n : ℝ) * Real.log n) :=
        mul_nonneg hg.le (sub_nonneg.mpr ha)
      constructor
      · linarith
      · linarith)
    (by
      intro p hp
      rw [ArtinGaloisNs2122.log_eq_of_prime_lem_12 σ hp]
      ring)
    (fun n => ArtinGaloisNs2122.finrank_card_le_lem_36 σ n)
    hψ x hx
  rw [← Finset.mul_sum] at h_eq_hyp_1326
  rw [ArtinGaloisNs2122.sum_mem_lem_1184, ArtinGaloisNs2122.card_eq_lem_338 hab σ]
  set S := ∑ n ∈ Finset.Iic ⌊x⌋₊, (ArtinGaloisNs2122.idealNormIdealNcardDef σ n : ℝ) with hS
  set g := (Nat.card Gal(L/K) : ℝ) with hgd
  set N := (Module.finrank ℚ L : ℝ) with h_tot_deg_le_hyp_6
  have e1 : S - 1 / g * MatrixLinearNs1928 x = (g * S - MatrixLinearNs1928 x) / g := by field_simp
  have e2 : 3 / 2 * (1 / g) * √x * (discrLogAbsDef L + N * Real.log x) * g =
      3 / 2 * √x * (discrLogAbsDef L + N * Real.log x) := by field_simp
  rw [e1, abs_div, abs_of_pos hg, div_le_iff₀ hg, e2]
  exact h_eq_hyp_1326

end ConvexMeasureNs364
end Deduction
