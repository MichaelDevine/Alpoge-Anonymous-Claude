import Mathlib
import Proofs.ZetaLSeries.DeductionZetaLseriesEq
import Proofs.ArtinGalois.DeductionConvexMeasure12
import Proofs.ArtinGalois.DeductionAbsIdealExists
import Proofs.ArtinGalois.DeductionArtinGaloisMemPart2

namespace Deduction

namespace ArtinGaloisNs1706

namespace WittSubspaceNs1036

namespace WittSubspaceNs36

open NumberField IsDedekindDomain

variable {K M : Type} [Field K] [NumberField K] [Field M] [NumberField M] [Algebra K M]
  [IsGalois K M]

private lemma ideal_eq_of_prime_spectrum_lem_8 {F : Type} [Field F] [NumberField F]
    (v : HeightOneSpectrum (𝓞 F)) (x : 𝓞 F) :
    FractionalIdeal.count F v (FractionalIdeal.spanSingleton (nonZeroDivisors (𝓞 F)) (x : F)) =
      FractionalIdeal.count F v ((Ideal.span {x} : Ideal (𝓞 F)) :
        FractionalIdeal (nonZeroDivisors (𝓞 F)) F) := by
  rw [FractionalIdeal.coeIdeal_span_singleton]

private lemma ideal_le_of_prime_spectrum_lem_8 {F : Type} [Field F] [NumberField F]
    (v : HeightOneSpectrum (𝓞 F)) (x : 𝓞 F) :
    0 ≤ FractionalIdeal.count F v (FractionalIdeal.spanSingleton (nonZeroDivisors (𝓞 F)) (x : F)) := by
  rw [ideal_eq_of_prime_spectrum_lem_8]
  exact FractionalIdeal.count_coe_nonneg F v _

private lemma ideal_iff_of_prime_spectrum_lem_24 {F : Type} [Field F] [NumberField F]
    (v : HeightOneSpectrum (𝓞 F)) (k : ℕ) (x : 𝓞 F) (hx : x ≠ 0) :
    x ∈ v.asIdeal ^ k ↔
      (k : ℤ) ≤ FractionalIdeal.count F v
        (FractionalIdeal.spanSingleton (nonZeroDivisors (𝓞 F)) (x : F)) := by
  classical
  have h_mem_hyp_2074 : (Ideal.span {x} : Ideal (𝓞 F)) ≠ 0 := by simp [hx]
  rw [ideal_eq_of_prime_spectrum_lem_8, FractionalIdeal.count_coe F v h_mem_hyp_2074, Nat.cast_le,
    ← Associates.prime_pow_dvd_iff_le (Associates.mk_ne_zero.mpr h_mem_hyp_2074) v.associates_irreducible,
    ← Associates.mk_pow, Associates.mk_le_mk_iff_dvd, Ideal.dvd_span_singleton]

private lemma ideal_eq_of_prime_spectrum_lem_6 {F : Type} [Field F] [NumberField F]
    (v : HeightOneSpectrum (𝓞 F)) (b c : F) (hb : b ≠ 0) (hc : c ≠ 0) :
    FractionalIdeal.count F v (FractionalIdeal.spanSingleton (nonZeroDivisors (𝓞 F)) (b * c)) =
      FractionalIdeal.count F v (FractionalIdeal.spanSingleton (nonZeroDivisors (𝓞 F)) b) +
      FractionalIdeal.count F v (FractionalIdeal.spanSingleton (nonZeroDivisors (𝓞 F)) c) := by
  rw [← FractionalIdeal.spanSingleton_mul_spanSingleton,
    FractionalIdeal.count_mul F v (by rwa [Ne, FractionalIdeal.spanSingleton_eq_zero_iff])
      (by rwa [Ne, FractionalIdeal.spanSingleton_eq_zero_iff])]

private lemma ideal_iff_of_prime_spectrum_lem_22 {F : Type} [Field F] [NumberField F]
    (v : HeightOneSpectrum (𝓞 F)) (x : 𝓞 F) (hx : x ≠ 0) :
    FractionalIdeal.count F v (FractionalIdeal.spanSingleton (nonZeroDivisors (𝓞 F)) (x : F)) = 0 ↔
      x ∉ v.asIdeal := by
  have h1 := ideal_iff_of_prime_spectrum_lem_24 v 1 x hx
  rw [pow_one] at h1
  have h0 := ideal_le_of_prime_spectrum_lem_8 v x
  rw [h1]
  push_cast
  omega

theorem ideal_iff_of_prime_spectrum_lem_14 {F : Type} [Field F] [NumberField F]
    (v : HeightOneSpectrum (𝓞 F)) (a : Fˣ) :
    a ∈ IsAbsIdealExistsPred F v.asIdeal 0 ↔
      FractionalIdeal.count F v (FractionalIdeal.spanSingleton (nonZeroDivisors (𝓞 F)) (a : F)) = 0 := by
  classical
  have coeff_ne_zero_of_val_lem : ∀ x : 𝓞 F, x ∉ v.asIdeal → x ≠ 0 := fun x hx h => hx (h ▸ v.asIdeal.zero_mem)
  have h_ne_zero_hyp_988 : ∀ x : 𝓞 F, x ≠ 0 → (x : F) ≠ 0 := fun x hx h =>
    hx (FaithfulSMul.algebraMap_injective (𝓞 F) F (by simpa using h))
  constructor
  · intro h
    change a ∈ Subgroup.closure _ at h
    induction h using Subgroup.closure_induction with
    | mem b hb =>
      obtain ⟨x, y, hx, hy, hxy, -⟩ := hb
      have h1 := ideal_eq_of_prime_spectrum_lem_6 v (b : F) (y : F) b.ne_zero (h_ne_zero_hyp_988 y (coeff_ne_zero_of_val_lem y hy))
      rw [hxy, (ideal_iff_of_prime_spectrum_lem_22 v x (coeff_ne_zero_of_val_lem x hx)).mpr hx,
        (ideal_iff_of_prime_spectrum_lem_22 v y (coeff_ne_zero_of_val_lem y hy)).mpr hy] at h1
      omega
    | one => simp [FractionalIdeal.spanSingleton_one, FractionalIdeal.count_one]
    | mul b c _ _ hb hc =>
      rw [Units.val_mul, ideal_eq_of_prime_spectrum_lem_6 v _ _ b.ne_zero c.ne_zero, hb, hc, add_zero]
    | inv b _ hb =>
      rw [Units.val_inv_eq_inv_val, ← FractionalIdeal.spanSingleton_inv, FractionalIdeal.count_inv,
        hb, neg_zero]
  · intro h
    obtain ⟨n, d, hd, hnd⟩ := IsFractionRing.div_surjective (A := 𝓞 F) (a : F)
    have core_arithmetic_exists_lem_828 : d ≠ 0 := nonZeroDivisors.ne_zero hd
    have h_eq_hyp_4166 : (d : F) ≠ 0 := h_ne_zero_hyp_988 d core_arithmetic_exists_lem_828
    have hna : (n : F) = (a : F) * (d : F) := by
      rw [← hnd]
      field_simp
    have core_arithmetic_le_lem_1142 : n ≠ 0 := by
      rintro rfl
      have : (a : F) * (d : F) = 0 := by rw [← hna]; simp
      exact mul_ne_zero a.ne_zero h_eq_hyp_4166 this
    obtain ⟨e, he⟩ : ∃ e : ℕ, FractionalIdeal.count F v
        (FractionalIdeal.spanSingleton (nonZeroDivisors (𝓞 F)) (d : F)) = e :=
      ⟨_, (Int.toNat_of_nonneg (ideal_le_of_prime_spectrum_lem_8 v d)).symm⟩
    have core_arithmetic_mem_lem_832 : FractionalIdeal.count F v
        (FractionalIdeal.spanSingleton (nonZeroDivisors (𝓞 F)) (n : F)) = e := by
      rw [hna, ideal_eq_of_prime_spectrum_lem_6 v _ _ a.ne_zero h_eq_hyp_4166, h, he, zero_add]
    have hdP : d ∈ v.asIdeal ^ e := (ideal_iff_of_prime_spectrum_lem_24 v e d core_arithmetic_exists_lem_828).mpr he.ge
    have h_nat_deg_hyp_60 : d ∉ v.asIdeal ^ (e + 1) := by
      intro h'
      have := (ideal_iff_of_prime_spectrum_lem_24 v (e + 1) d core_arithmetic_exists_lem_828).mp h'
      rw [he] at this
      push_cast at this
      omega
    have h_le_hyp_10786 : n ∈ v.asIdeal ^ e := (ideal_iff_of_prime_spectrum_lem_24 v e n core_arithmetic_le_lem_1142).mpr core_arithmetic_mem_lem_832.ge
    obtain ⟨J, matrix_eq_zero_lem_168⟩ := Ideal.dvd_span_singleton.mpr hdP
    have hJP : ¬ J ≤ v.asIdeal := by
      intro hle
      apply h_nat_deg_hyp_60
      rw [← Ideal.dvd_span_singleton, matrix_eq_zero_lem_168, pow_succ]
      exact mul_dvd_mul_left _ (Ideal.dvd_iff_le.mpr hle)
    obtain ⟨y, h_step_hyp_6362, h_step_hyp_56252⟩ := SetLike.not_le_iff_exists.mp hJP
    have hny : n * y ∈ Ideal.span {d} := matrix_eq_zero_lem_168 ▸ Ideal.mul_mem_mul h_le_hyp_10786 h_step_hyp_6362
    obtain ⟨x, hx⟩ := Ideal.mem_span_singleton'.mp hny
    have hxF : (x : F) * (d : F) = (n : F) * (y : F) := by
      have := congrArg (fun t : 𝓞 F => (t : F)) hx
      simpa using this
    have hay : (a : F) * (y : F) = (x : F) := by
      apply mul_right_cancel₀ h_eq_hyp_4166
      rw [hxF, hna]
      ring
    have hy0 : y ≠ 0 := coeff_ne_zero_of_val_lem y h_step_hyp_56252
    have hx0 : x ≠ 0 := by
      rintro rfl
      have : (a : F) * (y : F) = 0 := by rw [hay]; simp
      exact mul_ne_zero a.ne_zero (h_ne_zero_hyp_988 y hy0) this
    have hxP : x ∉ v.asIdeal := by
      rw [← ideal_iff_of_prime_spectrum_lem_22 v x hx0, ← hay, ideal_eq_of_prime_spectrum_lem_6 v _ _ a.ne_zero (h_ne_zero_hyp_988 y hy0), h,
        (ideal_iff_of_prime_spectrum_lem_22 v y hy0).mpr h_step_hyp_56252, add_zero]
    refine Subgroup.subset_closure ⟨x, y, hxP, h_step_hyp_56252, hay, ?_⟩
    rw [pow_zero, Ideal.one_eq_top]
    exact Submodule.mem_top

end WittSubspaceNs36

end WittSubspaceNs1036

end ArtinGaloisNs1706

end Deduction
