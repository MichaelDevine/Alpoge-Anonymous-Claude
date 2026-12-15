import Proofs.PolynomialRings.WittSubspaceComplexNsLogNorm
import Proofs.WittSubspace.WittSubspaceNs1164WittSubspaceLe
import Proofs.ArtinGalois.WittSubspaceNs1164DiscrFinrankSqrt
import Proofs.WittSubspace.WittSubspaceComplexNsPolynomialRingsLe
import Proofs.MatrixLinear.WittSubspaceNs70FieldArtinGaloisFramesPart2
import Proofs.CoreArithmetic.Arithmetic2CardLePred122
import Proofs.PolynomialRings.Arithmetic2PolynomialRings1122Part2
import Proofs.WittSubspace.Arithmetic2ArtinGaloisPart2
import Proofs.MatrixLinear.MatrixLinearNs1650SubmodulePrimeAbs
import Proofs.ConvexMeasure.ConvexMeasureNs1770Abs456
import Proofs.WittSubspace.WittSubspaceNs1048MvpolyPoly646
import Proofs.MatrixLinear.WittSubspaceNs1048ArtinGaloisNe
import Proofs.PolynomialRings.PolynomialRingsNs1436SubmoduleIff
import Proofs.AbelianHeights.AbcStatementNaturalRadicalPart2
import Proofs.PolynomialRings.PlacedTensorLiouvilleCoprimeExistsPred4
import Mathlib.Algebra.AffineMonoid.Basic
import Mathlib.Algebra.Order.Star.Real
import Mathlib.Analysis.CStarAlgebra.Classes
import Mathlib.Analysis.Complex.ExponentialBounds
import Mathlib.RingTheory.Flat.TorsionFree
import Mathlib.RingTheory.Henselian
import Mathlib.RingTheory.RegularLocalRing.Defs
import Mathlib.RingTheory.SimpleRing.Principal

section

noncomputable section

namespace ExplicitBounds.WittSubspaceComplexNs

open NumberField Module

variable {F : Type} [Field F] [NumberField F]

private theorem abs_le_lem_1164 (m : ℤ) (y : F) (k : ℕ) :
    house ((m : F) * y ^ k) ≤ |(m : ℝ)| * max 1 (house y) ^ k := by
  refine (house_mul_le _ _).trans ?_
  rw [house_intCast, Int.cast_abs, house_pow]
  exact mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (house_nonneg y) (le_max_right _ _) k)
    (abs_nonneg _)

private theorem ideal_norm_ideal_finrank_le_lem_14 (c : 𝓞 F) :
    ((Ideal.absNorm (Ideal.span {c}) : ℕ) : ℝ) ≤ max 1 (house (c : F)) ^ finrank ℚ F := by
  rw [Ideal.absNorm_span_singleton, Nat.cast_natAbs, Int.cast_abs,
    ← WittSubspaceNs1164.norm_abs_eq_of_prod_lem_2,
    ← WittSubspaceNs1164.finrank_card_abs_ne_zero_lem_2, ← Finset.card_univ, ← Finset.prod_const]
  exact Finset.prod_le_prod₀ (fun _ _ => norm_nonneg _) fun σ _ =>
    (norm_embedding_le_house _ σ.toRingHom).trans (le_max_right _ _)

private theorem finrank_le_of_discr_lem (θ : 𝓞 F) (pb : PowerBasis ℚ F) (hpb : pb.gen = θ)
    (n : ℤ) (hn : (n : ℚ) = Algebra.discr ℚ pb.basis) (x : 𝓞 F) (ν : ℤ) (hν : 0 < ν) :
    ∃ s w : 𝓞 F, (n : 𝓞 F) * x = s + (ν : 𝓞 F) * w ∧
      house (s : F) ≤ finrank ℚ F * ((ν : ℝ) * max 1 (house (θ : F)) ^ finrank ℚ F) := by
  have hθ : IsIntegral ℤ (θ : F) := θ.isIntegral_coe
  have hmem := Algebra.discr_mul_isIntegral_mem_adjoin ℚ (B := pb) (hpb ▸ hθ) x.isIntegral_coe
  rw [hpb, Algebra.adjoin_singleton_eq_range_aeval] at hmem
  obtain ⟨p, hp⟩ := hmem
  have h_step_hyp_18768 : (minpoly ℤ (θ : F)).Monic := minpoly.monic hθ
  set q := p %ₘ minpoly ℤ (θ : F)
  have IsPolyCoeffNatDegLePred6 : q.natDegree < finrank ℚ F := by
    refine (Polynomial.natDegree_modByMonic_lt p h_step_hyp_18768 (minpoly.ne_one ℤ _)).trans_le ?_
    rw [← h_step_hyp_18768.natDegree_map (algebraMap ℤ ℚ),
      ← minpoly.isIntegrallyClosed_eq_field_fractions' ℚ hθ]
    exact minpoly.natDegree_le _
  have hq : Polynomial.aeval θ q = (n : 𝓞 F) * x := by
    apply RingOfIntegers.ext
    have h : ((Polynomial.aeval θ q : 𝓞 F) : F) = Polynomial.aeval (θ : F) q :=
      (Polynomial.aeval_algebraMap_apply F θ q).symm
    have hp' : Polynomial.aeval (θ : F) p = Algebra.discr ℚ pb.basis • (x : F) := hp
    rw [h, Polynomial.aeval_modByMonic_eq_self_of_root (minpoly.aeval ℤ _), hp', ← hn]
    simp [Algebra.smul_def]
  refine ⟨∑ i ∈ Finset.range (finrank ℚ F), ((q.coeff i % ν : ℤ) : 𝓞 F) * θ ^ i,
    ∑ i ∈ Finset.range (finrank ℚ F), ((q.coeff i / ν : ℤ) : 𝓞 F) * θ ^ i, ?_, ?_⟩
  · rw [← hq, Polynomial.aeval_eq_sum_range' IsPolyCoeffNatDegLePred6, Finset.mul_sum, ← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl fun i _ => ?_
    conv_lhs => rw [← Int.mul_ediv_add_emod (q.coeff i) ν]
    ring
  · push_cast
    refine (house_sum_le_sum_house _ _).trans ?_
    calc _ ≤ ∑ _i ∈ Finset.range (finrank ℚ F), (ν : ℝ) * max 1 (house (θ : F)) ^ finrank ℚ F :=
          Finset.sum_le_sum fun i hi => (abs_le_lem_1164 _ _ _).trans <| by
            have h0 : 0 ≤ q.coeff i % ν := Int.emod_nonneg _ hν.ne'
            gcongr
            · rw [abs_of_nonneg (by exact_mod_cast h0)]
              exact_mod_cast (Int.emod_lt_of_pos _ hν).le
            · exact le_max_left _ _
            · exact (Finset.mem_range.1 hi).le
      _ = _ := by rw [Finset.sum_const, Finset.card_range, nsmul_eq_mul]

private theorem finrank_log_le_of_discr_lem {x : ℝ}
    (hx : x ≤ Real.sqrt |(discr F : ℝ)| * 2 ^ finrank ℚ F + 2) :
    Real.log (max 1 x) ≤ (finrank ℚ F + 3) * Arithmetic2.WittSubspaceNs70.discrLogAbsDef_6 F := by
  have hD : (1 : ℝ) ≤ |(discr F : ℝ)| := by exact_mod_cast Int.one_le_abs (discr_ne_zero F)
  have hsq : 1 ≤ Real.sqrt |(discr F : ℝ)| := Real.one_le_sqrt.2 hD
  have h2 : (1 : ℝ) ≤ 2 ^ finrank ℚ F := one_le_pow₀ one_le_two
  have hle : max 1 x ≤ 2 ^ (finrank ℚ F + 2) * Real.sqrt |(discr F : ℝ)| := by
    rw [pow_add]
    exact max_le (by nlinarith) (by nlinarith)
  have diff_on_diff_exists_lem_8 : Real.log (2 ^ (finrank ℚ F + 2) * Real.sqrt |(discr F : ℝ)|) =
      (finrank ℚ F + 2) * Real.log 2 + Real.log |(discr F : ℝ)| / 2 := by
    rw [Real.log_mul (by positivity) (by positivity), Real.log_pow, Real.log_sqrt (abs_nonneg _)]
    push_cast
    ring
  have h := (Real.log_le_log (by positivity) hle).trans_eq diff_on_diff_exists_lem_8
  have h_log_eq_hyp_6 : Real.log 2 ≤ 1 := by linarith [Real.log_two_lt_d9]
  have h_log_abs_le_hyp_14 : 0 ≤ Real.log |(discr F : ℝ)| := Real.log_nonneg hD
  have hd : (0 : ℝ) ≤ finrank ℚ F := Nat.cast_nonneg _
  unfold Arithmetic2.WittSubspaceNs70.discrLogAbsDef_6
  nlinarith [mul_le_mul_of_nonneg_left h_log_eq_hyp_6 (by positivity : (0 : ℝ) ≤ finrank ℚ F + 2),
    mul_nonneg hd h_log_abs_le_hyp_14]

theorem coeff_sum_eq_zero_of_nat_deg_lem_2 {F : Type} [Field F] [NumberField F] (a c : 𝓞 F) (hc : c ≠ 0) :
    ∃ (s t : 𝓞 F) (M₀ : ℤ), M₀ ≠ 0 ∧ s * a + t * c = M₀ ∧
      Real.log |(M₀ : ℝ)| ≤ Real.log (Ideal.absNorm (Ideal.span {a, c}) : ℝ) +
        abelianHeightsDef_740 (finrank ℚ F) * Arithmetic2.WittSubspaceNs70.discrLogAbsDef_6 F ∧
      Arithmetic2.WittSubspaceNs70.logHeightFinrankDef_2 s ≤ finrank ℚ F * Arithmetic2.WittSubspaceNs70.logHeightFinrankDef_2 c + abelianHeightsDef_740 (finrank ℚ F) * Arithmetic2.WittSubspaceNs70.discrLogAbsDef_6 F := by
  obtain ⟨θ, hθ, h_log_height_hyp_22⟩ := WittSubspaceNs1164.discr_finrank_sqrt_le_lem_10 F
  obtain ⟨pb, hpb⟩ := WittSubspaceNs1164.artin_galois_eq_lem_8798 (θ : F) hθ
  obtain ⟨n, hn⟩ := WittSubspaceNs1164.discr_eq_lem_24 pb (hpb ▸ θ.isIntegral_coe)
  set d := finrank ℚ F
  set H := max 1 (house (θ : F))
  have h_le_hyp_1782 : 1 ≤ H := le_max_left _ _
  have hnle : |(n : ℝ)| ≤ (2 * H) ^ (2 * (d * d)) := by
    simpa [← pb.finrank] using
      WittSubspaceNs1164.abs_le_of_discr_lem pb n hn H h_le_hyp_1782 (hpb ▸ le_max_right _ _)
  have core_arithmetic_le_lem_1142 : n ≠ 0 := by
    rintro rfl
    exact Algebra.discr_not_zero_of_basis ℚ pb.basis (by rw [← hn, Int.cast_zero])
  have val_fld_4070 : Ideal.absNorm (Ideal.span {a, c}) ≠ 0 := by
    rw [Ne, Ideal.absNorm_eq_zero_iff]
    exact fun h => hc (by simpa [h] using (Ideal.subset_span (by simp) : c ∈ Ideal.span {a, c}))
  have h_lt_hyp_468 : Ideal.absNorm (Ideal.span {c}) ≠ 0 := by
    rwa [Ne, Ideal.absNorm_eq_zero_iff, Ideal.span_singleton_eq_bot]
  obtain ⟨s₀, t₀, hst⟩ := Ideal.mem_span_pair.1 (Ideal.absNorm_mem (Ideal.span {a, c}))
  obtain ⟨g, hg⟩ := Ideal.mem_span_singleton'.1 (Ideal.absNorm_mem (Ideal.span {c}))
  obtain ⟨s, w, h_step_hyp_14074, hs⟩ := finrank_le_of_discr_lem θ pb hpb n hn s₀
    (Ideal.absNorm (Ideal.span {c}) : ℤ) (by exact_mod_cast Nat.pos_of_ne_zero h_lt_hyp_468)
  push_cast at h_step_hyp_14074 hs
  have h_log_hyp_368 : Real.log H ≤ (d + 3) * Arithmetic2.WittSubspaceNs70.discrLogAbsDef_6 F := finrank_log_le_of_discr_lem h_log_height_hyp_22
  have val_fld_5668 : 1 ≤ Arithmetic2.WittSubspaceNs70.discrLogAbsDef_6 F := by
    unfold Arithmetic2.WittSubspaceNs70.discrLogAbsDef_6
    linarith [Real.log_nonneg (by exact_mod_cast Int.one_le_abs (discr_ne_zero F) :
      (1 : ℝ) ≤ |(discr F : ℝ)|)]
  have core_arithmetic_exists_lem_828 : (0 : ℝ) ≤ d := Nat.cast_nonneg _
  have core_arithmetic_eq_lem_3242 : (1 : ℝ) ≤ d := by exact_mod_cast Module.finrank_pos
  have h_log_eq_hyp_6 : Real.log 2 ≤ 1 := by linarith [Real.log_two_lt_d9]
  have hB : (abelianHeightsDef_740 d : ℝ) = 100 * ((d : ℝ) + 1) ^ 3 := by
    simp [abelianHeightsDef_740]
  refine ⟨s, n * t₀ + g * w * a, n * Ideal.absNorm (Ideal.span {a, c}), ?_, ?_, ?_, ?_⟩
  · exact mul_ne_zero core_arithmetic_le_lem_1142 (by exact_mod_cast val_fld_4070)
  · push_cast
    linear_combination (n : 𝓞 F) * hst - a * h_step_hyp_14074 + w * a * hg
  · have hnpos : 0 < |(n : ℝ)| := abs_pos.2 (by exact_mod_cast core_arithmetic_le_lem_1142)
    have h_card_le_hyp_258 : Real.log |(n : ℝ)| ≤ 2 * (d * d) * (Real.log 2 + Real.log H) := by
      have := Real.log_le_log hnpos hnle
      rwa [Real.log_pow, Real.log_mul two_ne_zero (by positivity), Nat.cast_mul, Nat.cast_mul,
        Nat.cast_ofNat] at this
    have hA : (0 : ℝ) ≤ 2 * (d * d) := by positivity
    have matrix_linear_eq_of_mvpoly_poly_lem_444 : 2 * ((d : ℝ) * d) * (d + 4) ≤ 100 * ((d : ℝ) + 1) ^ 3 := by
      nlinarith [mul_nonneg (mul_nonneg core_arithmetic_exists_lem_828 core_arithmetic_exists_lem_828) core_arithmetic_exists_lem_828, mul_nonneg core_arithmetic_exists_lem_828 core_arithmetic_exists_lem_828]
    rw [Int.cast_mul, Int.cast_natCast, abs_mul, Real.log_mul hnpos.ne' (by positivity),
      Nat.abs_cast, hB]
    nlinarith [mul_le_mul_of_nonneg_left (add_le_add h_log_eq_hyp_6 h_log_hyp_368) hA,
      mul_le_mul_of_nonneg_left val_fld_5668 hA, mul_le_mul_of_nonneg_right matrix_linear_eq_of_mvpoly_poly_lem_444
          (by linarith : 0 ≤ Arithmetic2.WittSubspaceNs70.discrLogAbsDef_6 F)]
  · have h_le_hyp_8874 : (1 : ℝ) ≤ (Ideal.absNorm (Ideal.span {c}) : ℝ) := by
      exact_mod_cast Nat.one_le_iff_ne_zero.2 h_lt_hyp_468
    have hX1 : 1 ≤ (d : ℝ) * ((Ideal.absNorm (Ideal.span {c}) : ℝ) * H ^ d) :=
      one_le_mul_of_one_le_of_one_le core_arithmetic_eq_lem_3242 (one_le_mul_of_one_le_of_one_le h_le_hyp_8874 (one_le_pow₀ h_le_hyp_1782))
    have h_log_hyp_424 : Real.log (Ideal.absNorm (Ideal.span {c}) : ℝ) ≤ d * Arithmetic2.WittSubspaceNs70.logHeightFinrankDef_2 c := by
      rw [Arithmetic2.WittSubspaceNs70.logHeightFinrankDef_2, ← Real.log_pow]
      exact Real.log_le_log (by linarith) (ideal_norm_ideal_finrank_le_lem_14 c)
    have h_log_le_hyp_836 := Real.log_le_sub_one_of_pos (by linarith : (0 : ℝ) < d)
    have matrix_linear_eq_of_mvpoly_poly_lem_444 : (d : ℝ) * (d + 4) ≤ 100 * ((d : ℝ) + 1) ^ 3 := by
      nlinarith [mul_nonneg (mul_nonneg core_arithmetic_exists_lem_828 core_arithmetic_exists_lem_828) core_arithmetic_exists_lem_828, mul_nonneg core_arithmetic_exists_lem_828 core_arithmetic_exists_lem_828]
    rw [Arithmetic2.WittSubspaceNs70.logHeightFinrankDef_2, hB]
    calc Real.log (max 1 (house (s : F)))
        ≤ Real.log ((d : ℝ) * ((Ideal.absNorm (Ideal.span {c}) : ℝ) * H ^ d)) :=
          Real.log_le_log (by positivity) (max_le hX1 hs)
      _ = Real.log d + Real.log (Ideal.absNorm (Ideal.span {c}) : ℝ) + d * Real.log H := by
          rw [Real.log_mul (by positivity) (by positivity),
            Real.log_mul (by positivity) (by positivity), Real.log_pow]
          ring
      _ ≤ _ := by
          nlinarith [mul_le_mul_of_nonneg_left h_log_hyp_368 core_arithmetic_exists_lem_828, mul_le_mul_of_nonneg_left val_fld_5668 core_arithmetic_exists_lem_828,
            mul_le_mul_of_nonneg_right matrix_linear_eq_of_mvpoly_poly_lem_444 (by linarith : 0 ≤ Arithmetic2.WittSubspaceNs70.discrLogAbsDef_6 F)]

end ExplicitBounds.WittSubspaceComplexNs
