import Proofs.NumberField.NumberFieldIdealNorm
import Proofs.NumberField.NumberFieldPlaceFinrankLe77
import Proofs.IntermediateField.IntermediateFieldNumberFieldPlaceLe54
import Proofs.NumberField.NumberFieldPlaceFinrankLe82
import Proofs.NumberField.NumberFieldMvpolyFinrank128
import Proofs.NumberField.NumberFieldCard3
import Proofs.MvPolynomial.MvpolyCard4
import Proofs.WittVector.WittNumberFieldMvpoly52
import Proofs.Submodule.FinrankSubmoduleZmod2
import Proofs.Measure.MeasureFilterNnreal5
import Proofs.WittVector.WittMvpolySubmodule34
import Proofs.MvPolynomial.MvpolySubmodulePrimeNeZero
import Proofs.Prime.CoprimeLogFinset
import Proofs.NumberField.NumberFieldFinrankIdeal23
import Proofs.Prime.Coprime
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

namespace aux_sym_4781.AuxNs3872

open NumberField Module

variable {F : Type} [Field F] [NumberField F]

private theorem aux_le_lem_5121 (m : ℤ) (y : F) (k : ℕ) :
    house ((m : F) * y ^ k) ≤ |(m : ℝ)| * max 1 (house y) ^ k := by
  refine (house_mul_le _ _).trans ?_
  rw [house_intCast, Int.cast_abs, house_pow]
  exact mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (house_nonneg y) (le_max_right _ _) k)
    (abs_nonneg _)

private theorem finrank_ideal_le_lem_10 (c : 𝓞 F) :
    ((Ideal.absNorm (Ideal.span {c}) : ℕ) : ℝ) ≤ max 1 (house (c : F)) ^ finrank ℚ F := by
  rw [Ideal.absNorm_span_singleton, Nat.cast_natAbs, Int.cast_abs,
    ← AuxNs6657.alg_hom_complex_eq_lem_20,
    ← AuxNs6657.finrank_alg_hom_eq_lem_7, ← Finset.card_univ, ← Finset.prod_const]
  exact Finset.prod_le_prod₀ (fun _ _ => norm_nonneg _) fun σ _ =>
    (norm_embedding_le_house _ σ.toRingHom).trans (le_max_right _ _)

private theorem finrank_le_lem_70 (θ : 𝓞 F) (pb : PowerBasis ℚ F) (hpb : pb.gen = θ)
    (n : ℤ) (hn : (n : ℚ) = Algebra.discr ℚ pb.basis) (x : 𝓞 F) (ν : ℤ) (hν : 0 < ν) :
    ∃ s w : 𝓞 F, (n : 𝓞 F) * x = s + (ν : 𝓞 F) * w ∧
      house (s : F) ≤ finrank ℚ F * ((ν : ℝ) * max 1 (house (θ : F)) ^ finrank ℚ F) := by
  have hθ : IsIntegral ℤ (θ : F) := θ.isIntegral_coe
  have hmem := Algebra.discr_mul_isIntegral_mem_adjoin ℚ (B := pb) (hpb ▸ hθ) x.isIntegral_coe
  rw [hpb, Algebra.adjoin_singleton_eq_range_aeval] at hmem
  obtain ⟨p, hp⟩ := hmem
  have h_step_16576 : (minpoly ℤ (θ : F)).Monic := minpoly.monic hθ
  set q := p %ₘ minpoly ℤ (θ : F)
  have aux_sym_8921 : q.natDegree < finrank ℚ F := by
    refine (Polynomial.natDegree_modByMonic_lt p h_step_16576 (minpoly.ne_one ℤ _)).trans_le ?_
    rw [← h_step_16576.natDegree_map (algebraMap ℤ ℚ),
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
  · rw [← hq, Polynomial.aeval_eq_sum_range' aux_sym_8921, Finset.mul_sum, ← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl fun i _ => ?_
    conv_lhs => rw [← Int.mul_ediv_add_emod (q.coeff i) ν]
    ring
  · push_cast
    refine (house_sum_le_sum_house _ _).trans ?_
    calc _ ≤ ∑ _i ∈ Finset.range (finrank ℚ F), (ν : ℝ) * max 1 (house (θ : F)) ^ finrank ℚ F :=
          Finset.sum_le_sum fun i hi => (aux_le_lem_5121 _ _ _).trans <| by
            have h0 : 0 ≤ q.coeff i % ν := Int.emod_nonneg _ hν.ne'
            gcongr
            · rw [abs_of_nonneg (by exact_mod_cast h0)]
              exact_mod_cast (Int.emod_lt_of_pos _ hν).le
            · exact le_max_left _ _
            · exact (Finset.mem_range.1 hi).le
      _ = _ := by rw [Finset.sum_const, Finset.card_range, nsmul_eq_mul]

private theorem finrank_log_le_of_sqrt_lem {x : ℝ}
    (hx : x ≤ Real.sqrt |(discr F : ℝ)| * 2 ^ finrank ℚ F + 2) :
    Real.log (max 1 x) ≤ (finrank ℚ F + 3) * aux_sym_5167.aux_sym_349.aux_sym_7133 F := by
  have hD : (1 : ℝ) ≤ |(discr F : ℝ)| := by exact_mod_cast Int.one_le_abs (discr_ne_zero F)
  have hsq : 1 ≤ Real.sqrt |(discr F : ℝ)| := Real.one_le_sqrt.2 hD
  have h2 : (1 : ℝ) ≤ 2 ^ finrank ℚ F := one_le_pow₀ one_le_two
  have hle : max 1 x ≤ 2 ^ (finrank ℚ F + 2) * Real.sqrt |(discr F : ℝ)| := by
    rw [pow_add]
    exact max_le (by nlinarith) (by nlinarith)
  have aux_sym_5417 : Real.log (2 ^ (finrank ℚ F + 2) * Real.sqrt |(discr F : ℝ)|) =
      (finrank ℚ F + 2) * Real.log 2 + Real.log |(discr F : ℝ)| / 2 := by
    rw [Real.log_mul (by positivity) (by positivity), Real.log_pow, Real.log_sqrt (abs_nonneg _)]
    push_cast
    ring
  have h := (Real.log_le_log (by positivity) hle).trans_eq aux_sym_5417
  have h_step_11388 : Real.log 2 ≤ 1 := by linarith [Real.log_two_lt_d9]
  have h_step_41001 : 0 ≤ Real.log |(discr F : ℝ)| := Real.log_nonneg hD
  have hd : (0 : ℝ) ≤ finrank ℚ F := Nat.cast_nonneg _
  unfold aux_sym_5167.aux_sym_349.aux_sym_7133
  nlinarith [mul_le_mul_of_nonneg_left h_step_11388 (by positivity : (0 : ℝ) ≤ finrank ℚ F + 2),
    mul_nonneg hd h_step_41001]

theorem aux_sym_7186 {F : Type} [Field F] [NumberField F] (a c : 𝓞 F) (hc : c ≠ 0) :
    ∃ (s t : 𝓞 F) (M₀ : ℤ), M₀ ≠ 0 ∧ s * a + t * c = M₀ ∧
      Real.log |(M₀ : ℝ)| ≤ Real.log (Ideal.absNorm (Ideal.span {a, c}) : ℝ) +
        auxDef_12330 (finrank ℚ F) * aux_sym_5167.aux_sym_349.aux_sym_7133 F ∧
      aux_sym_5167.aux_sym_349.aux_sym_2211 s ≤ finrank ℚ F * aux_sym_5167.aux_sym_349.aux_sym_2211 c + auxDef_12330 (finrank ℚ F) * aux_sym_5167.aux_sym_349.aux_sym_7133 F := by
  obtain ⟨θ, hθ, h_step_10994⟩ := AuxNs6657.intermediate_field_finrank_le_of_number_field_lem_5 F
  obtain ⟨pb, hpb⟩ := AuxNs6657.eq_of_intermediate_field_number_field_lem_5 (θ : F) hθ
  obtain ⟨n, hn⟩ := AuxNs6657.eq_of_number_field_lem_24 pb (hpb ▸ θ.isIntegral_coe)
  set d := finrank ℚ F
  set H := max 1 (house (θ : F))
  have h_step_6656 : 1 ≤ H := le_max_left _ _
  have hnle : |(n : ℝ)| ≤ (2 * H) ^ (2 * (d * d)) := by
    simpa [← pb.finrank] using
      AuxNs6657.aux_le_lem_1392 pb n hn H h_step_6656 (hpb ▸ le_max_right _ _)
  have aux_sym_1930 : n ≠ 0 := by
    rintro rfl
    exact Algebra.discr_not_zero_of_basis ℚ pb.basis (by rw [← hn, Int.cast_zero])
  have aux_sym_6804 : Ideal.absNorm (Ideal.span {a, c}) ≠ 0 := by
    rw [Ne, Ideal.absNorm_eq_zero_iff]
    exact fun h => hc (by simpa [h] using (Ideal.subset_span (by simp) : c ∈ Ideal.span {a, c}))
  have h_step_12390 : Ideal.absNorm (Ideal.span {c}) ≠ 0 := by
    rwa [Ne, Ideal.absNorm_eq_zero_iff, Ideal.span_singleton_eq_bot]
  obtain ⟨s₀, t₀, hst⟩ := Ideal.mem_span_pair.1 (Ideal.absNorm_mem (Ideal.span {a, c}))
  obtain ⟨g, hg⟩ := Ideal.mem_span_singleton'.1 (Ideal.absNorm_mem (Ideal.span {c}))
  obtain ⟨s, w, h_step_12413, hs⟩ := finrank_le_lem_70 θ pb hpb n hn s₀
    (Ideal.absNorm (Ideal.span {c}) : ℤ) (by exact_mod_cast Nat.pos_of_ne_zero h_step_12390)
  push_cast at h_step_12413 hs
  have h_step_39491 : Real.log H ≤ (d + 3) * aux_sym_5167.aux_sym_349.aux_sym_7133 F := finrank_log_le_of_sqrt_lem h_step_10994
  have aux_sym_9303 : 1 ≤ aux_sym_5167.aux_sym_349.aux_sym_7133 F := by
    unfold aux_sym_5167.aux_sym_349.aux_sym_7133
    linarith [Real.log_nonneg (by exact_mod_cast Int.one_le_abs (discr_ne_zero F) :
      (1 : ℝ) ≤ |(discr F : ℝ)|)]
  have aux_sym_6653 : (0 : ℝ) ≤ d := Nat.cast_nonneg _
  have aux_sym_1538 : (1 : ℝ) ≤ d := by exact_mod_cast Module.finrank_pos
  have h_step_11388 : Real.log 2 ≤ 1 := by linarith [Real.log_two_lt_d9]
  have hB : (auxDef_12330 d : ℝ) = 100 * ((d : ℝ) + 1) ^ 3 := by
    simp [auxDef_12330]
  refine ⟨s, n * t₀ + g * w * a, n * Ideal.absNorm (Ideal.span {a, c}), ?_, ?_, ?_, ?_⟩
  · exact mul_ne_zero aux_sym_1930 (by exact_mod_cast aux_sym_6804)
  · push_cast
    linear_combination (n : 𝓞 F) * hst - a * h_step_12413 + w * a * hg
  · have hnpos : 0 < |(n : ℝ)| := abs_pos.2 (by exact_mod_cast aux_sym_1930)
    have h_step_31351 : Real.log |(n : ℝ)| ≤ 2 * (d * d) * (Real.log 2 + Real.log H) := by
      have := Real.log_le_log hnpos hnle
      rwa [Real.log_pow, Real.log_mul two_ne_zero (by positivity), Nat.cast_mul, Nat.cast_mul,
        Nat.cast_ofNat] at this
    have hA : (0 : ℝ) ≤ 2 * (d * d) := by positivity
    have aux_sym_8159 : 2 * ((d : ℝ) * d) * (d + 4) ≤ 100 * ((d : ℝ) + 1) ^ 3 := by
      nlinarith [mul_nonneg (mul_nonneg aux_sym_6653 aux_sym_6653) aux_sym_6653, mul_nonneg aux_sym_6653 aux_sym_6653]
    rw [Int.cast_mul, Int.cast_natCast, abs_mul, Real.log_mul hnpos.ne' (by positivity),
      Nat.abs_cast, hB]
    nlinarith [mul_le_mul_of_nonneg_left (add_le_add h_step_11388 h_step_39491) hA,
      mul_le_mul_of_nonneg_left aux_sym_9303 hA, mul_le_mul_of_nonneg_right aux_sym_8159
          (by linarith : 0 ≤ aux_sym_5167.aux_sym_349.aux_sym_7133 F)]
  · have h_step_31800 : (1 : ℝ) ≤ (Ideal.absNorm (Ideal.span {c}) : ℝ) := by
      exact_mod_cast Nat.one_le_iff_ne_zero.2 h_step_12390
    have hX1 : 1 ≤ (d : ℝ) * ((Ideal.absNorm (Ideal.span {c}) : ℝ) * H ^ d) :=
      one_le_mul_of_one_le_of_one_le aux_sym_1538 (one_le_mul_of_one_le_of_one_le h_step_31800 (one_le_pow₀ h_step_6656))
    have h_step_43566 : Real.log (Ideal.absNorm (Ideal.span {c}) : ℝ) ≤ d * aux_sym_5167.aux_sym_349.aux_sym_2211 c := by
      rw [aux_sym_5167.aux_sym_349.aux_sym_2211, ← Real.log_pow]
      exact Real.log_le_log (by linarith) (finrank_ideal_le_lem_10 c)
    have h_step_40286 := Real.log_le_sub_one_of_pos (by linarith : (0 : ℝ) < d)
    have aux_sym_8159 : (d : ℝ) * (d + 4) ≤ 100 * ((d : ℝ) + 1) ^ 3 := by
      nlinarith [mul_nonneg (mul_nonneg aux_sym_6653 aux_sym_6653) aux_sym_6653, mul_nonneg aux_sym_6653 aux_sym_6653]
    rw [aux_sym_5167.aux_sym_349.aux_sym_2211, hB]
    calc Real.log (max 1 (house (s : F)))
        ≤ Real.log ((d : ℝ) * ((Ideal.absNorm (Ideal.span {c}) : ℝ) * H ^ d)) :=
          Real.log_le_log (by positivity) (max_le hX1 hs)
      _ = Real.log d + Real.log (Ideal.absNorm (Ideal.span {c}) : ℝ) + d * Real.log H := by
          rw [Real.log_mul (by positivity) (by positivity),
            Real.log_mul (by positivity) (by positivity), Real.log_pow]
          ring
      _ ≤ _ := by
          nlinarith [mul_le_mul_of_nonneg_left h_step_39491 aux_sym_6653, mul_le_mul_of_nonneg_left aux_sym_9303 aux_sym_6653,
            mul_le_mul_of_nonneg_right aux_sym_8159 (by linarith : 0 ≤ aux_sym_5167.aux_sym_349.aux_sym_7133 F)]

end aux_sym_4781.AuxNs3872
