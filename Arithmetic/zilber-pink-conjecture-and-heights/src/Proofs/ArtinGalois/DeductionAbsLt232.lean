import Mathlib
import Proofs.ZetaLSeries.DeductionZetaLseriesEq
import Proofs.ArtinGalois.DeductionConvexMeasure12
import Proofs.ArtinGalois.DeductionAbsIdealExists
import Proofs.ArtinGalois.DeductionArtinGaloisMemPart2

namespace Deduction

namespace ArtinGaloisNs1706

namespace WittSubspaceNs1036

open NumberField NumberField.InfinitePlace

variable {K M : Type} [Field K] [NumberField K] [Field M] [NumberField M] [Algebra K M]
  [IsGalois K M]

private lemma abs_lt_lem_232 {a b c : ℝ} (h1 : 0 < a * b) (h2 : 0 < b * c) : 0 < a * c := by
  by_contra h
  push Not at h
  nlinarith [mul_pos h1 h2, mul_self_nonneg b]

private lemma abs_lt_lem_500 {x y : ℝ} (h : |y - x| < |y|) : 0 < x * y := by
  rcases lt_trichotomy y 0 with hy | hy | hy
  · rw [abs_of_neg hy] at h
    have h' := abs_lt.1 h
    nlinarith [h'.1, h'.2]
  · subst hy
    simp at h
    exact absurd h (not_lt.2 (abs_nonneg _))
  · rw [abs_of_pos hy] at h
    have h' := abs_lt.1 h
    nlinarith [h'.1, h'.2]

private lemma inf_place_lt_lem_6 (z : InfinitePlace K → K) (hz : ∀ v, z v ≠ 0) :
    ∃ t : K, ∀ v : {v : InfinitePlace K // v.IsReal},
      0 < embedding_of_isReal v.2 t * embedding_of_isReal v.2 (z v) := by
  obtain ⟨v₀, hv₀⟩ := Finite.exists_min (fun v : InfinitePlace K => v (z v))
  have hr : 0 < v₀ (z v₀) := v₀.pos_iff.2 (hz v₀)
  obtain ⟨t, ht⟩ := Metric.denseRange_iff.1 (denseRange_algebraMap_pi K)
    (fun v => WithAbs.toAbs v.1 (z v)) _ hr
  refine ⟨t, fun v => ?_⟩
  have h1 := (dist_le_pi_dist _ _ v.1).trans_lt ht
  have h2 : v.1 (z v.1 - t) < v.1 (z v.1) := by
    have e : dist (WithAbs.toAbs v.1.1 (z v.1))
        ((algebraMap K ((w : InfinitePlace K) → WithAbs w.1) t) v.1) = v.1 (z v.1 - t) := by
      rw [dist_eq_norm]
      exact WithAbs.norm_toAbs_eq _ _
    rw [e] at h1
    exact h1.trans_le (hv₀ v.1)
  rw [← norm_embedding_of_isReal v.2, ← norm_embedding_of_isReal v.2, map_sub,
    Real.norm_eq_abs, Real.norm_eq_abs] at h2
  exact abs_lt_lem_500 h2

private lemma inf_place_lt_lem_2 (z : InfinitePlace K → K) (hz : ∀ v, z v ≠ 0) :
    ∃ t : 𝓞 K, ∀ v : {v : InfinitePlace K // v.IsReal},
      0 < embedding_of_isReal v.2 (algebraMap (𝓞 K) K t) * embedding_of_isReal v.2 (z v) := by
  obtain ⟨t, ht⟩ := inf_place_lt_lem_6 z hz
  obtain ⟨x, y, hy, rfl⟩ := IsFractionRing.div_surjective (𝓞 K) t
  have hy0 : algebraMap (𝓞 K) K y ≠ 0 := fun h =>
    nonZeroDivisors.ne_zero hy ((IsFractionRing.injective (𝓞 K) K) (by rw [h, map_zero]))
  refine ⟨x * y, fun v => ?_⟩
  have coeff_ne_zero_of_val_lem : embedding_of_isReal v.2 (algebraMap (𝓞 K) K y) ≠ 0 := (map_ne_zero _).2 hy0
  have hsq : 0 < embedding_of_isReal v.2 (algebraMap (𝓞 K) K y) ^ 2 :=
    lt_of_le_of_ne (sq_nonneg _) (Ne.symm (pow_ne_zero 2 coeff_ne_zero_of_val_lem))
  have e : algebraMap (𝓞 K) K (x * y) =
      (algebraMap (𝓞 K) K x / algebraMap (𝓞 K) K y) * (algebraMap (𝓞 K) K y) ^ 2 := by
    rw [map_mul]
    field_simp
  rw [e, map_mul, map_pow, mul_right_comm]
  exact mul_pos (ht v) hsq

private lemma artin_galois_mem_of_ideal_lem_8 (p : Ideal (𝓞 K)) [hp : p.IsMaximal] (k : ℕ) (c : 𝓞 K)
    (hc : c ≠ 0) :
    ∃ n : ℕ, ∀ X : 𝓞 K, X - c ∈ p ^ n →
      ∃ x y : 𝓞 K, x ∉ p ∧ y ∉ p ∧ X * y = c * x ∧ x - y ∈ p ^ k := by
  have h_mem_hyp_2074 : Ideal.span {c} ≠ 0 := by
    rwa [Ne, Ideal.zero_eq_bot, Ideal.span_singleton_eq_bot]
  have hpu : ¬ IsUnit p := by
    rw [Ideal.isUnit_iff]
    exact hp.ne_top
  obtain ⟨v, J, matrix_eq_zero_lem_168, h_step_hyp_17692⟩ := WfDvdMonoid.max_power_factor' h_mem_hyp_2074 hpu
  rw [Ideal.dvd_iff_le, SetLike.not_le_iff_exists] at matrix_eq_zero_lem_168
  obtain ⟨z, hzJ, h_norm_lt_hyp_2⟩ := matrix_eq_zero_lem_168
  refine ⟨v + (k + 1), fun X hX => ?_⟩
  rw [pow_add] at hX
  have hmem : z * (X - c) ∈ Ideal.span {c} * p ^ (k + 1) := by
    have e : Ideal.span {c} * p ^ (k + 1) = J * (p ^ v * p ^ (k + 1)) := by
      rw [h_step_hyp_17692]
      ring
    rw [e]
    exact Ideal.mul_mem_mul hzJ hX
  obtain ⟨f, hf, hfe⟩ := Ideal.mem_span_singleton_mul.1 hmem
  have hfp : f ∈ p := Ideal.pow_le_self (Nat.succ_ne_zero k) hf
  refine ⟨z + f, z, fun h => h_norm_lt_hyp_2 ((Ideal.add_mem_iff_left p hfp).1 h), h_norm_lt_hyp_2, ?_, ?_⟩
  · linear_combination -hfe
  · rw [add_sub_cancel_left]
    exact Ideal.pow_le_pow_right (Nat.le_succ k) hf

private lemma artin_galois_mem_of_ideal_lem (S : Finset (Ideal (𝓞 K))) (hS : ∀ p ∈ S, p.IsMaximal)
    (k : Ideal (𝓞 K) → ℕ) (a : Ideal (𝓞 K) → Kˣ) :
    ∃ b : Kˣ, ∀ p ∈ S, b * (a p)⁻¹ ∈ IsAbsIdealExistsPred K p (k p) := by
  have hp0 : ∀ p ∈ S, p ≠ ⊥ := fun p hp =>
    haveI := hS p hp
    (Ideal.bot_lt_of_maximal p (RingOfIntegers.not_isField K)).ne'
  obtain ⟨D, hD⟩ := IsLocalization.exist_integer_multiples (nonZeroDivisors (𝓞 K)) S
    (fun p => (a p : K))
  choose! c hc using fun p (hp : p ∈ S) => RingHom.mem_rangeS.1 (hD p hp)
  have h_ne_zero_hyp_1494 : algebraMap (𝓞 K) K D ≠ 0 := fun h =>
    nonZeroDivisors.ne_zero D.2 ((IsFractionRing.injective (𝓞 K) K) (by rw [h, map_zero]))
  have h_le_hyp_15204 : ∀ p ∈ S, algebraMap (𝓞 K) K (c p) = algebraMap (𝓞 K) K D * (a p : K) :=
    fun p hp => by rw [hc p hp, Algebra.smul_def]
  have hc0 : ∀ p ∈ S, c p ≠ 0 := fun p hp h => by
    have := h_le_hyp_15204 p hp
    rw [h, map_zero] at this
    exact mul_ne_zero h_ne_zero_hyp_1494 (a p).ne_zero this.symm
  have hloc : ∀ p ∈ S, ∃ n : ℕ, ∀ X : 𝓞 K, X - c p ∈ p ^ n →
      ∃ x y : 𝓞 K, x ∉ p ∧ y ∉ p ∧ X * y = c p * x ∧ x - y ∈ p ^ k p := fun p hp =>
    haveI := hS p hp
    artin_galois_mem_of_ideal_lem_8 p (k p) (c p) (hc0 p hp)
  choose! n hn using hloc
  obtain ⟨X, hX⟩ := IsDedekindDomain.exists_forall_sub_mem_ideal (s := S) id n
    (fun p hp => Ideal.prime_of_isPrime (hp0 p hp) (hS p hp).isPrime)
    (fun i _ j _ hij => hij) (fun p => c p.1)
  by_cases h_step_hyp_61424 : X = 0
  · refine ⟨1, fun p hp => ?_⟩
    exfalso
    obtain ⟨x, y, hx, hy, hxy, -⟩ := hn p hp X (hX p hp)
    rw [h_step_hyp_61424, zero_mul, eq_comm, mul_eq_zero] at hxy
    rcases hxy with h | h
    · exact hc0 p hp h
    · exact hx (h ▸ p.zero_mem)
  · have core_arithmetic_eq_lem_712 : algebraMap (𝓞 K) K X ≠ 0 := fun h =>
      h_step_hyp_61424 ((IsFractionRing.injective (𝓞 K) K) (by rw [h, map_zero]))
    refine ⟨Units.mk0 _ (div_ne_zero core_arithmetic_eq_lem_712 h_ne_zero_hyp_1494), fun p hp => ?_⟩
    obtain ⟨x, y, hx, hy, hxy, hk⟩ := hn p hp X (hX p hp)
    apply Subgroup.subset_closure
    refine ⟨x, y, hx, hy, ?_, hk⟩
    have e := congrArg (algebraMap (𝓞 K) K) hxy
    rw [map_mul, map_mul, h_le_hyp_15204 p hp] at e
    have hap := (a p).ne_zero
    show algebraMap (𝓞 K) K X / algebraMap (𝓞 K) K D * ((a p)⁻¹ : Kˣ) * algebraMap (𝓞 K) K y =
      algebraMap (𝓞 K) K x
    rw [Units.val_inv_eq_inv_val]
    field_simp
    linear_combination e

theorem witt_subspace_le_of_matrix_zmod_lem (S : Finset (Ideal (𝓞 K))) (hS : ∀ p ∈ S, p.IsMaximal)
    (k : Ideal (𝓞 K) → ℕ) (a : Ideal (𝓞 K) → Kˣ) (s : {v : InfinitePlace K // v.IsReal} → Kˣ) :
    ∃ b : Kˣ, (∀ p ∈ S, b * (a p)⁻¹ ∈ IsAbsIdealExistsPred K p (k p)) ∧
      ∀ v : {v : InfinitePlace K // v.IsReal},
        (0 < embedding_of_isReal v.2 (b : K) ↔ 0 < embedding_of_isReal v.2 (s v : K)) := by
  classical
  have hp0 : ∀ p ∈ S, p ≠ ⊥ := fun p hp =>
    haveI := hS p hp
    (Ideal.bot_lt_of_maximal p (RingOfIntegers.not_isField K)).ne'
  obtain ⟨B, hB⟩ := artin_galois_mem_of_ideal_lem S hS k a
  let z : InfinitePlace K → K := fun v => if h : v.IsReal then (s ⟨v, h⟩ : K) / (B : K) else 1
  have hz : ∀ v, z v ≠ 0 := by
    intro v
    simp only [z]
    split_ifs
    · exact div_ne_zero (s _).ne_zero B.ne_zero
    · exact one_ne_zero
  obtain ⟨t, ht⟩ := inf_place_lt_lem_2 z hz
  set N : ℕ := ∏ q ∈ S, Ideal.absNorm (q ^ (k q + 1)) with h_step_hyp_57466
  have val_fld_4070 : N ≠ 0 := Finset.prod_ne_zero_iff.2 fun q hq => by
    rw [Ne, Ideal.absNorm_eq_zero_iff]
    exact pow_ne_zero _ (hp0 q hq)
  have h_ideal_mem_hyp_20 : ∀ p ∈ S, (N : 𝓞 K) ∈ p ^ (k p + 1) := fun p hp => by
    rw [h_step_hyp_57466, Nat.cast_prod]
    exact Ideal.mem_of_dvd _ (Finset.dvd_prod_of_mem _ hp) (Ideal.absNorm_mem _)
  have hσ : ∀ v : {v : InfinitePlace K // v.IsReal},
      embedding_of_isReal v.2 (algebraMap (𝓞 K) K t) ≠ 0 := fun v h => by
    have := ht v
    rw [h, zero_mul] at this
    exact lt_irrefl _ this
  have h_le_hyp_1950 : (0 : ℝ) < N := by exact_mod_cast Nat.pos_of_ne_zero val_fld_4070
  have matrix_linear_eq_of_mvpoly_poly_lem_12 : ∀ᶠ m : ℕ in Filter.atTop, ∀ v : {v : InfinitePlace K // v.IsReal},
      1 < (m : ℝ) * N * |embedding_of_isReal v.2 (algebraMap (𝓞 K) K t)| := by
    rw [Filter.eventually_all]
    intro v
    have hpos : 0 < (N : ℝ) * |embedding_of_isReal v.2 (algebraMap (𝓞 K) K t)| :=
      mul_pos h_le_hyp_1950 (abs_pos.2 (hσ v))
    obtain ⟨m₀, hm₀⟩ := exists_nat_gt ((N : ℝ) * |embedding_of_isReal v.2 (algebraMap (𝓞 K) K t)|)⁻¹
    refine Filter.eventually_atTop.2 ⟨m₀, fun m hm => ?_⟩
    have hlt : ((N : ℝ) * |embedding_of_isReal v.2 (algebraMap (𝓞 K) K t)|)⁻¹ < m :=
      hm₀.trans_le (by exact_mod_cast hm)
    calc (1 : ℝ) = ((N : ℝ) * |embedding_of_isReal v.2 (algebraMap (𝓞 K) K t)|)⁻¹ *
          ((N : ℝ) * |embedding_of_isReal v.2 (algebraMap (𝓞 K) K t)|) :=
          (inv_mul_cancel₀ hpos.ne').symm
      _ < m * ((N : ℝ) * |embedding_of_isReal v.2 (algebraMap (𝓞 K) K t)|) :=
          mul_lt_mul_of_pos_right hlt hpos
      _ = m * N * |embedding_of_isReal v.2 (algebraMap (𝓞 K) K t)| := by ring
  obtain ⟨m₀, hm₀⟩ := Filter.eventually_atTop.1 matrix_linear_eq_of_mvpoly_poly_lem_12
  have key : ∃ m : ℕ, (∀ v : {v : InfinitePlace K // v.IsReal},
      1 < (m : ℝ) * N * |embedding_of_isReal v.2 (algebraMap (𝓞 K) K t)|) ∧
      (1 + (N : 𝓞 K) * m * t) ≠ 0 := by
    by_cases h : (1 + (N : 𝓞 K) * m₀ * t) = 0
    · refine ⟨2 * m₀, hm₀ _ (by omega), fun h2 => ?_⟩
      have e : (1 : 𝓞 K) + N * ((2 * m₀ : ℕ) : 𝓞 K) * t = 2 * (1 + N * m₀ * t) - 1 := by
        push_cast
        ring
      rw [e, h] at h2
      simp at h2
    · exact ⟨m₀, hm₀ _ le_rfl, h⟩
  obtain ⟨m, hm, hw0⟩ := key
  set w : 𝓞 K := 1 + (N : 𝓞 K) * m * t with hw
  have hwK : algebraMap (𝓞 K) K w ≠ 0 := fun h =>
    hw0 ((IsFractionRing.injective (𝓞 K) K) (by rw [h, map_zero]))
  refine ⟨B * Units.mk0 _ hwK, fun p hp => ?_, fun v => ?_⟩
  · have hw1 : w - 1 ∈ p ^ (k p + 1) := by
      have e : w - 1 = (N : 𝓞 K) * (m * t) := by
        rw [hw]
        ring
      rw [e]
      exact Ideal.mul_mem_right _ _ (h_ideal_mem_hyp_20 p hp)
    have h_mem_hyp_838 : w - 1 ∈ p := Ideal.pow_le_self (Nat.succ_ne_zero _) hw1
    have h_ne_hyp_374 : (1 : 𝓞 K) ∉ p := fun h => (hS p hp).ne_top ((Ideal.eq_top_iff_one _).2 h)
    have hwc : Units.mk0 _ hwK ∈ IsAbsIdealExistsPred K p (k p) := by
      apply Subgroup.subset_closure
      refine ⟨w, 1, fun h => h_ne_hyp_374 ?_, h_ne_hyp_374, ?_, Ideal.pow_le_pow_right (Nat.le_succ _) hw1⟩
      · have := p.sub_mem h h_mem_hyp_838
        rwa [sub_sub_cancel] at this
      · show algebraMap (𝓞 K) K w * algebraMap (𝓞 K) K 1 = algebraMap (𝓞 K) K w
        rw [map_one, mul_one]
    rw [mul_comm B, mul_assoc]
    exact mul_mem hwc (hB p hp)
  · have h_step_hyp_43952 : embedding_of_isReal v.2 (algebraMap (𝓞 K) K w) =
        1 + N * m * embedding_of_isReal v.2 (algebraMap (𝓞 K) K t) := by
      rw [hw]
      simp
    have h1 : 0 < embedding_of_isReal v.2 (algebraMap (𝓞 K) K w) *
        embedding_of_isReal v.2 (algebraMap (𝓞 K) K t) := by
      rw [h_step_hyp_43952]
      have habs := abs_pos.2 (hσ v)
      have hq : (m : ℝ) * N * |embedding_of_isReal v.2 (algebraMap (𝓞 K) K t)| *
          |embedding_of_isReal v.2 (algebraMap (𝓞 K) K t)| =
          (m : ℝ) * N * (embedding_of_isReal v.2 (algebraMap (𝓞 K) K t) *
            embedding_of_isReal v.2 (algebraMap (𝓞 K) K t)) := by
        rw [mul_assoc _ |_|, abs_mul_abs_self]
      nlinarith [mul_lt_mul_of_pos_right (hm v) habs,
        neg_abs_le (embedding_of_isReal v.2 (algebraMap (𝓞 K) K t))]
    have h2 := ht v
    have witt_subspace_prop_lem_538 : z v.1 = (s v : K) / (B : K) := by
      simp [z, v.2]
    rw [witt_subspace_prop_lem_538, map_div₀] at h2
    have h3 := abs_lt_lem_232 h1 h2
    have hB0 : embedding_of_isReal v.2 (B : K) ≠ 0 := (map_ne_zero _).2 B.ne_zero
    apply pos_iff_pos_of_mul_pos
    have e : embedding_of_isReal v.2 ((B * Units.mk0 _ hwK : Kˣ) : K) *
        embedding_of_isReal v.2 (s v : K) =
        embedding_of_isReal v.2 (B : K) ^ 2 * (embedding_of_isReal v.2 (algebraMap (𝓞 K) K w) *
          (embedding_of_isReal v.2 (s v : K) / embedding_of_isReal v.2 (B : K))) := by
      rw [Units.val_mul, Units.val_mk0, map_mul]
      field_simp
    rw [e]
    exact mul_pos (lt_of_le_of_ne (sq_nonneg _) (Ne.symm (pow_ne_zero 2 hB0))) h3

end WittSubspaceNs1036

end ArtinGaloisNs1706

end Deduction
