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

private noncomputable def card_le_of_mvpoly_poly_lem_20 (v : IsDedekindDomain.HeightOneSpectrum (𝓞 K)) (x : K) : ℤ :=
  FractionalIdeal.count K v (FractionalIdeal.spanSingleton (nonZeroDivisors (𝓞 K)) x)

private theorem core_arithmetic_eq_lem_9190 (v : IsDedekindDomain.HeightOneSpectrum (𝓞 K)) {x y : K} (hx : x ≠ 0)
    (hy : y ≠ 0) : card_le_of_mvpoly_poly_lem_20 v (x * y) = card_le_of_mvpoly_poly_lem_20 v x + card_le_of_mvpoly_poly_lem_20 v y := by
  unfold card_le_of_mvpoly_poly_lem_20
  rw [← FractionalIdeal.spanSingleton_mul_spanSingleton,
    FractionalIdeal.count_mul K v (by rwa [Ne, FractionalIdeal.spanSingleton_eq_zero_iff])
      (by rwa [Ne, FractionalIdeal.spanSingleton_eq_zero_iff])]

private theorem ideal_eq_of_prime_spectrum_lem_40 (v : IsDedekindDomain.HeightOneSpectrum (𝓞 K)) {r : 𝓞 K}
    (hr : r ≠ 0) : card_le_of_mvpoly_poly_lem_20 v (algebraMap (𝓞 K) K r) =
      ((Associates.mk v.asIdeal).count (Associates.mk (Ideal.span {r})).factors : ℤ) := by
  unfold card_le_of_mvpoly_poly_lem_20
  rw [← FractionalIdeal.coeIdeal_span_singleton,
    FractionalIdeal.count_coe K v (by simpa using hr)]

private theorem artin_galois_eq_zero_of_prime_spectrum_ideal_lem_2 (v : IsDedekindDomain.HeightOneSpectrum (𝓞 K)) {r : 𝓞 K}
    (hr : r ∉ v.asIdeal) : card_le_of_mvpoly_poly_lem_20 v (algebraMap (𝓞 K) K r) = 0 := by
  have hr0 : r ≠ 0 := fun h => hr (h ▸ v.asIdeal.zero_mem)
  rw [ideal_eq_of_prime_spectrum_lem_40 v hr0, Nat.cast_eq_zero]
  by_contra h
  have hs : Ideal.span {r} ≠ 0 := by simpa using hr0
  have := (Associates.count_ne_zero_iff_dvd hs v.irreducible).1 h
  rw [Ideal.dvd_iff_le, Ideal.span_singleton_le_iff_mem] at this
  exact hr this

private theorem ideal_exists_of_prime_spectrum_lem_8 (v : IsDedekindDomain.HeightOneSpectrum (𝓞 K)) (J : Ideal (𝓞 M))
    (matrix_eq_zero_lem_168 : J ≠ ⊥) : ∃ m : ℕ, FractionalIdeal.count K v
      ((Ideal.relNorm (𝓞 K) J : Ideal (𝓞 K)) : FractionalIdeal (nonZeroDivisors (𝓞 K)) K) =
      ((v.asIdeal.inertiaDegIn (𝓞 M) : ℕ) : ℤ) * m ∧
      (m ≠ 0 → ∃ Q : Ideal (𝓞 M), Q.IsMaximal ∧ Q.LiesOver v.asIdeal ∧ J ≤ Q) := by
  induction J using UniqueFactorizationMonoid.induction_on_prime with
  | h₁ => exact absurd rfl matrix_eq_zero_lem_168
  | h₂ x hx =>
    rw [Ideal.isUnit_iff] at hx
    subst hx
    refine ⟨0, ?_, fun h => absurd rfl h⟩
    rw [Ideal.relNorm_top, FractionalIdeal.coeIdeal_top, FractionalIdeal.count_one]
    simp
  | h₃ a p ha hp ih =>
    obtain ⟨m, hm, h_le_hyp_11174⟩ := ih ha
    have hp0 : p ≠ ⊥ := hp.ne_zero
    have hpr : p.IsPrime := (Ideal.prime_iff_isPrime hp0).1 hp
    have matrix_linear_eq_lem_7668 : p.IsMaximal := hpr.isMaximal hp0
    have : p.LiesOver (p.under (𝓞 K)) := ⟨rfl⟩
    have hu0 : p.under (𝓞 K) ≠ ⊥ := by
      intro h
      have : p.LiesOver (⊥ : Ideal (𝓞 K)) := ⟨h.symm⟩
      exact hp0 (Ideal.eq_bot_of_liesOver_bot (𝓞 K) p)
    let w : IsDedekindDomain.HeightOneSpectrum (𝓞 K) := ⟨p.under (𝓞 K), inferInstance, hu0⟩
    have hrel : Ideal.relNorm (𝓞 K) p = w.asIdeal ^ p.inertiaDeg (𝓞 K) :=
      Ideal.relNorm_eq_pow_of_isMaximal p (p.under (𝓞 K))
    have hne1 : ((Ideal.relNorm (𝓞 K) p : Ideal (𝓞 K)) :
        FractionalIdeal (nonZeroDivisors (𝓞 K)) K) ≠ 0 := by
      rw [FractionalIdeal.coeIdeal_ne_zero, Ne, Ideal.relNorm_eq_bot_iff]; exact hp0
    have hne2 : ((Ideal.relNorm (𝓞 K) a : Ideal (𝓞 K)) :
        FractionalIdeal (nonZeroDivisors (𝓞 K)) K) ≠ 0 := by
      rw [FractionalIdeal.coeIdeal_ne_zero, Ne, Ideal.relNorm_eq_bot_iff]; exact ha
    rw [map_mul, FractionalIdeal.coeIdeal_mul, FractionalIdeal.count_mul K v hne1 hne2, hm,
      hrel, FractionalIdeal.coeIdeal_pow, FractionalIdeal.count_pow]
    classical
    rw [FractionalIdeal.count_maximal K v w]
    by_cases hw : w = v
    · have : p.LiesOver v.asIdeal := ⟨by rw [← hw]⟩
      have hf : v.asIdeal.inertiaDegIn (𝓞 M) = p.inertiaDeg (𝓞 K) :=
        Ideal.inertiaDegIn_eq_inertiaDeg v.asIdeal p Gal(M/K)
      refine ⟨m + 1, ?_, fun _ => ⟨p, matrix_linear_eq_lem_7668, inferInstance, Ideal.mul_le_left⟩⟩
      simp only [hw, ↓reduceIte]
      rw [hf]
      push_cast
      ring
    · refine ⟨m, ?_, fun h => ?_⟩
      · simp [hw]
      · obtain ⟨Q, hQ, h_eq_hyp_7032, h_le_hyp_7376⟩ := h_le_hyp_11174 h
        exact ⟨Q, hQ, h_eq_hyp_7032, le_trans Ideal.mul_le_right h_le_hyp_7376⟩

private theorem abs_eq_lem_1148 (v : IsDedekindDomain.HeightOneSpectrum (𝓞 K)) (x : Kˣ) (n : ℤ) :
    card_le_of_mvpoly_poly_lem_20 v ((x ^ n : Kˣ) : K) = n * card_le_of_mvpoly_poly_lem_20 v (x : K) := by
  unfold card_le_of_mvpoly_poly_lem_20
  cases n with
  | ofNat n =>
    rw [Int.ofNat_eq_natCast, zpow_natCast, Units.val_pow_eq_pow_val,
      ← FractionalIdeal.spanSingleton_pow, FractionalIdeal.count_pow]
  | negSucc n =>
    rw [zpow_negSucc, Units.val_inv_eq_inv_val, Units.val_pow_eq_pow_val,
      ← FractionalIdeal.spanSingleton_inv, ← FractionalIdeal.spanSingleton_pow,
      FractionalIdeal.count_inv, FractionalIdeal.count_pow, Int.negSucc_eq]
    push_cast
    ring

private theorem ideal_exists_of_prime_spectrum_lem_12 (v : IsDedekindDomain.HeightOneSpectrum (𝓞 K)) {r : 𝓞 M}
    (hr : r ≠ 0) : ∃ m : ℕ,
      card_le_of_mvpoly_poly_lem_20 v (algebraMap (𝓞 K) K (Algebra.intNorm (𝓞 K) (𝓞 M) r)) =
        ((v.asIdeal.inertiaDegIn (𝓞 M) : ℕ) : ℤ) * m ∧
      (m ≠ 0 → ∃ Q : Ideal (𝓞 M), Q.IsMaximal ∧ Q.LiesOver v.asIdeal ∧ r ∈ Q) := by
  unfold card_le_of_mvpoly_poly_lem_20
  rw [← FractionalIdeal.coeIdeal_span_singleton, ← Ideal.relNorm_singleton]
  obtain ⟨m, hm, hQ⟩ := ideal_exists_of_prime_spectrum_lem_8 (M := M) v (Ideal.span {r}) (by simpa using hr)
  refine ⟨m, hm, fun h => ?_⟩
  obtain ⟨Q, h1, h2, h3⟩ := hQ h
  exact ⟨Q, h1, h2, (Ideal.span_singleton_le_iff_mem Q).1 h3⟩

omit [IsGalois K M] in
private theorem artin_galois_eq_lem_806 (r : 𝓞 M) :
    Algebra.norm K (algebraMap (𝓞 M) M r) =
      algebraMap (𝓞 K) K (Algebra.intNorm (𝓞 K) (𝓞 M) r) :=
  (Algebra.algebraMap_intNorm (L := M) r).symm

private theorem ideal_dvd_of_prime_spectrum_lem_10 (v : IsDedekindDomain.HeightOneSpectrum (𝓞 K)) (y : Mˣ) :
    ((v.asIdeal.inertiaDegIn (𝓞 M) : ℕ) : ℤ) ∣ card_le_of_mvpoly_poly_lem_20 v (Algebra.norm K (y : M)) := by
  obtain ⟨x, z, hz, hxz⟩ := IsFractionRing.div_surjective (𝓞 M) (y : M)
  have h_step_hyp_21172 : z ≠ 0 := nonZeroDivisors.ne_zero hz
  have h_step_hyp_58938 : algebraMap (𝓞 M) M z ≠ 0 := by simpa using h_step_hyp_21172
  have h_eq_hyp_5756 : (y : M) * algebraMap (𝓞 M) M z = algebraMap (𝓞 M) M x := by
    rw [← hxz]; field_simp
  have hx0 : x ≠ 0 := by
    rintro rfl
    rw [map_zero] at h_eq_hyp_5756
    exact mul_ne_zero y.ne_zero h_step_hyp_58938 h_eq_hyp_5756
  have hN := congrArg (Algebra.norm K) h_eq_hyp_5756
  rw [map_mul, artin_galois_eq_lem_806, artin_galois_eq_lem_806] at hN
  have hc := core_arithmetic_eq_lem_9190 v (x := Algebra.norm K (y : M))
    (y := algebraMap (𝓞 K) K (Algebra.intNorm (𝓞 K) (𝓞 M) z))
    (Algebra.norm_ne_zero_iff.2 y.ne_zero)
    (by rw [← artin_galois_eq_lem_806]; exact Algebra.norm_ne_zero_iff.2 h_step_hyp_58938)
  rw [hN] at hc
  obtain ⟨m1, hm1, -⟩ := ideal_exists_of_prime_spectrum_lem_12 (M := M) v hx0
  obtain ⟨log_sum_prod_exists_lem, matrix_linear_eq_zero_lem_508, -⟩ := ideal_exists_of_prime_spectrum_lem_12 (M := M) v h_step_hyp_21172
  rw [hm1, matrix_linear_eq_zero_lem_508] at hc
  exact ⟨m1 - log_sum_prod_exists_lem, by linarith⟩

private theorem ideal_mem_of_prime_spectrum_lem (v : IsDedekindDomain.HeightOneSpectrum (𝓞 K)) (b : Kˣ)
    (hb : card_le_of_mvpoly_poly_lem_20 v (b : K) = 0) : b ∈ IsAbsIdealExistsPred K v.asIdeal 0 := by
  obtain ⟨x, y, hy, hxy⟩ := IsFractionRing.div_surjective (𝓞 K) (b : K)
  have hy0 : y ≠ 0 := nonZeroDivisors.ne_zero hy
  have h_step_hyp_17542 : algebraMap (𝓞 K) K y ≠ 0 := by simpa using hy0
  have h_eq_hyp_2548 : (b : K) * algebraMap (𝓞 K) K y = algebraMap (𝓞 K) K x := by
    rw [← hxy]; field_simp
  have hx0 : x ≠ 0 := by
    rintro rfl
    rw [map_zero] at h_eq_hyp_2548
    exact mul_ne_zero b.ne_zero h_step_hyp_17542 h_eq_hyp_2548
  have hc := core_arithmetic_eq_lem_9190 v b.ne_zero h_step_hyp_17542
  rw [h_eq_hyp_2548, hb, zero_add, ideal_eq_of_prime_spectrum_lem_40 v hx0, ideal_eq_of_prime_spectrum_lem_40 v hy0, Nat.cast_inj] at hc
  have zmodDef_48 : v.valuation K (b : K) = 1 := by
    have h1 := congrArg (v.valuation K) h_eq_hyp_2548
    rw [map_mul, IsDedekindDomain.HeightOneSpectrum.valuation_of_algebraMap,
      IsDedekindDomain.HeightOneSpectrum.valuation_of_algebraMap, v.intValuation_if_neg hx0,
      v.intValuation_if_neg hy0, hc] at h1
    exact (mul_eq_right₀ (by simp)).1 h1
  obtain ⟨n, d, hnd⟩ := v.exists_primeCompl_mul_eq_of_integer (b : K) zmodDef_48.le
  have hd : (d : 𝓞 K) ∉ v.asIdeal := d.2
  have hn : n ∉ v.asIdeal := by
    rw [← IsDedekindDomain.HeightOneSpectrum.valuation_eq_one_iff_notMem (K := K), ← hnd, map_mul,
      zmodDef_48, one_mul, IsDedekindDomain.HeightOneSpectrum.valuation_eq_one_iff_notMem]
    exact hd
  exact (artin_galois_mem_of_ideal_prime_lem_12 v.asIdeal 0 b).2 ⟨n, d, hn, hd, hnd, by simp⟩


theorem ideal_iff_of_prime_spectrum_lem (v : IsDedekindDomain.HeightOneSpectrum (𝓞 K)) (a : Kˣ) :
    a ∈ IsAbsIdealExistsPred K v.asIdeal 0 ⊔ idealDef_238 K M ↔
      ((v.asIdeal.inertiaDegIn (𝓞 M) : ℕ) : ℤ) ∣
        FractionalIdeal.count K v (FractionalIdeal.spanSingleton (nonZeroDivisors (𝓞 K)) (a : K)) := by
  classical
  have hvm : v.asIdeal.IsMaximal := v.isMaximal
  constructor
  · intro h
    obtain ⟨x, hx, z, hz, rfl⟩ := Subgroup.mem_sup.1 h
    obtain ⟨y, rfl⟩ := hz
    obtain ⟨r, s, hr, hs, hrs, -⟩ := (artin_galois_mem_of_ideal_prime_lem_12 v.asIdeal 0 x).1 hx
    have hs0 : s ≠ 0 := fun h0 => hs (h0 ▸ v.asIdeal.zero_mem)
    have hsK : algebraMap (𝓞 K) K s ≠ 0 := by simpa using hs0
    have hx0 : card_le_of_mvpoly_poly_lem_20 v (x : K) = 0 := by
      have := core_arithmetic_eq_lem_9190 v x.ne_zero hsK
      rw [hrs, artin_galois_eq_zero_of_prime_spectrum_ideal_lem_2 v hr, artin_galois_eq_zero_of_prime_spectrum_ideal_lem_2 v hs] at this
      linarith
    have hN : (Units.map (Algebra.norm K : M →* K) y : K) = Algebra.norm K (y : M) := rfl
    change _ ∣ card_le_of_mvpoly_poly_lem_20 v ((x * Units.map (Algebra.norm K : M →* K) y : Kˣ) : K)
    rw [Units.val_mul, core_arithmetic_eq_lem_9190 v x.ne_zero (Units.ne_zero _), hx0, zero_add, hN]
    exact ideal_dvd_of_prime_spectrum_lem_10 v y
  · rintro ⟨j, hj⟩
    change card_le_of_mvpoly_poly_lem_20 v (a : K) = _ at hj
    obtain ⟨Q, h_eq_hyp_5318, h_eq_hyp_7032⟩ := Ideal.exists_maximal_ideal_liesOver_of_isIntegral (S := 𝓞 M) v.asIdeal
    have h_ne_zero_hyp_604 : Q ≠ ⊥ := Ideal.ne_bot_of_liesOver_of_ne_bot v.ne_bot Q
    have h_step_hyp_9322 : Q ≠ ⊤ := h_eq_hyp_5318.ne_top
    obtain ⟨π, h_step_hyp_15080, h_sum_hyp_280⟩ := Ideal.exists_mem_pow_notMem_pow_succ Q h_ne_zero_hyp_604 h_step_hyp_9322 1
    rw [pow_one] at h_step_hyp_15080
    let S : Finset (Ideal (𝓞 M)) := (v.asIdeal.primesOver (𝓞 M)).toFinset
    have hSp : ∀ P ∈ S, P.IsPrime ∧ P.LiesOver v.asIdeal := fun P hP =>
      (Set.mem_toFinset (s := v.asIdeal.primesOver (𝓞 M))).1 hP
    have h_lt_hyp_898 : Q ∈ S := by
      simp only [S, Set.mem_toFinset]
      exact ⟨h_eq_hyp_5318.isPrime, h_eq_hyp_7032⟩
    obtain ⟨α, hα⟩ := IsDedekindDomain.exists_forall_sub_mem_ideal (s := S) id
      (fun P => if P = Q then 2 else 1)
      (fun P hP => by
        obtain ⟨h1, h2⟩ := hSp P hP
        exact (Ideal.prime_iff_isPrime (Ideal.ne_bot_of_liesOver_of_ne_bot v.ne_bot P)).2 h1)
      (fun i _ j _ h => h) (fun P => if P.1 = Q then π else 1)
    have h_mem_hyp_1928 : α - π ∈ Q ^ 2 := by simpa using hα Q h_lt_hyp_898
    have h_step_hyp_26800 : α ∈ Q := by
      have := Ideal.pow_le_self two_ne_zero h_mem_hyp_1928
      simpa using Q.add_mem this h_step_hyp_15080
    have h_step_hyp_57912 : α ∉ Q ^ 2 := by
      intro h
      apply h_sum_hyp_280
      simpa using (Q ^ 2).sub_mem h h_mem_hyp_1928
    have h_step_hyp_43942 : ∀ P ∈ S, P ≠ Q → α ∉ P := by
      intro P hP hPQ h
      have h1 : α - 1 ∈ P := by simpa [hPQ] using hα P hP
      have : (1 : 𝓞 M) ∈ P := by simpa using P.sub_mem h h1
      exact (hSp P hP).1.ne_top ((Ideal.eq_top_iff_one P).2 this)
    have hα0 : α ≠ 0 := by
      rintro rfl
      exact h_step_hyp_57912 (Q ^ 2).zero_mem
    obtain ⟨J, matrix_eq_zero_lem_168⟩ := Ideal.dvd_iff_le.2 ((Ideal.span_singleton_le_iff_mem Q).2 h_step_hyp_26800)
    have h_lt_hyp_1466 : J ≠ ⊥ := by
      rintro rfl
      rw [Ideal.mul_bot, Ideal.span_singleton_eq_bot] at matrix_eq_zero_lem_168
      exact hα0 matrix_eq_zero_lem_168
    obtain ⟨m, hm, h_le_hyp_11174⟩ := ideal_exists_of_prime_spectrum_lem_8 (M := M) v J h_lt_hyp_1466
    have hm0 : m = 0 := by
      by_contra coeff_ne_zero_of_val_lem
      obtain ⟨Q', h_mvpoly_poly_eq_hyp_22, h_step_hyp_18084, h_step_hyp_59572⟩ := h_le_hyp_11174 coeff_ne_zero_of_val_lem
      have h_mem_hyp_2936 : Q' ∈ S := by
        simp only [S, Set.mem_toFinset]
        exact ⟨h_mvpoly_poly_eq_hyp_22.isPrime, h_step_hyp_18084⟩
      by_cases h_step_hyp_2524 : Q' = Q
      · subst h_step_hyp_2524
        apply h_step_hyp_57912
        have : Ideal.span {α} ≤ Q' ^ 2 := by
          rw [matrix_eq_zero_lem_168, pow_two]; exact Ideal.mul_mono_right h_step_hyp_59572
        exact (Ideal.span_singleton_le_iff_mem _).1 this
      · apply h_step_hyp_43942 Q' h_mem_hyp_2936 h_step_hyp_2524
        have : Ideal.span {α} ≤ Q' := by
          rw [matrix_eq_zero_lem_168]; exact le_trans Ideal.mul_le_right h_step_hyp_59572
        exact (Ideal.span_singleton_le_iff_mem _).1 this
    have hf : v.asIdeal.inertiaDegIn (𝓞 M) = Q.inertiaDeg (𝓞 K) :=
      Ideal.inertiaDegIn_eq_inertiaDeg v.asIdeal Q Gal(M/K)
    have hrel : Ideal.relNorm (𝓞 K) Q = v.asIdeal ^ Q.inertiaDeg (𝓞 K) :=
      Ideal.relNorm_eq_pow_of_isMaximal Q v.asIdeal
    have h_step_hyp_51656 : card_le_of_mvpoly_poly_lem_20 v (algebraMap (𝓞 K) K (Algebra.intNorm (𝓞 K) (𝓞 M) α)) =
        ((v.asIdeal.inertiaDegIn (𝓞 M) : ℕ) : ℤ) := by
      unfold card_le_of_mvpoly_poly_lem_20
      have hne1 : ((Ideal.relNorm (𝓞 K) Q : Ideal (𝓞 K)) :
          FractionalIdeal (nonZeroDivisors (𝓞 K)) K) ≠ 0 := by
        rw [FractionalIdeal.coeIdeal_ne_zero, Ne, Ideal.relNorm_eq_bot_iff]; exact h_ne_zero_hyp_604
      have hne2 : ((Ideal.relNorm (𝓞 K) J : Ideal (𝓞 K)) :
          FractionalIdeal (nonZeroDivisors (𝓞 K)) K) ≠ 0 := by
        rw [FractionalIdeal.coeIdeal_ne_zero, Ne, Ideal.relNorm_eq_bot_iff]; exact h_lt_hyp_1466
      rw [← FractionalIdeal.coeIdeal_span_singleton, ← Ideal.relNorm_singleton, matrix_eq_zero_lem_168, map_mul,
        FractionalIdeal.coeIdeal_mul, FractionalIdeal.count_mul K v hne1 hne2, hm, hm0, hrel,
        FractionalIdeal.coeIdeal_pow, FractionalIdeal.count_pow, FractionalIdeal.count_self, hf]
      simp
    have h_dvd_hyp_226 : algebraMap (𝓞 M) M α ≠ 0 := by simpa using hα0
    let u : Mˣ := Units.mk0 (algebraMap (𝓞 M) M α) h_dvd_hyp_226
    let nu : Kˣ := Units.map (Algebra.norm K : M →* K) u
    have h_eq_hyp_2426 : (nu : K) = algebraMap (𝓞 K) K (Algebra.intNorm (𝓞 K) (𝓞 M) α) :=
      artin_galois_eq_lem_806 α
    have h_mem_hyp_3186 : nu ∈ idealDef_238 K M := ⟨u, rfl⟩
    let b : Kˣ := a * (nu ^ j)⁻¹
    have hab : a = b * nu ^ j := by simp [b]
    have hb : card_le_of_mvpoly_poly_lem_20 v (b : K) = 0 := by
      have h1 := core_arithmetic_eq_lem_9190 v b.ne_zero (nu ^ j).ne_zero
      rw [← Units.val_mul, ← hab, hj, abs_eq_lem_1148, h_eq_hyp_2426, h_step_hyp_51656] at h1
      linarith
    rw [hab]
    exact Subgroup.mul_mem_sup (ideal_mem_of_prime_spectrum_lem v b hb) (Subgroup.zpow_mem _ h_mem_hyp_3186 j)

end WittSubspaceNs1036

end ArtinGaloisNs1706

end Deduction
