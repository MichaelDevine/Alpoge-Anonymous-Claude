import Proofs.Galois.GaloisNumberFieldMatrix6

section

noncomputable section
namespace aux_sym_4781.aux_sym_9190.AuxNs2209
open NumberField IsDedekindDomain

namespace AuxNs1358

section AuxNs2209
variable {L : Type} [Field L] [NumberField L]

theorem aux_sym_5099 (w : aux_sym_8528.numberFieldDef_206 L) (n : ℕ) : w.valuation L (n : L) ≤
    1 := by
  simpa using w.valuation_le_one (K := L) (n : 𝓞 L)

theorem aux_iff_lem_177 (w : aux_sym_8528.numberFieldDef_206 L) (n : ℕ) : w.valuation L (n : L) <
    1 ↔
    (n : 𝓞 L) ∈ w.asIdeal := by
  simpa using w.valuation_lt_one_iff_mem (K := L) (n : 𝓞 L)

theorem of_coprime_lem_12 {w : aux_sym_8528.numberFieldDef_206 L} {q m : ℕ} (hw : aux_sym_8528.auxDef_100 w q) (hm :
    Nat.Coprime q m) :
    (m : 𝓞 L) ∉ w.asIdeal := by
  intro h
  have hb := Nat.gcd_eq_gcd_ab q m
  rw [hm.gcd_eq_one] at hb
  have h1 : (1 : 𝓞 L) = (q : 𝓞 L) * ((q.gcdA m : ℤ) : 𝓞 L) + (m : 𝓞 L) *
      ((q.gcdB m : ℤ) : 𝓞 L) := by
    have := congrArg (Int.cast : ℤ → 𝓞 L) hb
    push_cast at this
    exact this
  exact w.isPrime.ne_top ((Ideal.eq_top_iff_one _).2
    (h1 ▸ w.asIdeal.add_mem (w.asIdeal.mul_mem_right _ hw.2) (w.asIdeal.mul_mem_right _ h)))

theorem aux_lem_5192 {q : ℕ} (hq : q.Prime) : ∃ w : aux_sym_8528.numberFieldDef_206 L, aux_sym_8528.auxDef_100 w
    q := by
  have hP : (Ideal.span {(q : ℤ)}).IsPrime :=
    (Ideal.span_singleton_prime (by exact_mod_cast hq.ne_zero)).2 (Nat.prime_iff_prime_int.1 hq)
  obtain ⟨Q, -, hQ, hQP⟩ := Ideal.exists_ideal_over_prime_of_isIntegral (S := 𝓞 L)
      (Ideal.span {(q : ℤ)}) ⊥
    (by
      intro x hx
      simp only [Ideal.under, Ideal.mem_comap, Ideal.mem_bot] at hx
      have : x = 0 := by exact_mod_cast (FaithfulSMul.algebraMap_injective ℤ (𝓞 L))
                           (by simpa using hx)
      simp [this])
  have hmem : (q : 𝓞 L) ∈ Q := by
    have : (q : ℤ) ∈ Ideal.under ℤ Q := hQP ▸ Ideal.mem_span_singleton_self _
    simpa [Ideal.under, Ideal.mem_comap] using this
  refine ⟨⟨Q, hQ, ?_⟩, hq, hmem⟩
  intro h
  rw [h, Ideal.mem_bot] at hmem
  exact hq.ne_zero (by exact_mod_cast hmem)

theorem aux_lem_281 {w : aux_sym_8528.numberFieldDef_206 L} {q : ℕ} (hw : aux_sym_8528.auxDef_100 w q) : 0 <
    aux_sym_8528.aux_sym_5622 w (q : L) := by
  have h1 : w.valuation L (q : L) < 1 := (aux_iff_lem_177 w q).2 hw.2
  have h0 : w.valuation L (q : L) ≠ 0 := by simp [hw.1.ne_zero]
  rw [← WithZero.exp_log h0, ← WithZero.exp_zero, WithZero.exp_lt_exp] at h1
  simp only [aux_sym_8528.aux_sym_5622]
  linarith

theorem aux_lem_17876 {w : aux_sym_8528.numberFieldDef_206 L} {y : L} (h : w.valuation L y = 1) :
    aux_sym_8528.aux_sym_5622 w y = 0 := by
  simp [aux_sym_8528.aux_sym_5622, h]

theorem aux_lem_29087 {w : aux_sym_8528.numberFieldDef_206 L} {y : L} (h : w.valuation L y ≤ 1) : 0 ≤
    aux_sym_8528.aux_sym_5622 w y := by
  by_cases h0 : w.valuation L y = 0
  · simp [aux_sym_8528.aux_sym_5622, h0]
  rw [← WithZero.exp_log h0, ← WithZero.exp_zero, WithZero.exp_le_exp] at h
  simp only [aux_sym_8528.aux_sym_5622]
  linarith

theorem aux_lt_lem_796 {w : aux_sym_8528.numberFieldDef_206 L} {y : L} (h : aux_sym_8528.aux_sym_5622 w y < 0) :
    1 < w.valuation L y := by
  by_contra h'
  exact absurd (aux_lem_29087 (not_lt.1 h')) (not_le.2 h)

theorem aux_le_lem_9444 {w : aux_sym_8528.numberFieldDef_206 L} {q : ℕ} {y : L} (hw : aux_sym_8528.auxDef_100 w q) (h :
    w.valuation L y ≤ 1) : 0 ≤
    aux_sym_8528.aux_sym_4704 w q y :=
  div_nonneg (by exact_mod_cast aux_lem_29087 h) (by exact_mod_cast (aux_lem_281 hw).le)

theorem aux_ne_lem_226 {w : aux_sym_8528.numberFieldDef_206 L} {q : ℕ} {y : L} (h :
    aux_sym_8528.aux_sym_4704 w q y ≠ 0) :
    w.valuation L y ≠ 1 := by
  intro h1
  simp [aux_sym_8528.aux_sym_4704, aux_lem_17876 h1] at h

theorem of_exp_lem_19 {a b : WithZero (Multiplicative ℤ)} (hb : b ≤ 1)
    (h : ∀ n : ℕ, a ≤ WithZero.exp (-(n : ℤ)) ↔ b ≤ WithZero.exp (-(n : ℤ))) (hab : a < b) :
        False := by
  have aux_sym_989 : b ≠ 0 := ne_bot_of_gt hab
  have aux_sym_5417 : b.log ≤ 0 := by
    rw [← WithZero.exp_log aux_sym_989, ← WithZero.exp_zero, WithZero.exp_le_exp] at hb
    exact hb
  have ha : a ≤ WithZero.exp (b.log - 1) := by
    by_cases ha0 : a = 0
    · simp [ha0]
    rw [← WithZero.exp_log ha0, WithZero.exp_le_exp]
    rw [← WithZero.exp_log ha0, ← WithZero.exp_log aux_sym_989, WithZero.exp_lt_exp] at hab
    omega
  have hn := (h (1 - b.log).toNat).1 (by
    convert ha using 2
    omega)
  rw [← WithZero.exp_log aux_sym_989, WithZero.exp_le_exp] at hn
  simp only [WithZero.log_exp] at hn
  omega

variable (g : L ≃ₐ[ℚ] L)

def aux_sym_1199 (w : aux_sym_8528.numberFieldDef_206 L) : aux_sym_8528.numberFieldDef_206 L :=
  HeightOneSpectrum.comap (RingOfIntegers.mapRingEquiv g.toRingEquiv : 𝓞 L →+* 𝓞 L)
    (RingOfIntegers.mapRingEquiv g.toRingEquiv).surjective w

theorem number_field_eq_lem_4 (w : aux_sym_8528.numberFieldDef_206 L) (r : 𝓞 L) :
    (aux_sym_1199 g w).intValuation r = w.intValuation
        (RingOfIntegers.mapRingEquiv g.toRingEquiv r) := by
  set e := RingOfIntegers.mapRingEquiv g.toRingEquiv
  have key : ∀ n : ℕ, r ∈ (aux_sym_1199 g w).asIdeal ^ n ↔ e r ∈ w.asIdeal ^ n := by
    intro n
    have h1 : (aux_sym_1199 g w).asIdeal = Ideal.map e.symm w.asIdeal := by
      rw [← Ideal.comap_symm, RingEquiv.symm_symm]
      rfl
    rw [h1, ← Ideal.map_pow, ← Ideal.comap_symm, RingEquiv.symm_symm, Ideal.mem_comap]
  have h : ∀ n : ℕ, (aux_sym_1199 g w).intValuation r ≤ WithZero.exp (-(n : ℤ)) ↔
      w.intValuation (e r) ≤ WithZero.exp (-(n : ℤ)) := fun n => by
    rw [HeightOneSpectrum.intValuation_le_pow_iff_mem,
        HeightOneSpectrum.intValuation_le_pow_iff_mem, key]
  rcases lt_trichotomy ((aux_sym_1199 g w).intValuation r) (w.intValuation (e r)) with hl | hl | hl
  · exact (of_exp_lem_19 (w.intValuation_le_one _) h hl).elim
  · exact hl
  · exact (of_exp_lem_19 ((aux_sym_1199 g w).intValuation_le_one _) (fun n => (h n).symm) hl).elim

theorem aux_lem_31913 (w : aux_sym_8528.numberFieldDef_206 L) (y : L) : (aux_sym_1199 g w).valuation L y =
    w.valuation L (g y) := by
  obtain ⟨a, b, -, rfl⟩ := IsFractionRing.div_surjective (A := 𝓞 L) y
  have hg : ∀ r : 𝓞 L, g (algebraMap (𝓞 L) L r) =
      algebraMap (𝓞 L) L (RingOfIntegers.mapRingEquiv g.toRingEquiv r) :=
    fun r => by
      change g.toRingEquiv (r : L) = _
      exact (RingOfIntegers.mapRingEquiv_apply _ r).symm
  rw [map_div₀, map_div₀, map_div₀, hg, hg, HeightOneSpectrum.valuation_of_algebraMap,
    HeightOneSpectrum.valuation_of_algebraMap, HeightOneSpectrum.valuation_of_algebraMap,
    HeightOneSpectrum.valuation_of_algebraMap, number_field_eq_lem_4, number_field_eq_lem_4]

theorem aux_eq_lem_9952 (w : aux_sym_8528.numberFieldDef_206 L) (y : L) : aux_sym_8528.aux_sym_5622 (aux_sym_1199 g w) y
    = aux_sym_8528.aux_sym_5622 w (g y) := by
  simp [aux_sym_8528.aux_sym_5622, aux_lem_31913]

theorem aux_eq_lem_13412 (w : aux_sym_8528.numberFieldDef_206 L) (q : ℕ) (y : L) : aux_sym_8528.aux_sym_4704
    (aux_sym_1199 g w) q y = aux_sym_8528.aux_sym_4704 w q (g y) := by
  simp [aux_sym_8528.aux_sym_4704, aux_eq_lem_9952]

theorem aux_lem_8768 {w : aux_sym_8528.numberFieldDef_206 L} {q : ℕ} (hw : aux_sym_8528.auxDef_100 w q) :
    aux_sym_8528.auxDef_100 (aux_sym_1199 g w) q := by
  refine ⟨hw.1, ?_⟩
  rw [← aux_iff_lem_177, aux_lem_31913, map_natCast]
  exact (aux_iff_lem_177 w q).2 hw.2

section AuxNs1162
variable {F : Type} [Field F] [NumberField F]

theorem aux_lem_6134 (τ : F →ₐ[ℚ] L) {w : aux_sym_8528.numberFieldDef_206 L} {q : ℕ} (hw : aux_sym_8528.auxDef_100
    w q) :
    ∃ P : aux_sym_8528.numberFieldDef_206 F, ∀ y : F, P.valuation F y < 1 ↔ w.valuation L (τ y) < 1 := by
  set f := RingOfIntegers.mapRingHom τ.toRingHom
  have hf : ∀ r : 𝓞 F, τ (algebraMap (𝓞 F) F r) = algebraMap (𝓞 L) L (f r) := fun r => by
    change τ.toRingHom (r : F) = _
    exact (RingOfIntegers.mapRingHom_apply _ r).symm
  have aux_sym_8036 : w.asIdeal.comap f ≠ ⊥ := by
    intro h
    have hq : (q : 𝓞 F) ∈ w.asIdeal.comap f := by
      rw [Ideal.mem_comap, map_natCast]
      exact hw.2
    rw [h, Ideal.mem_bot] at hq
    exact hw.1.ne_zero (by exact_mod_cast hq)
  let P : aux_sym_8528.numberFieldDef_206 F := ⟨w.asIdeal.comap f, Ideal.comap_isPrime f w.asIdeal, aux_sym_8036⟩
  have aux : ∀ y : F, P.valuation F y ≤ 1 → (P.valuation F y < 1 ↔ w.valuation L (τ y) < 1) := by
    intro y hy
    obtain ⟨n, d, hnd⟩ := P.exists_primeCompl_mul_eq_of_integer (K := F) y hy
    have hd : P.valuation F (algebraMap (𝓞 F) F d) = 1 := (P.valuation_eq_one_iff_notMem).2 d.2
    have hd' : w.valuation L (algebraMap (𝓞 L) L (f d)) = 1 := (w.valuation_eq_one_iff_notMem).2 d.2
    have h1 : P.valuation F y = P.valuation F (algebraMap (𝓞 F) F n) := by
      rw [← hnd, map_mul, hd, mul_one]
    have h2 : w.valuation L (τ y) = w.valuation L (algebraMap (𝓞 L) L (f n)) := by
      rw [← hf, ← hnd, map_mul, map_mul, hf, hd', mul_one]
    rw [h1, h2, P.valuation_lt_one_iff_mem, w.valuation_lt_one_iff_mem]
    rfl
  refine ⟨P, fun y => ?_⟩
  by_cases hy : P.valuation F y ≤ 1
  · exact aux y hy
  have hlt : 1 < P.valuation F y := not_le.1 hy
  have hy0 : y ≠ 0 := by
    rintro rfl
    simp at hlt
  have hi : P.valuation F y⁻¹ < 1 := by
    rw [map_inv₀]
    exact (inv_lt_one₀ (zero_lt_one.trans hlt)).2 hlt
  have hw' := (aux y⁻¹ hi.le).1 hi
  rw [map_inv₀, map_inv₀] at hw'
  have hτ : τ y ≠ 0 := (map_ne_zero_iff τ τ.toRingHom.injective).2 hy0
  have hgt := (inv_lt_one₀ ((Valuation.pos_iff _).2 hτ)).1 hw'
  exact iff_of_false (not_lt.2 hlt.le) (not_lt.2 hgt.le)

theorem aux_iff_lem_38 {K : Type} [Field K]
    (v : Valuation K (WithZero (Multiplicative ℤ))) {y : K}
    (hy : y ≠ 0) : v y = 1 ↔ ¬ v y < 1 ∧ ¬ v y⁻¹ < 1 := by
  have hpos : 0 < v y := (Valuation.pos_iff v).2 hy
  rw [map_inv₀, inv_lt_one₀ hpos]
  constructor
  · intro h
    simp [h]
  · rintro ⟨h1, h2⟩
    exact le_antisymm (not_lt.1 h2) (not_lt.1 h1)

theorem iff_of_alg_hom_lem_4 {P : aux_sym_8528.numberFieldDef_206 F} {w : aux_sym_8528.numberFieldDef_206 L} {τ
    : F →ₐ[ℚ] L}
    (hP : ∀ y, P.valuation F y < 1 ↔ w.valuation L (τ y) < 1) {y : F} (hy : y ≠ 0) :
    P.valuation F y = 1 ↔ w.valuation L (τ y) = 1 := by
  rw [aux_iff_lem_38 _ hy, aux_iff_lem_38 _
    ((map_ne_zero_iff τ τ.toRingHom.injective).2 hy), hP, hP, map_inv₀]

theorem finrank_alg_hom_le_of_galois_lem_4 [IsGalois ℚ L] (τ : F →ₐ[ℚ] L) : Module.finrank ℚ F ≤
    Nat.card (L ≃ₐ[ℚ] L) := by
  rw [IsGalois.card_aut_eq_finrank]
  exact LinearMap.finrank_le_finrank_of_injective (f := τ.toLinearMap) τ.toRingHom.injective

def auxDef_2997 {d : ℕ} (σ : Fin d ≃ (F →ₐ[ℚ] L)) (γ : L ≃ₐ[ℚ] L) : Equiv.Perm (Fin d) where
  toFun i := σ.symm ((γ : L →ₐ[ℚ] L).comp (σ i))
  invFun i := σ.symm ((γ.symm : L →ₐ[ℚ] L).comp (σ i))
  left_inv i := by
    apply σ.injective
    ext y
    simp
  right_inv i := by
    apply σ.injective
    ext y
    simp

theorem eq_of_alg_hom_lem_290 {d : ℕ} (σ : Fin d ≃ (F →ₐ[ℚ] L)) (γ : L ≃ₐ[ℚ] L) (i : Fin d) (y : F) :
    γ (σ i y) = σ (auxDef_2997 σ γ i) y := by
  simp [auxDef_2997]

end AuxNs1162

theorem aux_eq_lem_3899 {w : aux_sym_8528.numberFieldDef_206 L} {u : L} {N : ℕ} (hN : N ≠ 0) (hu : u ^ N = 1) :
    w.valuation L u = 1 := by
  have h := congrArg (w.valuation L) hu
  rw [map_pow, map_one] at h
  exact (pow_eq_one_iff_left hN).1 h

theorem eq_of_alg_hom_coprime_lem_3 {w : aux_sym_8528.numberFieldDef_206 L} {q N : ℕ} {γ : L ≃ₐ[ℚ] L} {ζ : L} (hw :
    aux_sym_8528.auxDef_100 w q) (hγ : aux_sym_8528.auxDef_1375 w γ)
    (hN : Nat.Coprime q N) (aux_sym_6804 : N ≠ 0) (hζ : ζ ^ N = 1) : γ ζ = ζ := by
  have aux_sym_4691 : ζ ≠ 0 := by
    rintro rfl
    simp [aux_sym_6804] at hζ
  by_contra aux_sym_8036
  set δ := γ ζ / ζ with hδ
  have h_step_39059 : δ ^ N = 1 := by
    rw [hδ, div_pow, ← map_pow, hζ, map_one, div_one]
  have hδ1 : δ ≠ 1 := fun h => aux_sym_8036 ((div_eq_one_iff_eq aux_sym_4691).1 h)
  have h_step_34668 : w.valuation L (1 - δ) < 1 := by
    have h : 1 - δ = -(γ ζ - ζ) / ζ := by
      rw [hδ]
      field_simp
      ring
    rw [h, map_div₀, Valuation.map_neg, aux_eq_lem_3899 aux_sym_6804 hζ, div_one]
    exact hγ ζ (aux_eq_lem_3899 aux_sym_6804 hζ).le
  have hsum : (N : L) = ∑ j ∈ Finset.range N, (1 - δ ^ j) := by
    rw [Finset.sum_sub_distrib, geom_sum_eq hδ1, h_step_39059]
    simp
  have hlt : w.valuation L (N : L) < 1 := by
    rw [hsum]
    refine Valuation.map_sum_lt _ one_ne_zero fun j _ => ?_
    rw [← mul_neg_geom_sum, map_mul]
    refine lt_of_le_of_lt (mul_le_of_le_one_right' (Valuation.map_sum_le _ fun i _ => ?_)) h_step_34668
    rw [aux_eq_lem_3899 aux_sym_6804 (u := δ ^ i) (by rw [← pow_mul, mul_comm, pow_mul, h_step_39059, one_pow])]
  exact of_coprime_lem_12 hw hN ((aux_iff_lem_177 w N).1 hlt)

def expNnrealDef (w : aux_sym_8528.numberFieldDef_206 L) (q : ℕ) : NNReal := ⟨Real.exp (1 / aux_sym_8528.aux_sym_5622 w
    (q : L)), (Real.exp_pos _).le⟩

theorem aux_lem_16451 {w : aux_sym_8528.numberFieldDef_206 L} {q : ℕ} (hw : aux_sym_8528.auxDef_100 w q) : 1 <
    expNnrealDef w q := by
  rw [← NNReal.coe_lt_coe]
  show (1 : ℝ) < Real.exp (1 / aux_sym_8528.aux_sym_5622 w (q : L))
  exact lt_of_eq_of_lt Real.exp_zero.symm
      (Real.exp_lt_exp.2 (div_pos one_pos (by exact_mod_cast aux_lem_281 hw)))

theorem log_eq_lem_2 {w : aux_sym_8528.numberFieldDef_206 L} {q : ℕ} (hw : aux_sym_8528.auxDef_100 w q) {y : L}
    (hy : y ≠ 0) :
    -Real.log (w.adicAbv (aux_lem_16451 hw) y) = aux_sym_8528.aux_sym_4704 w q y := by
  have aux_sym_6589 : w.valuation L y ≠ 0 := (Valuation.ne_zero_iff _).2 hy
  show -Real.log ((WithZeroMulInt.toNNReal (ne_zero_of_lt (aux_lem_16451 hw)) (w.valuation L y) :
      NNReal) : ℝ) = _
  rw [WithZeroMulInt.toNNReal_neg_apply _ aux_sym_6589, NNReal.coe_zpow]
  have h1 : (WithZero.unzero aux_sym_6589).toAdd = WithZero.log (w.valuation L y) := by
    conv_rhs => rw [← WithZero.coe_unzero aux_sym_6589]
    rfl
  rw [h1, Real.log_zpow, show ((expNnrealDef w q : NNReal) : ℝ) = Real.exp (1 / aux_sym_8528.aux_sym_5622 w (q
      : L)) from rfl,
      Real.log_exp]
  simp only [aux_sym_8528.aux_sym_4704, aux_sym_8528.aux_sym_5622]
  push_cast
  ring

theorem aux_le_lem_9558 {w : aux_sym_8528.numberFieldDef_206 L} {q : ℕ} (hw : aux_sym_8528.auxDef_100 w q) (z : L) :
    max (aux_sym_8528.aux_sym_4704 w q z) 0 + aux_sym_8528.aux_sym_4704 w q (1 - z) ≤
        aux_sym_8528.auxDef_2750 (aux_sym_8528.aux_sym_4704 w q) z := by
  unfold aux_sym_8528.auxDef_2750
  rcases le_or_gt 0 (aux_sym_8528.aux_sym_4704 w q z) with h | h
  · rw [max_eq_left h, max_eq_right (by linarith : -aux_sym_8528.aux_sym_4704 w q z ≤ 0)]
    linarith [le_max_left (aux_sym_8528.aux_sym_4704 w q (1 - z)) 0]
  have h_step_26621 : aux_sym_8528.aux_sym_5622 w z < 0 := by
    by_contra hc
    exact absurd h (not_lt.2 (div_nonneg (by exact_mod_cast not_lt.1 hc)
        (by exact_mod_cast (aux_lem_281 hw).le)))
  have h1 : w.valuation L (1 - z) = w.valuation L z :=
    Valuation.map_sub_eq_of_lt_right (w.valuation L) (by rw [map_one]; exact aux_lt_lem_796 h_step_26621)
  have h2 : aux_sym_8528.aux_sym_4704 w q (1 - z) = aux_sym_8528.aux_sym_4704 w q z :=
      by simp [aux_sym_8528.aux_sym_4704, aux_sym_8528.aux_sym_5622, h1]
  rw [h2, max_eq_right h.le, max_eq_left (by linarith : 0 ≤ -aux_sym_8528.aux_sym_4704 w q z)]
  linarith

theorem norm_log_le_of_ring_hom_lem_2 (φ : L →+* ℂ) (z : L) :
    max (-Real.log ‖φ z‖) 0 + -Real.log ‖φ (1 - z)‖ - Real.log 2 ≤
        aux_sym_8528.auxDef_2750 (fun y => -Real.log ‖φ y‖) z := by
  unfold aux_sym_8528.auxDef_2750
  have hab : ‖φ z‖ ≤ 1 + ‖φ (1 - z)‖ := by
    have := norm_sub_le (1 : ℂ) (φ (1 - z))
    simpa [map_sub] using this
  have aux_sym_7560 : 0 < Real.log 2 := Real.log_pos one_lt_two
  have key : max (Real.log ‖φ z‖) 0 ≤ max (Real.log ‖φ (1 - z)‖) 0 + Real.log 2 := by
    rcases le_or_gt ‖φ z‖ 1 with ha | ha
    · rw [max_eq_right (Real.log_nonpos (norm_nonneg _) ha)]
      linarith [le_max_right (Real.log ‖φ (1 - z)‖) 0]
    rw [max_eq_left (Real.log_nonneg ha.le)]
    rcases le_or_gt ‖φ (1 - z)‖ 1 with hb | hb
    · have : Real.log ‖φ z‖ ≤ Real.log 2 := Real.log_le_log (by linarith) (by linarith)
      linarith [le_max_right (Real.log ‖φ (1 - z)‖) 0]
    · have : Real.log ‖φ z‖ ≤ Real.log (2 * ‖φ (1 - z)‖) :=
          Real.log_le_log (by linarith) (by linarith)
      rw [Real.log_mul (by norm_num) (by linarith)] at this
      linarith [le_max_left (Real.log ‖φ (1 - z)‖) 0]
  have e1 : max (-Real.log ‖φ (1 - z)‖) 0 =
      max (Real.log ‖φ (1 - z)‖) 0 - Real.log ‖φ (1 - z)‖ := by
    rcases le_total (Real.log ‖φ (1 - z)‖) 0 with hc | hc
    · rw [max_eq_left (by linarith), max_eq_right hc]
      ring
    · rw [max_eq_right (by linarith), max_eq_left hc]
      ring
  rw [e1, neg_neg]
  linarith

def auxDef_10676 (y : L) : Set Nat.Primes := {q | ∃ w : aux_sym_8528.numberFieldDef_206 L, aux_sym_8528.auxDef_100 w q
    ∧ w.valuation L y ≠ 1}

theorem aux_lem_13993 {y : L} (hy : y ≠ 0) : (auxDef_10676 y).Finite := by
  have hsub : auxDef_10676 y ⊆ ⋃ w ∈ HeightOneSpectrum.Support (𝓞 L) y ∪ HeightOneSpectrum.Support
      (𝓞 L) y⁻¹, {q : Nat.Primes | aux_sym_8528.auxDef_100 w q} := by
    rintro q ⟨w, hw, aux_sym_6589⟩
    simp only [Set.mem_iUnion, Set.mem_union, Set.mem_ofPred_eq, exists_prop]
    refine ⟨w, ?_, hw⟩
    rcases lt_or_gt_of_ne aux_sym_6589 with h | h
    · right
      show 1 < w.valuation L y⁻¹
      rw [map_inv₀]
      exact (one_lt_inv₀ ((Valuation.pos_iff _).2 hy)).2 h
    · exact Or.inl h
  refine Set.Finite.subset (Set.Finite.biUnion ((HeightOneSpectrum.Support.finite _ y).union
    (HeightOneSpectrum.Support.finite _ y⁻¹)) fun w _ => Set.Subsingleton.finite ?_) hsub
  intro q hq q' hq'
  by_contra aux_sym_8036
  have hc : Nat.Coprime q q' := (Nat.coprime_primes q.2 q'.2).2 fun h => aux_sym_8036 (Subtype.ext h)
  exact of_coprime_lem_12 hq hc hq'.2

theorem aux_eq_zero_lem_771 {y : L} {w : aux_sym_8528.numberFieldDef_206 L} {q : Nat.Primes} (hw :
    aux_sym_8528.auxDef_100 w q)
    (hq : q ∉ auxDef_10676 y) :
    aux_sym_8528.aux_sym_4704 w q y = 0 := by
  by_contra h
  exact hq ⟨w, hw, aux_ne_lem_226 h⟩

def auxDef_5749 (w : aux_sym_8528.numberFieldDef_206 L) (y : L) (e : ℕ) : ℝ :=
  if w.valuation L y = 1 ∧ w.valuation L (1 - y) = 1 then 1 - 1 / (e : ℝ) else 1

theorem aux_le_lem_3034 (w : aux_sym_8528.numberFieldDef_206 L) (y : L) (e : ℕ) : 0 ≤ auxDef_5749 w y e := by
  unfold auxDef_5749
  split_ifs
  · have : 1 / (e : ℝ) ≤ 1 := by
      rcases Nat.eq_zero_or_pos e with h | h
      · simp [h]
      · exact div_le_one_of_le₀ (by exact_mod_cast h) (by positivity)
    linarith
  · norm_num

theorem aux_le_lem_1734 {d s : ℕ} (ζ : L) (x : Fin d → L) (w : aux_sym_8528.numberFieldDef_206 L) (H : Fin s
    → aux_sym_8528.AuxNs323 d) :
    aux_sym_8528.auxDef_5966 ζ x w H ≤ 1 := by
  unfold aux_sym_8528.auxDef_5966
  split_ifs <;> norm_num

omit [NumberField L] in
theorem aux_ne_zero_lem_772 {d s : ℕ} {ζ : L} {x : Fin d → L} {aux_sym_8744 : Fin d → Fin s → L}
    {H : Fin s → aux_sym_8528.AuxNs323 d}
    (aux_sym_5952 : aux_sym_8528.aux_sym_343 ζ x aux_sym_8744 H ≠ 0) (a : Fin s) : (H a).aux_sym_363 ζ x ≠ 0 := by
  intro h
  apply aux_sym_5952
  unfold aux_sym_8528.aux_sym_343
  exact Matrix.det_eq_zero_of_row_eq_zero a fun j => by simp [h]

end AuxNs2209

theorem aux_lem_5742 (h_step_45446 : aux_sym_8528.galoisNumberFieldAlgHomDef_5) (hFI : AuxNs2868.galoisNumberFieldDef_3)
    (hIP : aux_sym_8528.galoisNumberFieldAlgHomDef_2) (h_step_23698 : aux_sym_8528.galoisNumberFieldMatrixDef_3)
    (h_step_15425 : aux_sym_8528.numberFieldMatrixDetDef) {L F : Type} [Field L] [NumberField L] [IsGalois ℚ L] [Field F]
    [NumberField F] {d s : ℕ}
    (σ : Fin d ≃ (F →ₐ[ℚ] L)) (x₀ : F) (ζ : L) (aux_sym_8744 : Fin d → Fin s → L) (A : Fin s → Fin d)
    (hgen : aux_sym_8528.AuxNs4317 ζ (fun i => σ i x₀) aux_sym_8744) (aux_sym_6395 : (Matrix.of fun a => aux_sym_8744 (A a)).det ≠ 0)
    (h_step_21523 : d ≤ Nat.card (L ≃ₐ[ℚ] L)) {W : aux_sym_8528.numberFieldDef_206 L} {q : ℕ} (hW : aux_sym_8528.auxDef_100
        W q) (P : Fin d → aux_sym_8528.numberFieldDef_206 F)
    (hP : ∀ i y, (P i).valuation F y < 1 ↔ W.valuation L (σ i y) < 1) :
    ∃ H : Fin s → aux_sym_8528.AuxNs323 d, (aux_sym_8528.aux_sym_343 ζ
        (fun i => σ i x₀) aux_sym_8744 H ≠ 0 ∧ (∀ a, (H a).auxDef_3529) ∧
      (q ≤ Nat.card (L ≃ₐ[ℚ] L) → ∀ a, (H a).perm = 1) ∧
      (Nat.card (L ≃ₐ[ℚ] L) < q → ∃ γ π, aux_sym_8528.algHomSubgroupDef W γ ∧ aux_sym_8528.aux_decl_536 ζ
          (fun i => σ i x₀) γ π ∧ ∀ a,
      (H a).perm = π)) ∧ ∑ a, (aux_sym_8528.auxDef_2750 (aux_sym_8528.aux_sym_4704 W q) (σ (A a) x₀) -
          auxDef_5749 W (σ (A a) x₀)
          (aux_sym_8528.aux_sym_5622 (P (A a)) (q : F)).toNat) -
        (if q ≤ Nat.card (L ≃ₐ[ℚ] L) then s * (Real.log 2 + aux_sym_8528.aux_sym_4704 W q
            (d.factorial : L)) + 1 else 0) -
        aux_sym_8528.aux_sym_4704 W q (Matrix.of fun a => aux_sym_8744 (A a)).det ≤
      -aux_sym_8528.aux_sym_4704 W q (aux_sym_8528.aux_sym_343 ζ
          (fun i => σ i x₀) aux_sym_8744 H) - aux_sym_8528.auxDef_5966 ζ (fun i => σ i x₀) W H := by
  by_cases hq : q ≤ Nat.card (L ≃ₐ[ℚ] L)
  · obtain ⟨H, hH, aux_sym_5952, hineq⟩ := h_step_15425 L ζ (fun i => σ i x₀) aux_sym_8744 A
        (W.adicAbv (aux_lem_16451 hW)) hgen.ne aux_sym_6395
    refine ⟨H, ⟨aux_sym_5952, fun a => (hH a).2, fun _ a => (hH a).1, fun h => absurd h (not_lt.2 hq)⟩, ?_⟩
    simp only [hq, ↓reduceIte]
    have h_step_19795 : ∑ a, aux_sym_8528.auxDef_2750
        (fun y => -Real.log (W.adicAbv (aux_lem_16451 hW) y)) (σ (A a) x₀) =
        ∑ a, aux_sym_8528.auxDef_2750 (aux_sym_8528.aux_sym_4704 W q) (σ (A a) x₀) := Finset.sum_congr
            rfl fun a _ => by
      unfold aux_sym_8528.auxDef_2750
      dsimp only
      rw [log_eq_lem_2 hW (hgen.ne _).1, log_eq_lem_2 hW (sub_ne_zero.2 (hgen.ne _).2.symm)]
    have hfac : Real.log (W.adicAbv (aux_lem_16451 hW) ((d.factorial : ℕ) : L)) =
        -aux_sym_8528.aux_sym_4704 W q (d.factorial : L) := by
      rw [← log_eq_lem_2 hW (Nat.cast_ne_zero.2 d.factorial_ne_zero)]
      ring
    have hD : -Real.log (W.adicAbv (aux_lem_16451 hW) (Matrix.of fun a => aux_sym_8744 (A a)).det) =
        aux_sym_8528.aux_sym_4704 W q (Matrix.of fun a => aux_sym_8744 (A a)).det := log_eq_lem_2 hW aux_sym_6395
    have hJ' : Real.log (W.adicAbv (aux_lem_16451 hW) (aux_sym_8528.aux_sym_343 ζ
        (fun i => σ i x₀) aux_sym_8744 H)) =
        -aux_sym_8528.aux_sym_4704 W q (aux_sym_8528.aux_sym_343 ζ (fun i => σ i x₀) aux_sym_8744 H) := by
      rw [← log_eq_lem_2 hW aux_sym_5952]
      ring
    rw [h_step_19795, hfac, hD, hJ'] at hineq
    have hr : ∑ a, (aux_sym_8528.auxDef_2750 (aux_sym_8528.aux_sym_4704 W q) (σ (A a) x₀) - auxDef_5749 W (σ
        (A a) x₀)
        (aux_sym_8528.aux_sym_5622 (P (A a)) (q : F)).toNat) ≤ ∑ a, aux_sym_8528.auxDef_2750
            (aux_sym_8528.aux_sym_4704 W q) (σ (A a) x₀) :=
      Finset.sum_le_sum fun a _ => by linarith [aux_le_lem_3034 W (σ (A a) x₀)
                                        (aux_sym_8528.aux_sym_5622 (P (A a)) (q : F)).toNat]
    linarith [aux_le_lem_1734 ζ (fun i => σ i x₀) W H]
  · have h_step_17067 : Nat.card (L ≃ₐ[ℚ] L) < q := not_le.1 hq
    obtain ⟨γ, hγ⟩ := h_step_45446 L W q hW h_step_17067
    have hcop : Nat.Coprime q d.factorial :=
      (Nat.Prime.coprime_iff_not_dvd hW.1).2 fun h => by
        have := (Nat.Prime.dvd_factorial hW.1).1 h
        omega
    have h_step_50333 : aux_sym_8528.aux_decl_536 ζ (fun i => σ i x₀) γ (auxDef_2997 σ γ) :=
      ⟨eq_of_alg_hom_coprime_lem_3 hW hγ.1 hcop d.factorial_ne_zero hgen.prim.pow_eq_one, fun i =>
          eq_of_alg_hom_lem_290 σ γ i x₀⟩
    have h_step_8840 : ∀ i, aux_sym_8528.auxDef_100 (P i) q := fun i =>
        ⟨hW.1, (aux_iff_lem_177 (P i) q).1 ((hP i q).2 (by
      rw [map_natCast]
      exact (aux_iff_lem_177 W q).2 hW.2))⟩
    have he : ∀ i, 0 < (aux_sym_8528.aux_sym_5622 (P i) (q : F)).toNat ∧ (γ ^ (aux_sym_8528.aux_sym_5622 (P i)
        (q : F)).toNat) (σ i x₀) =
        σ i x₀ := fun i =>
      ⟨by have := aux_lem_281 (h_step_8840 i); omega, hIP L F (σ i) W (P i) q γ hW hγ (hP i) x₀⟩
    obtain ⟨H, hH, aux_sym_5952, hineq⟩ := h_step_23698 hFI L ζ (fun i => σ i x₀) aux_sym_8744 A W q γ (auxDef_2997 σ γ)
      (fun i => (aux_sym_8528.aux_sym_5622 (P i) (q : F)).toNat) hgen hW
          (lt_of_le_of_lt h_step_21523 h_step_17067) hγ h_step_50333 he aux_sym_6395
    refine ⟨H, ⟨aux_sym_5952, fun a => (hH a).2, fun h => absurd h hq, fun _ =>
        ⟨γ, auxDef_2997 σ γ, hγ, h_step_50333, fun a => (hH a).1⟩⟩, ?_⟩
    simp only [hq, ↓reduceIte, auxDef_5749]
    linarith

theorem matrix_det_ne_zero_of_number_field_lem (h_step_15425 : aux_sym_8528.numberFieldMatrixDetDef) {L : Type} [Field L] [NumberField L] {d s : ℕ} (ζ :
    L)
    (x : Fin d → L)
    (aux_sym_8744 : Fin d → Fin s → L) (A : Fin s → Fin d) (hx : ∀ i, x i ≠ 0 ∧ x i ≠ 1)
    (aux_sym_6395 : (Matrix.of fun a => aux_sym_8744 (A a)).det ≠ 0) (φ : L →+* ℂ) :
    ∃ H : Fin s → aux_sym_8528.AuxNs323 d, (aux_sym_8528.aux_sym_343 ζ x aux_sym_8744 H ≠ 0 ∧ ∀ a, (H a).perm = 1 ∧ (H
        a).auxDef_3529) ∧
      ∑ a, aux_sym_8528.auxDef_2750 (fun y => -Real.log ‖φ y‖) (x (A a)) - s *
        (Real.log 2 - Real.log (d.factorial : ℝ)) + Real.log ‖φ (Matrix.of fun a => aux_sym_8744 (A a)).det‖ ≤
            Real.log ‖φ (aux_sym_8528.aux_sym_343 ζ x aux_sym_8744 H)‖ := by
  obtain ⟨H, hH, aux_sym_5952, hineq⟩ := h_step_15425 L ζ x aux_sym_8744 A (NumberField.place φ) hx aux_sym_6395
  refine ⟨H, ⟨aux_sym_5952, hH⟩, ?_⟩
  simp only [NumberField.place_apply, map_natCast, Complex.norm_natCast] at hineq
  linarith

end AuxNs1358
end aux_sym_4781.aux_sym_9190.AuxNs2209
