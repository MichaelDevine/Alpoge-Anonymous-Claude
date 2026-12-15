import Proofs.ArtinGalois.CoreArithmeticInjNsIff312
import Proofs.ArtinGalois.ComplexAnalyticNs108PrimeLt

set_option autoImplicit false

noncomputable section
namespace MatrixLinearNs2372.CoreArithmeticInjNs
open Matrix MatrixLinearNs2372.ComplexAnalyticNs108 NumberField IsDedekindDomain WithZero
open MatrixLinearNs2372.MatrixLinearNs1854 (AlgClosureLoc10 ArtinGaloisNs846)
variable {g : ℕ}

lemma artin_galois_eq_lem_3544 (h : F.IsArtinGaloisExistsPred448) : MatrixLinearNs34 := fun L c => (h L c).1

lemma artin_galois_eq_lem_10166 (a b : ℂ) : ex (a + b) = ex a * ex b := by rw [ex, ex, ex, mul_add, Complex.exp_add]
lemma artin_galois_ne_zero_lem_124 (n : ℤ) (a : ℂ) : ex (n * a) = ex a ^ n := by
  rw [ex, ex, ← Complex.exp_int_mul]; congr 1; ring
lemma artin_galois_eq_lem_9808 {n : ℕ} (h : n ≠ 0) : IsPrimitiveRoot (ex (1 / n)) n := by
  have := Complex.isPrimitiveRoot_exp n h
  rw [ex]; convert this using 2; ring
lemma artin_galois_ne_zero_lem_366 {l : ℕ} (h : l ≠ 0) (n : ℤ) : coreArithmeticDef_2886 (2 * l) (32 * l * n) = ex (1 / l) ^ n := by
  rw [← artin_galois_ne_zero_lem_124, coreArithmeticDef_2886]; congr 1
  have : (l : ℂ) ≠ 0 := by exact_mod_cast h
  push_cast; field_simp; ring
lemma artin_galois_ne_zero_lem_136 {l : ℕ} (h : l ≠ 0) : MatrixLinearNs120 l (coreArithmeticDef_2886 (2 * l)) := fun n e => by
  rw [artin_galois_ne_zero_lem_366 h] at e
  exact ((artin_galois_eq_lem_9808 h).zpow_eq_one_iff_dvd n).1 e
lemma artin_galois_eq_lem_5978 (H : IsCoreArithmeticLtPred76) {l : ℕ} (h : l ≠ 0) {τ : ArtinGaloisNs1088 g} (hτ : τ ∈ absDef_314 g) {s : ℂ} (hs : s ≠ 0) :
    WittSubspaceNs1120 (2 * l) (coreArithmeticDef_2886 (2 * l)) (fun x => s * coreArithmeticDef_854 (2 * l) τ x) ∧ PolynomialRingsNs300 (2 * l) (fun x => s * coreArithmeticDef_854 (2 * l) τ x) := by
  have := H g (2 * l) (by omega) τ hτ
  rw [show ((2 * l : ℕ) : ℤ) = 2 * l by push_cast; rfl] at this
  exact ⟨matrix_linear_eq_lem_6698 this.1 s, fun a => (this.2 a).imp fun m hm => mul_ne_zero hs hm⟩
lemma artin_galois_prop_lem_422 (H : IsCoreArithmeticLtPred76) {M l : ℕ} (h : l ≠ 0) {τ : ArtinGaloisNs1088 g} (hτ : τ ∈ absDef_314 g) {c₀ : MatrixLinearNs1568 g M} (hs : matrix_linear_eq_zero_of_mvpoly_poly_lem_124 M τ c₀ ≠ 0) :
    WittSubspaceNs1120 (2 * l) (coreArithmeticDef_2886 (2 * l)) (subsetEqualIndicator l c₀ τ) ∧ PolynomialRingsNs300 (2 * l) (subsetEqualIndicator l c₀ τ) := by
  have e : subsetEqualIndicator l c₀ τ = fun x => (matrix_linear_eq_zero_of_mvpoly_poly_lem_124 M τ c₀)⁻¹ * coreArithmeticDef_854 (2 * l) τ x := by
    ext x; rw [subsetEqualIndicator, div_eq_inv_mul]
  rw [e]; exact artin_galois_eq_lem_5978 H h hτ (inv_ne_zero hs)
lemma artin_galois_le_lem_2382 {F Γ : Type} [Field F] [LinearOrderedCommGroupWithZero Γ] (v : Valuation F Γ) {a b : F}
    (ha : v a ≤ 1) (hb : v b ≤ 1) (h : v (a * b) = 1) : v a = 1 ∧ v b = 1 := by
  rw [map_mul] at h
  exact ⟨le_antisymm ha (h ▸ mul_le_of_le_one_right' hb), le_antisymm hb (h ▸ mul_le_of_le_one_left' ha)⟩
lemma artin_galois_prop_lem_2160 {l : ℕ} (hl : Odd l) {A B : AbelianHeightsNs14 g ℤ} (hA : TensorLiouvilleNs68 32 A 1) (hB : TensorLiouvilleNs68 32 B 1) (h : TensorLiouvilleNs68 l A B) :
    TensorLiouvilleNs68 (32 * l) A B := fun i j => by
  obtain ⟨k, hk⟩ := hl
  have c2 : IsCoprime (l : ℤ) 2 := ⟨1, -k, by rw [hk]; push_cast; ring⟩
  have h_coprime_hyp_6 : IsCoprime (l : ℤ) 32 := by simpa using c2.pow_right (n := 5)
  have := dvd_sub (hA i j) (hB i j)
  simp only [Matrix.sub_apply, sub_sub_sub_cancel_right] at this
  push_cast
  exact h_coprime_hyp_6.symm.mul_dvd this (h i j)

theorem deriv_eq_of_has_deriv_lem (H : IsCoreArithmeticLtPred76) : IsPrimeValLtPred := by
  intro g l hl ho τ hτ s κ O a b h2 hκ G ha hb _ _ e
  have s0 : s ≠ 0 := by
    rintro rfl
    obtain ⟨m, hm⟩ := (G 0).2
    simp at hm
  obtain ⟨S, N⟩ := artin_galois_eq_lem_5978 H hl.ne_zero hτ s0
  obtain ⟨v2, polynomial_rings_eq_lem_1228⟩ := artin_galois_le_lem_2382 O.valuation (by simpa using abs_ne_zero_lem_220 O.valuation 2) (abs_ne_zero_lem_220 O.valuation l) h2
  have k : ∀ {A B : AbelianHeightsNs14 g ℤ}, TensorLiouvilleNs68 32 A 1 → TensorLiouvilleNs68 32 B 1 →
      (∀ x, O.valuation (s * coreArithmeticDef_854 (2 * l) τ (A *ᵥ x) - κ * (s * coreArithmeticDef_854 (2 * l) τ (B *ᵥ x))) < 1) → TensorLiouvilleNs68 (32 * l) A B :=
    fun hA hB e => artin_galois_prop_lem_2160 ho hA hB (polynomial_rings_prop_lem_1586 O.valuation l ho S N v2 polynomial_rings_eq_lem_1228 (artin_galois_ne_zero_lem_136 hl.ne_zero) G hA hB hκ.le e)
  have n : ∀ (A : AbelianHeightsNs14 g ℤ) x, s * coreArithmeticDef_854 (2 * l) τ (-A *ᵥ x) = s * coreArithmeticDef_854 (2 * l) τ (A *ᵥ x) := fun A x => by
    rw [neg_mulVec]; exact S.even _
  rcases ha with hA | hA <;> rcases hb with hB | hB
  · exact .inl (k hA hB e)
  · exact .inr (k hA (matrix_eq_lem_980 hB) fun x => by rw [n]; exact e x)
  · exact .inr (core_arithmetic_eq_lem_7502 (k (matrix_eq_lem_980 hA) hB fun x => by rw [n]; exact e x))
  · exact .inl (by simpa using core_arithmetic_eq_lem_7502 (k (matrix_eq_lem_980 hA) (matrix_eq_lem_980 hB) fun x => by rw [n, n]; exact e x))

lemma val_ne_zero_lem_76 {L : Type} [Field L] [CharZero L] (O : ValuationSubring L) {a : L} (ha : IsAlgebraic ℚ a) (a0 : a ≠ 0)
    (h : O.valuation a < 1) : ∃ p : ℕ, p ≠ 0 ∧ O.valuation (p : L) < 1 := by
  obtain ⟨n, n0, hn⟩ := ((IsFractionRing.isAlgebraic_iff ℤ ℚ L).2 ha.inv).exists_integral_multiple
  refine ⟨n.natAbs, Int.natAbs_ne_zero.2 n0, ?_⟩
  have := (O.valuation_le_one_iff _).2 (artin_galois_mem_lem_808 O hn)
  have e : O.valuation ((n.natAbs : ℕ) : L) = O.valuation (n • a⁻¹) * O.valuation a := by
    rw [← map_mul, zsmul_eq_mul, inv_mul_cancel_right₀ a0, ← Int.cast_natCast]
    rcases Int.natAbs_eq n with e | e
    · rw [← e]
    · rw [← Valuation.map_neg, ← Int.cast_neg, ← e]
  rw [e]
  exact (mul_le_of_le_one_left' this).trans_lt h

theorem val_exists_lem_92 (A : F.IsArtinGaloisExistsPred448) : IsArtinGaloisExistsPred68 := by
  intro k _ O O' σ h hσ
  by_cases c : ∃ p : ℕ, p ≠ 0 ∧ O.valuation (p : ℂ) < 1
  · obtain ⟨p, p0, hp⟩ := c
    obtain ⟨ρ, h1, h2⟩ := mvpoly_poly_eq_lem_4 k (artin_galois_eq_lem_3544 A) O O' p0 hp h
    refine ⟨(ρ.symm.trans σ).trans ρ, fun a ha hO => ?_, fun a ha hs => ?_⟩
    · have hb := witt_subspace_exists_lem_18 ρ.symm.toRingHom ha
      have := hσ _ hb ((h2 _ hb).2 (by simpa using hO))
      have hc := (witt_subspace_exists_lem_18 σ.toRingHom hb).sub hb
      rw [← ValuationSubring.mem_nonunits_iff, ValuationSubring.mem_nonunits_iff_or] at this ⊢
      have e : (ρ.symm.trans σ).trans ρ a - a = ρ (σ (ρ.symm a) - ρ.symm a) := by simp
      rw [e, ← map_inv₀, map_eq_zero]
      exact this.imp id fun n m => n ((h2 _ hc.inv).2 m)
    · have : ρ.symm a = a := ρ.symm_apply_eq.2 (h1 a ha).symm
      simp only [RingEquiv.trans_apply, this, h1 _ hs]
  · refine ⟨RingEquiv.refl ℂ, fun a _ _ => by simp, fun a ha _ => ?_⟩
    have al := artin_galois_exists_lem_354 k ha
    have m : a ∈ O := by
      by_contra n
      have a0 : a ≠ 0 := by rintro rfl; exact n O.zero_mem
      exact c (val_ne_zero_lem_76 O al.inv (inv_ne_zero a0) (O.inv_mem_nonunits_iff.2 (.inr n)))
    by_contra n
    exact c (val_ne_zero_lem_76 O ((witt_subspace_exists_lem_18 σ.toRingHom al).sub al) (sub_ne_zero.2 fun e => n e.symm) (hσ a al m))

lemma artin_galois_eq_lem_3026 {K L : Type} [Field K] [Field L] (f : K →+* L) (w : ValuationSubring K) :
    ∃ O : ValuationSubring L, O.comap f = w := by
  obtain ⟨O, h, hl⟩ := IsLocalRing.exists_factor_valuationRing (f.comp w.subtype)
  refine ⟨O, le_antisymm (fun x hx => ?_) fun x hx => h ⟨x, hx⟩⟩
  by_contra n
  have x0 : x ≠ 0 := by rintro rfl; exact n w.zero_mem
  have i := (w.mem_or_inv_mem x).resolve_left n
  have : IsUnit (⟨x⁻¹, i⟩ : w) := hl.1 _ (IsUnit.of_mul_eq_one ⟨f x, hx⟩ (Subtype.ext (by
    change f x⁻¹ * f x = 1
    rw [← map_mul, inv_mul_cancel₀ x0, map_one])))
  rw [ValuationSubring.valuation_eq_one_iff] at this
  exact (w.inv_mem_nonunits_iff.2 (.inr n)).ne this

theorem matrix_linear_ne_zero_lem_412 (A : F.IsArtinGaloisExistsPred448) : IsDiscrPrimeValExistsPred := by
  intro k _ p hp hd
  have pp : Prime (p : ℤ) := Nat.prime_iff_prime_int.1 hp
  have := (not_dvd_discr_iff_forall_liesOver k (𝓞 k) pp).not.1 (not_not.2 hd)
  push Not at this
  obtain ⟨P, hP, hl, hu⟩ := this
  let v : HeightOneSpectrum ℤ := ⟨Ideal.span {(p : ℤ)}, (Ideal.span_singleton_prime pp.ne_zero).2 pp,
    Ideal.span_singleton_eq_bot.not.2 pp.ne_zero⟩
  let u : HeightOneSpectrum (𝓞 k) := ⟨P, hP.isPrime, Ideal.ne_bot_of_liesOver_of_ne_bot v.ne_bot P⟩
  have : u.asIdeal.LiesOver v.asIdeal := hl
  have := v.isPrime
  have e1 : v.asIdeal.ramificationIdx' u.asIdeal ≠ 1 := by
    rw [Ideal.ramificationIdx'_eq_ramificationIdx v.asIdeal u.asIdeal v.ne_bot]
    exact fun e => hu (Ideal.ramificationIdx_eq_one_iff.1 e)
  obtain ⟨O, hO⟩ := artin_galois_eq_lem_3026 (algebraMap k ℂ) (u.valuation k).valuationSubring
  have E : (u.valuation k).IsEquiv (O.comap (algebraMap k ℂ)).valuation := hO ▸ Valuation.isEquiv_valuation_valuationSubring _
  have vp : O.valuation (p : ℂ) < 1 := by
    have : u.valuation k (algebraMap (𝓞 k) k p) < 1 := (u.valuation_lt_one_iff_mem _).2 (by
      have := hl.1.le (Ideal.mem_span_singleton_self (p : ℤ))
      simpa [Ideal.under] using this)
    rw [E.lt_one_iff_lt_one, val_iff_lem_312] at this
    simpa using this
  obtain ⟨π, hπ⟩ := u.valuation_exists_uniformizer k
  have : NumberField (⊥ : IntermediateField ℚ ℂ) := NumberField.of_module_finite ℚ _
  obtain ⟨σ, -, h2, h3⟩ := polynomial_rings_eq_zero_of_inj_lem_4 ⊥ (artin_galois_eq_lem_3544 A) O hp.ne_zero vp (artin_galois_exists_lem_354 k π.2) fun b hb e => by
    obtain ⟨q, rfl⟩ := IntermediateField.mem_bot.1 hb
    have : u.valuation k (algebraMap ℚ k q) = u.valuation k π := E.eq_iff.2 ((val_iff_lem_20 O _ _ _).2 e)
    rw [← HeightOneSpectrum.valuation_liesOver k v u q, hπ] at this
    have l := congrArg log this
    rw [log_pow, log_exp, nsmul_eq_mul] at l
    exact e1 (by exact_mod_cast Int.eq_one_of_dvd_one (Int.natCast_nonneg _) ⟨-_, by rw [mul_neg, l, neg_neg]⟩)
  exact ⟨O, σ, vp, h2, π, π.2, h3⟩

lemma artin_galois_eq_lem_664 {M l : ℕ} (hM : 4 ∣ M) (M0 : 0 < M) (convexMeasureDef_642 : l ≠ 0) (c : ArtinGaloisFramesNs g) : ∃ (c' : MatrixLinearNs1568 g M) (c₁ n : ArtinGaloisFramesNs g),
    (l : ℤ) • c = (l : ℤ) • c₁ + (2 * (2 * l) : ℤ) • n ∧ ∀ τ : ArtinGaloisNs1088 g, coreArithmeticDef_854 (2 * l) τ ((l : ℤ) • c₁) = matrix_linear_eq_zero_of_mvpoly_poly_lem_124 M τ c' := by
  obtain ⟨r, rfl⟩ := hM
  refine ⟨fun i => ⟨(c i % 4).toNat * r, ?_⟩, fun i => c i % 4, fun i => c i / 4, ?_, fun τ => ?_⟩
  · exact Nat.mul_lt_mul_of_pos_right (by omega) (by omega)
  · ext i
    simp only [Pi.add_apply, Pi.smul_apply, smul_eq_mul]
    linear_combination (-(l : ℤ)) * Int.emod_add_mul_ediv (c i) 4
  · rw [coreArithmeticDef_854, matrix_linear_eq_zero_of_mvpoly_poly_lem_124]; congr 1; ext i
    have h1 : (l : ℚ) ≠ 0 := by exact_mod_cast convexMeasureDef_642
    have h2 : (r : ℚ) ≠ 0 := by exact_mod_cast (by omega : r ≠ 0)
    have h3 : (((c i % 4).toNat : ℕ) : ℚ) = ((c i % 4 : ℤ) : ℚ) := by
      rw [← Int.cast_natCast, Int.toNat_of_nonneg (by omega)]
    simp only [Pi.smul_apply, smul_eq_mul, Nat.cast_mul, h3, Int.cast_mul, Int.cast_natCast, Nat.cast_ofNat]
    field_simp; ring
lemma artin_galois_exists_lem_40 (H : IsCoreArithmeticLtPred76) {M l : ℕ} (hM : 4 ∣ M) (M0 : 0 < M) (convexMeasureDef_642 : l ≠ 0) (c : ArtinGaloisFramesNs g) : ∃ (c' : MatrixLinearNs1568 g M) (e : ℤ),
    ∀ τ ∈ absDef_314 g, ∀ c₀, matrix_linear_eq_zero_of_mvpoly_poly_lem_124 M τ c₀ ≠ 0 → subsetEqualIndicator l c₀ τ ((l : ℤ) • c) = coreArithmeticDef_2886 (2 * l) e * artin_galois_eq_lem_56 M c₀ τ c' := by
  obtain ⟨c', c₁, n, e1, e2⟩ := artin_galois_eq_lem_664 hM M0 convexMeasureDef_642 c
  refine ⟨c', 4 * (2 * l) ^ 2 * sumDef_8 n + 2 * (2 * l) * coreArithmeticDef_62 n ((l : ℤ) • c₁), fun τ hτ c₀ h0 => ?_⟩
  rw [e1, (artin_galois_prop_lem_422 H convexMeasureDef_642 hτ h0).1.convex_measure_exists_lem_240, subsetEqualIndicator, e2, artin_galois_eq_lem_56]
lemma artin_galois_prop_lem_2006 (H : IsCoreArithmeticLtPred76) {M l : ℕ} (hM : 4 ∣ M) (M0 : 0 < M) (convexMeasureDef_642 : l ≠ 0) {τ : ArtinGaloisNs1088 g} (hτ : τ ∈ absDef_314 g) {c₀ : MatrixLinearNs1568 g M}
    (h0 : matrix_linear_eq_zero_of_mvpoly_poly_lem_124 M τ c₀ ≠ 0) (ha : ∀ c, IsAlgebraic ℚ (artin_galois_eq_lem_56 M c₀ τ c)) (a : ArtinGaloisFramesNs g) : IsAlgebraic ℚ (subsetEqualIndicator l c₀ τ a) := by
  have S := (artin_galois_prop_lem_422 H convexMeasureDef_642 hτ h0).1
  have i := witt_subspace_eq_lem_48 S (by omega) (algebraicClosure ℚ ℂ).toSubring (fun m => by
    obtain ⟨c', e, he⟩ := artin_galois_exists_lem_40 H hM M0 convexMeasureDef_642 ((2 : ℤ) • m)
    have : (2 * l : ℤ) • m = (l : ℤ) • (2 : ℤ) • m := by module
    rw [this, he τ hτ c₀ h0]
    refine mem_algebraicClosure_iff.2 (IsAlgebraic.mul (IsAlgebraic.of_pow (n := 8 * (2 * l : ℤ).natAbs ^ 2) ?_ ?_) (ha c'))
    · have : 0 < (2 * l : ℤ).natAbs := by omega
      positivity
    · rw [core_arithmetic_ne_zero_lem_2 S]; exact isAlgebraic_one) a
  have i' : IsIntegral (algebraicClosure ℚ ℂ) (2 ^ g * subsetEqualIndicator l c₀ τ a) := i
  have := i'.isAlgebraic.restrictScalars ℚ
  have t : IsAlgebraic ℚ ((2 : ℂ) ^ g)⁻¹ := ((isAlgebraic_nat 2).pow g).inv
  simpa using t.mul this

end MatrixLinearNs2372.CoreArithmeticInjNs
