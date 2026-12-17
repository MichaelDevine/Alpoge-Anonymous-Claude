import Proofs.Galois.GaloisIntermediateFieldNumberFieldIff2
import Proofs.IntermediateField.IntermediateFieldNumberFieldMvpoly29

set_option autoImplicit false

noncomputable section
namespace aux_sym_9078.aux_sym_6397
open Matrix aux_sym_9078.aux_sym_6091 NumberField IsDedekindDomain WithZero
open aux_sym_9078.aux_sym_7320 (AuxStruct297 AuxStruct101)
variable {g : ℕ}

lemma aux_lem_11536 (h : F.auxDef_11238) : AuxNs120 := fun L c => (h L c).1

lemma aux_lem_32162 (a b : ℂ) : ex (a + b) = ex a * ex b := by rw [ex, ex, ex, mul_add, Complex.exp_add]
lemma aux_lem_5761 (n : ℤ) (a : ℂ) : ex (n * a) = ex a ^ n := by
  rw [ex, ex, ← Complex.exp_int_mul]; congr 1; ring
lemma aux_lem_30912 {n : ℕ} (h : n ≠ 0) : IsPrimitiveRoot (ex (1 / n)) n := by
  have := Complex.isPrimitiveRoot_exp n h
  rw [ex]; convert this using 2; ring
lemma aux_eq_lem_7273 {l : ℕ} (h : l ≠ 0) (n : ℤ) : aux_sym_10798 (2 * l) (32 * l * n) = ex (1 / l) ^ n := by
  rw [← aux_lem_5761, aux_sym_10798]; congr 1
  have : (l : ℂ) ≠ 0 := by exact_mod_cast h
  push_cast; field_simp; ring
lemma aux_lem_6420 {l : ℕ} (h : l ≠ 0) : AuxNs369 l (aux_sym_10798 (2 * l)) := fun n e => by
  rw [aux_eq_lem_7273 h] at e
  exact ((aux_lem_30912 h).zpow_eq_one_iff_dvd n).1 e
lemma of_complex_lem_521 (H : auxDef_11178) {l : ℕ} (h : l ≠ 0) {τ : aux_sym_3628 g} (hτ : τ ∈ aux_sym_5808 g) {s : ℂ} (hs : s ≠ 0) :
    aux_sym_10109 (2 * l) (aux_sym_10798 (2 * l)) (fun x => s * aux_sym_3191 (2 * l) τ x) ∧ aux_sym_1148 (2 * l) (fun x => s * aux_sym_3191 (2 * l) τ x) := by
  have := H g (2 * l) (by omega) τ hτ
  rw [show ((2 * l : ℕ) : ℤ) = 2 * l by push_cast; rfl] at this
  exact ⟨aux_lem_15725 this.1 s, fun a => (this.2 a).imp fun m hm => mul_ne_zero hs hm⟩
lemma aux_lem_4344 (H : auxDef_11178) {M l : ℕ} (h : l ≠ 0) {τ : aux_sym_3628 g} (hτ : τ ∈ aux_sym_5808 g) {c₀ : aux_sym_6119 g M} (hs : aux_sym_9136 M τ c₀ ≠ 0) :
    aux_sym_10109 (2 * l) (aux_sym_10798 (2 * l)) (aux_decl_215 l c₀ τ) ∧ aux_sym_1148 (2 * l) (aux_decl_215 l c₀ τ) := by
  have e : aux_decl_215 l c₀ τ = fun x => (aux_sym_9136 M τ c₀)⁻¹ * aux_sym_3191 (2 * l) τ x := by
    ext x; rw [aux_decl_215, div_eq_inv_mul]
  rw [e]; exact of_complex_lem_521 H h hτ (inv_ne_zero hs)
lemma aux_sym_6978 {F Γ : Type} [Field F] [LinearOrderedCommGroupWithZero Γ] (v : Valuation F Γ) {a b : F}
    (ha : v a ≤ 1) (hb : v b ≤ 1) (h : v (a * b) = 1) : v a = 1 ∧ v b = 1 := by
  rw [map_mul] at h
  exact ⟨le_antisymm ha (h ▸ mul_le_of_le_one_right' hb), le_antisymm hb (h ▸ mul_le_of_le_one_left' ha)⟩
lemma aux_lem_23070 {l : ℕ} (hl : Odd l) {A B : AuxNs196 g ℤ} (hA : AuxNs1940 32 A 1) (hB : AuxNs1940 32 B 1) (h : AuxNs1940 l A B) :
    AuxNs1940 (32 * l) A B := fun i j => by
  obtain ⟨k, hk⟩ := hl
  have c2 : IsCoprime (l : ℤ) 2 := ⟨1, -k, by rw [hk]; push_cast; ring⟩
  have h_step_13375 : IsCoprime (l : ℤ) 32 := by simpa using c2.pow_right (n := 5)
  have := dvd_sub (hA i j) (hB i j)
  simp only [Matrix.sub_apply, sub_sub_sub_cancel_right] at this
  push_cast
  exact h_step_13375.symm.mul_dvd this (h i j)

theorem aux_sym_2410 (H : auxDef_11178) : complexDef_82 := by
  intro g l hl ho τ hτ s κ O a b h2 hκ G ha hb _ _ e
  have s0 : s ≠ 0 := by
    rintro rfl
    obtain ⟨m, hm⟩ := (G 0).2
    simp at hm
  obtain ⟨S, N⟩ := of_complex_lem_521 H hl.ne_zero hτ s0
  obtain ⟨v2, aux_sym_2124⟩ := aux_sym_6978 O.valuation (by simpa using aux_sym_7145 O.valuation 2) (aux_sym_7145 O.valuation l) h2
  have k : ∀ {A B : AuxNs196 g ℤ}, AuxNs1940 32 A 1 → AuxNs1940 32 B 1 →
      (∀ x, O.valuation (s * aux_sym_3191 (2 * l) τ (A *ᵥ x) - κ * (s * aux_sym_3191 (2 * l) τ (B *ᵥ x))) < 1) → AuxNs1940 (32 * l) A B :=
    fun hA hB e => aux_lem_23070 ho hA hB (aux_lem_26172 O.valuation l ho S N v2 aux_sym_2124 (aux_lem_6420 hl.ne_zero) G hA hB hκ.le e)
  have n : ∀ (A : AuxNs196 g ℤ) x, s * aux_sym_3191 (2 * l) τ (-A *ᵥ x) = s * aux_sym_3191 (2 * l) τ (A *ᵥ x) := fun A x => by
    rw [neg_mulVec]; exact S.even _
  rcases ha with hA | hA <;> rcases hb with hB | hB
  · exact .inl (k hA hB e)
  · exact .inr (k hA (aux_lem_10607 hB) fun x => by rw [n]; exact e x)
  · exact .inr (aux_lem_9624 (k (aux_lem_10607 hA) hB fun x => by rw [n]; exact e x))
  · exact .inl (by simpa using aux_lem_9624 (k (aux_lem_10607 hA) (aux_lem_10607 hB) fun x => by rw [n, n]; exact e x))

lemma aux_ne_zero_lem_712 {L : Type} [Field L] [CharZero L] (O : ValuationSubring L) {a : L} (ha : IsAlgebraic ℚ a) (a0 : a ≠ 0)
    (h : O.valuation a < 1) : ∃ p : ℕ, p ≠ 0 ∧ O.valuation (p : L) < 1 := by
  obtain ⟨n, n0, hn⟩ := ((IsFractionRing.isAlgebraic_iff ℤ ℚ L).2 ha.inv).exists_integral_multiple
  refine ⟨n.natAbs, Int.natAbs_ne_zero.2 n0, ?_⟩
  have := (O.valuation_le_one_iff _).2 (aux_lem_19358 O hn)
  have e : O.valuation ((n.natAbs : ℕ) : L) = O.valuation (n • a⁻¹) * O.valuation a := by
    rw [← map_mul, zsmul_eq_mul, inv_mul_cancel_right₀ a0, ← Int.cast_natCast]
    rcases Int.natAbs_eq n with e | e
    · rw [← e]
    · rw [← Valuation.map_neg, ← Int.cast_neg, ← e]
  rw [e]
  exact (mul_le_of_le_one_left' this).trans_lt h

theorem aux_sym_4255 (A : F.auxDef_11238) : complexDef_83 := by
  intro k _ O O' σ h hσ
  by_cases c : ∃ p : ℕ, p ≠ 0 ∧ O.valuation (p : ℂ) < 1
  · obtain ⟨p, p0, hp⟩ := c
    obtain ⟨ρ, h1, h2⟩ := aux_sym_79 k (aux_lem_11536 A) O O' p0 hp h
    refine ⟨(ρ.symm.trans σ).trans ρ, fun a ha hO => ?_, fun a ha hs => ?_⟩
    · have hb := aux_lem_2838 ρ.symm.toRingHom ha
      have := hσ _ hb ((h2 _ hb).2 (by simpa using hO))
      have hc := (aux_lem_2838 σ.toRingHom hb).sub hb
      rw [← ValuationSubring.mem_nonunits_iff, ValuationSubring.mem_nonunits_iff_or] at this ⊢
      have e : (ρ.symm.trans σ).trans ρ a - a = ρ (σ (ρ.symm a) - ρ.symm a) := by simp
      rw [e, ← map_inv₀, map_eq_zero]
      exact this.imp id fun n m => n ((h2 _ hc.inv).2 m)
    · have : ρ.symm a = a := ρ.symm_apply_eq.2 (h1 a ha).symm
      simp only [RingEquiv.trans_apply, this, h1 _ hs]
  · refine ⟨RingEquiv.refl ℂ, fun a _ _ => by simp, fun a ha _ => ?_⟩
    have al := of_complex_lem_325 k ha
    have m : a ∈ O := by
      by_contra n
      have a0 : a ≠ 0 := by rintro rfl; exact n O.zero_mem
      exact c (aux_ne_zero_lem_712 O al.inv (inv_ne_zero a0) (O.inv_mem_nonunits_iff.2 (.inr n)))
    by_contra n
    exact c (aux_ne_zero_lem_712 O ((aux_lem_2838 σ.toRingHom al).sub al) (sub_ne_zero.2 fun e => n e.symm) (hσ a al m))

lemma comap_eq_of_ring_hom_lem_3 {K L : Type} [Field K] [Field L] (f : K →+* L) (w : ValuationSubring K) :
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

theorem aux_sym_5212 (A : F.auxDef_11238) : auxDef_3853 := by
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
  obtain ⟨O, hO⟩ := comap_eq_of_ring_hom_lem_3 (algebraMap k ℂ) (u.valuation k).valuationSubring
  have E : (u.valuation k).IsEquiv (O.comap (algebraMap k ℂ)).valuation := hO ▸ Valuation.isEquiv_valuation_valuationSubring _
  have vp : O.valuation (p : ℂ) < 1 := by
    have : u.valuation k (algebraMap (𝓞 k) k p) < 1 := (u.valuation_lt_one_iff_mem _).2 (by
      have := hl.1.le (Ideal.mem_span_singleton_self (p : ℤ))
      simpa [Ideal.under] using this)
    rw [E.lt_one_iff_lt_one, comap_iff_of_ring_hom_lem_22] at this
    simpa using this
  obtain ⟨π, hπ⟩ := u.valuation_exists_uniformizer k
  have : NumberField (⊥ : IntermediateField ℚ ℂ) := NumberField.of_module_finite ℚ _
  obtain ⟨σ, -, h2, h3⟩ := aux_sym_4978 ⊥ (aux_lem_11536 A) O hp.ne_zero vp (of_complex_lem_325 k π.2) fun b hb e => by
    obtain ⟨q, rfl⟩ := IntermediateField.mem_bot.1 hb
    have : u.valuation k (algebraMap ℚ k q) = u.valuation k π := E.eq_iff.2 ((comap_iff_of_ring_hom_lem O _ _ _).2 e)
    rw [← HeightOneSpectrum.valuation_liesOver k v u q, hπ] at this
    have l := congrArg log this
    rw [log_pow, log_exp, nsmul_eq_mul] at l
    exact e1 (by exact_mod_cast Int.eq_one_of_dvd_one (Int.natCast_nonneg _) ⟨-_, by rw [mul_neg, l, neg_neg]⟩)
  exact ⟨O, σ, vp, h2, π, π.2, h3⟩

lemma aux_sym_944 {M l : ℕ} (hM : 4 ∣ M) (M0 : 0 < M) (aux_sym_7933 : l ≠ 0) (c : AuxStruct24 g) : ∃ (c' : aux_sym_6119 g M) (c₁ n : AuxStruct24 g),
    (l : ℤ) • c = (l : ℤ) • c₁ + (2 * (2 * l) : ℤ) • n ∧ ∀ τ : aux_sym_3628 g, aux_sym_3191 (2 * l) τ ((l : ℤ) • c₁) = aux_sym_9136 M τ c' := by
  obtain ⟨r, rfl⟩ := hM
  refine ⟨fun i => ⟨(c i % 4).toNat * r, ?_⟩, fun i => c i % 4, fun i => c i / 4, ?_, fun τ => ?_⟩
  · exact Nat.mul_lt_mul_of_pos_right (by omega) (by omega)
  · ext i
    simp only [Pi.add_apply, Pi.smul_apply, smul_eq_mul]
    linear_combination (-(l : ℤ)) * Int.emod_add_mul_ediv (c i) 4
  · rw [aux_sym_3191, aux_sym_9136]; congr 1; ext i
    have h1 : (l : ℚ) ≠ 0 := by exact_mod_cast aux_sym_7933
    have h2 : (r : ℚ) ≠ 0 := by exact_mod_cast (by omega : r ≠ 0)
    have h3 : (((c i % 4).toNat : ℕ) : ℚ) = ((c i % 4 : ℤ) : ℚ) := by
      rw [← Int.cast_natCast, Int.toNat_of_nonneg (by omega)]
    simp only [Pi.smul_apply, smul_eq_mul, Nat.cast_mul, h3, Int.cast_mul, Int.cast_natCast, Nat.cast_ofNat]
    field_simp; ring
lemma aux_ne_zero_lem_48 (H : auxDef_11178) {M l : ℕ} (hM : 4 ∣ M) (M0 : 0 < M) (aux_sym_7933 : l ≠ 0) (c : AuxStruct24 g) : ∃ (c' : aux_sym_6119 g M) (e : ℤ),
    ∀ τ ∈ aux_sym_5808 g, ∀ c₀, aux_sym_9136 M τ c₀ ≠ 0 → aux_decl_215 l c₀ τ ((l : ℤ) • c) = aux_sym_10798 (2 * l) e * aux_sym_177 M c₀ τ c' := by
  obtain ⟨c', c₁, n, e1, e2⟩ := aux_sym_944 hM M0 aux_sym_7933 c
  refine ⟨c', 4 * (2 * l) ^ 2 * aux_sym_178 n + 2 * (2 * l) * aux_sym_251 n ((l : ℤ) • c₁), fun τ hτ c₀ h0 => ?_⟩
  rw [e1, (aux_lem_4344 H aux_sym_7933 hτ h0).1.aux_sym_5201, aux_decl_215, e2, aux_sym_177]
lemma aux_lem_21415 (H : auxDef_11178) {M l : ℕ} (hM : 4 ∣ M) (M0 : 0 < M) (aux_sym_7933 : l ≠ 0) {τ : aux_sym_3628 g} (hτ : τ ∈ aux_sym_5808 g) {c₀ : aux_sym_6119 g M}
    (h0 : aux_sym_9136 M τ c₀ ≠ 0) (ha : ∀ c, IsAlgebraic ℚ (aux_sym_177 M c₀ τ c)) (a : AuxStruct24 g) : IsAlgebraic ℚ (aux_decl_215 l c₀ τ a) := by
  have S := (aux_lem_4344 H aux_sym_7933 hτ h0).1
  have i := aux_decl_440 S (by omega) (algebraicClosure ℚ ℂ).toSubring (fun m => by
    obtain ⟨c', e, he⟩ := aux_ne_zero_lem_48 H hM M0 aux_sym_7933 ((2 : ℤ) • m)
    have : (2 * l : ℤ) • m = (l : ℤ) • (2 : ℤ) • m := by module
    rw [this, he τ hτ c₀ h0]
    refine mem_algebraicClosure_iff.2 (IsAlgebraic.mul (IsAlgebraic.of_pow (n := 8 * (2 * l : ℤ).natAbs ^ 2) ?_ ?_) (ha c'))
    · have : 0 < (2 * l : ℤ).natAbs := by omega
      positivity
    · rw [aux_eq_lem_25 S]; exact isAlgebraic_one) a
  have i' : IsIntegral (algebraicClosure ℚ ℂ) (2 ^ g * aux_decl_215 l c₀ τ a) := i
  have := i'.isAlgebraic.restrictScalars ℚ
  have t : IsAlgebraic ℚ ((2 : ℂ) ^ g)⁻¹ := ((isAlgebraic_nat 2).pow g).inv
  simpa using t.mul this

end aux_sym_9078.aux_sym_6397
