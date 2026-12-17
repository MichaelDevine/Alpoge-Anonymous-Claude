import Proofs.NumberField.NumberFieldPolyMatrix

namespace aux_sym_5167.aux_sym_10058.AuxNs2956
open NumberField Module

variable {𝔽 : Type} [Field 𝔽] [NumberField 𝔽] {K : Type} [Field K] (P : ℕ) [Fact P.Prime] [CharP K P]

private theorem ideal_lem_17 {J : Ideal (𝓞 𝔽)} (h_step_35628 : J ≠ ⊥)
    (aux_sym_5952 : J ⊔ Ideal.span {(P : 𝓞 𝔽)} = ⊤) : ¬ P ∣ Ideal.absNorm J := by
  intro hdvd
  have aux_sym_8036 : Nat.card (𝓞 𝔽 ⧸ J) ≠ 0 := by
    rw [← Submodule.cardQuot_apply, ← Ideal.absNorm_apply]
    exact fun h => h_step_35628 (Ideal.absNorm_eq_zero_iff.mp h)
  have : Finite (𝓞 𝔽 ⧸ J) := Nat.finite_of_card_ne_zero aux_sym_8036
  let : Fintype (𝓞 𝔽 ⧸ J) := Fintype.ofFinite _
  rw [Ideal.absNorm_apply, Submodule.cardQuot_apply, Nat.card_eq_fintype_card] at hdvd
  obtain ⟨x, hx⟩ := exists_prime_addOrderOf_dvd_card P hdvd
  obtain ⟨y, rfl⟩ := Ideal.Quotient.mk_surjective x
  have h_step_33559 : (P : 𝓞 𝔽) * y ∈ J := by
    rw [← Ideal.Quotient.eq_zero_iff_mem, map_mul, map_natCast, ← nsmul_eq_mul, ← hx, addOrderOf_nsmul_eq_zero]
  have h1 : (1 : 𝓞 𝔽) ∈ J ⊔ Ideal.span {(P : 𝓞 𝔽)} := aux_sym_5952 ▸ Submodule.mem_top
  obtain ⟨j, hj, z, hz, h_step_14654⟩ := Submodule.mem_sup.mp h1
  obtain ⟨w, rfl⟩ := Ideal.mem_span_singleton'.mp hz
  have hy : y ∈ J := by
    have : y = y * j + (P * y) * w := by
      calc y = y * (j + w * P) := by rw [h_step_14654, mul_one]
        _ = y * j + (P * y) * w := by ring
    rw [this]
    exact J.add_mem (J.mul_mem_left y hj) (J.mul_mem_right w h_step_33559)
  have h0 : Ideal.Quotient.mk J y = 0 := Ideal.Quotient.eq_zero_iff_mem.mpr hy
  rw [h0, addOrderOf_zero] at hx
  exact (Fact.out : P.Prime).one_lt.ne hx

omit [Fact P.Prime] in
private theorem finrank_ideal_eq_lem_9 :
    Ideal.absNorm (Ideal.span {(P : 𝓞 𝔽)}) = P ^ finrank ℚ 𝔽 := by
  rw [Ideal.absNorm_span_natCast, RingOfIntegers.rank]

private theorem ideal_ne_lem_9 :
    Ideal.span {(P : 𝓞 𝔽)} ≠ ⊥ ∧ Ideal.span {(P : 𝓞 𝔽)} ≠ ⊤ := by
  have hd : 0 < finrank ℚ 𝔽 := finrank_pos
  have hP1 := (Fact.out : P.Prime).one_lt
  constructor
  · intro h
    have := finrank_ideal_eq_lem_9 (𝔽 := 𝔽) P
    rw [h, Ideal.absNorm_bot] at this
    exact (pow_ne_zero _ (by omega : P ≠ 0)) this.symm
  · intro h
    have := finrank_ideal_eq_lem_9 (𝔽 := 𝔽) P
    rw [h, Ideal.absNorm_top] at this
    exact (Nat.one_lt_pow hd.ne' hP1).ne this

private theorem ideal_ne_zero_lem_3 {I : Ideal (𝓞 𝔽)} (hI : I ≠ ⊥) :
    ∃ x ∈ I, x ≠ 0 ∧
      padicValNat P (Ideal.absNorm (Ideal.span {x})) = padicValNat P (Ideal.absNorm I) := by
  obtain ⟨hPb, h_step_26073⟩ := ideal_ne_lem_9 (𝔽 := 𝔽) P
  have hIP : I * Ideal.span {(P : 𝓞 𝔽)} ≠ 0 := mul_ne_zero hI hPb
  obtain ⟨x, hx⟩ := IsDedekindDomain.exists_sup_span_eq Ideal.mul_le_left hIP
  have hxI : Ideal.span {x} ≤ I := hx ▸ le_sup_right
  obtain ⟨L, hL⟩ := Ideal.dvd_iff_le.mpr hxI
  have hcop : Ideal.span {(P : 𝓞 𝔽)} ⊔ L = ⊤ := by
    apply mul_left_cancel₀ hI
    rw [Ideal.mul_sup, ← hL, hx, Ideal.mul_top]
  have hx0 : x ≠ 0 := by
    rintro rfl
    have h_step_14704 : L = ⊥ := by
      rw [Set.singleton_zero, Ideal.span_zero] at hL
      exact (mul_eq_zero.mp hL.symm).resolve_left hI
    rw [h_step_14704, sup_bot_eq] at hcop
    exact h_step_26073 hcop
  have h_step_14704 : L ≠ ⊥ := by
    rintro rfl
    rw [Ideal.mul_bot, Ideal.span_singleton_eq_bot] at hL
    exact hx0 hL
  refine ⟨x, hxI (Ideal.mem_span_singleton_self x), hx0, ?_⟩
  have hnI : Ideal.absNorm I ≠ 0 := fun h => hI (Ideal.absNorm_eq_zero_iff.mp h)
  have aux_sym_6924 : Ideal.absNorm L ≠ 0 := fun h => h_step_14704 (Ideal.absNorm_eq_zero_iff.mp h)
  have hnd : ¬ P ∣ Ideal.absNorm L :=
    ideal_lem_17 P h_step_14704 (by rw [sup_comm]; exact hcop)
  rw [hL, map_mul, padicValNat.mul hnI aux_sym_6924, padicValNat.eq_zero_of_not_dvd hnd, add_zero]

theorem finrank_ideal_ne_zero_of_card_lem (τ : 𝓞 𝔽 →+* K) {f : ℕ} (hf : Nat.card (𝓞 𝔽 ⧸ RingHom.ker τ) = P ^ f)
    (hP : (P : 𝓞 𝔽) ∉ RingHom.ker τ ^ 2) :
    ∃ a b : 𝓞 𝔽, a ≠ 0 ∧ b ≠ 0 ∧ τ a = 0 ∧ padicValInt P (Algebra.norm ℤ a) ≤ f ∧
      padicValInt P (Algebra.norm ℤ b) + f ≤ finrank ℚ 𝔽 ∧
      ∀ c ∈ RingHom.ker τ, b * c ∈ Ideal.span {(P : 𝓞 𝔽)} := by
  obtain ⟨hPb, -⟩ := ideal_ne_lem_9 (𝔽 := 𝔽) P
  have h_step_12561 : (P : 𝓞 𝔽) ∈ RingHom.ker τ := by
    rw [RingHom.mem_ker, map_natCast, CharP.cast_eq_zero]
  have hle : Ideal.span {(P : 𝓞 𝔽)} ≤ RingHom.ker τ := (Ideal.span_singleton_le_iff_mem _).mpr h_step_12561
  have h_step_35981 : RingHom.ker τ ≠ ⊥ := fun h => hPb (le_bot_iff.mp (h ▸ hle))
  have hnorm : Ideal.absNorm (RingHom.ker τ) = P ^ f := by
    rw [Ideal.absNorm_apply, Submodule.cardQuot_apply, hf]
  have aux_sym_6589 : ∀ x : 𝓞 𝔽, padicValInt P (Algebra.norm ℤ x) = padicValNat P (Ideal.absNorm (Ideal.span {x})) := by
    intro x
    rw [Ideal.absNorm_span_singleton]
    rfl
  obtain ⟨a, ha, ha0, hav⟩ := ideal_ne_zero_lem_3 P h_step_35981
  obtain ⟨J, aux_sym_5952⟩ := Ideal.dvd_iff_le.mpr hle
  have h_step_35628 : J ≠ ⊥ := by
    rintro rfl
    rw [Ideal.mul_bot] at aux_sym_5952
    exact hPb aux_sym_5952
  obtain ⟨b, hb, aux_sym_989, hbv⟩ := ideal_ne_zero_lem_3 P h_step_35628
  refine ⟨a, b, ha0, aux_sym_989, (RingHom.mem_ker).mp ha, ?_, ?_, ?_⟩
  · rw [aux_sym_6589, hav, hnorm, padicValNat.prime_pow]
  · have h_step_15334 : Ideal.absNorm J ≠ 0 := fun h => h_step_35628 (Ideal.absNorm_eq_zero_iff.mp h)
    have h_step_25190 := congrArg (padicValNat P) (finrank_ideal_eq_lem_9 (𝔽 := 𝔽) P)
    rw [aux_sym_5952, map_mul, hnorm, padicValNat.mul (pow_ne_zero _ (Fact.out : P.Prime).ne_zero) h_step_15334,
      padicValNat.prime_pow, padicValNat.prime_pow] at h_step_25190
    rw [aux_sym_6589, hbv]
    omega
  · intro c hc
    rw [aux_sym_5952, mul_comm b c]
    exact Ideal.mul_mem_mul hc hb

end aux_sym_5167.aux_sym_10058.AuxNs2956
