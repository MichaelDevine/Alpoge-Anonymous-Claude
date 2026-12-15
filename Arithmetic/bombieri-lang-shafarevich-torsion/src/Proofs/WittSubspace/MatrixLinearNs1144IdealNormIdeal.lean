import Proofs.ArtinGalois.MatrixLinearNs1144FinrankMatrixFinrank

namespace Arithmetic2.AllDegreesForm.MatrixLinearNs1144
open NumberField Module

variable {𝔽 : Type} [Field 𝔽] [NumberField 𝔽] {K : Type} [Field K] (P : ℕ) [Fact P.Prime] [CharP K P]

private theorem ideal_norm_ideal_dvd_lem {J : Ideal (𝓞 𝔽)} (h_lt_hyp_1466 : J ≠ ⊥)
    (matrix_eq_zero_lem_168 : J ⊔ Ideal.span {(P : 𝓞 𝔽)} = ⊤) : ¬ P ∣ Ideal.absNorm J := by
  intro hdvd
  have coeff_ne_zero_of_val_lem : Nat.card (𝓞 𝔽 ⧸ J) ≠ 0 := by
    rw [← Submodule.cardQuot_apply, ← Ideal.absNorm_apply]
    exact fun h => h_lt_hyp_1466 (Ideal.absNorm_eq_zero_iff.mp h)
  have : Finite (𝓞 𝔽 ⧸ J) := Nat.finite_of_card_ne_zero coeff_ne_zero_of_val_lem
  let : Fintype (𝓞 𝔽 ⧸ J) := Fintype.ofFinite _
  rw [Ideal.absNorm_apply, Submodule.cardQuot_apply, Nat.card_eq_fintype_card] at hdvd
  obtain ⟨x, hx⟩ := exists_prime_addOrderOf_dvd_card P hdvd
  obtain ⟨y, rfl⟩ := Ideal.Quotient.mk_surjective x
  have h_step_hyp_38010 : (P : 𝓞 𝔽) * y ∈ J := by
    rw [← Ideal.Quotient.eq_zero_iff_mem, map_mul, map_natCast, ← nsmul_eq_mul, ← hx, addOrderOf_nsmul_eq_zero]
  have h1 : (1 : 𝓞 𝔽) ∈ J ⊔ Ideal.span {(P : 𝓞 𝔽)} := matrix_eq_zero_lem_168 ▸ Submodule.mem_top
  obtain ⟨j, hj, z, hz, h_step_hyp_16642⟩ := Submodule.mem_sup.mp h1
  obtain ⟨w, rfl⟩ := Ideal.mem_span_singleton'.mp hz
  have hy : y ∈ J := by
    have : y = y * j + (P * y) * w := by
      calc y = y * (j + w * P) := by rw [h_step_hyp_16642, mul_one]
        _ = y * j + (P * y) * w := by ring
    rw [this]
    exact J.add_mem (J.mul_mem_left y hj) (J.mul_mem_right w h_step_hyp_38010)
  have h0 : Ideal.Quotient.mk J y = 0 := Ideal.Quotient.eq_zero_iff_mem.mpr hy
  rw [h0, addOrderOf_zero] at hx
  exact (Fact.out : P.Prime).one_lt.ne hx

omit [Fact P.Prime] in
private theorem ideal_norm_ideal_finrank_eq_lem_16 :
    Ideal.absNorm (Ideal.span {(P : 𝓞 𝔽)}) = P ^ finrank ℚ 𝔽 := by
  rw [Ideal.absNorm_span_natCast, RingOfIntegers.rank]

private theorem ideal_ne_lem_26 :
    Ideal.span {(P : 𝓞 𝔽)} ≠ ⊥ ∧ Ideal.span {(P : 𝓞 𝔽)} ≠ ⊤ := by
  have hd : 0 < finrank ℚ 𝔽 := finrank_pos
  have hP1 := (Fact.out : P.Prime).one_lt
  constructor
  · intro h
    have := ideal_norm_ideal_finrank_eq_lem_16 (𝔽 := 𝔽) P
    rw [h, Ideal.absNorm_bot] at this
    exact (pow_ne_zero _ (by omega : P ≠ 0)) this.symm
  · intro h
    have := ideal_norm_ideal_finrank_eq_lem_16 (𝔽 := 𝔽) P
    rw [h, Ideal.absNorm_top] at this
    exact (Nat.one_lt_pow hd.ne' hP1).ne this

private theorem padic_val_ideal_norm_ideal_exists_lem {I : Ideal (𝓞 𝔽)} (hI : I ≠ ⊥) :
    ∃ x ∈ I, x ≠ 0 ∧
      padicValNat P (Ideal.absNorm (Ideal.span {x})) = padicValNat P (Ideal.absNorm I) := by
  obtain ⟨hPb, h_step_hyp_29500⟩ := ideal_ne_lem_26 (𝔽 := 𝔽) P
  have hIP : I * Ideal.span {(P : 𝓞 𝔽)} ≠ 0 := mul_ne_zero hI hPb
  obtain ⟨x, hx⟩ := IsDedekindDomain.exists_sup_span_eq Ideal.mul_le_left hIP
  have hxI : Ideal.span {x} ≤ I := hx ▸ le_sup_right
  obtain ⟨L, hL⟩ := Ideal.dvd_iff_le.mpr hxI
  have hcop : Ideal.span {(P : 𝓞 𝔽)} ⊔ L = ⊤ := by
    apply mul_left_cancel₀ hI
    rw [Ideal.mul_sup, ← hL, hx, Ideal.mul_top]
  have hx0 : x ≠ 0 := by
    rintro rfl
    have h_le_hyp_4022 : L = ⊥ := by
      rw [Set.singleton_zero, Ideal.span_zero] at hL
      exact (mul_eq_zero.mp hL.symm).resolve_left hI
    rw [h_le_hyp_4022, sup_bot_eq] at hcop
    exact h_step_hyp_29500 hcop
  have h_le_hyp_4022 : L ≠ ⊥ := by
    rintro rfl
    rw [Ideal.mul_bot, Ideal.span_singleton_eq_bot] at hL
    exact hx0 hL
  refine ⟨x, hxI (Ideal.mem_span_singleton_self x), hx0, ?_⟩
  have hnI : Ideal.absNorm I ≠ 0 := fun h => hI (Ideal.absNorm_eq_zero_iff.mp h)
  have prop_fld_1452 : Ideal.absNorm L ≠ 0 := fun h => h_le_hyp_4022 (Ideal.absNorm_eq_zero_iff.mp h)
  have hnd : ¬ P ∣ Ideal.absNorm L :=
    ideal_norm_ideal_dvd_lem P h_le_hyp_4022 (by rw [sup_comm]; exact hcop)
  rw [hL, map_mul, padicValNat.mul hnI prop_fld_1452, padicValNat.eq_zero_of_not_dvd hnd, add_zero]

theorem padic_val_ideal_ne_zero_of_card_lem (τ : 𝓞 𝔽 →+* K) {f : ℕ} (hf : Nat.card (𝓞 𝔽 ⧸ RingHom.ker τ) = P ^ f)
    (hP : (P : 𝓞 𝔽) ∉ RingHom.ker τ ^ 2) :
    ∃ a b : 𝓞 𝔽, a ≠ 0 ∧ b ≠ 0 ∧ τ a = 0 ∧ padicValInt P (Algebra.norm ℤ a) ≤ f ∧
      padicValInt P (Algebra.norm ℤ b) + f ≤ finrank ℚ 𝔽 ∧
      ∀ c ∈ RingHom.ker τ, b * c ∈ Ideal.span {(P : 𝓞 𝔽)} := by
  obtain ⟨hPb, -⟩ := ideal_ne_lem_26 (𝔽 := 𝔽) P
  have h_mem_hyp_1020 : (P : 𝓞 𝔽) ∈ RingHom.ker τ := by
    rw [RingHom.mem_ker, map_natCast, CharP.cast_eq_zero]
  have hle : Ideal.span {(P : 𝓞 𝔽)} ≤ RingHom.ker τ := (Ideal.span_singleton_le_iff_mem _).mpr h_mem_hyp_1020
  have h_ne_hyp_294 : RingHom.ker τ ≠ ⊥ := fun h => hPb (le_bot_iff.mp (h ▸ hle))
  have hnorm : Ideal.absNorm (RingHom.ker τ) = P ^ f := by
    rw [Ideal.absNorm_apply, Submodule.cardQuot_apply, hf]
  have core_arithmetic_eq_lem_15176 : ∀ x : 𝓞 𝔽, padicValInt P (Algebra.norm ℤ x) = padicValNat P (Ideal.absNorm (Ideal.span {x})) := by
    intro x
    rw [Ideal.absNorm_span_singleton]
    rfl
  obtain ⟨a, ha, ha0, hav⟩ := padic_val_ideal_norm_ideal_exists_lem P h_ne_hyp_294
  obtain ⟨J, matrix_eq_zero_lem_168⟩ := Ideal.dvd_iff_le.mpr hle
  have h_lt_hyp_1466 : J ≠ ⊥ := by
    rintro rfl
    rw [Ideal.mul_bot] at matrix_eq_zero_lem_168
    exact hPb matrix_eq_zero_lem_168
  obtain ⟨b, hb, polynomial_rings_eq_lem_496, hbv⟩ := padic_val_ideal_norm_ideal_exists_lem P h_lt_hyp_1466
  refine ⟨a, b, ha0, polynomial_rings_eq_lem_496, (RingHom.mem_ker).mp ha, ?_, ?_, ?_⟩
  · rw [core_arithmetic_eq_lem_15176, hav, hnorm, padicValNat.prime_pow]
  · have h_mem_hyp_1250 : Ideal.absNorm J ≠ 0 := fun h => h_lt_hyp_1466 (Ideal.absNorm_eq_zero_iff.mp h)
    have h_le_hyp_7034 := congrArg (padicValNat P) (ideal_norm_ideal_finrank_eq_lem_16 (𝔽 := 𝔽) P)
    rw [matrix_eq_zero_lem_168, map_mul, hnorm, padicValNat.mul (pow_ne_zero _ (Fact.out : P.Prime).ne_zero) h_mem_hyp_1250,
      padicValNat.prime_pow, padicValNat.prime_pow] at h_le_hyp_7034
    rw [core_arithmetic_eq_lem_15176, hbv]
    omega
  · intro c hc
    rw [matrix_eq_zero_lem_168, mul_comm b c]
    exact Ideal.mul_mem_mul hc hb

end Arithmetic2.AllDegreesForm.MatrixLinearNs1144
