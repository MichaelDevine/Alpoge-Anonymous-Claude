module
public import Proofs.MatrixLinear.ConvexMeasureNs62IdealDvdIdeal
public import Proofs.WittSubspace.ConvexMeasureNs62IdealNormIdeal
public import Mathlib.NumberTheory.Padics.PadicVal.Basic

@[expose] public section

namespace Corollaries.ConvexMeasureNs62

open NumberField Module

theorem padic_val_ideal_norm_le_of_prime_lem_2 {F : Type*} [Field F] [NumberField F] {l : ℕ}
    (hl : l.Prime) :
    padicValNat l (Ideal.absNorm (differentIdeal ℤ (𝓞 F))) ≤
      finrank ℚ F * (1 + padicValNat l (finrank ℚ F).factorial) := by
  classical
  have := Fact.mk hl
  refine padic_val_ideal_norm_le_of_prime_lem hl differentIdeal_ne_bot ?_
  intro P hP h_le_hyp_7330 e he he1
  obtain ⟨Q, hQ⟩ := he
  have h_ideal_dvd_hyp_6 : P ∣ Ideal.span {(l : 𝓞 F)} :=
    Ideal.dvd_iff_le.mpr ((Ideal.span_singleton_le_iff_mem _).mpr h_le_hyp_7330)
  have hQP : ¬ Q ≤ P := by
    intro h
    apply he1
    rw [hQ, pow_succ]
    exact mul_dvd_mul_left _ (Ideal.dvd_iff_le.mpr h)
  have h_mem_hyp_2074 : Ideal.absNorm (Ideal.span {(l : 𝓞 F)}) = l ^ finrank ℚ F := by
    rw [Ideal.absNorm_span_natCast, RingOfIntegers.rank]
  have hPe : Ideal.absNorm (P ^ e) ∣ l ^ finrank ℚ F := by
    rw [← h_mem_hyp_2074, hQ]
    exact map_dvd _ (dvd_mul_right _ _)
  have hP1 : Ideal.absNorm P ∣ l ^ finrank ℚ F := by
    rw [← h_mem_hyp_2074]
    exact map_dvd _ h_ideal_dvd_hyp_6
  obtain ⟨f, -, hf⟩ := (Nat.dvd_prime_pow hl).mp hP1
  have hef : e * f ≤ finrank ℚ F := by
    rw [map_pow, hf, ← pow_mul, mul_comm f e] at hPe
    exact (Nat.pow_dvd_pow_iff_le_right hl.one_lt).mp hPe
  have he0 : e ≠ 0 := by
    rintro rfl
    apply he1
    rwa [zero_add, pow_one]
  have core_arithmetic_eq_zero_lem_46 : f ≠ 0 := by
    rintro rfl
    exact hP.ne_top (Ideal.absNorm_eq_one_iff.mp (by simpa using hf))
  have hn : ¬ l ^ (1 + padicValNat l (finrank ℚ F).factorial) ∣ e * f := by
    intro h
    have h2 := h.trans (Nat.dvd_factorial (Nat.pos_of_ne_zero (mul_ne_zero he0 core_arithmetic_eq_zero_lem_46)) hef)
    rw [padicValNat_dvd_iff_le (Nat.factorial_ne_zero _)] at h2
    omega
  exact ideal_dvd_of_ideal_norm_lem hl hQ.symm hQP hf hn

end Corollaries.ConvexMeasureNs62
