module

public import Proofs.Galois.GaloisNumberFieldPoly3
public import Proofs.Galois.GaloisIntermediateFieldNumberFieldEq26

@[expose] public section

namespace aux_sym_9833.AuxNs1361

open NumberField

namespace NumberFieldIdealNs4

theorem zmod_of_ideal_alg_hom_lem (N : ℕ) [NeZero N] {p : ℕ} (h_step_13302 : ¬ p ∣ N)
    (c : CyclotomicField N ℚ ≃ₐ[ℚ] CyclotomicField N ℚ) {P : Ideal (𝓞 (CyclotomicField N ℚ))}
    (hP : P ∈ (Ideal.span {(p : ℤ)}).primesOver (𝓞 (CyclotomicField N ℚ)))
    (hc : IsArithFrobAt ℤ c P) :
    ((IsCyclotomicExtension.Rat.galEquivZMod N (CyclotomicField N ℚ) c : (ZMod N)ˣ) : ZMod N) =
      p := by
  obtain ⟨hPp, h_step_24241⟩ := hP
  have hζ := (IsCyclotomicExtension.zeta_spec N ℚ (CyclotomicField N ℚ)).toInteger_isPrimitiveRoot
  have h_step_31812 : P.under ℤ = Ideal.span {(p : ℤ)} := h_step_24241.over.symm
  have hN : ((N : ℕ) : 𝓞 (CyclotomicField N ℚ)) ∉ P := by
    intro h
    have h' : ((N : ℕ) : ℤ) ∈ P.under ℤ := by
      show _ ∈ Ideal.comap _ P
      rw [Ideal.mem_comap]
      simpa using h
    rw [h_step_31812, Ideal.mem_span_singleton] at h'
    exact h_step_13302 (Int.natCast_dvd_natCast.mp h')
  have h1 := hc.apply_of_pow_eq_one hζ.pow_eq_one hN
  rw [h_step_31812, Int.card_ideal_quot, MulSemiringAction.toAlgHom_apply,
    IsCyclotomicExtension.Rat.galEquivZMod_smul_of_pow_eq N _ c hζ.pow_eq_one,
    (hζ.isOfFinOrder (NeZero.ne _)).pow_eq_pow_iff_modEq, ← hζ.eq_orderOf,
    ← ZMod.natCast_eq_natCast_iff, ZMod.natCast_zmod_val] at h1
  exact h1

end NumberFieldIdealNs4

theorem complex_sum_eq_of_prime_lem (N : ℕ) [NeZero N] (χ : DirichletCharacter ℂ N) {p : ℕ}
    (hp : p.Prime) (h_step_13302 : ¬ p ∣ N) (hd : ¬ (p : ℤ) ∣ discr (CyclotomicField N ℚ)) :
    ∑ c, complexDef_448 N χ c * (idealAlgHomPrimeDef (CyclotomicField N ℚ) c p : ℂ) = χ p := by
  classical
  have key : ∀ c, complexDef_448 N χ c * (idealAlgHomPrimeDef (CyclotomicField N ℚ) c p : ℂ) =
      χ p * (idealAlgHomPrimeDef (CyclotomicField N ℚ) c p : ℂ) := by
    intro c
    by_cases h : idealAlgHomPrimeDef (CyclotomicField N ℚ) c p = 0
    · simp [h]
    · have h0 : Nat.card {P : Ideal (𝓞 (CyclotomicField N ℚ)) //
          P ∈ (Ideal.span {(p : ℤ)}).primesOver (𝓞 (CyclotomicField N ℚ)) ∧
          IsArithFrobAt ℤ c P} ≠ 0 := by
        intro h0
        apply h
        simp only [idealAlgHomPrimeDef, hp, hd, not_false_eq_true, and_self, ↓reduceIte, h0,
          Nat.cast_zero, zero_div]
      obtain ⟨⟨P, hP, hc⟩⟩ := (Nat.card_ne_zero.mp h0).1
      rw [complexDef_448, NumberFieldIdealNs4.zmod_of_ideal_alg_hom_lem N h_step_13302 c hP hc]
  rw [Finset.sum_congr rfl fun c _ => key c, ← Finset.mul_sum, ← Complex.ofReal_sum,
    alg_hom_sum_eq_of_prime_lem (CyclotomicField N ℚ) hp hd, Complex.ofReal_one, mul_one]

end aux_sym_9833.AuxNs1361
