import Mathlib
import Proofs.ZetaAndIdealCharacterConditions
import Proofs.NumberField.NumberFieldPlaceTrace9
import Proofs.NumberField.NumberFieldPlaceIdeal18
import Proofs.NumberField.NumberFieldPlaceSubmoduleEq4
import Proofs.NumberField.NumberFieldPlaceIdealEq23
import Proofs.NumberField.NumberFieldPlaceIdealEq17
import Proofs.NumberField.NumberFieldPlaceIdealEq19

namespace AuxNs288

namespace aux_sym_9369

open NumberField NumberField.InfinitePlace Complex

open scoped nonZeroDivisors

variable {K : Type*} [Field K] [NumberField K]

theorem ideal_complex_eq_lem_6 (c : aux_sym_851 K) {ι : Type*} [Fintype ι] (J : ι → (Ideal (𝓞 K))⁰)
    (aux_sym_5952 : Function.Bijective fun i ↦ ClassGroup.mk0 (J i))
    (hcop : ∀ i, IsCoprime (J i : Ideal (𝓞 K)) c.modulus) {s : ℂ} (hs : 1 < s.re) :
    c.complexCoeffDef s = ((Units.torsionOrder K : ℕ) : ℂ)⁻¹ *
      ∑ i, ((Ideal.absNorm (J i : Ideal (𝓞 K)) : ℕ) : ℂ) ^ s *
        complexNormSumDef_7 (((J i : Ideal (𝓞 K)) : FractionalIdeal (𝓞 K)⁰ K) : Set K)
          (fun x ↦ aux_sym_7394 c (J i) x * aux_sym_2475 c.aux_sym_4017 x) s := by
  classical
  set w : ℂ := ((Units.torsionOrder K : ℕ) : ℂ) with hw
  have hw0 : w ≠ 0 := by
    rw [hw, Nat.cast_ne_zero]
    exact Nat.card_pos.ne'
  set g : Ideal (𝓞 K) → ℂ := fun P ↦ c.toFun P * ((Ideal.absNorm P : ℕ) : ℂ) ^ (-s) with hg
  have key : ∀ J : (Ideal (𝓞 K))⁰, IsCoprime (J : Ideal (𝓞 K)) c.modulus →
      ∑' I : {I : (Ideal (𝓞 K))⁰ // ClassGroup.mk0 I = (ClassGroup.mk0 J)⁻¹},
          c.toFun ((I : (Ideal (𝓞 K))⁰) : Ideal (𝓞 K)) *
            ((Ideal.absNorm ((I : (Ideal (𝓞 K))⁰) : Ideal (𝓞 K)) : ℕ) : ℂ) ^ (-s) =
        w⁻¹ * (((Ideal.absNorm (J : Ideal (𝓞 K)) : ℕ) : ℂ) ^ s *
          complexNormSumDef_7 (((J : Ideal (𝓞 K)) : FractionalIdeal (𝓞 K)⁰ K) : Set K)
            (fun x ↦ aux_sym_7394 c J x * aux_sym_2475 c.aux_sym_4017 x) s) := by
    intro J h_step_34542
    have h_step_35628 : (J : Ideal (𝓞 K)) ≠ ⊥ := nonZeroDivisors.coe_ne_zero J
    have h_step_15598 : c.toFun J ≠ 0 := fun h ↦ ((c.eq_zero_iff _ h_step_35628).1 h) h_step_34542
    have h_step_18732 : ((Ideal.absNorm (J : Ideal (𝓞 K)) : ℕ) : ℂ) ≠ 0 := by
      rw [Nat.cast_ne_zero]
      exact fun h ↦ h_step_35628 (Ideal.absNorm_eq_zero_iff.1 h)
    have h_step_55632 : ((Ideal.absNorm (J : Ideal (𝓞 K)) : ℕ) : ℂ) ^ s ≠ 0 := by
      rw [Ne, cpow_eq_zero_iff]
      exact fun h ↦ h_step_18732 h.1
    have h_step_12338 : ∀ I : {I : (Ideal (𝓞 K))⁰ // ClassGroup.mk0 I = (ClassGroup.mk0 J)⁻¹},
        c.toFun ((I : (Ideal (𝓞 K))⁰) : Ideal (𝓞 K)) *
            ((Ideal.absNorm ((I : (Ideal (𝓞 K))⁰) : Ideal (𝓞 K)) : ℕ) : ℂ) ^ (-s) =
          (((Ideal.absNorm (J : Ideal (𝓞 K)) : ℕ) : ℂ) ^ s * (c.toFun J)⁻¹) *
            g (((I : (Ideal (𝓞 K))⁰) : Ideal (𝓞 K)) * J) := by
      intro I
      simp only [hg]
      rw [map_mul Ideal.absNorm, Nat.cast_mul, natCast_mul_natCast_cpow, c.map_mul,
        cpow_neg ((Ideal.absNorm (J : Ideal (𝓞 K)) : ℕ) : ℂ)]
      field_simp
    have hW : ∀ a : 𝓞 K, a ≠ 0 →
        (fun x ↦ aux_sym_7394 c J x * aux_sym_2475 c.aux_sym_4017 x) (a : K) =
          (fun P ↦ c.toFun P / c.toFun J) (Ideal.span {a}) := by
      intro a ha
      simp only
      rw [eq_of_ideal_lem_64, aux_eq_lem_10374 c ha]
      ring
    rw [tsum_congr h_step_12338, tsum_mul_left, ideal_sum_eq_of_complex_lem J g,
      ideal_complex_lem_5 J _ (fun P ↦ c.toFun P / c.toFun J) hW s]
    have hinner : ∑' P : {P : (Ideal (𝓞 K))⁰ //
          (J : Ideal (𝓞 K)) ∣ P ∧ (P : Ideal (𝓞 K)).IsPrincipal},
        c.toFun ((P : (Ideal (𝓞 K))⁰) : Ideal (𝓞 K)) / c.toFun J *
          ((Ideal.absNorm ((P : (Ideal (𝓞 K))⁰) : Ideal (𝓞 K)) : ℕ) : ℂ) ^ (-s) =
        (c.toFun J)⁻¹ * ∑' P : {P : (Ideal (𝓞 K))⁰ //
          (J : Ideal (𝓞 K)) ∣ P ∧ (P : Ideal (𝓞 K)).IsPrincipal},
            g ((P : (Ideal (𝓞 K))⁰) : Ideal (𝓞 K)) := by
      rw [← tsum_mul_left]
      refine tsum_congr fun P ↦ ?_
      simp only [hg]
      ring
    rw [hinner]
    field_simp
    rw [hw]
  rw [ideal_sum_of_complex_lem c hs, ideal_sum_eq_of_complex_lem_2 (ideal_complex_lem_10 c hs)]
  let e : ι ≃ ClassGroup (𝓞 K) := (Equiv.ofBijective _ aux_sym_5952).trans (Equiv.inv _)
  rw [← e.sum_comp, Finset.mul_sum]
  refine Finset.sum_congr rfl fun i _ ↦ ?_
  exact key (J i) (hcop i)

end aux_sym_9369

end AuxNs288
