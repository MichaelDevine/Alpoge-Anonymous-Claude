module

public import Proofs.Galois.GaloisNumberFieldPlace33
public import Proofs.NumberField.NumberFieldIdealComplexLe
public import Proofs.Galois.GaloisNumberFieldIdealMem5
public import Proofs.NumberField.NumberFieldIdealPrime4

@[expose] public section

namespace aux_sym_10207.AuxNs135

open NumberField IsDedekindDomain

variable {K L : Type} [Field K] [NumberField K] [Field L] [NumberField L] [Algebra K L]

theorem complex_exp_eq_of_galois_lem_2 [IsGalois K L] (ψ : Gal(L/K) →* ℂˣ) (c : aux_sym_851 K)
    (hc : galoisIdealComplexDef ψ c) {s : ℂ} (hs : 1 < s.re) :
    Complex.exp (complexSumDef_24 (fun g => (ψ g : ℂ)) s) = c.complexCoeffDef s := by
  have hS := of_complex_lem_127 (fun g : Gal(L/K) => (ψ g : ℂ)) hs
  have aux_sym_7472 : ∀ v : HeightOneSpectrum (𝓞 K),
      ∑' j : ℕ, idealComplexDef_6 (fun g : Gal(L/K) => (ψ g : ℂ)) s (v, j) =
        -Complex.log (1 - NumberFieldIdealNs3.idealComplexDef_8 c s v.asIdeal) := by
    intro v
    refine Eq.trans ?_ (NumberFieldIdealNs3.complex_log_of_norm_lem
      (NumberFieldIdealNs3.norm_lt_of_ideal_complex_lem c hs v.isPrime v.ne_bot)).tsum_eq
    refine tsum_congr fun j => ?_
    have he : -(((j : ℂ) + 1) * s) = ((j + 1 : ℕ) : ℂ) * (-s) := by
      push_cast
      ring
    rw [idealComplexDef_6, complex_eq_of_galois_lem ψ c hc v (j + 1) (by omega), NumberFieldIdealNs3.complex_eq_of_ideal_lem_2,
      mul_pow, he, Complex.cpow_nat_mul]
  let e : HeightOneSpectrum (𝓞 K) ≃ {P : Ideal (𝓞 K) // P.IsPrime ∧ P ≠ ⊥} :=
    { toFun := fun v => ⟨v.asIdeal, v.isPrime, v.ne_bot⟩
      invFun := fun P => ⟨P.1, P.2.1, P.2.2⟩
      left_inv := fun _ => rfl
      right_inv := fun _ => rfl }
  rw [complexSumDef_24, hS.tsum_prod' (fun v => hS.prod_factor v), tsum_congr aux_sym_7472,
    ← NumberFieldIdealNs3.ideal_complex_ne_lem_2 c hs,
    ← e.tsum_eq (fun P => -Complex.log (1 - NumberFieldIdealNs3.idealComplexDef_8 c s P.1))]
  rfl

end aux_sym_10207.AuxNs135
