module

public import Proofs.Galois.GaloisNumberFieldPlace33
public import Proofs.Polynomial.PolyMatrixDetEq28
public import Proofs.Galois.GaloisNumberFieldTraceEq3
public import Proofs.Complex.ComplexExpSum
public import Proofs.NumberField.NumberFieldIdealComplexLe

@[expose] public section

namespace aux_sym_10207.AuxNs135

open NumberField IsDedekindDomain

variable {K L : Type} [Field K] [NumberField K] [Field L] [NumberField L] [Algebra K L]

namespace EulerProduct

theorem ideal_le_lem_28 (v : HeightOneSpectrum (𝓞 K)) : 2 ≤ Ideal.absNorm v.asIdeal := by
  have h0 : Ideal.absNorm v.asIdeal ≠ 0 := by
    rw [Ne, Ideal.absNorm_eq_zero_iff]
    exact v.ne_bot
  have h1 : Ideal.absNorm v.asIdeal ≠ 1 := by
    rw [Ne, Ideal.absNorm_eq_one_iff]
    exact v.isPrime.ne_top
  omega

theorem ideal_complex_lt_lem_4 (v : HeightOneSpectrum (𝓞 K)) {s : ℂ} (hs : 1 < s.re) :
    ‖(Ideal.absNorm v.asIdeal : ℂ) ^ (-s)‖ < 1 := by
  have h2 := ideal_le_lem_28 v
  rw [Complex.norm_natCast_cpow_of_pos (by omega)]
  apply Real.rpow_lt_one_of_one_lt_of_neg
  · exact_mod_cast (by omega : 1 < Ideal.absNorm v.asIdeal)
  · simp only [Complex.neg_re]
    linarith

end EulerProduct

open EulerProduct

theorem ideal_complex_of_galois_lem [IsGalois K L] {V : Type} [AddCommGroup V] [Module ℂ V]
    [FiniteDimensional ℂ V] (ρ : Representation ℂ Gal(L/K) V)
    (P : HeightOneSpectrum (𝓞 K) → ℂ → ℂ) (hP : ∀ v, IsArtinEulerPolynomial ρ v (P v)) {s : ℂ}
    (hs : 1 < s.re) :
    HasProd (fun v => (P v ((Ideal.absNorm v.asIdeal : ℂ) ^ (-s)))⁻¹)
      (Complex.exp (complexSumDef_24 (complexDef_448 ρ) s)) := by
  choose Q hQ h_step_40344 σ hσ A hA h_step_13420 using hP
  have key : ∀ v, (P v ((Ideal.absNorm v.asIdeal : ℂ) ^ (-s)))⁻¹ =
      Complex.exp (∑' j, idealComplexDef_6 (complexDef_448 ρ) s (v, j)) := by
    intro v
    have hz := ideal_complex_lt_lem_4 v hs
    have aux_sym_5406 : ∀ k : ℕ, ∀ x, ((A v ^ k) x : V) = ρ (σ v ^ k) x := by
      intro k
      induction k with
      | zero => intro x; simp
      | succ k ih =>
        intro x
        rw [pow_succ', Module.End.mul_apply, hA v, ih, pow_succ', map_mul, Module.End.mul_apply]
    have hAn : A v ^ orderOf (σ v) = 1 := by
      ext x
      rw [aux_sym_5406, pow_orderOf_eq_one, map_one]
      rfl
    obtain ⟨w, hw, h_step_48818⟩ := det_trace_eq_of_norm_lem (A v) (orderOf (σ v))
      (orderOf_pos (σ v)) hAn hz
    have h_step_12338 : (fun j : ℕ => idealComplexDef_6 (complexDef_448 ρ) s (v, j)) = fun j : ℕ =>
        LinearMap.trace ℂ _ (A v ^ (j + 1)) * ((Ideal.absNorm v.asIdeal : ℂ) ^ (-s)) ^ (j + 1) /
          ((j : ℂ) + 1) := by
      funext j
      simp only [idealComplexDef_6]
      rw [trace_linear_map_eq_of_galois_lem ρ v (Q v) (hQ v) (h_step_40344 v) (σ v) (hσ v) (A v) (hA v) (j + 1) (by omega),
        show -(((j : ℂ) + 1) * s) = ((j + 1 : ℕ) : ℂ) * (-s) by push_cast; ring,
        Complex.cpow_nat_mul]
    rw [h_step_12338, hw.tsum_eq, h_step_48818, h_step_13420 v]
  rw [show (fun v => (P v ((Ideal.absNorm v.asIdeal : ℂ) ^ (-s)))⁻¹) =
      fun v => Complex.exp (∑' j, idealComplexDef_6 (complexDef_448 ρ) s (v, j)) from funext key]
  exact complex_exp_lem_25 (idealComplexDef_6 (complexDef_448 ρ) s) (of_complex_lem_127 (complexDef_448 ρ) hs)

end aux_sym_10207.AuxNs135
