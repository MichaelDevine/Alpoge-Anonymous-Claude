import Proofs.NumberField.NumberFieldFinrankIdeal24

noncomputable section
namespace aux_sym_5167.aux_sym_10058
open NumberField IsDedekindDomain Module

def numberFieldFinrankLogDef_102 (F : Type) [Field F] [NumberField F] : ℝ := Real.log |(discr F : ℝ)| / finrank ℚ F

def auxDef_26 (B : ℕ) (F : Type) [Field F] [NumberField F] : ℝ :=
  B * ((1 + Real.log (finrank ℚ F)) ^ B + numberFieldFinrankLogDef_102 F)

def auxDef_3366 (A : ℕ → ℕ) : Prop := ∀ n d : ℕ, aux_sym_4157.aux_sym_6738 d (1 / (n + 1)) (A n)

def numberFieldMvpolyFinrankDef_55 {F : Type} [Field F] [NumberField F] (q : ℕ) (G : MvPolynomial (Fin 2) (𝓞 F))
    (a b : 𝓞 F) : ℝ :=
  (∑ᶠ (v : HeightOneSpectrum (𝓞 F))
    (_ : v.intValuation (MvPolynomial.eval ![a, b] G) < max (v.intValuation a)
        (v.intValuation b) ^ q),
    Real.log (Ideal.absNorm v.asIdeal)) / finrank ℚ F

end aux_sym_5167.aux_sym_10058
