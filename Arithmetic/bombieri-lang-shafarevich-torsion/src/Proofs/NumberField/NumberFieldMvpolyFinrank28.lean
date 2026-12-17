module
public import Proofs.NumberField.NumberFieldFinrankComplex

@[expose] public section

noncomputable section

namespace aux_sym_5167.AuxNs2404

open aux_sym_4157 aux_sym_5167.AuxNs1607 IsDedekindDomain NumberField Real Module Height

def numberFieldMvpolyFinrankDef_96 : Prop :=
  ∀ (d : ℕ) (ε : ℝ), 0 < ε → ∃ (G : MvPolynomial (Fin 4) ℤ) (e : ℕ) (C : ℝ), G.IsHomogeneous e ∧
    ¬ (∑ i, MvPolynomial.X i) ∣ G ∧ ∀ (F : Type) [Field F] [NumberField F], finrank ℚ F = d →
      ∀ t : Fin 4 → F, Function.Injective t → MvPolynomial.aeval t G ≠ 0 →
        logHeight (auxDef_12327 t) ≤ idealLogSumDef_2 (auxDef_4462 t) + ε * sumDef_78 (auxDef_4462 t) +
          log |(discr F : ℝ)| + C

def auxDef_7209 : Prop := numberFieldMvpolyFinrankDef_47 → numberFieldMvpolyFinrankDef_96

def mvpolyAevalSumDef : Prop :=
  ∀ (G : MvPolynomial (Fin 4) ℤ) (e : ℕ), G.IsHomogeneous e → ¬ (∑ i, MvPolynomial.X i) ∣ G →
    ∃ G' : MvPolynomial (Fin 3) ℤ, G' ≠ 0 ∧ G'.IsWeightedHomogeneous ![2, 3, 4] (24 * e) ∧
      ∀ (K : Type) [Field K] (a x y : K) (t : Fin 4 → K), auxDef_11912 a x y t →
        MvPolynomial.aeval ![x, y, a] G' ≠ 0 → MvPolynomial.aeval t G ≠ 0

def numberFieldFinrankIdealDef_19 : Prop :=
  ∃ C : ℝ, ∀ (F : Type) [Field F] [NumberField F] (a b x y : ℤ) (t : Fin 4 → F),
    4 * a ^ 3 + 27 * b ^ 2 ≠ 0 → y ^ 2 = x ^ 3 + a * x + b → auxDef_11912 (a : F) x y t →
      Function.Injective t ∧
      idealLogSumDef_2 (auxDef_4462 t) ≤ (∑ᶠ (v : HeightOneSpectrum (𝓞 F))
        (_ : v.valuation F (((2 * (4 * a ^ 3 + 27 * b ^ 2)).natAbs : ℕ) : F) < 1),
          log (Ideal.absNorm v.asIdeal)) ∧
      sumDef_78 (auxDef_4462 t) ≤
        C * finrank ℚ F * log (max (max |(x : ℝ)| 2) (max |(a : ℝ)| |(b : ℝ)|))

def AuxNs5616 : Prop := auxDef_6299 → numberFieldFinrankIdealDef_19

end aux_sym_5167.AuxNs2404
