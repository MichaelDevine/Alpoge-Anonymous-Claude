import Mathlib
import Proofs.Weierstrass.WeierstrassNumberFieldPoly
import Proofs.Weierstrass.WeierstrassDerivationMvpoly4

set_option autoImplicit false
set_option maxSynthPendingDepth 3

namespace aux_sym_8266.Core

open NumberField IsDedekindDomain MvPolynomial

noncomputable section

variable {F : Type*} [Field F] [NumberField F]

abbrev numberFieldDef_19 (w : HeightOneSpectrum (𝓞 F)) (x : F) : ℝ := NumberField.HeightOneSpectrum.adicAbv F w x

def aux_sym_3542 (y q : Fin 5 → F) : Fin 11 → F :=
  ![1, y 0, y 1, y 2, y 3, y 4, q 0, q 1, q 2, q 3, q 4]

def AuxNs272 (w : HeightOneSpectrum (𝓞 F)) (y q : Fin 5 → F) (T : ℕ) : Prop :=
  (∀ i, w.valuation F (y i) ≤ 1) ∧ (∀ i, w.valuation F (q i) ≤ 1) ∧
    numberFieldDef_19 w (q 0 - y 0) < 1 ∧
    ∀ i ∈ ({2, 3, 4} : Finset (Fin 5)),
      numberFieldDef_19 w ((T.factorial : F) * (q i - ∑ j ∈ Finset.range T,
          aeval y ((D ℤ)^[j] (X i)) * (q 0 - y 0) ^ j / (j.factorial : F))) ≤
        numberFieldDef_19 w (q 0 - y 0) ^ T

def AuxNs3273 (y : Fin 5 → F) (M : ℕ) : Prop :=
  ∀ i ∈ ({2, 3, 4} : Finset (Fin 5)), ∃ G : MvPolynomial (Fin 2) ℚ, G ≠ 0 ∧ G.totalDegree ≤ M ∧
    ∀ j : ℕ, aeval y ((D ℚ)^[j] (aeval (![X 0, X i] : Fin 2 → auxDef_8039 ℚ) G)) = 0

def aux_sym_2850 (K : ℕ) : ℕ := K ^ (50000 ^ 11)

def Core : Prop :=
  ∀ (F : Type) [Field F] [NumberField F] (y q : Fin 5 → F), aux_sym_8606 y → aux_sym_8606 q → q 0 - y 0 ≠ 0 →
    ∀ K : ℕ, 1024 ≤ K →
      aux_decl_372 (y 0) ≤ (aux_sym_2850 K : ℝ) ∨ AuxNs3273 y (aux_sym_2850 K) ∨
        ∀ S : Finset (HeightOneSpectrum (𝓞 F)), (∀ w ∈ S, ∀ T ≤ aux_sym_2850 K, AuxNs272 w y q T) →
          ∑ w ∈ S, Real.log (numberFieldDef_19 w (q 0 - y 0))⁻¹ / (Module.finrank ℚ F : ℝ) ≤
            Height.logHeight (aux_sym_3542 y q) / (Module.finrank ℚ F : ℝ) / (K : ℝ) + (aux_sym_2850 K : ℝ)

end

end aux_sym_8266.Core
