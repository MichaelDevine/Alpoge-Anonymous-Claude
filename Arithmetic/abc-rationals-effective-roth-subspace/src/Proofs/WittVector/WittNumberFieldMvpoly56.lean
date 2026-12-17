import Proofs.NumberField.NumberFieldMvpolyPoly50
import Proofs.NumberField.NumberFieldMvpolyPoly106
import Proofs.NumberField.NumberFieldMvpolyPolyLe61
import Proofs.MvPolynomial.MvpolyLogNnreal2
import Proofs.NumberField.NumberFieldMvpolyPoly108
import Proofs.WittVector.WittNumberFieldMvpoly55

namespace aux_sym_4781.AuxNs1710
open aux_sym_5167
open D E

def auxDef_2903 : ℕ → ℕ → ℕ → ℕ := AuxNs6255.auxDef_8212 AuxNs6255.auxDef_4872
def auxDef_3316 (a N d : ℕ) : ℕ := AuxNs4956.auxDef_10304 (AuxNs6255.auxDef_3609
    a N d)

end aux_sym_4781.AuxNs1710

noncomputable section
namespace aux_sym_4781.AuxNs1710
open aux_sym_5167
open E aux_sym_4249 aux_sym_4249.AuxNs4096.aux_sym_9450

section Field
open NumberField Polynomial D
open aux_sym_4249.aux_sym_1256 (aux_sym_7932)

def wittNumberFieldMvpolyDef_11 (c : ℕ → ℕ → ℕ → ℕ) : Prop :=
  ∀ (a N d J₀ Q : ℕ) (F : Type) [Field F] [NumberField F], Module.finrank ℚ F = d →
  ∀ (G : (AuxStruct153 F)[X]) (α β : F) (lam : AuxStruct153 F), AuxStruct29 a N G α β lam →
  ∀ s t : F, G.eval₂ (MvPolynomial.eval ![1, t]) s = 0 →
    ((c a N d * (Q + 1) : ℕ) : ℝ) * AuxNs6255.numberFieldDef_65 G α β lam < aux_sym_4157.ht t → (J₀ : ℝ) ≤
        aux_sym_4157.ht t →
    ∃ (J : ℝ) (aux_sym_5294 : (MvPolynomial (Fin 2) (𝓞 F))[X]) (m0 : 𝓞 F) (z : Fin 5 → 𝓞 F) (h_step_44867 : ℝ) (M : ℤ),
      (J₀ : ℝ) ≤ J ∧ Q * (1 + Real.log |(discr F : ℝ)|) ≤ J ∧ 0 ≤ h_step_44867 ∧
      (∀ l, Real.log (max 1 (house (z l : F))) ≤ h_step_44867 * AuxNs6255.auxDef_4596 a l * J ∧ h_step_44867 *
          AuxNs6255.auxDef_4596 a l ≤ 1 / 5) ∧
      (∀ i, (AuxNs6255.mvpolyDef_220 aux_sym_5294 m0 i).totalDegree ≤ AuxNs6255.auxDef_3609 a N d ∧
        (∀ m, Q * Real.log (max 1 (house (((AuxNs6255.mvpolyDef_220 aux_sym_5294 m0 i).coeff m : 𝓞 F) : F))) ≤
            J) ∧
        MvPolynomial.eval z (AuxNs6255.mvpolyDef_220 aux_sym_5294 m0 i) = 0) ∧
      aux_sym_17 (Algebra.norm ℤ (z 0)) ≤ J / 5 ∧
      (d * AuxNs6255.auxDef_9966 a N * h_step_44867 : ℝ) + 1 / AuxNs6255.auxDef_3609 a N d ≤
          (AuxNs6255.auxDef_9966 a N + 1 : ℕ) * (aux_sym_17 (Algebra.norm ℤ (z 0)) / J) ∧
      M ≠ 0 ∧ aux_sym_17 M ≤ AuxNs6255.auxDef_3609 a N d * J ∧
      ∀ (p : ℕ) [Fact p.Prime] (σ : 𝓞 F →+* WittVector p (aux_sym_7932 p)), ¬ (p : ℤ) ∣ M →
          AuxNs6255.auxDef_3609 a N d < p →
        ∃ (α' β' : aux_sym_7932 p) (h_step_53604 : AuxStruct153 (aux_sym_7932 p)), AuxNs6255.MvpolyPolyCoeffStruct2 a N (aux_sym_5294.map
            (MvPolynomial.map σ)) ∧
          AuxNs6255.MvpolyStruct a N ((aux_sym_5294.map (MvPolynomial.map σ)).map (MvPolynomial.map
              AuxNs6255.wittRingHomPrimeDef)) α' β' h_step_53604 ∧
          MvPolynomial.eval ![0, 1] (aux_sym_81 ((aux_sym_5294.map (MvPolynomial.map σ)).map (MvPolynomial.map
              AuxNs6255.wittRingHomPrimeDef))
            (derivative ((aux_sym_5294.map (MvPolynomial.map σ)).map (MvPolynomial.map
                AuxNs6255.wittRingHomPrimeDef)))) ≠ 0 ∧
          MvPolynomial.eval ![AuxNs6255.wittRingHomPrimeDef (σ (z 0)), AuxNs6255.wittRingHomPrimeDef (σ (z 2))]
            (aux_sym_81 ((aux_sym_5294.map (MvPolynomial.map σ)).map (MvPolynomial.map AuxNs6255.wittRingHomPrimeDef))
              (derivative ((aux_sym_5294.map (MvPolynomial.map σ)).map (MvPolynomial.map
                  AuxNs6255.wittRingHomPrimeDef)))) ≠ 0 ∧
          AuxNs6255.wittRingHomPrimeDef (σ (z 0)) ≠ 0 ∧ AuxNs6255.wittRingHomPrimeDef (σ m0) ≠ 0 ∧
          ∀ q, MvPolynomial.eval
              (fun l => σ (z l)) (AuxNs6255.mvpolyDef_220 (aux_sym_5294.map (MvPolynomial.map σ)) (σ m0) q) = 0

end Field

section AuxNs4519
def auxDef_11104 : Prop := ∀ a N d : ℕ, 1 ≤ a → 2 ≤ N → 1 ≤ d → auxDef_3316 a N d ≤
    (15 * a * N * d) ^ 36 ∧
  48 * d + 56 ≤ AuxNs1107.auxDef_12524 (auxDef_3316 a N d) ∧
      2 * AuxNs1107.auxDef_12524 (auxDef_3316 a N d) + 2 ≤ (15 * a * N * d) ^ 288
def auxDef_8455 : Prop := ∀ a N d : ℕ, 1 ≤ a → 2 ≤ N → 1 ≤ d → auxDef_2903 a N d ≤
    (15 * a * N * d) ^ 40
end AuxNs4519

end aux_sym_4781.AuxNs1710
