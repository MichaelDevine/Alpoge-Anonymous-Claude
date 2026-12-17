import Proofs.WittVector.WittNumberFieldMvpoly22
import Proofs.NumberField.NumberFieldPlaceFinrank22

open scoped BigOperators
noncomputable section
namespace aux_sym_5167.AuxNs477
open MvPolynomial NumberField aux_sym_5167.aux_sym_349 aux_sym_5167.F
open aux_sym_4249.AuxNs4096.CoprimeLogNs (ex)

def aux_sym_4519 {R : Type} [CommRing R] (j : R) (G : MvPolynomial (Fin 2) R) : MvPolynomial (Fin 2) R :=
  aeval ![X 0 - C j * X 1, X 1] G

def auxDef_4765 (d q r : ℕ) : ℕ := 100 * (q + 1) ^ 3 * (d + q + 2) ^ 2 + 100 * d * (r + 1) ^ 4 + auxDef_12330 d

structure AuxNs5792 (F : Type) [Field F] [NumberField F] (r : ℕ) where
  num : 𝓞 F
  den : 𝓞 F
  shift : ℕ
  zeta : 𝓞 F
  beta : 𝓞 F
  fld_1189 : ℤ
  part : Fin (r ^ 2 + 1) → 𝓞 F
  aux_sym_8073 : ℤ
  aux_sym_5108 : 𝓞 F
  aux_sym_1180 : 𝓞 F
  aux_sym_2686 : 𝓞 F
  fld_1899 : ℤ
  aux_sym_1869 : 𝓞 F
  poly_fld_12 : Polynomial (𝓞 F)
  poly_fld_8 : Polynomial (𝓞 F)

namespace AuxNs5792
variable {F : Type} [Field F] [NumberField F] {r : ℕ}

def aux_sym_198 (R : AuxNs5792 F r) (G : MvPolynomial (Fin 2) (𝓞 F)) : MvPolynomial (Fin 2) (𝓞 F) := aux_sym_4519 (R.shift : 𝓞 F) G

def aux_sym_42 (R : AuxNs5792 F r) (G : MvPolynomial (Fin 2) (𝓞 F)) : 𝓞 F := auxDef_426 (R.aux_sym_198 G) R.num R.den

def aux_sym_5421 (R : AuxNs5792 F r) : 𝓞 F := ∏ j, R.part j ^ (ex r j - 1)

structure aux_sym_8606 (R : AuxNs5792 F r) (q : ℕ) (G : MvPolynomial (Fin 2) (𝓞 F)) (a b : 𝓞 F) (B : ℝ) : Prop where
  aux_sym_402 : ((R.num : 𝓞 F) - R.shift * R.den) * b = R.den * a
  aux_sym_3679 : R.zeta * R.beta = R.fld_1189
  split : (R.aux_sym_8073 : 𝓞 F) * R.aux_sym_42 G = (∏ j, R.part j ^ ex r j) * R.aux_sym_5108
  aux_sym_1393 : R.aux_sym_1180 * R.num + R.aux_sym_2686 * R.den = R.fld_1899
  aux_sym_8326 : R.poly_fld_12 * mvpolyPolyAevalDef_5 (R.aux_sym_198 G) + R.poly_fld_8 * Polynomial.derivative (mvpolyPolyAevalDef_5 (R.aux_sym_198 G)) =
    Polynomial.C R.aux_sym_1869
  aux_sym_3930 : R.den ≠ 0
  aux_sym_6685 : R.aux_sym_42 G ≠ 0
  fld_798 : R.fld_1189 ≠ 0 ∧ R.aux_sym_8073 ≠ 0 ∧ R.fld_1899 ≠ 0 ∧ R.aux_sym_1869 ≠ 0
  aux_sym_794 : auxDef_426 (R.aux_sym_198 G) 0 1 ≠ 0
  aux_sym_5556 : (R.aux_sym_198 G).IsHomogeneous q
  coeff : ∀ i, aux_sym_2211 ((R.aux_sym_198 G).coeff i) ≤
    B + q * Real.log (2 * (Module.finrank ℚ F + q + 1)) + Real.log (q + 1)
  fld_703 : aux_sym_2211 R.aux_sym_1869 ≤
    8 * q ^ 2 * (B + q * Real.log (2 * (Module.finrank ℚ F + q + 1)) + Real.log (q + 1) + 1)
  place_finrank_fld : ∀ w : InfinitePlace F, aux_sym_4157.ht ((a : F) / b) - Module.finrank ℚ F * aux_sym_7133 F -
    Real.log (2 * (Module.finrank ℚ F + q + 1)) ≤ Real.log (w (R.num : F))
  finrank_log_fld : aux_sym_2211 R.num ≤ aux_sym_4157.ht ((a : F) / b) + aux_sym_7133 F + Real.log (Module.finrank ℚ F + q + 1)
  fld_848 : aux_sym_2211 R.den ≤ aux_sym_4157.ht ((a : F) / b) + aux_sym_7133 F
  finrank_ideal_fld : Real.log (Ideal.absNorm (Ideal.span {R.num, R.den}) : ℝ) ≤ Module.finrank ℚ F * aux_sym_7133 F
  aux_sym_9106 : Real.log |(R.fld_1189 : ℝ)| ≤ Module.finrank ℚ F * aux_sym_7133 F
  finrank_fld : aux_sym_2211 (R.aux_sym_42 G * R.zeta ^ r) ≤ aux_sym_4393 (R.aux_sym_42 G) / Module.finrank ℚ F + r * aux_sym_7133 F
  finrank_fld_3 : aux_sym_2211 R.beta ≤ (aux_sym_2211 (R.aux_sym_42 G) - aux_sym_4393 (R.aux_sym_42 G) / Module.finrank ℚ F) / r + Module.finrank ℚ F * aux_sym_7133 F
  finrank_log_fld_2 : Real.log |(R.aux_sym_8073 : ℝ)| ≤ (r : ℝ) ^ 4 * Module.finrank ℚ F * aux_sym_7133 F
  fld_2691 : ∀ k : Fin (r ^ 2 + 1) → ℕ, (∀ j, k j ≤ ex r j) →
    aux_sym_2211 (∏ j, R.part j ^ k j) ≤ aux_sym_2211 (R.aux_sym_42 G) + (r : ℝ) ^ 4 * aux_sym_7133 F
  ideal_fld_3 : (1 - 2 / (r : ℝ)) * aux_sym_4393 (R.aux_sym_42 G) - numberFieldIdealLogDef_5 (Ideal.span {R.aux_sym_42 G}) ≤ aux_sym_4393 R.aux_sym_5421
  radical : numberFieldIdealLogDef_5 (Ideal.span {R.aux_sym_42 G}) ≤
    Module.finrank ℚ F * mvpolyFinrankIdealDef_2 q G a b + Real.log (Ideal.absNorm (Ideal.span {R.num, R.den}) : ℝ)
  log_fld_6 : Real.log |(R.fld_1899 : ℝ)| ≤
    Real.log (Ideal.absNorm (Ideal.span {R.num, R.den}) : ℝ) + auxDef_12330 (Module.finrank ℚ F) * aux_sym_7133 F
  finrank_fld_2 : aux_sym_2211 R.aux_sym_1180 ≤ Module.finrank ℚ F * aux_sym_2211 R.den + auxDef_12330 (Module.finrank ℚ F) * aux_sym_7133 F

def aux_sym_2772 (R : AuxNs5792 F r) (G : MvPolynomial (Fin 2) (𝓞 F)) (K' : ℕ) : AuxNs4792 r → 𝓞 F :=
  Sum.elim ![R.num, R.den, R.beta, R.aux_sym_42 G * R.zeta ^ r, R.zeta, R.aux_sym_5108, R.num ^ K' * R.aux_sym_5421, R.aux_sym_1180,
    R.aux_sym_2686] R.part

def aux_decl_251 (R : AuxNs5792 F r) (G : MvPolynomial (Fin 2) (𝓞 F)) : 𝓞 F := auxDef_426 (R.aux_sym_198 G) 0 1 * R.aux_sym_1869

end AuxNs5792

end aux_sym_5167.AuxNs477
