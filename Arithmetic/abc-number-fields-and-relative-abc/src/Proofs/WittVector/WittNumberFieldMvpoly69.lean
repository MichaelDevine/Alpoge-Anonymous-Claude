import Proofs.WittVector.WittNumberFieldMvpoly68

section

open scoped BigOperators
noncomputable section
namespace aux_sym_5167.AuxNs477
open aux_sym_4249 aux_sym_4249.AuxNs4096.aux_sym_9450 MvPolynomial NumberField aux_sym_5167.aux_sym_349

def mvpolyPolyAevalDef_5 {R : Type} [CommRing R] (G : MvPolynomial (Fin 2) R) : Polynomial R :=
  aeval ![1, Polynomial.X] G

def AuxNs5376 : Prop :=
  ∀ (p : ℕ) [Fact p.Prime] (q : ℕ) (G : MvPolynomial (Fin 2)
      (WittVector p (aux_sym_1256.aux_sym_7932 p))), 1 ≤ q →
    G.IsHomogeneous q → IsUnit (auxDef_426 G 0 1) →
    ∀ (h_step_54303 : WittVector p (aux_sym_1256.aux_sym_7932 p)) (u w : Polynomial (WittVector p (aux_sym_1256.aux_sym_7932 p))),
        IsUnit h_step_54303 →
      u * mvpolyPolyAevalDef_5 G + w * Polynomial.derivative (mvpolyPolyAevalDef_5 G) = Polynomial.C h_step_54303 →
      ∃ θ : Fin q → WittVector p (aux_sym_1256.aux_sym_7932 p), Function.Injective (fun v => (θ v).coeff 0) ∧
        G = C (auxDef_426 G 0 1) * ∏ v, (X 1 - C (θ v) * X 0)

end aux_sym_5167.AuxNs477
