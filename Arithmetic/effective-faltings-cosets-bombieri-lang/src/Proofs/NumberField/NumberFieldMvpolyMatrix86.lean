module
public import Proofs.IntermediateField.IntermediateFieldNumberFieldDerivationDefs7

@[expose] public section

noncomputable section
namespace AuxNs3019.AuxNs4389
open NumberField Height Module MvPolynomial

namespace AuxNs455

variable {k : Type} [Field k] [NumberField k] {r : ℕ} (Z : AuxNs455 k r) {h_step_17734 : Type}
  {ρ : h_step_17734 → MvPolynomial (Fin (r + 1)) k}

def aux_sym_177 (ω : AuxNs2798 ρ) (I₀ I : Fin Z.n → Fin ω.g) : Z.K :=
  Z.aux_sym_14 (fun a i => Z.aux_sym_198 ω a (Z.D i)) I / Z.aux_sym_14 (fun a i => Z.aux_sym_198 ω a (Z.D i)) I₀

end AuxNs455

def AuxNs1037 {ι T F : Type} [Field F] (x : ι → F) (w : ι → MvPowerSeries T F)
    (f : MvPowerSeries T F) : Prop :=
  ∃ G H : MvPolynomial ι F, eval x H ≠ 0 ∧ f * aeval w H = aeval w G

section Series

variable {k : Type} [Field k] {r : ℕ} {h_step_17734 : Type} {ρ : h_step_17734 → MvPolynomial (Fin (r + 1)) k}
  (ω : AuxNs2798 ρ) (o : Fin (r + 1)) {ι T F : Type} [Field F] [Algebra k F]
  (w : ι → MvPowerSeries T F) (aux_sym_10735 : Fin (r + 1) → ι)

def aux_sym_7259 (a : Fin ω.g) (t : T) : MvPowerSeries T F :=
  ∑ l, aeval (fun l => w (aux_sym_10735 l)) (ω.c a o l) * MvPowerSeries.pderiv t (w (aux_sym_10735 l))

def matrixDetDef_3 {n : ℕ} (ν : Fin n ≃ T) (I : Fin n → Fin ω.g) : MvPowerSeries T F :=
  (Matrix.of fun i j => aux_sym_7259 ω o w aux_sym_10735 (I i) (ν j)).det

def auxDef_1660 {n : ℕ} (ν : Fin n ≃ T) (I₀ I : Fin n → Fin ω.g) : MvPowerSeries T F :=
  matrixDetDef_3 ω o w aux_sym_10735 ν I * (matrixDetDef_3 ω o w aux_sym_10735 ν I₀)⁻¹

end Series

end AuxNs3019.AuxNs4389
