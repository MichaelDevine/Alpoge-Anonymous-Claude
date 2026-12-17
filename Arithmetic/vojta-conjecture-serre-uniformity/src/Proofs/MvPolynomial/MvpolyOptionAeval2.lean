import Proofs.IntermediateField.IntermediateFieldNumberFieldMvpoly124
import Proofs.NumberField.NumberFieldPlaceMvpoly32
import Proofs.NumberField.NumberFieldFinrankLog24
import Proofs.MvPolynomial.MvpolyPolyMatrix67

noncomputable section
namespace aux_sym_5167.AuxNs1827
open aux_sym_4157 MvPolynomial aux_sym_5167.V aux_sym_5167.V.aux_sym_7037 aux_sym_5167.V.AuxNs1303 aux_sym_5167.AuxNs416 aux_sym_5167.AuxNs890 aux_sym_5167.aux_sym_6159

def auxDef_518 : Prop := ∀ (g : ℕ) (k σ : Type) [Field k] [CharZero k] (θ : k) (Φ : MvPolynomial (Option σ) ℤ),
  let Ψ : MvPolynomial σ k := aeval (fun o : Option σ => o.elim (C θ) X) Φ
  (aux_sym_6190 g fun _ : Unit => θ) → aux_sym_388 g Φ → Ψ ≠ 0 →
    ∃ H : MvPolynomial σ ℤ, H ≠ 0 ∧ aux_sym_388 ((g + 2) ^ 6) H ∧ Ψ ∣ map (Int.castRingHom k) H

def AuxNs2097 : Prop := AuxNs32.mvpolyMatrixCardDef_7 → auxDef_518
def auxDef_1575 : Prop := AuxNs6103.numberFieldMvpolyPrimeDef_4 → AuxNs6103.numberFieldMvpolyPrimeDef_3 → AuxNs6103.numberFieldMvpolyAevalDef_2 → auxDef_518 →
  (∀ (P : Pair) (f : P.K), P.prodDef_20 1 0 f → aevalDef_11 P 1 0 f) →
  ∀ A e err, numberFieldFinrankLogDef_42 (fun _ P m f => ∀ i, aevalDef_11 P m 0 (f i)) A e err →
    intermediateFieldNumberFieldMvpolyDef_10 (fun g => e ((g + 2) ^ 6)) fun g => err ((g + 2) ^ 6)
def auxDef_3795 : Prop := AuxNs1230 → ∀ e err, AuxNs4761 e err → numberFieldFinrankNormDef_8 e err
def AuxNs3928 : Prop := (∀ g j, auxDef_10831 g j ≤ auxDef_7953 g j) → logDef_111 → logDef_145

end aux_sym_5167.AuxNs1827
