import Proofs.Computability.Computable43
import Proofs.NumberField.NumberFieldComputableCard2
import Proofs.WittVector.WittNumberFieldMvpoly12
import Proofs.MvPolynomial.MvpolySubmodulePrime6
import Proofs.NumberField.NumberFieldPlaceFinrank22

namespace aux_sym_5167.E.AuxNs377
open aux_sym_5167.aux_sym_349

def computableDef_194 : Prop :=
  computableDef_146 → computableDef_125 → ∀ (s : ℕ) (aux_sym_2417 kf : ℕ → ℕ), Computable aux_sym_2417 → Computable kf →
    Computable₂ fun d t => aux_sym_5822 d (aux_sym_9056 d t) s (aux_sym_9989 s d t) (aux_sym_2417 (aux_sym_9989 s d t)) (kf (aux_sym_9989 s d t))

def computableDef_30 : Prop :=
  computableDef_146 → computableDef_125 → ∀ cF J Q : ℕ → ℕ → ℕ, Computable₂ cF → Computable₂ J → Computable₂ Q →
    Computable₂ fun d t => aux_sym_5446 cF d t (J d t) (Q d t)

def computableDef_72 : Prop := computableDef_146 → computableDef_125 → Computable aux_sym_10515

def computableDef_96 : Prop := computableDef_146 → computableDef_125 → Computable aux_sym_10514.aux_sym_5464

def computableDef_173 : Prop := computableDef_146 → computableDef_125 → Computable₂ aux_sym_5167.F.auxDef_4394

end aux_sym_5167.E.AuxNs377
