import Proofs.NumberField.NumberFieldRingHomZmod4

open scoped NNReal BigOperators
noncomputable section
namespace aux_sym_5167.aux_sym_10058.AuxNs263
open aux_sym_4249 aux_sym_4249.AuxNs1028 aux_sym_10020 NumberField aux_sym_349 aux_sym_5167.aux_sym_10058 aux_sym_5167.aux_sym_10058.AuxNs4887

def logDef_47 : Prop :=
  ∀ (A : AuxStruct6) (y z : A.M.F) (R : ℕ), 1 ≤ R → A.AuxNs1526 y → A.AuxNs1526 z → aux_sym_10033.AuxNs2652 y R → aux_sym_10033.AuxNs2652 z R →
    aux_sym_2669 (fun ℓ => A.B.aux_sym_139 ℓ y z) (A.D y + A.D z - A.D (y ⊞₂ z) + 2000 * R * Real.log (2 * R)) ∧
    A.AuxNs1162 (fun P => dist (A.auxDef_6224 P (y ⊞₂ z)) (A.auxDef_6224 P y ⊞₂ A.auxDef_6224 P z) ^ 2)
        (fun ℓ => 8 * R * A.B.aux_sym_139 ℓ y z) ∧
    A.AuxNs1162 (fun P => aux_sym_6129 (A.auxDef_6224 P y) (A.auxDef_6224 P z) - aux_sym_6129 y z) (fun ℓ => 4 * R * A.B.aux_sym_139 ℓ y z)

def AuxNs1575 : Prop :=
  ∀ (A : AuxStruct6) (U U' : A.M.Sub Unit), A.AuxNs457 U → A.AuxNs457 U' →
    aux_sym_2669 (fun ℓ => A.B.auxDef_9267 ℓ U U') (4 - A.aux_sym_377 U - A.aux_sym_377 U') ∧
    A.aux_sym_377 U + A.aux_sym_377 U' - 4 ≤ A.aux_sym_377 (U ⊔ U') ∧ A.aux_sym_377 U + A.aux_sym_377 U' - 4 ≤ A.aux_sym_377 (U ⊓ U') ∧
    A.AuxNs1162 (fun P => AuxStruct315.aux_decl_247 (A.aux_sym_27 P (U ⊔ U')) (A.aux_sym_27 P U ⊔ A.aux_sym_27 P U'))
        (fun ℓ => A.B.auxDef_9267 ℓ U U') ∧
    A.AuxNs1162 (fun P => AuxStruct315.aux_decl_247 (A.aux_sym_27 P (U ⊓ U')) (A.aux_sym_27 P U ⊓ A.aux_sym_27 P U'))
        (fun ℓ => A.B.auxDef_9267 ℓ U U')

def AuxNs1961 : Prop :=
  ∀ (A : AuxStruct6) (y : A.M.F) (R : ℕ) (l : ℤ), A.AuxNs1526 y → aux_sym_10033.AuxNs2652 y R → -A.aux_sym_377 (y.step l) ≤ A.D y

def AuxNs1253 : Prop :=
  ∀ (A : AuxStruct6) (y : A.A₀.M.F) (R : ℕ), A.A₀.AuxNs1526 y → aux_sym_10033.AuxNs2652 y R → A.AuxNs12 R (A.d₀.D y) (A.B.auxDef_3681 y)

end aux_sym_5167.aux_sym_10058.AuxNs263
