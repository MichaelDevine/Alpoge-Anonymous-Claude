import Proofs.WittVector.WittNumberFieldMatrix5
import Proofs.NumberField.NumberFieldMvpolyFinrank133

namespace aux_sym_5167.aux_sym_10058.AuxNs21
open aux_sym_4249 NumberField

def AuxNs1676 : Prop := ∀ (F : Type) [Field F] [NumberField F] (T : AuxNs4834) (s : AuxNs4096.AuxStruct286)
    (m : ℕ) (J : ℝ),
  E.AuxNs3967.AuxNs327 T s m → auxDef_2936 T → aux_sym_217 (auxDef_5922 T.n) (auxDef_10138 T.n m) F ≤ J →
    zmodPrimeDef_13 F T s m (auxDef_10138 T.n m) J

end aux_sym_5167.aux_sym_10058.AuxNs21
