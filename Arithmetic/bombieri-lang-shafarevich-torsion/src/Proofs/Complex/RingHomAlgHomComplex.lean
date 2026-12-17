import Proofs.NumberField.NumberFieldMatrixDet19

namespace AuxNs4304.AuxNs98.AuxNs6242

open AuxNs2092.K aux_sym_1701 SchemeGaloisNs

abbrev auxDef_6468 (g m : ℕ) : Type := ((Fin 4 → Fin m) × (Fin 4 → Fin m)) ⊕ aux_sym_6119 (Fin g) 4

variable {K : AuxStruct297} {A : AuxNs4256 K} {e : aux_sym_4014 →+* ℂ} {m g k : ℕ} {c : AuxNs6103 A.X (Fin m)}
  {u : (Fin g → ℂ) →+ aux_sym_3628 A (e.comp (algebraMap K aux_sym_4014))}

noncomputable def aux_sym_9001 (Z : AuxNs6204 c u k) (a : V (Fin g)) : auxDef_6468 g m → ℂ :=
  Sum.elim (fun p => Z.aux_decl_263 p.1 a * Z.aux_decl_263 p.2 a ^ 63) (aux_sym_317 4 Z.Ω (4 • a))

end AuxNs4304.AuxNs98.AuxNs6242
