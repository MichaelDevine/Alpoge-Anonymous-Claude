import Proofs.IntermediateField.IntermediateFieldMatrixDetLe9
import Proofs.Prime.PrimeMod18
import Proofs.IntermediateField.IntermediateFieldNumberFieldMatrix20
import Proofs.IntermediateField.IntermediateFieldMvpolyMatrix60
import Proofs.Matrix.MatrixDetRingHomEq25
import Proofs.Matrix.MatrixComplexFinset9

set_option autoImplicit false
noncomputable section
namespace aux_sym_4729.M
open aux_sym_6671 aux_sym_6671.aux_sym_4702 aux_sym_6671.aux_sym_3000 Matrix
variable {F : ℕ → ℕ} {S : aux_sym_10109}
theorem aux_lem_24728 (h : X.AuxNs6120 F S) : AuxNs6120 F S := by
  rintro D _ R rfl s k f σ x x' x'' u u'' α β fx
  obtain ⟨ζ, z, -, h⟩ := h D R k s f
  exact h σ x x' x'' u u'' α β (fx ζ (aux_mem_lem_1024 z))
theorem aux_lem_22426 (g : AuxStruct114 F) (h : auxDef_3853 F S) : X.auxDef_3853 F S := fun D R s aux_sym_10991 =>
  let ⟨c, l, h⟩ := h D R s aux_sym_10991; ⟨c, l, D.n, s.2.1.1.trans (g.aux_sym_3 R), h⟩
theorem aux_lem_5333 (aux_sym_10648 : aux_sym_6445.AuxNs3181 (A 20)) (g : AuxStruct114 F) (aux_sym_3644 : auxDef_3777 F) (hk : auxDef_5151 F S) : aux_sym_5618 (aux_sym_8270 F) S := fun D C M T o m R z => by
  have := g.aux_sym_78 z.sd.1
  obtain ⟨c, cm⟩ := (aux_sym_3644 D R z.sd).1
  obtain ⟨α, q, -, a, -, f, n⟩ := aux_sym_10648 D _ c (aux_lem_30134 z.sd) cm
  obtain ⟨γ, rfl⟩ := (o.inj.2 α).2 (aux_sym_7922.aux_exists_lem_317 a.1)
  obtain ⟨h1, h2⟩ := hk (F (F (F (F R)))) T D D o 1 M m z.aux_sym_9570.up
  obtain ⟨x, e, xs⟩ := h2 c cm.1 (aux_lem_25768 cm.2)
  rw [aux_sym_7922.aux_lem_7875] at e
  subst e
  exact ⟨(aux_lem_30134 z.sd).2.1.1, z.aux_decl_170.up, x, γ, ⟨f, n⟩, xs.up, (h1 D 1 M m γ _ z.aux_sym_9570.up (aux_lem_33514 q (K.aux_sym_4136 g (n := 3) (by decide) _)) (by rw [Matrix.mul_one, Matrix.one_mul])).up⟩

end aux_sym_4729.M
