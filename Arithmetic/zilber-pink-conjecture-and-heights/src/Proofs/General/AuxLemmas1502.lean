import Proofs.MvPolynomial.MvpolyMatrixRingHom40
import Proofs.MvPolynomial.MvpolyPolyMatrix189

theorem aux_sym_4729.J.aux_sym_7115 (lv : aux_sym_6671.F.aux_sym_3085) {F : ℕ → ℕ} (h : aux_sym_6445.auxDef_12427 F) : AuxNs3530.auxDef_8850 F := fun D R s => ⟨(h D R s).1, fun B b M m l p q =>
  let ⟨w, r, η, a, c, d, e⟩ := (h D R s).2 B b M m l p q
  ⟨w, r, η, a, c, ⟨d.1.2.2.2.1, aux_sym_4729.AuxNs3530.aux_lem_23327 lv d.1⟩, e⟩⟩
