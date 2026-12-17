import Proofs.MvPolynomial.MvpolyMatrixDet56
import Proofs.NumberField.NumberFieldMvpolyIdealEq

set_option autoImplicit false
noncomputable section
open MvPolynomial NumberField

namespace aux_sym_7646.E

theorem aux_lem_13530 : AuxStruct3 → AuxStruct338 → ringHomDef_79 → finrankRingHomAlgHomDef_2 → numberFieldFinrankAlgHomDef_20 := by
  rintro o _ fs ⟨c, hc, h⟩
  refine ⟨c, hc, fun σ s N n d a b K _ _ F h1 h2 h3 H hH hF => ?_⟩
  obtain ⟨φ⟩ : Nonempty (K →+* ℂ) := inferInstance
  obtain ⟨D, k, e', G, γ, Z, d0, d1, hN, hG, hg, hα, aux_sym_5944, aux_sym_3081, pc⟩ := h σ s N n d a b K F h1 h2 h3 φ H hH hF
  refine ⟨D, d0, d1, fun L _ _ _ O hO => ?_⟩
  obtain ⟨j, ι, hι, e1, e2, aux_sym_7858⟩ := NumberFieldMvpolyNs17.ring φ O D hO
  obtain ⟨p1, p2⟩ := fs N n d a b k e' O ℂ _ ι Z (aux_sym_10091 j G) hι (fun t ht => aux_sym_7858 t (aux_sym_5944 t ht)) fun i => (hG i).map j
  rw [NumberFieldMvpolyNs17.aux_sym_1749, e1] at p1 p2
  obtain ⟨aux_sym_838, γ₀, -, aux_sym_2364⟩ := p2 γ hN aux_sym_3081
  exact ⟨NumberFieldMvpolyNs17.aux_sym_168 _ O F D (fun α => (hF α).1) hα hO, gen (aux_sym_10091 j G), NumberFieldMvpolyNs17.aux_eq_lem_12931 o.aux_sym_6351 O _ _ j e2 G F hg,
    o.fld_357 N _ O _ _ aux_sym_838 (p1 pc), e', γ₀, aux_sym_2364⟩

end aux_sym_7646.E
