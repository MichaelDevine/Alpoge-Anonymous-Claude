import Proofs.Matrix.MatrixDetTrace59
import Proofs.Matrix.MatrixTraceFinrank18
import Proofs.NumberField.NumberFieldMatrixTrace11
import Proofs.IntermediateField.IntermediateFieldNumberFieldMatrix34
import Proofs.General.AuxLemmas1582
import Proofs.NumberField.NumberFieldMatrixComplex4
set_option autoImplicit false
noncomputable section
namespace aux_sym_2832.aux_sym_6662
open aux_sym_9078 aux_sym_2832.aux_sym_7288 aux_sym_2832.aux_sym_2594
theorem aux_lem_19405 (E : Ext) (h0 : auxDef_6) (h1 : AuxNs474) (aux_sym_10871 : aux_sym_6067) (nz : matrixDef_173) : traceFinrankDef := aux_sym_6397.aux_lem_29979 nz E h0 h1 aux_sym_10871 (aux_lem_4700 E.fr.aux_sym_9303)
theorem aux_lem_11259 (E : Ext) (aux_sym_5558 : auxDef_2417) (aux_sym_629 : auxDef_5463) (g2 : auxDef_7251) (h0 : auxDef_6) (h1 : AuxNs474) (aux_sym_10871 : aux_sym_6067) (nz : matrixDef_173) : numberFieldFinrankRingHomDef_15 :=
  have aux_sym_4711 := aux_lem_839 E aux_sym_629 aux_lem_28491 aux_lem_6572
  aux_lem_17366 E g2 h0 (aux_lem_6414 E aux_sym_629 (aux_lem_3210 aux_lem_8084 E)) (aux_lem_4509 E aux_lem_8676 (aux_lem_4700 E.fr.aux_sym_9303) (aux_lem_3440 aux_lem_8084 E) (aux_sym_6397.aux_lem_6863 E)) aux_sym_4711
    (aux_lem_23508 aux_sym_5558 aux_sym_629 E aux_lem_30469 aux_sym_4711) (aux_sym_6397.aux_sym_5980 E h0 h1 aux_sym_10871) (AuxNs4500.aux_lem_7936 E h0 h1 aux_lem_8676 aux_sym_4711 (aux_lem_19405 E h0 h1 aux_sym_10871 nz))
    (aux_lem_12760 E aux_sym_5558 aux_sym_629 aux_lem_6572 aux_sym_4711)
theorem aux_lem_28327 (E : Ext) (h0 : auxDef_6) (wt : aux_sym_10314) (aux_sym_10288 : complexDef_564) (aux_sym_629 : auxDef_5463) (rc : auxDef_5105) (aux_sym_3555 : numberFieldDef_92) (d1 : auxDef_1689) (d2 : numberFieldFinrankRingHomDef_15)
    {j : ℕ} (hj : j ≤ 55) (lw : ∀ g M, AuxNs893.AuxNs34 8 g M → Lw g M)
    (aux_sym_5928 : ∀ g M, AuxNs893.AuxNs34 8 g M → ∀ r R, AuxNs893.aux_sym_9622 g r M R → AuxNs2428 g r M (aux_sym_3620.E j R)) : AuxNs893.auxDef_4151 := by
  intro g M lv r R aux_sym_8806
  have hM : M ≤ R := (aux_sym_3620.aux_le_lem_6896 95 M).trans aux_sym_8806.1
  have hR : aux_sym_3620.aux_sym_6058 R := le_trans (Nat.le_add_left _ g) ((aux_sym_3620.aux_le_lem_6896 8 _).trans ((Nat.self_le_factorial _).trans
    ((Nat.le_of_dvd lv.1 lv.2).trans hM)))
  have hg : g ≤ R := (Nat.le_add_right g r).trans aux_sym_8806.2
  have la : ∀ a ≤ g, AuxNs893.AuxNs34 8 a M := fun a ha =>
    ⟨lv.1, (Nat.factorial_dvd_factorial (aux_sym_3620.aux_le_lem_7464 8 (Nat.add_le_add_right ha _))).trans lv.2⟩
  obtain ⟨c, aux_sym_10091, h⟩ := aux_le_lem_7649 E h0 wt aux_sym_10288 aux_sym_629 rc aux_sym_3555 d1 d2 (hR.E 55) (aux_sym_3620.aux_sym_8093 _ ((Nat.le_add_left r g).trans aux_sym_8806.2))
    (aux_sym_3620.aux_sym_8093 _ hM) g (aux_sym_3620.aux_sym_8093 _ hg) fun a ha => ⟨lw a M (la a ha), fun m n R₀ x y => aux_sym_5928 a M (la a ha) r R
      ⟨aux_sym_8806.1, (Nat.add_le_add_right ha r).trans aux_sym_8806.2⟩ m n R₀ x ((aux_sym_3620.aux_le_lem_9176 hj R).trans y)⟩
  rw [aux_sym_3620.aux_eq_lem_9873] at aux_sym_10091 h
  have b : aux_sym_3620.aux_sym_8248 (198 * (g + 1)) (aux_sym_3620.E (71 + 55) R) ≤ aux_sym_3620.E 128 R := by
    have := aux_sym_3620.aux_decl_214 (n := 2 * (g + 1)) (hR.E 126) (aux_sym_3620.aux_sym_302 (k := 125) hR (by repeat' first | (apply aux_sym_3620.Le.aux_decl_227; with_reducible assumption) | (apply aux_sym_3620.Le.aux_decl_28; with_reducible assumption; decide) | (apply aux_sym_3620.Le.aux_lem_283; decide) | (with_reducible first | apply aux_sym_3620.Le.add | apply aux_sym_3620.Le.mul | apply aux_sym_3620.Le.pow | apply aux_sym_3620.Le.aux_lem_357 | apply aux_sym_3620.Le.card_lem_99 | apply aux_sym_3620.Le.card_lem_42 | apply aux_sym_3620.Le.card_lem_123 | apply aux_sym_3620.Le.card_option_lem_6 | apply aux_sym_3620.Le.card_lem_83 | apply aux_sym_3620.Le.card_lem_54)))
    rwa [aux_sym_3620.aux_eq_lem_9873, ← mul_assoc] at this
  refine ⟨c, aux_sym_3620.up (aux_sym_10091.trans b), fun A A2 R' l1 aux_sym_1247 𝔲 T T' k _ y y' hu hT hT' => ?_⟩
  obtain ⟨B, aux_sym_5718, h⟩ := h A A2
  obtain ⟨r1, r2⟩ := h 𝔲 T T' k y y' hu hT hT'
  refine ⟨r1.imp_left fun w => aux_lem_11278 w (fun _ x => ⟨x, trivial⟩) le_rfl,
    r2.imp (fun w => aux_lem_11278 w (fun _ x => ⟨x.1, trivial, x.2⟩) le_rfl) fun w => aux_lem_33427 w (aux_sym_5718.trans ?_)⟩
  have x1 := b.trans (aux_sym_3620.aux_le_lem_7464 128 l1)
  have aux_sym_9368 := Nat.ceil_le.2 aux_sym_1247
  have := aux_sym_3620.aux_le_lem_7464 31 (aux_sym_3620.aux_sym_302 (k := 128) (hR.mono l1) ((aux_sym_3620.Le.aux_decl_256 x1).add (aux_sym_3620.Le.aux_decl_227 aux_sym_9368)))
  rw [aux_sym_3620.aux_eq_lem_9873] at this
  exact aux_sym_3620.up this
end aux_sym_2832.aux_sym_6662
