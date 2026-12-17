module
public import Proofs.NumberField.NumberFieldPolyLe3
public import Proofs.Finset.FinsetCardCoeffDefs
public import Proofs.Computability.ComputableLe6

@[expose] public section

noncomputable section

open NumberField Polynomial
open aux_sym_5167.V.aux_sym_7037
open scoped Polynomial.Bivariate

namespace aux_sym_5167.aux_sym_3096

theorem le_of_number_field_poly_lem_6 {F : Type} [Field F] [NumberField F] {J : ℝ} {G : ℕ → ℕ} (hG : aux_sym_8606 G) {b n r : ℕ}
    (hn : n ≤ b) (hr : r ≤ b) {E : F[X][Y]} (hE : (auxDef_6454 F J).aux_sym_3472.size E ≤ b) :
    (auxDef_6454 F J).aux_decl_80.size (polyDef_189 r (polyDef_12 r (polyDef_142 n E))) ≤ aux_sym_1727^[2] G b ∧
      ∀ a, (auxDef_6454 F J).size (polyEvalDef_6 r (polyDef_12 r (polyDef_142 n E)) a) ≤ aux_sym_1727^[2] G b := by
  have hd : (auxDef_6454 F J).aux_decl_80.size (polyDef_142 n E) ≤ G^[9] b :=
    (auxDef_6454 F J).le_of_poly_lem_47 hG (hG.aux_sym_224 0 hn) hE
  have hm : (auxDef_6454 F J).aux_decl_80.size (polyDef_12 r (polyDef_142 n E)) ≤ G^[9 + 8] b :=
    le_of_poly_lem_86 hG (hG.aux_sym_224 9 hr) hd
  have hH : aux_sym_8606 (aux_sym_1727^[1] G) := hG.aux_sym_9103 1
  have hm' : (auxDef_6454 F J).aux_decl_80.size (polyDef_12 r (polyDef_142 n E)) ≤ (aux_sym_1727^[1] G)^[1] b :=
    hG.aux_le_lem_498 (by norm_num) hm
  have hr' : r ≤ (aux_sym_1727^[1] G)^[1] b := hH.aux_sym_224 1 hr
  obtain ⟨h₁, h₂⟩ := AuxStruct2.le_of_poly_alg_hom_lem_3 (auxDef_6454 F J) hG alg_hom_le_lem_4 hr' hm'
  have aux_sym_10764 : ∀ {x : ℕ}, x ≤ aux_sym_1727 G ((aux_sym_1727^[1] G)^[1] b) → x ≤ aux_sym_1727^[2] G b := fun hx =>
    hG.aux_le_lem_2422 (k := 1) (n := 2) (by norm_num) (hG.aux_le_lem_10429 (k := 1) (l := 1) (i := 1) le_rfl hx)
  exact ⟨aux_sym_10764 h₁, fun a => aux_sym_10764 (h₂ a)⟩

end aux_sym_5167.aux_sym_3096
