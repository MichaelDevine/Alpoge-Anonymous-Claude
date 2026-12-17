module
public import Proofs.NumberField.NumberFieldPolySubmoduleLe2
public import Proofs.NumberField.NumberFieldPolyFinsetMem
public import Proofs.NumberField.NumberFieldDerivationPoly2

@[expose] public section

noncomputable section

namespace aux_sym_5167.aux_sym_3096
open aux_sym_5167.V.aux_sym_7037 NumberField Polynomial aux_sym_6463.V AuxNs4718
open scoped Polynomial.Bivariate

namespace aux_sym_2482

variable {g d c : ℕ} {X : aux_sym_2482 g d} {J : ℝ} {e : Fin (aux_sym_8316 g d) → X.K}
  {la : Fin 3 → Fin (aux_sym_8316 g d) → Fin (c + 1)} {E : X.F[X][Y]} {G : ℕ → ℕ} {i b : ℕ}
variable (hG : aux_sym_8606 G) (hg : 2 ≤ g) (hgb : g ≤ G^[i] b) (hd : d ≤ G^[i] b) (hc : c ≤ G^[i] b) (he : X.AuxStruct J e)
  (hE : X.AuxNs6201 e la E)
include hG hg hgb hd hc he hE

theorem AuxNs6201.aux_lem_23320 {c' : ℕ} (hc' : c' ≤ G^[i] b)
    (la' : Fin 3 → Fin (aux_sym_8316 g d) → Fin (c' + 1)) :
    AuxNs4991 X.F J (auxDef_2065 (auxDef_11738 e la)) (auxDef_13601 (auxDef_11738 e la)) (G^[i + 100] b)
      (aux_sym_1376 X.F X.x (auxDef_2065 (auxDef_11738 e la')) / aux_sym_1376 X.F X.x (auxDef_2065 (auxDef_11738 e la))) := by
  have h_step_47734 := hG.up (hE.aux_le_lem_3743 hG hg hgb hd hc he) (show i + 30 ≤ i + 74 by omega)
  exact hE.aux_lem_11925.of_derivation_lem_121 hG h_step_47734 (aux_sym_1376 X.F X.x)
    (hE.aux_lem_25619 hG hg hgb hd hc he hc' la')

end aux_sym_2482

end aux_sym_5167.aux_sym_3096
