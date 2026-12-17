module
public import Proofs.MvPolynomial.MvpolyMatrixComplex33
public import Proofs.Convex.ConvexMvpolyMatrix5
public import Proofs.Matrix.MatrixComplexDerivLe9
public import Proofs.Matrix.MatrixComplexDerivLe3
public import Proofs.IntermediateField.IntermediateFieldMvpolyPoly61
public import Proofs.MvPolynomial.MvpolyPolyIdealEq13
public import Proofs.MvPolynomial.MvpolyPolyLinearMapLe2
public import Proofs.MvPolynomial.MvpolyPolyComplex14
public import Proofs.Integration.IntegralMvpolyPolyLe
public import Proofs.MvPolynomial.MvpolyPolyFinrank12
public import Proofs.Matrix.MatrixDetComplexEq19
public import Proofs.General.AuxLemmas96
public import Proofs.Measure.MeasureMatrixComplexLe6

@[expose] public section

namespace aux_sym_5167.aux_sym_6953

open AuxNs6654

private lemma aux_lt_lem_502 {L B B' : ℕ → ℕ} {g : ℕ} (h : 0 < L g) :
    0 < auxDef_1743 L B B' g := by
  unfold auxDef_1743
  positivity

theorem aux_lem_25477 : auxDef_7428 := by
  intro aux_sym_5944 hC hI h_step_18167 L B B' c hL hc hB hB' g
  refine ⟨aux_lt_lem_502 (hL g).1, fun M hM hdvd => ?_⟩
  have hL' : L g ∣ M :=
    ((dvd_mul_right (L g) (2 * max (B g) 1)).trans (dvd_mul_right _ _)).trans hdvd
  have h2 : 2 * max (B g) 1 ∣ M :=
    ((dvd_mul_left (2 * max (B g) 1) (L g)).trans (dvd_mul_right _ _)).trans hdvd
  have h4 : 4 * max (B' g) 1 ∣ M := (dvd_mul_left _ _).trans hdvd
  exact hI (aux_lem_11680 aux_lem_2214) h_step_18167
    aux_lem_23042 aux_lem_2214 aux_lem_10541
    aux_lem_25853
    (aux_lem_9150 aux_lem_4678 aux_lem_2690)
    aux_lem_6041 g M hM ((hL g).2 M hM hL')
    (aux_sym_5944 aux_lem_33507 aux_lem_11113 aux_lem_2214 g
      (c g) (B g) (hc g).1 (hc g).2 (hB g) M hM h2)
    (hC aux_lem_33507 aux_lem_11113 aux_lem_2214
      aux_lem_6676 g (c g) (B' g) (hc g).1 (hc g).2 (hB' g) M hM h4)

end aux_sym_5167.aux_sym_6953
