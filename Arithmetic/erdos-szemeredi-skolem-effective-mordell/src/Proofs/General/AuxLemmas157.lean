module
public import Proofs.MvPolynomial.MvpolyMatrixComplexEq13
public import Proofs.Matrix.MatrixDetLinearMap10
public import Proofs.Matrix.MatrixComplexTendsto3
public import Proofs.Matrix.MatrixComplexNormEq
public import Proofs.MvPolynomial.MvpolyMatrixComplexEq19
public import Proofs.Matrix.MatrixDetLinearMap6
public import Proofs.MvPolynomial.MvpolyPolyMatrix26
public import Proofs.MvPolynomial.MvpolyPolyMatrixEq30
public import Proofs.MvPolynomial.MvpolyMatrixRingHomEq15
public import Proofs.General.AuxLtLemmas6
public import Proofs.General.AuxLtLemmas10
public import Proofs.General.AuxLemmas423
public import Proofs.MvPolynomial.MvpolyMatrixRingHomEq11
public import Proofs.MvPolynomial.MvpolyMatrixComplexSubset2
public import Proofs.MvPolynomial.MvpolyMatrixComplexEq12
public import Proofs.MvPolynomial.MvpolyMatrixComplex23
public import Proofs.Matrix.MatrixComplexEventually5
public import Proofs.MvPolynomial.MvpolyMatrixDetMem9
public import Proofs.MvPolynomial.MvpolyPolyMatrix42
public import Proofs.MvPolynomial.MvpolyMatrixDet67
public import Proofs.MvPolynomial.MvpolyPolyRingHom30
public import Proofs.General.AuxLemmas514
public import Proofs.NumberField.NumberFieldMod13

@[expose] public section

noncomputable section

namespace aux_sym_5167.aux_sym_6953.AuxNs6654

open aux_sym_5167.aux_sym_6953

theorem aux_lem_24698
    (hBD : mvpolyMatrixLinIndepDef) (h_step_15741 : matrixComplexDef_188) (h_step_23062 : matrixComplexDef_5)
    (h_step_20144 : matrixComplexDef_55) (h_step_53567 : matrixLinIndepComplexDef)
    {k : ℕ → ℕ} (hk : mvpolyMatrixComplexDef_53 k) {m : ℕ → ℕ → ℕ → ℕ}
    (hm : mvpolyMatrixComplexDef_38 m) {aux_sym_10258 : ℕ → ℕ}
    (h_step_34942 : ∀ g, 0 < aux_sym_10258 g ∧ ∀ M : ℕ, 0 < M → aux_sym_10258 g ∣ M → matrixComplexDef_143 g M)
    {c : ℕ → ℝ} (hc : auxDef_7165 c) {B B' : ℕ → ℕ}
    (hB : ∀ g M : ℕ, B g ≤ M → matrixComplexOptionDef_6 g (c g) M)
    (hB' : ∀ g M : ℕ, B' g ≤ M → matrixComplexNormDef_9 g (c g) M) {aux_sym_1091 : ℕ → ℕ}
    (aux_sym_5082 : ∀ g, 0 < aux_sym_1091 g ∧ matrixComplexContinuousDef g 2 (aux_sym_1091 g)) {aux_sym_9807 : ℕ → ℕ}
    (hKs : ∀ g, 0 < aux_sym_9807 g ∧ matrixDetComplexDef_21 g (aux_sym_9807 g)) {aux_sym_9554 : ℕ → ℕ}
    (h_step_15150 : ∀ g, 0 < aux_sym_9554 g ∧ ∀ M : ℕ, 0 < M → aux_sym_9554 g ∣ M → numberFieldMvpolyMatrixDef_7 g M)
    {h_step_21805 : ℕ → ℕ} {D : ℕ → ℕ → ℕ} (h_step_9096 : auxDef_3245 h_step_21805 D) :
    auxDef_6070 (auxDef_8709 k m aux_sym_10258 B B' aux_sym_1091 aux_sym_9807 aux_sym_9554 h_step_21805) D :=
  aux_lem_33432 aux_lem_6432
    aux_lem_24005 aux_lem_3681
    aux_lem_30703 aux_lem_23586
    aux_lem_5734 aux_lem_8522 aux_lem_29942
    aux_lem_2758 aux_lem_25477 aux_lem_23576
    aux_lem_32611 aux_lem_14511 aux_lem_14373
    aux_lem_11959 aux_lem_3986
    aux_lem_10694 aux_lem_5162
    aux_lem_26845 aux_lem_22718
    aux_lem_27560
    hBD h_step_15741 h_step_23062 h_step_20144 h_step_53567 hk hm h_step_34942 hc hB hB' aux_sym_5082 hKs h_step_15150 h_step_9096

theorem aux_lem_1889 {M₁ : ℕ → ℕ → ℕ} {C₁ : ℕ → ℕ → ℕ → ℕ → ℕ}
    (hθ : numberFieldMatrixFinrankDef_7 M₁ C₁)
    (hBD : mvpolyMatrixLinIndepDef) (h_step_15741 : matrixComplexDef_188) (h_step_23062 : matrixComplexDef_5)
    (h_step_20144 : matrixComplexDef_55) (h_step_53567 : matrixLinIndepComplexDef)
    {k : ℕ → ℕ} (hk : mvpolyMatrixComplexDef_53 k) {m : ℕ → ℕ → ℕ → ℕ}
    (hm : mvpolyMatrixComplexDef_38 m) {aux_sym_10258 : ℕ → ℕ}
    (h_step_34942 : ∀ g, 0 < aux_sym_10258 g ∧ ∀ M : ℕ, 0 < M → aux_sym_10258 g ∣ M → matrixComplexDef_143 g M)
    {c : ℕ → ℝ} (hc : auxDef_7165 c) {B B' : ℕ → ℕ}
    (hB : ∀ g M : ℕ, B g ≤ M → matrixComplexOptionDef_6 g (c g) M)
    (hB' : ∀ g M : ℕ, B' g ≤ M → matrixComplexNormDef_9 g (c g) M) {aux_sym_1091 : ℕ → ℕ}
    (aux_sym_5082 : ∀ g, 0 < aux_sym_1091 g ∧ matrixComplexContinuousDef g 2 (aux_sym_1091 g)) {aux_sym_9807 : ℕ → ℕ}
    (hKs : ∀ g, 0 < aux_sym_9807 g ∧ matrixDetComplexDef_21 g (aux_sym_9807 g)) {aux_sym_9554 : ℕ → ℕ}
    (h_step_15150 : ∀ g, 0 < aux_sym_9554 g ∧ ∀ M : ℕ, 0 < M → aux_sym_9554 g ∣ M → numberFieldMvpolyMatrixDef_7 g M)
    {h_step_21805 : ℕ → ℕ} {aux_sym_7535 : ℕ → ℕ → ℕ} (h_step_9096 : auxDef_3245 h_step_21805 aux_sym_7535)
    {L₂ R : ℕ → ℕ} {δ : ℕ → ℕ → ℕ} {b : ℕ → ℕ → ℝ} (hT : auxDef_5499 L₂ δ b)
    (hR : ∀ g, 0 < R g) (hC : ∀ (g M : ℕ) (hM : 0 < M), R g ∣ M → numberFieldMvpolyMatrixDef_8 g M hM)
    {aux_sym_7622 : ℕ → ℕ → ℕ → ℕ} (hD : galoisIntermediateFieldNumberFieldDef_3 aux_sym_7622) (hb : intermediateFieldNumberFieldMatrixDef_7)
    (hgen : intermediateFieldNumberFieldMvpolyDef_17) (h_step_9363 : matrixDetRingHomDef_13) :
    intermediateFieldNumberFieldFinrankDef_20 (finsetSumDef_45
      (fun g n => M₁ g n * ((auxDef_8709 k m aux_sym_10258 B B' aux_sym_1091 aux_sym_9807 aux_sym_9554 h_step_21805 g * L₂ g * R g) *
        (auxDef_8709 k m aux_sym_10258 B B' aux_sym_1091 aux_sym_9807 aux_sym_9554 h_step_21805 g * L₂ g * R g)))
      (fun g n M d => C₁ g n M d + ⌈logSqrtDef_9 aux_sym_7535 δ b g M d⌉₊) aux_sym_7622 logDef_144) :=
  aux_lem_659 hθ
    (aux_lem_24698 hBD h_step_15741 h_step_23062 h_step_20144 h_step_53567 hk hm h_step_34942 hc hB hB' aux_sym_5082 hKs h_step_15150
      h_step_9096)
    hT hR hC hD hb hgen h_step_9363

end aux_sym_5167.aux_sym_6953.AuxNs6654
