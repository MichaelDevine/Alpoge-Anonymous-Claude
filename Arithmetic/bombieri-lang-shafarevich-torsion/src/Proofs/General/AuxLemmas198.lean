import Proofs.General.AuxLemmas556
import Proofs.NumberField.NumberFieldMod13
import Proofs.General.AuxLemmas157
import Proofs.Matrix.MatrixDetFinset3
import Proofs.Matrix.MatrixDetFinsetLe5
import Proofs.Matrix.MatrixDetRingHomEqZero3
import Proofs.Matrix.MatrixDetComplexLe11
import Proofs.Matrix.MatrixComplexEq8
import Proofs.MvPolynomial.MvpolyMatrixComplex13
import Proofs.General.AuxLemmas311
import Proofs.NumberField.NumberFieldMvpolyMatrix3
import Proofs.MvPolynomial.MvpolyMatrixRingHom15
import Proofs.IntermediateField.IntermediateFieldNumberFieldMatrix11
import Proofs.NumberField.NumberFieldRingHomAlgHom4
import Proofs.General.AuxLemmas383
import Proofs.General.AuxLemmas636
import Proofs.Computability.ComputableLe
import Proofs.Matrix.MatrixComplexExpLt
import Proofs.General.AuxLemmas493
import Proofs.Measure.MeasureMvpolyMatrix21
import Proofs.IntermediateField.IntermediateFieldMvpolyMatrix25
import Proofs.Matrix.MatrixLinearMapRingHom10
import Proofs.Scheme.SchemeIntermediateFieldNumberFieldLe2

namespace aux_sym_5167.aux_sym_6953

open AuxNs6654

theorem aux_lem_2232 :
    auxDef_5499 (fun g => 4 * AuxNs4304.aux_sym_5756 g) AuxNs4304.auxDef_5372
      (fun g _ => 1 / 16 * (1 / (2 * (g + 1).factorial)) ^ g) := by
  intro g
  refine ⟨by unfold AuxNs4304.aux_sym_5756; positivity, fun M hM hd => ?_⟩
  have hL : AuxNs4304.aux_sym_5756 g ≤ M := Nat.le_of_dvd hM ((dvd_mul_left _ _).trans hd)
  have h₄ : 4 ∣ M := (dvd_mul_right _ _).trans hd
  have h₂ : Even M := even_iff_two_dvd.2 (.trans (by decide) h₄)
  exact ⟨by positivity, AuxNs4304.aux_lem_23685 hL h₂,
    AuxNs4304.aux_lem_13349 hM h₄, AuxNs4304.aux_lem_23289 hM h₂⟩

theorem aux_lt_lem_160 (g : ℕ) :
    0 < AuxNs4304.aux_sym_408 g ∧ ∀ M : ℕ, 0 < M → AuxNs4304.aux_sym_408 g ∣ M →
      numberFieldMvpolyMatrixDef_7 g M :=
  ⟨aux_lt_lem_1204 g, fun _ hM hd _ hτ L _ _ i y hy hζ =>
    (of_number_field_matrix_lem_5 hM hd hτ L i y hy hζ).ge⟩

theorem aux_lem_14503 : auxDef_7165 auxDef_3654 :=
  aux_lem_5799 aux_lem_24992 aux_lem_3235
    aux_lem_4926

theorem aux_lem_32414 {k : ℕ → ℕ} (hk : mvpolyMatrixComplexDef_53 k)
    {m : ℕ → ℕ → ℕ → ℕ} (hm : mvpolyMatrixComplexDef_38 m) {B : ℕ → ℕ}
    (hB : ∀ g M : ℕ, B g ≤ M → matrixComplexOptionDef_6 g (auxDef_3654 g) M)
    {aux_sym_1091 : ℕ → ℕ} (aux_sym_5082 : ∀ g, 0 < aux_sym_1091 g ∧ matrixComplexContinuousDef g 2 (aux_sym_1091 g))
    {aux_sym_9807 : ℕ → ℕ} (hKs : ∀ g, 0 < aux_sym_9807 g ∧ matrixDetComplexDef_21 g (aux_sym_9807 g))
    {h_step_21805 : ℕ → ℕ} {aux_sym_7535 : ℕ → ℕ → ℕ} (h_step_9096 : auxDef_3245 h_step_21805 aux_sym_7535) :
    auxDef_6070 (auxDef_8709 k m auxDef_7824 B
      (fun g => auxDef_1986 g (auxDef_3654 g)) aux_sym_1091 aux_sym_9807 AuxNs4304.aux_sym_408 h_step_21805) aux_sym_7535 :=
  aux_lem_24698 AuxNs4304.aux_lem_32406.2.2.1 AuxNs4304.aux_lem_32406.2.2.2.2.2.1
    AuxNs4304.aux_lem_32406.2.2.2.2.1 AuxNs6580.aux_lem_19046
    AuxNs6580.aux_lem_19622 hk hm
    (aux_lem_19861 aux_lem_24992 aux_lem_3235
      aux_lem_4926 aux_lem_10857
      aux_lem_11173)
    aux_lem_14503 hB
    (fun g _ hM => aux_lem_32708 g (auxDef_3654 g) (aux_lem_14503 g).1 _ hM)
    aux_sym_5082 hKs aux_lt_lem_160 h_step_9096


noncomputable def auxDef_12842 (k : ℕ → ℕ) (m : ℕ → ℕ → ℕ → ℕ) (B aux_sym_1091 aux_sym_9807 h_step_21805 : ℕ → ℕ) (g : ℕ) : ℕ :=
  auxDef_8709 k m auxDef_7824 B
      (fun g => auxDef_1986 g (auxDef_3654 g)) aux_sym_1091 aux_sym_9807 AuxNs4304.aux_sym_408 h_step_21805 g *
    (4 * AuxNs4304.aux_sym_5756 g) * AuxNs4304.aux_sym_408 g

noncomputable def auxDef_11818 (g _M : ℕ) : ℝ := 1 / 16 * (1 / (2 * (g + 1).factorial)) ^ g

theorem aux_lem_3011 {k : ℕ → ℕ} (hk : mvpolyMatrixComplexDef_53 k)
    {m : ℕ → ℕ → ℕ → ℕ} (hm : mvpolyMatrixComplexDef_38 m) {B : ℕ → ℕ}
    (hB : ∀ g M : ℕ, B g ≤ M → matrixComplexOptionDef_6 g (auxDef_3654 g) M)
    {aux_sym_1091 : ℕ → ℕ} (aux_sym_5082 : ∀ g, 0 < aux_sym_1091 g ∧ matrixComplexContinuousDef g 2 (aux_sym_1091 g))
    {aux_sym_9807 : ℕ → ℕ} (hKs : ∀ g, 0 < aux_sym_9807 g ∧ matrixDetComplexDef_21 g (aux_sym_9807 g))
    {h_step_21805 : ℕ → ℕ} {aux_sym_7535 : ℕ → ℕ → ℕ} (h_step_9096 : auxDef_3245 h_step_21805 aux_sym_7535) :
    numberFieldMvpolyMatrixDef_9
        (fun g n => aux_sym_5167.AuxNs2305.AuxNs3864.auxDef_977 g n *
          (auxDef_12842 k m B aux_sym_1091 aux_sym_9807 h_step_21805 g * auxDef_12842 k m B aux_sym_1091 aux_sym_9807 h_step_21805 g))
        (fun g n M d => aux_sym_5167.AuxNs2305.AuxNs3864.auxDef_1289 g n M d +
          ⌈logSqrtDef_9 aux_sym_7535 AuxNs4304.auxDef_5372 auxDef_11818 g M d⌉₊) ∧
      numberFieldMvpolyMatrixDef_32 :=
  ⟨aux_lem_13617 aux_sym_5167.AuxNs2305.AuxNs3864.aux_lem_28530
    (aux_lem_14582 (aux_lem_32414 hk hm hB aux_sym_5082 hKs h_step_9096)
      aux_lem_2232 (R := AuxNs4304.aux_sym_408) aux_lt_lem_1204
      fun _ _ hM hd => aux_lem_1341 hM hd),
    aux_lem_25472⟩

theorem aux_lem_18214 {k : ℕ → ℕ} (hk : mvpolyMatrixComplexDef_53 k)
    {m : ℕ → ℕ → ℕ → ℕ} (hm : mvpolyMatrixComplexDef_38 m) {B : ℕ → ℕ}
    (hB : ∀ g M : ℕ, B g ≤ M → matrixComplexOptionDef_6 g (auxDef_3654 g) M)
    {aux_sym_1091 : ℕ → ℕ} (aux_sym_5082 : ∀ g, 0 < aux_sym_1091 g ∧ matrixComplexContinuousDef g 2 (aux_sym_1091 g))
    {aux_sym_9807 : ℕ → ℕ} (hKs : ∀ g, 0 < aux_sym_9807 g ∧ matrixDetComplexDef_21 g (aux_sym_9807 g))
    {h_step_21805 : ℕ → ℕ} {aux_sym_7535 : ℕ → ℕ → ℕ} (h_step_9096 : auxDef_3245 h_step_21805 aux_sym_7535) :
    auxDef_10980 (finsetSumDef_45
      (fun g n => aux_sym_5167.AuxNs2305.AuxNs3864.auxDef_977 g n *
        ((auxDef_8709 k m auxDef_7824 B
            (fun g => auxDef_1986 g (auxDef_3654 g)) aux_sym_1091 aux_sym_9807 AuxNs4304.aux_sym_408 h_step_21805 g *
            (4 * AuxNs4304.aux_sym_5756 g) * AuxNs4304.aux_sym_408 g) *
          (auxDef_8709 k m auxDef_7824 B
            (fun g => auxDef_1986 g (auxDef_3654 g)) aux_sym_1091 aux_sym_9807 AuxNs4304.aux_sym_408 h_step_21805 g *
            (4 * AuxNs4304.aux_sym_5756 g) * AuxNs4304.aux_sym_408 g)))
      (fun g n M d => aux_sym_5167.AuxNs2305.AuxNs3864.auxDef_1289 g n M d +
        ⌈logSqrtDef_9 aux_sym_7535 AuxNs4304.auxDef_5372 auxDef_11818 g M d⌉₊)
      auxDef_11521 logDef_144) :=
  aux_lem_23624 aux_sym_5167.AuxNs2305.AuxNs3864.aux_lem_28530
    (aux_lem_32414 hk hm hB aux_sym_5082 hKs h_step_9096) aux_lem_2232 aux_lt_lem_1204
    (fun _ _ hM hd => aux_lem_1341 hM hd) AuxNs4304.aux_lem_1173
    AuxNs4304.aux_lem_712 AuxNs4304.aux_lem_2412 AuxNs4304.aux_lem_5514
    aux_lem_30456 aux_lem_9141

theorem aux_lem_12676 :
    intermediateFieldNumberFieldMatrixDef_2 (fun g n => 8 * aux_sym_5167.AuxNs2305.AuxNs3864.auxDef_977 (8 * g) n)
      (fun g M d => AuxNs5712.auxDef_743 (g + M + d))
      (finsetSumDef_135 aux_sym_5167.AuxNs2305.AuxNs3864.auxDef_1289
        (fun g M d => AuxNs5712.auxDef_743 (g + M + d)) fun D _ => logDef_46 D) :=
  aux_lem_27849 aux_sym_5167.AuxNs2305.AuxNs3864.aux_lem_28530
    AuxNs4304.aux_lem_32929

theorem aux_lem_23386 : matrixComplexDef_144 :=
  aux_lem_11248 AuxNs4304.aux_lem_32406.2.2.2.2.2.1 AuxNs6580.aux_lem_19046

theorem aux_lem_5877 {k : ℕ → ℕ} (hk : mvpolyMatrixComplexDef_53 k)
    {m : ℕ → ℕ → ℕ → ℕ} (hm : mvpolyMatrixComplexDef_38 m)
    {h_step_21805 : ℕ → ℕ} {aux_sym_7535 : ℕ → ℕ → ℕ} (h_step_9096 : auxDef_3245 h_step_21805 aux_sym_7535) :
    numberFieldMvpolyMatrixDef_9
        (fun g n => aux_sym_5167.AuxNs2305.AuxNs3864.auxDef_977 g n *
          (auxDef_12842 k m auxDef_1384 (fun _ => 4) (fun _ => 12) h_step_21805 g *
            auxDef_12842 k m auxDef_1384 (fun _ => 4) (fun _ => 12) h_step_21805 g))
        (fun g n M d => aux_sym_5167.AuxNs2305.AuxNs3864.auxDef_1289 g n M d +
          ⌈logSqrtDef_9 aux_sym_7535 AuxNs4304.auxDef_5372 auxDef_11818 g M d⌉₊) ∧
      numberFieldMvpolyMatrixDef_32 :=
  aux_lem_3011 hk hm (B := auxDef_1384) aux_lem_3005
    aux_lt_lem_981
    (aux_lt_lem_41 aux_lem_23386 AuxNs6580.aux_lem_19046) h_step_9096

theorem aux_lem_22606 {k : ℕ → ℕ} (hk : mvpolyMatrixComplexDef_53 k)
    {m : ℕ → ℕ → ℕ → ℕ} (hm : mvpolyMatrixComplexDef_38 m)
    {h_step_21805 : ℕ → ℕ} {aux_sym_7535 : ℕ → ℕ → ℕ} (h_step_9096 : auxDef_3245 h_step_21805 aux_sym_7535) :
    auxDef_10980 (finsetSumDef_45
      (fun g n => aux_sym_5167.AuxNs2305.AuxNs3864.auxDef_977 g n *
        ((auxDef_8709 k m auxDef_7824 auxDef_1384
            (fun g => auxDef_1986 g (auxDef_3654 g)) (fun _ => 4) (fun _ => 12)
            AuxNs4304.aux_sym_408 h_step_21805 g *
            (4 * AuxNs4304.aux_sym_5756 g) * AuxNs4304.aux_sym_408 g) *
          (auxDef_8709 k m auxDef_7824 auxDef_1384
            (fun g => auxDef_1986 g (auxDef_3654 g)) (fun _ => 4) (fun _ => 12)
            AuxNs4304.aux_sym_408 h_step_21805 g *
            (4 * AuxNs4304.aux_sym_5756 g) * AuxNs4304.aux_sym_408 g)))
      (fun g n M d => aux_sym_5167.AuxNs2305.AuxNs3864.auxDef_1289 g n M d +
        ⌈logSqrtDef_9 aux_sym_7535 AuxNs4304.auxDef_5372 auxDef_11818 g M d⌉₊)
      auxDef_11521 logDef_144) :=
  aux_lem_18214 hk hm (B := auxDef_1384)
    aux_lem_3005 aux_lt_lem_981
    (aux_lt_lem_41 aux_lem_23386 AuxNs6580.aux_lem_19046) h_step_9096

theorem aux_lem_26724 :
    numberFieldMvpolyMatrixDef_9
        (fun g n => aux_sym_5167.AuxNs2305.AuxNs3864.auxDef_977 g n *
          (auxDef_12842 AuxNs4304.auxDef_7617 AuxNs4304.auxDef_2937 auxDef_1384
              (fun _ => 4) (fun _ => 12) AuxNs4304.auxDef_7943 g *
            auxDef_12842 AuxNs4304.auxDef_7617 AuxNs4304.auxDef_2937 auxDef_1384
              (fun _ => 4) (fun _ => 12) AuxNs4304.auxDef_7943 g))
        (fun g n M d => aux_sym_5167.AuxNs2305.AuxNs3864.auxDef_1289 g n M d +
          ⌈logSqrtDef_9 AuxNs4304.auxDef_13800 AuxNs4304.auxDef_5372
            auxDef_11818 g M d⌉₊) ∧
      numberFieldMvpolyMatrixDef_32 :=
  aux_lem_5877 AuxNs4304.computable_le_lem_12.1.1 AuxNs4304.computable_le_lem_12.1.2.1
    AuxNs4304.computable_le_lem_12.1.2.2

theorem aux_lem_22024 :
    auxDef_10980 (finsetSumDef_45
      (fun g n => aux_sym_5167.AuxNs2305.AuxNs3864.auxDef_977 g n *
        ((auxDef_8709 AuxNs4304.auxDef_7617 AuxNs4304.auxDef_2937
            auxDef_7824 auxDef_1384
            (fun g => auxDef_1986 g (auxDef_3654 g)) (fun _ => 4) (fun _ => 12)
            AuxNs4304.aux_sym_408 AuxNs4304.auxDef_7943 g *
            (4 * AuxNs4304.aux_sym_5756 g) * AuxNs4304.aux_sym_408 g) *
          (auxDef_8709 AuxNs4304.auxDef_7617 AuxNs4304.auxDef_2937
            auxDef_7824 auxDef_1384
            (fun g => auxDef_1986 g (auxDef_3654 g)) (fun _ => 4) (fun _ => 12)
            AuxNs4304.aux_sym_408 AuxNs4304.auxDef_7943 g *
            (4 * AuxNs4304.aux_sym_5756 g) * AuxNs4304.aux_sym_408 g)))
      (fun g n M d => aux_sym_5167.AuxNs2305.AuxNs3864.auxDef_1289 g n M d +
        ⌈logSqrtDef_9 AuxNs4304.auxDef_13800 AuxNs4304.auxDef_5372
          auxDef_11818 g M d⌉₊)
      auxDef_11521 logDef_144) :=
  aux_lem_22606 AuxNs4304.computable_le_lem_12.1.1 AuxNs4304.computable_le_lem_12.1.2.1
    AuxNs4304.computable_le_lem_12.1.2.2

end aux_sym_5167.aux_sym_6953

