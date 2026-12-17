module
public import Proofs.MvPolynomial.MvpolyRingHomFinsetLe3
public import Proofs.MvPolynomial.MvpolyMatrixDetLe12
public import Proofs.MvPolynomial.MvpolySubmodulePrimeLe11
public import Proofs.Derivation.DerivationMvpolyPolyLe
public import Proofs.MvPolynomial.MvpolyMatrixIdealEq4
public import Proofs.WittVector.WittMvpolyAlgHomLe
public import Proofs.WittVector.WittIntermediateFieldNumberFieldNeZero
public import Proofs.NumberField.NumberFieldMvpolyFinrank
public import Proofs.NumberField.NumberFieldMvpolyPolyLe
public import Proofs.IntermediateField.IntermediateFieldNumberFieldPlaceLe4
public import Proofs.IntermediateField.IntermediateFieldNumberFieldPlaceLe17
public import Proofs.IntermediateField.IntermediateFieldNumberFieldPlaceLe11
public import Proofs.IntermediateField.IntermediateFieldNumberFieldPlaceMem3
public import Proofs.IntermediateField.IntermediateFieldNumberFieldPlace6
public import Proofs.NumberField.NumberFieldFinrankRingHomEq4
public import Proofs.MvPolynomial.MvpolyPolyAlgHomEq9
public import Proofs.NumberField.NumberFieldPolyFinrankEq5
public import Proofs.IntermediateField.IntermediateFieldNumberFieldPlaceEq6
public import Proofs.IntermediateField.IntermediateFieldNumberFieldMvpolyEq14
public import Proofs.Derivation.DerivationMvpolyMatrix3
public import Proofs.WittVector.WittMvpolyPoly5
public import Proofs.NumberField.NumberFieldMvpolyFinrankLe3
public import Proofs.IntermediateField.IntermediateFieldNumberFieldMvpolyEq7
public import Proofs.NumberField.NumberFieldValuationMvpolyLe
public import Proofs.NumberField.NumberFieldMvpolyFinrankLe10
public import Proofs.IntermediateField.IntermediateFieldNumberFieldValuationLe6
public import Proofs.IntermediateField.IntermediateFieldNumberFieldFinrankLe
public import Proofs.IntermediateField.IntermediateFieldNumberFieldPlaceEq12
public import Proofs.NumberField.NumberFieldPlaceMvpolyMem4
public import Proofs.NumberField.NumberFieldMvpolyFinrankLe6
public import Proofs.Derivation.DerivationMvpolyMatrix22
public import Proofs.WittVector.WittMvpolyPolyEq15
public import Proofs.MvPolynomial.MvpolyPolyMatrix62
public import Proofs.WittVector.WittMvpolyPolyEq2
public import Proofs.WittVector.WittMvpolyPolyEq13
public import Proofs.NumberField.NumberFieldMvpolyFinrankNeZero2
public import Proofs.Matrix.MatrixPrimeLog
public import Proofs.IntermediateField.IntermediateFieldNumberFieldMvpolyMem
public import Proofs.IntermediateField.IntermediateFieldNumberFieldMvpolyEq20
public import Proofs.General.AuxLemmas329
public import Proofs.Computability.Computable12
public import Proofs.NumberField.NumberFieldMatrixFinrank5
public import Proofs.General.AuxLemmas42

@[expose] public section

noncomputable section

namespace aux_sym_5167.aux_sym_6953

def auxDef_406 (G : ℕ → ℕ) (s : ℕ) : ℕ := G (2 * s) + 1

def auxDef_8747 (G : ℕ → ℕ) (s : ℕ) : ℕ := G (2 * s) + (G (2 * s) + 1) * s

def auxDef_10707 (B G : ℕ → ℕ) : ℕ → ℕ → ℕ :=
  auxDef_11455 B (auxDef_8019 (auxDef_406 G))
    (auxDef_5424 (auxDef_406 G) (auxDef_8747 G))
    (fun _ _ => 0) auxDef_4458 (fun _ => 0) auxDef_7533

def auxDef_12852 (B G G₁ G₂ : ℕ → ℕ) : ℕ → ℕ → ℕ :=
  auxDef_1774 (auxDef_13842 G₁ G₂ (auxDef_406 G))
    (auxDef_10707 B G)

def auxDef_8559 (N _n a a' : ℕ) : ℕ :=
  auxDef_13640 auxDef_8464
    (NumberFieldPlaceNs8.bound auxDef_6423 auxDef_9239
      auxDef_9842 auxDef_2019 auxDef_8642)
    (auxDef_5319 auxDef_4227 auxDef_1086)
    (fun N => auxDef_13508 (auxDef_1086 N) N) auxDef_13037
    (fun N => auxDef_14248 N (auxDef_12002 N) (auxDef_10877 N)
      (auxDef_5710 N) (auxDef_8642 N))
    (auxDef_9444 auxDef_1086)
    (fun N => auxDef_2487 (N, auxDef_1086 N))
    (fun N _ => auxDef_9677 auxDef_1086 N) auxDef_695 N a a'

def auxDef_9448 (B G G₁ G₂ : ℕ → ℕ) : ℕ → ℕ → ℕ → ℕ :=
  auxDef_10571 (auxDef_12852 B G G₁ G₂) auxDef_10541
    auxDef_2458 (fun _ _ => 0) (fun n => 2 * (n + 1)) auxDef_8559
    auxDef_8464

theorem aux_lem_22651 :
    intermediateFieldNumberFieldFinrankDef_57 (fun n => 2 * (n + 1)) auxDef_8559 :=
  aux_lem_4875 _ _ _ _ _ _ _ _ _ _ aux_lem_4737
    (aux_lem_31513 _ _ _ _ _ aux_lem_5757
      aux_lem_15887 aux_lem_18103
      aux_lem_29378 aux_lem_25640)
    (aux_lem_22996 _ _ aux_lem_31856
      aux_lem_26027)
    (aux_lem_11214 _ aux_lem_26027)
    (aux_lem_20362 _ _ _ _ _ _ aux_lem_5497
      aux_lem_4383 aux_lem_28319 aux_lem_29378
      aux_lem_25640)
    (aux_lem_12491 _ _ aux_lem_31856
      aux_lem_26027)
    (aux_lem_3727 _ aux_lem_26027) aux_lem_7761
    (aux_lem_6883 _ aux_lem_26027) aux_lem_3741
    aux_lem_17935

theorem aux_lem_7434 {B G G₁ G₂ : ℕ → ℕ} (hB : aux_sym_5167.cardDef_25 B)
    (hS : aux_sym_5167.AuxNs2876.auxDef_95 G) (h_step_3664 : aux_sym_5167.AuxNs2876.auxDef_46 G₂)
    (h_step_10487 : aux_sym_5167.aux_sym_3096.aux_sym_7037.auxDef_11713 G₁) :
    mvpolyPrimeCoeffDef_16 (auxDef_12852 B G G₁ G₂) := by
  have hM := aux_lem_5911 aux_lem_25058 G hS
  have aux_sym_5952 := aux_lem_4119 _ _ hM
  have hL := aux_lem_3478 B _ _ _ _ _ _ hB aux_sym_5952 aux_lem_6133
  have hT := aux_lem_3485 G₁ G₂ _ _ h_step_10487 aux_lem_3878 hM h_step_3664
  exact aux_lem_12143 _ _ hT hL

theorem aux_lem_15199 {B G G₁ G₂ : ℕ → ℕ} (hB : aux_sym_5167.cardDef_25 B)
    (hS : aux_sym_5167.AuxNs2876.auxDef_95 G) (h_step_3664 : aux_sym_5167.AuxNs2876.auxDef_46 G₂)
    (h_step_10487 : aux_sym_5167.aux_sym_3096.aux_sym_7037.auxDef_11713 G₁) :
    auxDef_5574 (auxDef_9448 B G G₁ G₂) :=
  aux_lem_25546 _ _ _ _ _ _ _ (aux_lem_7434 hB hS h_step_3664 h_step_10487)
    aux_lem_17708 aux_lem_23432 aux_lem_13517
    aux_lem_29303 aux_lem_29326
    aux_lem_5572 aux_lem_32322 aux_lem_22651
    aux_lem_4852 aux_lem_4737

theorem aux_lem_27789 {B G G₁ G₂ G' M₀ : ℕ → ℕ} (hB : aux_sym_5167.cardDef_25 B)
    (hS : aux_sym_5167.AuxNs2876.auxDef_95 G) (h_step_3664 : aux_sym_5167.AuxNs2876.auxDef_46 G₂)
    (h_step_10487 : aux_sym_5167.aux_sym_3096.aux_sym_7037.auxDef_11713 G₁) (hθ : auxDef_10939 G' M₀) :
    auxDef_11753 M₀ (auxDef_8115 G' auxDef_872
      (auxDef_9448 B G G₁ G₂)) :=
  aux_lem_13328 _ _ _ _ hθ (aux_lem_15199 hB hS h_step_3664 h_step_10487)
    aux_lem_19819 aux_lem_7963

theorem aux_lem_25193 {B G G₁ G₂ G' M₀ M₂ : ℕ → ℕ} {M₁ : ℕ → ℕ → ℕ}
    {C₁ : ℕ → ℕ → ℕ → ℕ → ℕ} (hB : aux_sym_5167.cardDef_25 B) (hS : aux_sym_5167.AuxNs2876.auxDef_95 G)
    (h_step_3664 : aux_sym_5167.AuxNs2876.auxDef_46 G₂) (h_step_10487 : aux_sym_5167.aux_sym_3096.aux_sym_7037.auxDef_11713 G₁)
    (hθ : auxDef_10939 G' M₀) (h₁ : auxDef_11085 M₁ C₁) (h₂ : auxDef_8392 M₂)
    (hd : matrixComplexDef_21) :
    numberFieldMatrixFinrankDef_7 (auxDef_13071 M₁ M₂ M₀)
      (auxDef_13170 C₁ (auxDef_8115 G' auxDef_872
        (auxDef_9448 B G G₁ G₂))) :=
  aux_lem_4629 h₁ h₂ (aux_lem_27789 hB hS h_step_3664 h_step_10487 hθ) hd

theorem computable_lem_461 {G F : ℕ → ℕ} {C : ℕ → ℕ → ℕ → ℕ} (hG : Computable G)
    (hF : Computable F) (hC : Computable fun x : ℕ × ℕ × ℕ => C x.1 x.2.1 x.2.2) :
    Computable fun x : ℕ × ℕ × ℕ × ℕ => auxDef_8115 G F C x.1 x.2.1 x.2.2.1 x.2.2.2 := by
  unfold auxDef_8115
  have add := Primrec.nat_add.to_comp
  have mul := Primrec.nat_mul.to_comp
  have hg : Computable fun x : ℕ × ℕ × ℕ × ℕ => x.1 := Computable.fst
  have hn : Computable fun x : ℕ × ℕ × ℕ × ℕ => x.2.1 := Computable.fst.comp Computable.snd
  have hM : Computable fun x : ℕ × ℕ × ℕ × ℕ => x.2.2.1 :=
    Computable.fst.comp (Computable.snd.comp Computable.snd)
  have hd : Computable fun x : ℕ × ℕ × ℕ × ℕ => x.2.2.2 :=
    Computable.snd.comp (Computable.snd.comp Computable.snd)
  have h_step_6722 : Computable fun x : ℕ × ℕ × ℕ × ℕ => G (x.1 + x.2.2.1) := hG.comp (add.comp hg hM)
  have hN : Computable fun x : ℕ × ℕ × ℕ × ℕ =>
      G (x.1 + x.2.2.1) + x.1 + x.1 * G (x.1 + x.2.2.1) + 1 :=
    add.comp (add.comp (add.comp h_step_6722 hg) (mul.comp hg h_step_6722)) (Computable.const 1)
  have hD : Computable fun x : ℕ × ℕ × ℕ × ℕ => F (G (x.1 + x.2.2.1)) * x.2.2.2 :=
    mul.comp (hF.comp h_step_6722) hd
  have h_step_37224 : Computable fun x : ℕ × ℕ × ℕ × ℕ =>
      C (G (x.1 + x.2.2.1) + x.1 + x.1 * G (x.1 + x.2.2.1) + 1)
        (F (G (x.1 + x.2.2.1)) * x.2.2.2) x.2.1 :=
    hC.comp (Computable.pair hN (Computable.pair hD hn))
  exact mul.comp hd h_step_37224

theorem of_computable_lem_63 (B : ℕ → ℕ) (hB : Computable B) (hC : aux_sym_5167.cardDef_25 B)
    {G' M₀ : ℕ → ℕ} (h_step_37611 : Computable G') (h_step_44565 : Computable M₀) (hθ : auxDef_10939 G' M₀)
    {M₁ : ℕ → ℕ → ℕ} {C₁ : ℕ → ℕ → ℕ → ℕ → ℕ} {M₂ : ℕ → ℕ} (h_step_52385 : Computable₂ M₁)
    (h_step_14357 : Computable fun x : ℕ × ℕ × ℕ × ℕ => C₁ x.1 x.2.1 x.2.2.1 x.2.2.2)
    (h_step_34146 : Computable M₂) (h₁ : auxDef_11085 M₁ C₁) (h₂ : auxDef_8392 M₂)
    (hd : matrixComplexDef_21) : computableDef_2 := by
  obtain ⟨C, aux_sym_6769, hS⟩ := of_computable_lem_10 B hB hC
  obtain ⟨F, cF, hF⟩ := aux_lem_8987
  have h₈ := aux_lem_13328 G' M₀ F C hθ hS hF aux_lem_7963
  exact of_computable_lem_5 h_step_52385 h_step_14357 h_step_34146 h_step_44565 (computable_lem_461 h_step_37611 cF aux_sym_6769) h₁ h₂ h₈ hd

end aux_sym_5167.aux_sym_6953
