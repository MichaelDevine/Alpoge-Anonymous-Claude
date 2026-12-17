module
public import Proofs.MvPolynomial.MvpolyMatrixDet27
public import Proofs.General.AuxLemmas559
public import Proofs.MvPolynomial.MvpolyMatrixComplex9

@[expose] public section

noncomputable section

namespace aux_sym_5167.aux_sym_6953.AuxNs6654

theorem aux_lem_17606 {c : ℕ → ℝ} (h : matrixDetSumDef_4 c) :
    matrixDetSumDef_9 := fun g => ⟨c g, h g⟩

theorem aux_lem_11555 {c : ℕ → ℝ} (h : auxDef_7165 c) : matrixComplexDef_142 :=
  fun g => ⟨c g, h g⟩

theorem aux_lem_17424 {M₁ : ℕ → ℝ → ℕ}
    (h : matrixComplexDef_199 M₁) : matrixComplexDef_128 :=
  fun g c hc => ⟨M₁ g c, h g c hc⟩

theorem aux_lem_7518 {L : ℕ → ℕ} (h : matrixComplexDef_201 L) :
    matrixComplexDef_60 := fun g => ⟨L g, h g⟩

theorem aux_lem_29319 {M₁ : ℕ → ℝ → ℕ} (h : matrixComplexNormDef_16 M₁) :
    matrixComplexNormDef_15 := fun g c hc => ⟨M₁ g c, h g c hc⟩

theorem aux_lem_17544 {L : ℕ → ℕ} (h : finsetEvalDef_3 L) :
    finsetEvalDef_8 := fun g => ⟨L g, h g⟩

theorem aux_lem_29573 {L : ℕ → ℕ} (h : complexFinsetEvalDef_6 L) : complexFinsetEvalDef_3 :=
  fun g => ⟨L g, h g⟩

theorem aux_lem_13957 {L : ℕ → ℕ} (h : finsetEvalDef_6 L) :
    finsetEvalDef_4 := fun g => ⟨L g, h g⟩

theorem aux_lem_13840 {L : ℕ → ℕ} (h : complexFinsetEvalDef_2 L) :
    complexFinsetEvalDef_5 := fun g => ⟨L g, h g⟩

theorem aux_lem_13335 {L : ℕ → ℕ} (h : mvpolyComplexEvalDef_23 L) :
    mvpolyComplexEvalDef_29 := fun g => ⟨L g, h g⟩

theorem aux_lem_20676 {K : ℕ → ℝ → ℝ} (h : matrixComplexExpDef_7 K) :
    matrixComplexExpDef_16 := fun g c hc => ⟨K g c, h g c hc⟩

theorem aux_lem_33394 {N₀ : ℕ → ℝ → ℕ} (h : matrixComplexDef_141 N₀) :
    matrixComplexDef_200 := fun g c hc => ⟨N₀ g c, h g c hc⟩

theorem aux_lem_10302 {N₀ : ℕ → ℕ} (h : matrixComplexDef_57 N₀) :
    matrixComplexDef_107 := fun g => ⟨N₀ g, h g⟩

def auxDef_3654 (g : ℕ) : ℝ :=
  min (auxDef_9002 aux_sym_3312 g) (1 / 2)

def auxDef_7824 (g : ℕ) : ℕ :=
  2 * max (expCardOptionDef g (auxDef_3654 g)) 1

def auxDef_1059 (g : ℕ) : ℕ :=
  2 * max (auxDef_1986 g (auxDef_3654 g)) 1

def auxDef_7996 (g : ℕ) : ℕ :=
  auxDef_7824 g * auxDef_1059 g

def auxDef_4788 (g : ℕ) : ℕ :=
  max (⌈2 * auxDef_11661 g (auxDef_3654 g)⌉₊ + 1) 1

theorem aux_lem_5799 (hH : auxDef_3228) (hM : auxDef_5797)
    (hS : auxDef_4612) : auxDef_7165 auxDef_3654 :=
  hS _ aux_lem_33507 (hM _ hH) aux_lem_16631

theorem aux_lem_19861 (hH : auxDef_3228)
    (hM : auxDef_5797) (hS : auxDef_4612)
    (hR : auxDef_7862) (hF : auxDef_12495) :
    matrixComplexDef_201 auxDef_7824 :=
  hF auxDef_3654 expCardOptionDef aux_lem_33507
    (aux_lem_5799 hH hM hS) hR
    (aux_lem_27182 aux_lem_33507
      (aux_lem_28329 aux_lem_33507 aux_lem_9875
        aux_lem_28445 aux_lem_32920) aux_lem_23042)

theorem aux_lem_32690 (hH : auxDef_3228)
    (hM : auxDef_5797) (hS : auxDef_4612) (hD : auxDef_2429)
    (hC : auxDef_700) : finsetEvalDef_3 auxDef_1059 :=
  hC auxDef_3654 auxDef_1986 aux_lem_33507 (aux_lem_5799 hH hM hS)
    (aux_lem_28329 aux_lem_33507 aux_lem_9875
      aux_lem_28445 aux_lem_32920) aux_lem_23042 hD

theorem aux_lem_10931 (h_step_23456 : mvpolyComplexAevalDef_12) (hH : auxDef_3228)
    (hM : auxDef_5797) (hS : auxDef_4612)
    (hR : auxDef_7862) (hF : auxDef_12495)
    (hD : auxDef_2429) (hC : auxDef_700) (hI : auxDef_7903) :
    complexFinsetEvalDef_6 auxDef_7996 :=
  hI _ _ (aux_lem_7085 aux_lem_23042) h_step_23456
    (aux_lem_19861 hH hM hS hR hF) aux_lem_23042
    (aux_lem_32690 hH hM hS hD hC) aux_lem_10541
    aux_lem_25853
    (aux_lem_9150 aux_lem_4678 aux_lem_2690)
    aux_lem_6041

theorem aux_lem_30623 (hH : auxDef_3228) (hM : auxDef_5797)
    (hS : auxDef_4612) (hK : auxDef_8321)
    (hP : auxDef_2814) (hT : auxDef_7065) :
    matrixComplexDef_57 auxDef_4788 :=
  hT auxDef_3654 _ aux_lem_33507 (aux_lem_5799 hH hM hS)
    (hP _ aux_lem_9875 aux_lem_28445 aux_lem_14359 hK)
    aux_lem_733

end aux_sym_5167.aux_sym_6953.AuxNs6654
