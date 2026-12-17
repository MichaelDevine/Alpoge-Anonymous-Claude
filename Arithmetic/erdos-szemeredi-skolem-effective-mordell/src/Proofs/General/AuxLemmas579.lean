module
public import Proofs.General.AuxLemmas106
public import Proofs.MvPolynomial.MvpolyMatrixComplex52
public import Proofs.MvPolynomial.MvpolyMatrixLinIndep
public import Proofs.General.AuxLemmas559
public import Proofs.Matrix.MatrixDetLinearMap11
public import Proofs.Matrix.MatrixComplexNorm26
public import Proofs.Matrix.MatrixComplexDerivLe9
public import Proofs.General.AuxLemmas96
public import Proofs.Matrix.MatrixDetComplexEq19
public import Proofs.Matrix.MatrixDetRingHomEqZero2
public import Proofs.Matrix.MatrixDetFinset18
public import Proofs.Matrix.MatrixDetRingHomEq8
public import Proofs.MvPolynomial.MvpolyIdealRingHom2
public import Proofs.MvPolynomial.MvpolyPolyMatrixEq22
public import Proofs.Matrix.MatrixComplexExp3
public import Proofs.Matrix.MatrixComplexExp
public import Proofs.Matrix.MatrixComplexDerivLe
public import Proofs.Measure.MeasurableMeasureMatrix
public import Proofs.Matrix.MatrixComplexExpLt

@[expose] public section

noncomputable section

namespace aux_sym_5167.aux_sym_6953

theorem aux_lem_32677
    (h_step_28017 : auxDef_6371) (h_step_22401 : auxDef_13179)
    (h_step_53944 : auxDef_13898) (h_step_50979 : auxDef_3477)
    (h_step_53263 : auxDef_6887) (h_step_15259 : auxDef_10159)
    (h_step_9072 : auxDef_10751) (h_step_4988 : auxDef_335)
    (h_step_863 : auxDef_3429) (h_step_34698 : auxDef_13495)
    (h_step_18167 : auxDef_11299) (hBD : mvpolyMatrixLinIndepDef) (h_step_43326 : mvpolyMatrixFinrankDef)
    (h_step_5210 : mvpolyMatrixComplexDef_24) (h_step_15741 : matrixComplexDef_188) (h_step_23062 : matrixComplexDef_5)
    (h_step_20144 : matrixComplexDef_55) (h_step_53567 : matrixLinIndepComplexDef)
    (h_step_8025 : mvpolyMatrixComplexDef_50) (h_step_36872 : auxDef_9123)
    (h_step_5049 : auxDef_10397) :
    auxDef_11304 := by
  have h_step_55928 : complexFinsetEvalDef := aux_lem_15973 (h_step_18167 hBD)
  have hχ : matrixComplexFinsetDef := aux_lem_4083
  have h_step_41361 : matrixComplexDef_60 := aux_lem_27656
  have h_step_44086 : matrixComplexOptionDef := aux_lem_26600 aux_lem_33507
    (aux_lem_15900 aux_lem_33507 aux_lem_16362
      aux_lem_16631) aux_lem_11113 aux_lem_2214
    aux_lem_13531
  have hprime : matrixRingHomComplexDef_2 := aux_lem_4365 aux_lem_15788
  have h_step_25375 : mvpolyMatrixRingHomDef_27 := aux_lem_13112 aux_lem_15788
    aux_lem_31008 h_step_53567 h_step_43326
  have h_step_35962 : matrixComplexDef_144 := aux_lem_11248 h_step_15741 h_step_20144
  have aux_sym_2752 : matrixComplexDef_63 := h_step_28017 h_step_20144
  have h_step_7463 : matrixComplexExpDef_14 := h_step_22401 aux_lem_8825 h_step_20144 h_step_15741
    aux_lem_31008 aux_lem_20665
  have hJ2 : matrixComplexDef_101 := h_step_53944 aux_lem_31008 h_step_20144 h_step_7463
  have aux_sym_2947 : matrixComplexDef_207 := h_step_50979 h_step_8025 h_step_20144 h_step_5210
  have hN2 : matrixComplexDef_31 := h_step_53263 aux_lem_8064 aux_sym_2947 h_step_23062 h_step_15741 hJ2
  have h_step_44515 : matrixComplexDef_125 := h_step_15259 hN2 aux_lem_29428 aux_sym_2752
  have hU : ∀ g : ℕ, matrixComplexNormDef_13 g := aux_lem_5023 aux_lem_11914
  obtain ⟨hdesc, h_step_23765⟩ := aux_lt_lem_1123 aux_lem_20757
    aux_lem_13616 aux_lem_6680 aux_lem_5023
    aux_lem_1790 aux_lem_5988
    (fun g M => aux_lem_15564 (g := g) (M := M)) aux_lem_6401
    aux_lem_11914 (fun g M => aux_lem_32033 (g := g) (M := M))
    aux_lem_5401 aux_lem_32180 aux_lem_17862
  have hconj : auxDef_13945 := by
    intro g
    rcases Nat.eq_zero_or_pos g with rfl | hg
    · exact ⟨1, one_pos, fun M hM _ => aux_lem_14810 M hM⟩
    obtain ⟨M₁, hM₁, h₁⟩ := h_step_34698 h_step_55928 hχ aux_lem_11605 h_step_20144 h_step_44515
      aux_lem_8152 g
    refine ⟨2 * M₁, by positivity, fun M hM hdvd => ?_⟩
    have h_step_38452 : 2 ∣ M := Dvd.dvd.trans ⟨M₁, rfl⟩ hdvd
    have h2 : 2 ≤ M := Nat.le_of_dvd hM h_step_38452
    exact aux_lem_5771 aux_lem_3115 hprime h_step_25375
      aux_lem_17469 aux_lem_32227 g M hM hg h2 h_step_38452
      (h₁ M hM (Dvd.dvd.trans ⟨2, by ring⟩ hdvd)
        (aux_lem_15627 aux_lem_28727 g M hM (hdesc g M)
          (h_step_23765 g M hM)))
  have h_step_3312 : matrixDetComplexDef_17 := h_step_863 h_step_35962 h_step_20144
  have h_step_36974 : matrixDetComplexDef_25 := aux_lem_1931 h_step_3312
    (aux_lem_18403
      (aux_lem_25324 aux_lem_30053 aux_lem_14382))
  have h_step_9933 : matrixComplexOptionDef_14 := h_step_9072 hN2 aux_lem_29428 aux_sym_2752
    h_step_20144 h_step_35962 (aux_lem_26321 h_step_3312 h_step_36974)
  have h_step_37240 : matrixComplexNhdsDef_3 := aux_lem_22572
    aux_lem_16347
    (aux_lem_31374 aux_lem_16347
      aux_lem_29428 h_step_20144)
    (h_step_4988 hN2 h_step_35962 aux_lem_12739 aux_sym_2752)
  have h_step_44577 : continuousOptionDef :=
    aux_lem_32348 h_step_9933 aux_lem_2214 h_step_55928 h_step_37240
  have h_step_21941 : mvpolyMatrixComplexDef_9 := aux_lem_22393 hχ
    aux_lem_7997 (aux_lem_12839 h_step_41361 h_step_44086 aux_lem_2214)
    (aux_lem_22302 h_step_55928 hχ h_step_37240)
    (aux_lem_24319 aux_lem_10541
      aux_lem_15296 aux_lem_24460 aux_lem_14736
      aux_lem_17384
      (aux_lem_21464 aux_lem_717
        (aux_lem_1719 aux_lem_20455
          aux_lem_7494))
      aux_lem_18520 aux_lem_17656)
  have h_step_48084 : mvpolyMatrixComplexDef_35 := aux_lem_22264
    aux_lem_2285 aux_lem_27999 h_step_5049 h_step_9933 h_step_44577 h_step_21941
    (aux_lem_23688
      (aux_lem_9564 aux_lem_1738))
    aux_lem_6578 aux_lem_7997 aux_lem_21371
    aux_lem_15788 aux_lem_4630 hχ
    (fun g M => aux_lem_17858 (aux_lem_26835 (g := g) (M := M))
      (aux_lem_30242 g M) (hU g))
  have h_step_9376 : ∀ (g M : ℕ) (hM : 0 < M), mvpolyMatrixRingHomDef_26 g M hM := fun g M hM =>
    aux_lem_10010 g M hM
      (aux_lem_24605 g M hM (aux_lem_26835 (g := g) (M := M))
        (aux_lem_30242 g M) (hU g) (aux_lem_31010 g M hM))
  have hN := aux_lem_5930 h_step_48084 h_step_9376
    (aux_lem_23907 aux_lem_33284)
    (aux_lem_9102 (aux_lem_33512 aux_lem_15788 aux_lem_19742)
      aux_lem_26297 aux_lem_15788)
    (aux_lem_5697 h_step_25375) h_step_36872 aux_lem_21371 aux_lem_22267
    aux_lem_15413 aux_lem_13116 h_step_44086 hχ aux_lem_8152
  have hB := aux_lt_lem_847 aux_lem_16514 aux_lem_24139
    aux_lem_28946 aux_lem_20765 aux_lem_28845
    aux_lem_19580 aux_lem_16289 aux_lem_26002 hχ
    (aux_lem_8851 h_step_5049)
  exact aux_lem_22900 aux_lem_18924 aux_lem_15413
    aux_lem_23465 aux_lem_8152 aux_lem_31617
    aux_lem_30760 aux_lem_13116 hconj hN hB

end aux_sym_5167.aux_sym_6953
