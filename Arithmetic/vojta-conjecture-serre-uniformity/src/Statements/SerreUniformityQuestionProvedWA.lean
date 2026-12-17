import Statements.SerreUniformityQuestion
import Proofs.General.AuxLemmas1221

set_option autoImplicit false
set_option relaxedAutoImplicit false
set_option maxSynthPendingDepth 3

theorem SerreUniformityQuestionProofWA.aux_eq_lem_11606 :
    @SerreUniformityQuestion.GaloisImages.Points = @_root_.GaloisImagesInternal.AuxNs395 ∧
    @SerreUniformityQuestion.GaloisImages.arithmeticAction = @_root_.GaloisImagesInternal.aux_sym_47 ∧
    @SerreUniformityQuestion.GaloisImages.WithoutComplexMultiplication = @_root_.GaloisImagesInternal.auxDef_3070 ∧
    @SerreUniformityQuestion.GaloisImages.ContainsSpecialLinear = @_root_.GaloisImagesInternal.aux_sym_6058 ∧
    @SerreUniformityQuestion.GaloisImages.Full = @_root_.GaloisImagesInternal.aux_sym_142 :=
  ⟨rfl, rfl, rfl, rfl, rfl⟩

theorem SerreUniformityQuestionProofWA.aux_sym_1626 (c : ℕ) (h : _root_.GaloisImagesInternal.auxDef_122 c) : SerreUniformityQuestion.LargeImageAbove c =
    (type_of% fun F i j W k hW p hp => (@h F i j W k hW p hp).1) := rfl

theorem SerreUniformityQuestionProofWA.cut (c : ℕ) (h : _root_.GaloisImagesInternal.auxDef_122 c) : SerreUniformityQuestion.LargeImageAbove c :=
  fun F i j W k hW p hp => (@h F i j W k hW p hp).1

theorem SerreUniformityQuestionProofWA.aux_sym_8590 : SerreUniformityQuestion.LargeImageAbove (2 ^ 2 ^ 2 ^ 20) := SerreUniformityQuestionProofWA.cut _ AuxNs3512.aux_sym_250
