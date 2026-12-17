import Proofs.NumberField.NumberFieldMatrixFinrankEq36

open scoped NNReal ENNReal BigOperators
noncomputable section
namespace aux_sym_5167.aux_sym_10058
open aux_sym_4249 NumberField Module aux_sym_349

namespace AuxNs5333

variable {A : aux_sym_279} {F : Type} [Field F] [NumberField F] {ω : Basis (Fin (finrank ℚ F)) ℤ (𝓞 F)}
  {B : AuxNs4244 A F} (aux_sym_8134 : NumberFieldMatrixFinrankStruct (ω := ω) B) (e : Basis (AuxNs1909 F) ℤ (𝓞 F × 𝓞 F))
  {ι κ : Type} [Fintype ι]
  [Fintype κ]

theorem of_matrix_lem_135 (ℓ : Nat.Primes) (t : Matrix κ ι (𝓞 F)) (S : B.M.Sub ι) :
    A.matrixEnnrealNnrealDef_2 ℓ (aux_sym_6273 e t) (auxDef_12118 aux_sym_8134 e S) =
        2 * A.matrixEnnrealNnrealDef_2 ℓ (aux_decl_46 ω t) (aux_sym_8134.st.e ι S) := by
  classical
  have hV : matrixFinrankDef_3 ω e ι * matrixFinrankDef ω e ι = 1 := aux_eq_lem_2981 ω e
  have hV' : matrixFinrankDef ω e ι * matrixFinrankDef_3 ω e ι = 1 := aux_eq_lem_16554 ω e
  have h_step_43665 : matrixFinrankDef_3 ω e κ * matrixFinrankDef ω e κ = 1 := aux_eq_lem_2981 ω e
  have h_step_2746 : aux_sym_9362 ℚ (matrixFinrankDef_3 ω e ι) * aux_sym_9362 ℚ (matrixFinrankDef ω e ι) = 1 := by
    rw [← AuxNs5324.eq_of_matrix_lem_2, hV, AuxNs5324.matrix_eq_lem_6]
  have h_step_43647 : aux_sym_9362 ℚ (matrixFinrankDef ω e ι) * aux_sym_9362 ℚ (matrixFinrankDef_3 ω e ι) = 1 := by
    rw [← AuxNs5324.eq_of_matrix_lem_2, hV', AuxNs5324.matrix_eq_lem_6]
  have h_step_55661 : aux_sym_9362 ℚ (matrixFinrankDef_3 ω e κ) * aux_sym_9362 ℚ (matrixFinrankDef ω e κ) = 1 := by
    rw [← AuxNs5324.eq_of_matrix_lem_2, h_step_43665, AuxNs5324.matrix_eq_lem_6]
  have hc := matrix_eq_lem_20 ω e t
  set Z := aux_sym_279.aux_decl_764 (aux_sym_8134.st.e ι S) (aux_sym_8134.st.e ι S)
  have ha := aux_sym_279.of_matrix_lem_37 ℓ (aux_sym_6273 e t) (matrixFinrankDef ω e ι) Z
  have hb := aux_sym_279.of_matrix_lem_37 ℓ (matrixFinrankDef ω e κ)
      (Matrix.fromBlocks (aux_decl_46 ω t) 0 0 (aux_decl_46 ω t)) Z
  rw [aux_sym_279.eq_zero_of_matrix_lem_19 ℓ hV, add_zero] at ha
  rw [aux_sym_279.eq_zero_of_matrix_lem_19 ℓ h_step_43665, zero_add] at hb
  have aux_sym_8713 : aux_sym_279.aux_decl_255 (matrixFinrankDef ω e κ)
      (aux_sym_279.aux_sym_4418 (Matrix.fromBlocks (aux_decl_46 ω t) 0 0 (aux_decl_46 ω t)) Z) = ⊥ := by
    rw [aux_sym_279.aux_decl_255, AuxStruct26.Sub.eq_of_matrix_lem_11 h_step_55661, inf_bot_eq]
  rw [aux_sym_8713, aux_sym_279.aux_eq_lem_7196, (A.pl ℓ).T.aux_sym_7315 bot_le, add_zero, hc] at hb
  have hka : aux_sym_279.aux_decl_255 (aux_sym_6273 e t) (aux_sym_279.aux_sym_4418 (matrixFinrankDef ω e ι) Z) =
      aux_sym_279.aux_sym_4418 (matrixFinrankDef ω e ι) (aux_sym_279.aux_decl_255 (aux_sym_6273 e t * matrixFinrankDef ω e ι) Z) := by
    rw [aux_sym_279.aux_sym_4418, aux_sym_279.aux_sym_4418, AuxStruct26.Sub.eq_of_matrix_lem_882 h_step_43647 h_step_2746, AuxStruct26.Sub.eq_of_matrix_lem_882 h_step_43647 h_step_2746, aux_sym_279.aux_decl_255,
        aux_sym_279.aux_decl_255,
      AuxStruct26.Sub.eq_of_matrix_lem_9, AuxStruct26.Sub.aux_eq_lem_255, AuxNs5324.eq_of_matrix_lem_2, Matrix.mul_assoc, h_step_43647, Matrix.mul_one]
  rw [hka, aux_sym_279.eq_of_matrix_lem_125 ℓ hV, (A.pl ℓ).T.aux_sym_7315 le_rfl, add_zero] at ha
  show A.matrixEnnrealNnrealDef_2 ℓ (aux_sym_6273 e t) (aux_sym_279.aux_sym_4418 (matrixFinrankDef ω e ι) Z) = _
  rw [← ha, hb, aux_sym_279.matrix_eq_lem_135, two_mul]

theorem finrank_eq_of_matrix_lem (ℓ : Nat.Primes) (t : Matrix κ ι ℤ) (S : B.M.Sub ι) :
    A.matrixEnnrealNnrealDef_2 ℓ (matrixDef_199 (AuxNs1909 F) t) (auxDef_12118 aux_sym_8134 e S) = 2 * finrank ℚ F * B.matrixEnnrealNnrealDef_2 ℓ t S := by
  have h := of_matrix_lem_135 aux_sym_8134 e ℓ (aux_sym_9362 (𝓞 F) t) S
  rw [eq_of_matrix_lem_920, finrank_eq_of_matrix_lem_2, ← aux_sym_8134.tau ℓ ι κ t S] at h
  rw [h, mul_assoc]

omit aux_sym_8134 e in
theorem finrank_ennreal_of_matrix_lem (aux_sym_9569 : AuxNs1473 (ω := ω) B) (ℓ : Nat.Primes)
    (t : Matrix κ ι (𝓞 F))
    (S : B.M.Sub ι) : (finrank ℚ F : ℝ≥0∞) * B.matrixEnnrealNnrealDef_3 ℓ t S =
        A.matrixEnnrealNnrealDef_2 ℓ (aux_decl_46 ω t) (aux_sym_9569.st.e ι S) := by
  have hp := (aux_sym_9569.pow ℓ).rel (B.aux_sym_2528 ℓ (S.map (aux_sym_137 t))) (B.op ℓ t (B.aux_sym_2528 ℓ S))
  rw [Fintype.card_fin, aux_sym_9569.fld_607, aux_sym_9569.e_op, aux_sym_9569.fld_607, aux_sym_9569.st.map,
      AuxNs5864.eq_of_matrix_lem_38 ω aux_sym_9569.b_eq] at hp
  exact hp

end AuxNs5333

end aux_sym_5167.aux_sym_10058
