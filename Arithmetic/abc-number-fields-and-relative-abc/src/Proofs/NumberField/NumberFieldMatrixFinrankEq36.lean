import Proofs.NumberField.NumberFieldMatrixFinrank40

open scoped NNReal ENNReal BigOperators
noncomputable section
namespace aux_sym_5167.aux_sym_10058
open aux_sym_4249 NumberField Module aux_sym_349

namespace AuxNs5333

private theorem matrix_eq_lem_128 {R : Type} [CommRing R] {M : AuxStruct26.{0} R} {ι κ ι' κ' : Type} [Fintype ι]
    [Fintype κ]
    [Fintype ι'] [Fintype κ'] (a : Matrix κ ι R) (a' : Matrix κ' ι' R) (X : M.Sub κ)
        (X' : M.Sub κ') :
    (X.aux_sym_254 a).aux_sym_6126 (X'.aux_sym_254 a') = AuxStruct26.Sub.aux_sym_254 (Matrix.fromBlocks a 0 0 a') (X.aux_sym_6126 X') :=
  AuxStruct26.Sub.ext fun x => by
    simp only [AuxStruct26.Sub.aux_iff_lem_1132, AuxStruct26.Sub.iff_of_matrix_lem, aux_sym_5362, aux_sym_2933, add_zero, zero_add]
    rfl

variable {A : aux_sym_279} {F : Type} [Field F] [NumberField F] {ω : Basis (Fin (finrank ℚ F)) ℤ (𝓞 F)}
  {B : AuxNs4244 A F} (aux_sym_8134 : NumberFieldMatrixFinrankStruct (ω := ω) B) (e : Basis (AuxNs1909 F) ℤ (𝓞 F × 𝓞 F))
  {ι κ : Type} [Fintype ι]
  [Fintype κ]

def auxDef_12118 (S : B.M.Sub ι) : A.M.Sub (ι × AuxNs1909 F) :=
  aux_sym_279.aux_sym_4418 (matrixFinrankDef ω e ι) (aux_sym_279.aux_decl_764 (aux_sym_8134.st.e ι S) (aux_sym_8134.st.e ι S))

omit [Fintype κ] in
private theorem aux_eq_lem_2141 :
    AuxStruct26.Sub.aux_sym_254 (aux_sym_9362 ℚ (matrixFinrankDef ω e ι)) (⊥ : A.M.Sub (ι × AuxNs1909 F)) = ⊥ := by
  classical
  exact AuxStruct26.Sub.eq_of_matrix_lem_11 (by rw [← AuxNs5324.eq_of_matrix_lem_2, aux_eq_lem_2981, AuxNs5324.matrix_eq_lem_6])

omit [Fintype κ] in
private theorem of_finrank_lem (Z : A.M.Sub ((ι × Fin (finrank ℚ F)) ⊕ (ι × Fin (finrank ℚ F)))) :
    AuxStruct26.Sub.map (aux_sym_9362 ℚ (matrixFinrankDef ω e ι)) Z =
        AuxStruct26.Sub.aux_sym_254 (aux_sym_9362 ℚ (matrixFinrankDef_3 ω e ι)) Z := by
  classical
  exact AuxStruct26.Sub.eq_of_matrix_lem_882 (by rw [← AuxNs5324.eq_of_matrix_lem_2, aux_eq_lem_16554, AuxNs5324.matrix_eq_lem_6])
    (by rw [← AuxNs5324.eq_of_matrix_lem_2, aux_eq_lem_2981, AuxNs5324.matrix_eq_lem_6]) Z

private theorem matrix_lem_88 {n : Type} [Fintype n] (t : Matrix κ (ι × n) ℤ) (X : A.M.Sub (ι × n)) :
    aux_sym_279.aux_decl_764 (aux_sym_279.aux_sym_4418 t X) (aux_sym_279.aux_sym_4418 t X) =
        aux_sym_279.aux_sym_4418 (Matrix.fromBlocks t 0 0 t) (aux_sym_279.aux_decl_764 X X) := by
  dsimp only [aux_sym_279.aux_decl_764, aux_sym_279.aux_sym_4418]
  rw [AuxNs5324.eq_of_matrix_lem_925, AuxStruct26.Sub.matrix_eq_lem_95]

theorem of_matrix_lem_234 (t : Matrix κ ι (𝓞 F)) (S : B.M.Sub ι) :
    auxDef_12118 aux_sym_8134 e (S.map (aux_sym_137 t) : B.M.Sub κ) =
        aux_sym_279.aux_sym_4418 (aux_sym_6273 e t) (auxDef_12118 aux_sym_8134 e S) := by
  unfold auxDef_12118
  rw [aux_sym_8134.st.map, AuxNs5864.eq_of_matrix_lem_38 ω aux_sym_8134.b_eq, ← AuxNs5324.aux_eq_lem_5628,
      ← matrix_eq_lem_20,
    AuxNs5324.aux_eq_lem_5628]
  exact congrArg _ (matrix_lem_88 _ _)

theorem of_matrix_lem_179 (t : Matrix κ ι ℤ) (S : B.M.Sub ι) :
    auxDef_12118 aux_sym_8134 e (S.map (aux_sym_9362 F t) : B.M.Sub κ) =
        aux_sym_279.aux_sym_4418 (matrixDef_199 (AuxNs1909 F) t) (auxDef_12118 aux_sym_8134 e S) := by
  have h : (aux_sym_9362 F t : Matrix κ ι F) = aux_sym_137 (aux_sym_9362 (𝓞 F) t) := by ext; simp [aux_sym_137, aux_sym_9362]
  rw [h, of_matrix_lem_234, eq_of_matrix_lem_920]

theorem aux_lem_19986 (f : ι ≃ κ) (S : B.M.Sub ι) :
    auxDef_12118 aux_sym_8134 e (S.map (aux_sym_2775 F f) : B.M.Sub κ) =
      aux_sym_279.aux_decl_290 (f.prodCongr (Equiv.refl (AuxNs1909 F))) (auxDef_12118 aux_sym_8134 e S) := by
  rw [← AuxNs5864.aux_eq_lem_14830, of_matrix_lem_179, AuxNs5864.aux_eq_lem_13901, aux_sym_279.aux_sym_4418,
    AuxNs5864.aux_eq_lem_14830]

theorem of_matrix_lem_48 (t : Matrix κ ι ℤ) (S : B.M.Sub κ) :
    auxDef_12118 aux_sym_8134 e (S.aux_sym_254 (aux_sym_9362 F t) : B.M.Sub ι) =
      AuxStruct26.Sub.aux_sym_254 (aux_sym_9362 ℚ (matrixDef_199 (AuxNs1909 F) t)) (auxDef_12118 aux_sym_8134 e S) := by
  classical
  have hV := matrix_eq_lem_20 ω e (aux_sym_9362 (𝓞 F) t)
  rw [finrank_eq_of_matrix_lem_2, eq_of_matrix_lem_920] at hV
  have hN : Matrix.fromBlocks (matrixDef_199 (Fin (finrank ℚ F)) t) 0 0 (matrixDef_199 (Fin (finrank ℚ F)) t) *
      matrixFinrankDef_3 ω e ι = matrixFinrankDef_3 ω e κ * matrixDef_199 (AuxNs1909 F) t := by
    calc _ = matrixFinrankDef_3 ω e κ * (matrixFinrankDef ω e κ * Matrix.fromBlocks
          (matrixDef_199 (Fin (finrank ℚ F)) t) 0 0
            (matrixDef_199 (Fin (finrank ℚ F)) t)) * matrixFinrankDef_3 ω e ι := by
          rw [← Matrix.mul_assoc, aux_eq_lem_2981, Matrix.one_mul]
      _ = matrixFinrankDef_3 ω e κ * matrixDef_199 (AuxNs1909 F) t := by
          rw [hV, Matrix.mul_assoc, Matrix.mul_assoc, aux_eq_lem_16554,
              Matrix.mul_one]
  unfold auxDef_12118
  dsimp only [aux_sym_279.aux_decl_764, aux_sym_279.aux_sym_4418]
  rw [aux_sym_8134.st.comap, AuxNs5864.eq_of_matrix_lem_702, matrix_eq_lem_128, ← AuxNs5324.eq_of_matrix_lem_925,
      of_finrank_lem,
    of_finrank_lem, AuxStruct26.Sub.aux_eq_lem_255, AuxStruct26.Sub.aux_eq_lem_255, ← AuxNs5324.eq_of_matrix_lem_2, ← AuxNs5324.eq_of_matrix_lem_2, hN]

theorem of_matrix_lem_273 (t : Matrix κ ι (𝓞 F)) (S : B.M.Sub ι) :
    auxDef_12118 aux_sym_8134 e (S ⊓ AuxStruct26.Sub.aux_sym_254 (aux_sym_137 t) (⊥ : B.M.Sub κ)) =
      aux_sym_279.aux_decl_255 (aux_sym_6273 e t) (auxDef_12118 aux_sym_8134 e S) := by
  have hX : aux_sym_8134.st.e ι (S ⊓ AuxStruct26.Sub.aux_sym_254 (aux_sym_137 t) (⊥ : B.M.Sub κ)) =
      aux_sym_279.aux_decl_255 (aux_decl_46 ω t) (aux_sym_8134.st.e ι S) := by
    rw [map_inf, aux_sym_8134.st.comap, map_bot, AuxNs5864.eq_of_matrix_lem_38 ω aux_sym_8134.b_eq]
    rfl
  have aux_sym_5944 : aux_sym_279.aux_decl_764 (aux_sym_279.aux_decl_255 (aux_decl_46 ω t) (aux_sym_8134.st.e ι S))
      (aux_sym_279.aux_decl_255 (aux_decl_46 ω t) (aux_sym_8134.st.e ι S)) =
      aux_sym_279.aux_decl_255 (matrixFinrankDef ω e κ * Matrix.fromBlocks (aux_decl_46 ω t) 0 0 (aux_decl_46 ω t))
        (aux_sym_279.aux_decl_764 (aux_sym_8134.st.e ι S) (aux_sym_8134.st.e ι S)) := by
    dsimp only [aux_sym_279.aux_decl_764, aux_sym_279.aux_decl_255]
    rw [AuxNs5324.eq_of_matrix_lem_2, ← AuxStruct26.Sub.aux_eq_lem_255, aux_eq_lem_2141,
      AuxNs5324.eq_of_matrix_lem_925, AuxNs5324.eq_of_matrix_lem_545]
  unfold auxDef_12118
  rw [hX, aux_sym_5944, matrix_eq_lem_20, AuxNs5324.eq_of_matrix_lem_233]

theorem finrank_lem_6 (S : B.M.Sub ι) : aux_sym_3844.aux_sym_6360 (auxDef_12118 aux_sym_8134 e S) =
    2 * (finrank ℚ F : ℝ) * aux_sym_3844.aux_sym_6360 S := by
  have h := aux_sym_3844.eq_of_matrix_lem_354 (aux_sym_9362 ℚ (matrixFinrankDef ω e ι)) (aux_sym_279.aux_decl_764 (aux_sym_8134.st.e ι S) (aux_sym_8134.st.e ι S))
  rw [aux_eq_lem_2141, inf_bot_eq, aux_sym_3844.aux_eq_zero_lem_1398, add_zero, aux_sym_3844.aux_eq_lem_431, aux_sym_8134.st.aux_sym_6360,
    Fintype.card_fin] at h
  rw [auxDef_12118, aux_sym_279.aux_sym_4418, ← h]
  ring

theorem aux_lem_13976 {S : B.M.Sub ι} (hS : B.AuxNs457 S) : A.AuxNs457 (auxDef_12118 aux_sym_8134 e S) :=
  aux_sym_279.of_matrix_lem_316 _ (aux_sym_279.aux_lem_33532 (aux_sym_8134.word ι S hS) (aux_sym_8134.word ι S hS))

end AuxNs5333

end aux_sym_5167.aux_sym_10058
