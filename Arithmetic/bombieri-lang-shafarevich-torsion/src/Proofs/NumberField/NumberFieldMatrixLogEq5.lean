import Proofs.NumberField.NumberFieldMatrixLog5

open scoped NNReal ENNReal BigOperators
noncomputable section
namespace aux_sym_5167.aux_sym_10058.AuxNs263.AuxNs3802.aux_sym_116
open aux_sym_4249 NumberField aux_sym_5167.aux_sym_10058 aux_sym_5167.aux_sym_10058.AuxNs4887

variable {A : AuxStruct6} {ι κ : Type} [Fintype ι] [Fintype κ]

omit [Fintype κ] in
private theorem aux_eq_lem_13923 (x : ι → A.M.W) :
    aux_sym_47 A.M.W (aux_sym_9362 A.F (aux_sym_8832 κ ι)) x = Sum.elim (0 : κ → A.M.W) x := by
  classical
  ext (k | i) <;> simp [aux_sym_9294, aux_sym_8832]

private theorem aux_lem_2449 (K : A.M.Sub ι) : K.map (aux_sym_9362 A.F (aux_sym_8832 κ ι)) = (⊥ : A.M.Sub κ).aux_sym_6126 K :=
  AuxStruct26.Sub.aux_eq_lem_16641 fun y => by
    simp only [AuxStruct26.Sub.aux_sym_206, AuxStruct26.Sub.aux_iff_lem_1132, AuxStruct26.Sub.aux_sym_334, aux_eq_lem_13923]
    constructor
    · rintro ⟨x, hx, rfl⟩
      exact ⟨rfl, hx⟩
    · rintro ⟨e, h⟩
      refine ⟨_, h, funext fun j => ?_⟩
      rcases j with k | i
      · exact (congrFun e k).symm
      · rfl

omit [Fintype ι] [Fintype κ] in
private theorem of_matrix_lem_261 (q : ℤ) (t : Matrix κ ι ℤ) : aux_sym_9362 A.F (q • t) = (q : A.F) • aux_sym_9362 A.F t := by
  ext
  simp

private theorem matrix_eq_lem_285 [DecidableEq ι] :
    Matrix.fromCols (0 : Matrix ι κ ℤ) (1 : Matrix ι ι ℤ) * aux_sym_8832 κ ι = 1 := by
  ext i j
  simp [Matrix.mul_apply, aux_sym_8832, Matrix.one_apply]

private theorem aux_eq_lem_16414 {q : ℤ} (hq : q ≠ 0) (K : A.M.Sub ι) :
    K ⊓ AuxStruct26.Sub.aux_sym_254 (aux_sym_9362 A.F (q • aux_sym_8832 κ ι)) (⊥ : A.M.Sub (κ ⊕ ι)) = ⊥ := by
  refine le_bot_iff.1 fun x hx => AuxStruct26.Sub.aux_sym_334.2 ?_
  have h := AuxStruct26.Sub.aux_sym_334.1 (AuxStruct26.Sub.iff_of_matrix_lem.1 hx.2)
  rw [of_matrix_lem_261, aux_eq_lem_12521, aux_eq_lem_13923] at h
  funext i
  simpa [Int.cast_ne_zero.2 hq] using congrFun h (.inr i)

private theorem log_eq_lem_107 (smul : AuxNs1585) (split : matrixDef_303) {q : ℤ} (hq : q ≠ 0) (K : A.M.Sub ι) :
    A.B.aux_sym_358 (q • aux_sym_8832 κ ι) K = aux_sym_3844.aux_sym_6360 K * Real.log |(q : ℝ)| := by
  classical
  have hlg : aux_sym_3844.aux_sym_6360 (K.map (aux_sym_9362 A.F (aux_sym_8832 κ ι))) = aux_sym_3844.aux_sym_6360 K := by
    rw [aux_lem_2449, aux_sym_3844.aux_eq_lem_431, aux_sym_3844.aux_eq_zero_lem_1398, zero_add]
  have term : ∀ ℓ : Nat.Primes, Real.log ℓ * (A.B.matrixEnnrealNnrealDef_2 ℓ (q • aux_sym_8832 κ ι) K).toReal =
      Real.log ℓ * padicValInt ℓ q * aux_sym_3844.aux_sym_6360 K := fun ℓ => by
    rw [smul A ℓ q _ K hq, split A ℓ _ _ K matrix_eq_lem_285, zero_add, hlg,
      ENNReal.toReal_ofReal (mul_nonneg (Nat.cast_nonneg _) (aux_sym_3844.aux_le_lem_9167 _)), mul_assoc]
  rw [AuxNs4244.aux_sym_358, funext term, ((log_lem q).mul_right (aux_sym_3844.aux_sym_6360 K)).tsum_eq, mul_comm]

theorem aux_lem_25083 (smul : AuxNs1585) (split : matrixDef_303) (zero : AuxNs5133) : logDef_71 := by
  intro A ι κ _ _ K q hK hq
  rw [aux_sym_219, aux_eq_lem_16414 hq, of_matrix_lem_261, AuxStruct26.Sub.eq_of_matrix_lem_555 (Int.cast_ne_zero.2 hq).isUnit,
    log_eq_lem_107 smul split hq, aux_lem_2449, A.dg.aux_sym_6126 _ _ (AuxStruct26.AuxNs457.bot κ) hK, (zero A).1,
    (zero A).1]
  ring

end aux_sym_5167.aux_sym_10058.AuxNs263.AuxNs3802.aux_sym_116
