import Proofs.NumberField.NumberFieldMatrixLog5

open scoped NNReal ENNReal BigOperators
noncomputable section
namespace aux_sym_5167.aux_sym_10058.AuxNs263.AuxNs3802.aux_sym_116
open aux_sym_4249 NumberField aux_sym_5167.aux_sym_10058 aux_sym_5167.aux_sym_10058.AuxNs4887

namespace AuxNs6510

variable {A : AuxStruct6} {ι κ μ : Type} [Fintype ι] [Fintype κ] [Fintype μ]

omit [Fintype ι] [Fintype μ] in
theorem aux_sym_1172 (s : Matrix μ κ ℤ) (t : Matrix κ ι ℤ) : aux_sym_9362 A.F (s * t) = aux_sym_9362 A.F s * aux_sym_9362 A.F t :=
  Matrix.map_mul (f := Int.castRingHom A.F)

theorem of_matrix_lem_255 (s : Matrix μ κ ℤ) (t : Matrix κ ι ℤ) (S : A.M.Sub ι) :
    S ⊓ AuxStruct26.Sub.aux_sym_254 (aux_sym_9362 A.F (s * t)) (⊥ : A.M.Sub μ) ⊓ AuxStruct26.Sub.aux_sym_254 (aux_sym_9362 A.F t) (⊥ : A.M.Sub κ) =
      S ⊓ AuxStruct26.Sub.aux_sym_254 (aux_sym_9362 A.F t) (⊥ : A.M.Sub κ) := by
  rw [aux_sym_1172, ← AuxStruct26.Sub.aux_eq_lem_255, inf_assoc, ← AuxStruct26.Sub.eq_of_matrix_lem_9, inf_bot_eq]

theorem of_matrix_lem_67 (s : Matrix μ κ ℤ) (t : Matrix κ ι ℤ) (S : A.M.Sub ι) :
    (S ⊓ AuxStruct26.Sub.aux_sym_254 (aux_sym_9362 A.F (s * t)) (⊥ : A.M.Sub μ)).map (aux_sym_9362 A.F t) =
      S.map (aux_sym_9362 A.F t) ⊓ AuxStruct26.Sub.aux_sym_254 (aux_sym_9362 A.F s) (⊥ : A.M.Sub μ) := by
  rw [aux_sym_1172, ← AuxStruct26.Sub.aux_eq_lem_255, AuxStruct26.Sub.eq_of_matrix_lem_378]

theorem eq_of_matrix_lem_6 (s : Matrix μ κ ℤ) (t : Matrix κ ι ℤ) (S : A.M.Sub ι) :
    S.map (aux_sym_9362 A.F (s * t)) = (S.map (aux_sym_9362 A.F t)).map (aux_sym_9362 A.F s) := by
  rw [aux_sym_1172, AuxStruct26.Sub.aux_eq_lem_195]

theorem eq_of_matrix_lem_126 {t : Matrix κ ι ℤ} {S : A.M.Sub ι} (h : A.B.auxDef_10820 t S ≠ ∞) :
    A.B.aux_sym_358 t S = (A.B.auxDef_10820 t S).toReal := by
  rw [AuxNs4244.auxDef_10820, ENNReal.tsum_toReal_eq (ENNReal.ne_top_of_tsum_ne_top h), AuxNs4244.aux_sym_358]
  refine tsum_congr fun ℓ => ?_
  rw [ENNReal.toReal_mul, ENNReal.toReal_ofReal (Real.log_natCast_nonneg _)]

theorem aux_lem_14930 {ι' κ' : Type} [Fintype ι'] [Fintype κ'] {S : A.M.Sub ι} {S' : A.M.Sub ι'}
    (hS : A.B.toAuxStruct53.AuxNs457 S) (hS' : A.B.toAuxStruct53.AuxNs457 S') (t : Matrix κ ι ℤ) (t' : Matrix κ' ι' ℤ) :
    A.B.aux_sym_358 t S + A.B.aux_sym_358 t' S' =
      (∑' ℓ : Nat.Primes, ENNReal.ofReal (Real.log ℓ) * (A.B.matrixEnnrealNnrealDef_2 ℓ t S + A.B.matrixEnnrealNnrealDef_2 ℓ t' S')).toReal := by
  have h := A.dg.summable t S hS
  have h' := A.dg.summable t' S' hS'
  rw [eq_of_matrix_lem_126 h, eq_of_matrix_lem_126 h', ← ENNReal.toReal_add h h', AuxNs4244.auxDef_10820, AuxNs4244.auxDef_10820,
    ← ENNReal.tsum_add]
  simp only [mul_add]

theorem aux_lem_18931 (mul : AuxNs6275) {S : A.M.Sub ι} (hS : A.B.toAuxStruct53.AuxNs457 S) (s : Matrix μ κ ℤ)
    (t : Matrix κ ι ℤ) :
    A.B.aux_sym_358 (s * t) S + A.B.aux_sym_358 t (S ⊓ AuxStruct26.Sub.aux_sym_254 (aux_sym_9362 A.F (s * t)) (⊥ : A.M.Sub μ)) =
      A.B.aux_sym_358 s (S.map (aux_sym_9362 A.F t)) + A.B.aux_sym_358 t S := by
  have hK : A.B.toAuxStruct53.AuxNs457 (S ⊓ AuxStruct26.Sub.aux_sym_254 (aux_sym_9362 A.F (s * t)) (⊥ : A.M.Sub μ)) :=
    AuxStruct26.AuxNs457.inf hS (AuxStruct26.AuxNs457.comap _ (AuxStruct26.AuxNs457.bot μ))
  rw [aux_lem_14930 hS hK, aux_lem_14930 (AuxStruct26.AuxNs457.map _ hS) hS]
  exact congrArg (fun f : Nat.Primes → ℝ≥0∞ => (∑' ℓ : Nat.Primes, ENNReal.ofReal (Real.log ℓ) * f ℓ).toReal)
    (funext fun ℓ => mul A ℓ s t S)

end AuxNs6510

theorem aux_lem_9382 (mul : AuxNs6275) : AuxNs6510 := by
  intro A ι κ μ _ _ _ s t S hS
  have := AuxNs6510.aux_lem_18931 mul hS s t
  simp only [aux_sym_219, AuxNs6510.of_matrix_lem_255, AuxNs6510.of_matrix_lem_67, AuxNs6510.eq_of_matrix_lem_6]
  linarith

end aux_sym_5167.aux_sym_10058.AuxNs263.AuxNs3802.aux_sym_116
