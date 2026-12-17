import Proofs.NumberField.NumberFieldMatrixLog5

open scoped ENNReal
noncomputable section
namespace aux_sym_5167.aux_sym_10058.AuxNs263.AuxNs3802.aux_sym_116
open aux_sym_4249 NumberField aux_sym_5167.aux_sym_10058 aux_sym_5167.aux_sym_10058.AuxNs4887 AuxStruct26 AuxStruct26.Sub

namespace AuxNs1585
variable (A : AuxStruct6) (ℓ : Nat.Primes) {ι κ : Type} [Fintype ι] [Fintype κ]

theorem ennreal_of_matrix_lem_3 (t : Matrix κ ι ℤ) (S : A.M.Sub ι)
    (aux_sym_5181 : A.B.aux_sym_2528 ℓ (S ⊓ aux_sym_254 (aux_sym_9362 A.F t) (⊥ : A.M.Sub κ)) = A.B.aux_sym_2528 ℓ S ⊓ aux_sym_254 t ⊥)
    {ϑ : ℝ} (h : 0 ≤ ϑ) :
    (A.aux_sym_68 ℓ).T.rel ((A.B.aux_sym_2528 ℓ S).map t) ((A.aux_sym_68 ℓ).T.aux_sym_9569 ϑ ((A.B.aux_sym_2528 ℓ S).map t)) =
      ENNReal.ofReal (ϑ * aux_sym_3844.aux_sym_6360 (S.map (aux_sym_9362 A.F t))) := by
  have e := AuxNs2181.ennreal_of_matrix_lem t (A.B.fld_288 ℓ S).1 (aux_sym_5181 ▸ (A.B.fld_288 ℓ _).1) h
  rw [← aux_sym_5181, (A.B.fld_288 ℓ S).2, (A.B.fld_288 ℓ _).2, aux_sym_3844.eq_of_matrix_lem_354 (aux_sym_9362 A.F t) S, mul_add,
    ENNReal.ofReal_add (mul_nonneg h (aux_sym_3844.aux_le_lem_9167 _)) (mul_nonneg h (aux_sym_3844.aux_le_lem_9167 _))] at e
  exact (ENNReal.add_left_inj ENNReal.ofReal_ne_top).1 e

end AuxNs1585

theorem aux_lem_23124 (aux_sym_2528 : AuxNs5940) : AuxNs1585 := by
  intro A ℓ ι κ _ _ q t S hq
  classical
  have e : aux_sym_9362 A.F (q • t) = (q : A.F) • aux_sym_9362 A.F t := by
    ext
    simp [aux_sym_9362]
  have hC := (A.aux_sym_68 ℓ).T.matrix_fld_28 t _ (A.B.fld_288 ℓ S).1.1
  have e' : (A.B.aux_sym_2528 ℓ S).map (q • t) = (A.aux_sym_68 ℓ).T.aux_sym_9569 (padicValInt ℓ q) ((A.B.aux_sym_2528 ℓ S).map t) := by
    rw [← A.B.aux_sym_3447 ℓ _ hC q hq, Sub.aux_eq_lem_195, Matrix.smul_mul, Matrix.one_mul]
  rw [AuxNs4244.matrixEnnrealNnrealDef_2, e, eq_of_matrix_lem_555 (Int.cast_ne_zero.2 hq).isUnit,
    (A.aux_sym_68 ℓ).T.rel_add (aux_le_lem_6595 q t _) (aux_sym_2528 A ℓ t S).2.2.2, e',
    AuxNs1585.ennreal_of_matrix_lem_3 A ℓ t S (aux_sym_2528 A ℓ t S).2.2.1 (Nat.cast_nonneg _), AuxNs4244.matrixEnnrealNnrealDef_2]

end aux_sym_5167.aux_sym_10058.AuxNs263.AuxNs3802.aux_sym_116
