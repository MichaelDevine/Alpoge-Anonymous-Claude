module
public import Proofs.CoreArithmetic.FieldToF

@[expose] public section

noncomputable section
open scoped ENNReal
namespace AnalyticZeroFree.Field.CoreArithmeticNs2216
open PlacedTensorLiouville
variable {𝔽 O : Type} [Field 𝔽] [CharZero 𝔽] [CommRing O] [IsDomain O] [Algebra O 𝔽] {M : ConvexMeasureNs826.{0} 𝔽}
  {P : Nat.Primes} {𝔓 : Ideal O} {B : TensorLiouvilleNs6 𝔽 O M P 𝔓} {ι : O →+* PrimeZmodPrimeStruct P} {R : ConvexMeasureNs826.{0} (PrimeZmodPrimeStruct P)}
  (Z : CoreArithmeticNs2216 B ι R) {κ κ' : Type} [Fintype κ] [Fintype κ']

theorem core_arithmetic_eq_lem_12312 {K : Type} [CommRing K] {N : ConvexMeasureNs826.{0} K} {ρ : Type} [Fintype ρ] {A C : N.Sub ρ}
    (h : A ≤ C) (hl : ConvexMeasureNs826.matrixLinearDef_900 A = ConvexMeasureNs826.matrixLinearDef_900 C) : A = C := by
  rcases h.lt_or_eq with hlt | heq
  · exact absurd hl (ConvexMeasureNs826.tendsto_mono_exists_lem_2 hlt).ne
  · exact heq

theorem core_arithmetic_eq_lem_9696 : Z.red (⊤ : M.Sub κ) = ⊤ := by
  apply core_arithmetic_eq_lem_12312 le_top
  rw [Z.convex_measure_eq_lem_6836, ConvexMeasureNs826.card_eq_lem_38, ConvexMeasureNs826.card_eq_lem_38, B.convex_measure_eq_lem_1214, Z.val_fld_6486]

theorem matrix_le_lem_114 : Z.red (⊥ : M.Sub κ) = ⊥ := by
  symm
  apply core_arithmetic_eq_lem_12312 bot_le
  rw [Z.convex_measure_eq_lem_6836, ConvexMeasureNs826.convex_measure_eq_zero_lem_754, ConvexMeasureNs826.convex_measure_eq_zero_lem_754]

theorem witt_subspace_le_of_matrix_lem_26 (t : Matrix κ' κ O) (S : M.Sub κ') :
    Z.red (S.tensorLiouvilleDef_10 (toF t)) ≤ (Z.red S).tensorLiouvilleDef_10 (t.map ι) := by
  rw [← CoreArithmeticNs170.Sub.matrix_iff_lem_18]
  exact (Z.convex_measure_le_of_matrix_lem_34 t _).trans (Z.red.monotone (CoreArithmeticNs170.Sub.matrix_iff_lem_18.2 le_rfl))

theorem witt_subspace_eq_lem_1636 {J : Type} [Fintype J] (U : J → M.Sub Unit) :
    Z.red (ConvexMeasureNs2026.sum_eq_of_has_deriv_lem U) = ConvexMeasureNs2026.sum_eq_of_has_deriv_lem fun j => Z.red (U j) := by
  classical
  have hle : Z.red (ConvexMeasureNs2026.sum_eq_of_has_deriv_lem U) ≤ ConvexMeasureNs2026.sum_eq_of_has_deriv_lem fun j => Z.red (U j) := by
    refine le_iInf fun j => ?_
    let e : Matrix Unit J O := fun _ i => if i = j then 1 else 0
    have hF : (fun (_ : Unit) (i : J) => if i = j then (1 : 𝔽) else 0) = toF e := by
      funext a i
      show (if i = j then (1 : 𝔽) else 0) = algebraMap O 𝔽 (if i = j then 1 else 0)
      split_ifs <;> simp
    have hK : (fun (_ : Unit) (i : J) => if i = j then (1 : PrimeZmodPrimeStruct P) else 0) = e.map ι := by
      funext a i
      show (if i = j then (1 : PrimeZmodPrimeStruct P) else 0) = ι (if i = j then 1 else 0)
      split_ifs <;> simp
    have h1 : ConvexMeasureNs2026.sum_eq_of_has_deriv_lem U ≤ (U j).tensorLiouvilleDef_10 (toF e) := by
      rw [← hF]
      exact iInf_le (fun j' => (U j').tensorLiouvilleDef_10 fun (_ : Unit) (i : J) => if i = j' then (1 : 𝔽) else 0) j
    rw [hK]
    exact (Z.red.monotone h1).trans (witt_subspace_le_of_matrix_lem_26 Z e (U j))
  apply core_arithmetic_eq_lem_12312 hle
  rw [Z.convex_measure_eq_lem_6836, ConvexMeasureNs2026.sum_eq_lem_2432, ConvexMeasureNs2026.sum_eq_lem_2432]
  exact Finset.sum_congr rfl fun j _ => (Z.convex_measure_eq_lem_6836 (U j)).symm

end AnalyticZeroFree.Field.CoreArithmeticNs2216
