module
public import Proofs.CoreArithmetic.FieldCoreArithmetic198
public import Proofs.CoreArithmetic.TensorLiouvilleNs6CoreArithmeticEqPart2
public import Proofs.MatrixLinear.TensorLiouvilleNs6CoreArithmeticEq
import Proofs.MatrixLinear.MatrixLinearNs938MatrixLinearEqPart2
import Proofs.WittSubspace.WittSubspaceNs806MatrixSumLePart2

@[expose] public section

noncomputable section
open scoped ENNReal
namespace AnalyticZeroFree.Field
open PlacedTensorLiouville CoreArithmeticNs3666 ConvexMeasureNs2026

namespace TensorLiouvilleNs6
variable {𝔽 O : Type} [Field 𝔽] [CharZero 𝔽] [CommRing O] [IsDomain O] [Algebra O 𝔽] {M : ConvexMeasureNs826.{0} 𝔽}
  {P : Nat.Primes} {𝔓 : Ideal O} (B : TensorLiouvilleNs6 𝔽 O M P 𝔓)

theorem convex_measure_le_lem_4030 (𝔟 : MatrixLinearNs1896 M) (s : O) (E : ℝ) : 0 ≤ B.IsConvexMeasureLePred90 𝔟 s E :=
  Real.iInf_nonneg fun _ => ENNReal.toReal_nonneg

theorem convex_measure_le_lem_626 (𝔟 : MatrixLinearNs1896 M) (s : O) {E : ℝ} (hE : 0 ≤ E) : B.IsConvexMeasureLePred90 𝔟 s E ≤ E * 𝔟.artinGaloisDef_56 := by
  set T := B.T
  set I := B.IsPolynomialRingsExistsPred102 (𝔟.convex_measure_eq_lem_120 (algebraMap O 𝔽 s, 1))
  have hp : (algebraMap O 𝔽 s, (1 : 𝔽)) ≠ 0 := by simp [Prod.ext_iff]
  have hpure := B.prop_fld_224 (𝔟.convex_measure_eq_lem_120 (algebraMap O 𝔽 s, 1))
  have hrk : T.artinGaloisDef_56 I = 𝔟.artinGaloisDef_56 := by rw [hpure.2, MatrixLinearNs1896.convex_measure_ne_zero_lem_90 𝔟 hp]
  have h_le_hyp_860 : T.rel I (T.tensorPower E I) = ENNReal.ofReal (E * 𝔟.artinGaloisDef_56) := by
    have h := WittSubspaceNs806.witt_subspace_eq_lem_1408 (T := T) hpure.1 (bot_le : (⊥ : T.Sub Unit) ≤ I) hE
    rw [bot_sup_eq, T.convex_measure_eq_zero_lem_766 bot_le, add_zero, hrk] at h
    exact h
  have hbdd : BddBelow (Set.range fun e : ℕ => (T.rel I
      (B.polynomial_rings_le_of_nat_deg_lem (matrixDef_770 (s, 1) e) (B.IsPolynomialRingsExistsPred102 (𝔟.b e)) ⊔ T.tensorPower E I)).toReal) :=
    ⟨0, by rintro _ ⟨e, rfl⟩; exact ENNReal.toReal_nonneg⟩
  refine (ciInf_le hbdd 0).trans ?_
  have hle : T.rel I (B.polynomial_rings_le_of_nat_deg_lem (matrixDef_770 (s, 1) 0) (B.IsPolynomialRingsExistsPred102 (𝔟.b 0)) ⊔ T.tensorPower E I) ≤ T.rel I (T.tensorPower E I) :=
    MatrixLinearNs938.convex_measure_le_lem_3936 _ _ le_sup_right
  have hnn : 0 ≤ E * 𝔟.artinGaloisDef_56 := mul_nonneg hE (by rw [← hrk]; exact ENNReal.toReal_nonneg)
  calc _ ≤ (T.rel I (T.tensorPower E I)).toReal := ENNReal.toReal_mono (by rw [h_le_hyp_860]; exact ENNReal.ofReal_ne_top) hle
    _ = E * 𝔟.artinGaloisDef_56 := by rw [h_le_hyp_860, ENNReal.toReal_ofReal hnn]

theorem convex_measure_eq_zero_lem_770 (s : O) (E : ℝ) : B.IsConvexMeasureLePred90 (MatrixLinearNs1896.const (⊤ : M.Sub Unit)) s E = 0 := by
  classical
  refine le_antisymm ?_ (B.convex_measure_le_lem_4030 _ s E)
  have hbdd : BddBelow (Set.range fun e : ℕ =>
      (B.T.rel (B.IsPolynomialRingsExistsPred102 ((MatrixLinearNs1896.const (⊤ : M.Sub Unit)).convex_measure_eq_lem_120 (algebraMap O 𝔽 s, 1)))
        (B.polynomial_rings_le_of_nat_deg_lem (matrixDef_770 (s, 1) e) (B.IsPolynomialRingsExistsPred102 ((MatrixLinearNs1896.const (⊤ : M.Sub Unit)).b e)) ⊔
          B.T.tensorPower E (B.IsPolynomialRingsExistsPred102 ((MatrixLinearNs1896.const (⊤ : M.Sub Unit)).convex_measure_eq_lem_120 (algebraMap O 𝔽 s, 1))))).toReal) :=
    ⟨0, by rintro _ ⟨e, rfl⟩; exact ENNReal.toReal_nonneg⟩
  refine (ciInf_le hbdd 1).trans (le_of_eq ?_)
  rw [MatrixLinearNs1896.convex_measure_eq_lem_1444, MatrixLinearNs1896.convex_measure_eq_lem_7372]
  set t : Matrix Unit (Fin 1) O := matrixDef_770 (s, 1) 1 with ht
  set r : Matrix (Fin 1) Unit O := Matrix.of fun _ _ => 1 with hr
  have matrix_linear_mem_lem_1702 : t * r = 1 := by
    ext i j
    rw [Matrix.mul_apply]
    simp [ht, hr, matrixDef_770]
  have hmono : ∀ {X Y : B.T.Sub (Fin 1)}, X ≤ Y → B.polynomial_rings_le_of_nat_deg_lem t X ≤ B.polynomial_rings_le_of_nat_deg_lem t Y := fun h =>
    (B.iso Unit).monotone (CoreArithmeticNs170.Sub.matrix_le_lem_6 _ ((B.iso (Fin 1)).symm.monotone h))
  have hr' : B.polynomial_rings_le_of_nat_deg_lem r (B.IsPolynomialRingsExistsPred102 (⊤ : M.Sub Unit)) ≤ B.IsPolynomialRingsExistsPred102 (⊤ : M.Sub (Fin 1)) :=
    le_trans (B.convex_measure_eq_of_matrix_lem_88 r ⊤) (B.IsPolynomialRingsExistsPred102.monotone le_top)
  have hle : B.IsPolynomialRingsExistsPred102 (⊤ : M.Sub Unit) ≤ B.polynomial_rings_le_of_nat_deg_lem t (B.IsPolynomialRingsExistsPred102 (⊤ : M.Sub (Fin 1))) := by
    calc B.IsPolynomialRingsExistsPred102 (⊤ : M.Sub Unit) = B.polynomial_rings_le_of_nat_deg_lem (t * r) (B.IsPolynomialRingsExistsPred102 (⊤ : M.Sub Unit)) := by rw [matrix_linear_mem_lem_1702, B.matrix_eq_lem_38]
      _ = B.polynomial_rings_le_of_nat_deg_lem t (B.polynomial_rings_le_of_nat_deg_lem r (B.IsPolynomialRingsExistsPred102 (⊤ : M.Sub Unit))) := (B.core_arithmetic_eq_of_matrix_prime_lem_16 t r _).symm
      _ ≤ B.polynomial_rings_le_of_nat_deg_lem t (B.IsPolynomialRingsExistsPred102 (⊤ : M.Sub (Fin 1))) := hmono hr'
  rw [B.T.convex_measure_eq_zero_lem_766 (le_sup_of_le_left hle)]
  simp

theorem convex_measure_eq_zero_lem_34 (s : O) (E : ℝ) : B.IsConvexMeasureLePred90 (MatrixLinearNs1896.const (⊥ : M.Sub Unit)) s E = 0 := by
  unfold IsConvexMeasureLePred90
  simp only [MatrixLinearNs1896.convex_measure_eq_lem_1444, B.matrix_eq_lem_1346]
  simp [B.T.convex_measure_eq_zero_lem_766 bot_le]

end TensorLiouvilleNs6
end AnalyticZeroFree.Field
