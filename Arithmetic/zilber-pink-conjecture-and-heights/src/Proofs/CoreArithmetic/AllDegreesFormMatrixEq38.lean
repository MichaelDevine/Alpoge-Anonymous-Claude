import Proofs.CoreArithmetic.AllDegreesFormCoreArithmeticLePart3
import Proofs.CoreArithmetic.AllDegreesFormCoreArithmeticLe

open scoped ENNReal
noncomputable section
namespace Arithmetic2.AllDegreesForm
open PlacedTensorLiouville NumberField Module

variable {A : MatrixLinearNs110} {F : Type} [Field F] [NumberField F] {ω : Basis (Fin (finrank ℚ F)) ℤ (𝓞 F)}
  {B : CoreArithmeticNs2482 A F}
namespace CoreArithmeticNs788

private theorem matrix_eq_lem_38 (ℓ : Nat.Primes) {ι : Type} [Fintype ι] [DecidableEq ι] (X : (B.pl ℓ).T.toCoreArithmeticNs170.Sub ι) :
    B.op ℓ (1 : Matrix ι ι (𝓞 F)) X = X := by
  have h := B.matrix_eq_fld_2 ℓ (1 : Matrix ι ι ℤ) X
  rw [CoreArithmeticNs170.Sub.matrix_eq_lem] at h
  simpa [matrixMatrixDef_262] using h

private theorem core_arithmetic_eq_of_matrix_prime_lem_16 (ℓ : Nat.Primes) {ι : Type} [Fintype ι] [DecidableEq ι] {t t' : Matrix ι ι (𝓞 F)}
    (h_ne_hyp_304 : t' * t = 1) (X : (B.pl ℓ).T.toCoreArithmeticNs170.Sub ι) : B.op ℓ t' (B.op ℓ t X) = X := by
  rw [← B.op_mul, h_ne_hyp_304, matrix_eq_lem_38]

private theorem core_arithmetic_le_of_matrix_prime_lem_2 (ℓ : Nat.Primes) {ι κ : Type} [Fintype ι] [Fintype κ] (t : Matrix κ ι (𝓞 F))
    {X Y : (B.pl ℓ).T.toCoreArithmeticNs170.Sub ι} (h : X ≤ Y) : B.op ℓ t X ≤ B.op ℓ t Y := by
  have := B.op_sup ℓ t X Y
  rw [sup_eq_right.2 h] at this
  rw [this]
  exact le_sup_left

private def matrixPrimeDef_4 (ℓ : Nat.Primes) {ι : Type} [Fintype ι] [DecidableEq ι] {t t' : Matrix ι ι (𝓞 F)}
    (h_ne_hyp_304 : t' * t = 1) : (B.pl ℓ).T.toCoreArithmeticNs170.Sub ι ≃o (B.pl ℓ).T.toCoreArithmeticNs170.Sub ι where
  toFun := B.op ℓ t
  invFun := B.op ℓ t'
  left_inv := core_arithmetic_eq_of_matrix_prime_lem_16 ℓ h_ne_hyp_304
  right_inv := core_arithmetic_eq_of_matrix_prime_lem_16 ℓ (mul_eq_one_comm.1 h_ne_hyp_304)
  map_rel_iff' := by
    intro X Y
    refine ⟨fun h => ?_, core_arithmetic_le_of_matrix_prime_lem_2 ℓ t⟩
    simpa only [Equiv.coe_fn_mk, core_arithmetic_eq_of_matrix_prime_lem_16 ℓ h_ne_hyp_304] using core_arithmetic_le_of_matrix_prime_lem_2 ℓ t' h

private theorem convex_measure_eq_of_matrix_lem_88 (ℓ : Nat.Primes) {ι : Type} [Fintype ι] [DecidableEq ι] {t t' : Matrix ι ι (𝓞 F)}
    (h_ne_hyp_304 : t' * t = 1) (S : B.M.Sub ι) : B.IsPolynomialRingsExistsPred102 ℓ (S.map (matrixLinearDef_18 t)) = B.op ℓ t (B.IsPolynomialRingsExistsPred102 ℓ S) := by
  refine le_antisymm ?_ (B.matrix_fld_12 ℓ t S)
  have hS : (S.map (matrixLinearDef_18 t)).map (matrixLinearDef_18 t') = S := by
    rw [CoreArithmeticNs170.Sub.matrix_eq_lem_46, matrixLinearDef_18, matrixLinearDef_18, ← Matrix.map_mul, h_ne_hyp_304, Matrix.map_one _ (map_zero _) (map_one _),
      CoreArithmeticNs170.Sub.matrix_eq_lem]
  calc B.IsPolynomialRingsExistsPred102 ℓ (S.map (matrixLinearDef_18 t))
      = B.op ℓ t (B.op ℓ t' (B.IsPolynomialRingsExistsPred102 ℓ (S.map (matrixLinearDef_18 t)))) :=
        (core_arithmetic_eq_of_matrix_prime_lem_16 ℓ (mul_eq_one_comm.1 h_ne_hyp_304) _).symm
    _ ≤ B.op ℓ t (B.IsPolynomialRingsExistsPred102 ℓ ((S.map (matrixLinearDef_18 t)).map (matrixLinearDef_18 t'))) := core_arithmetic_le_of_matrix_prime_lem_2 ℓ t (B.matrix_fld_12 ℓ t' _)
    _ = B.op ℓ t (B.IsPolynomialRingsExistsPred102 ℓ S) := by rw [hS]

private theorem core_arithmetic_eq_of_matrix_prime_lem_14 (h : CoreArithmeticNs788 (ω := ω) B) (ℓ : Nat.Primes) {ι : Type} [Fintype ι] [DecidableEq ι]
    {t t' : Matrix ι ι (𝓞 F)} (h_ne_hyp_304 : t' * t = 1) (X Y : (B.pl ℓ).T.toCoreArithmeticNs170.Sub ι) :
    (B.pl ℓ).T.rel (B.op ℓ t X) (B.op ℓ t Y) = (B.pl ℓ).T.rel X Y := by
  refine le_antisymm (h.core_arithmetic_le_of_matrix_prime_lem_6 ℓ t X Y) ?_
  have := h.core_arithmetic_le_of_matrix_prime_lem_6 ℓ t' (B.op ℓ t X) (B.op ℓ t Y)
  rwa [core_arithmetic_eq_of_matrix_prime_lem_16 ℓ h_ne_hyp_304, core_arithmetic_eq_of_matrix_prime_lem_16 ℓ h_ne_hyp_304] at this

private theorem mvpoly_poly_tot_deg_le_lem_2 (ℓ : Nat.Primes) {ι : Type} [Fintype ι] [DecidableEq ι] {t t' : Matrix ι ι (𝓞 F)}
    (h_ne_hyp_304 : t' * t = 1) (n : B.X ℓ) (hn : B.IsStable ℓ n) : B.op ℓ t (n.pt.1.pow ι) = n.pt.1.pow ι := by
  refine le_antisymm (B.core_arithmetic_le_of_matrix_prime_lem_4 ℓ t n hn) ?_
  calc n.pt.1.pow ι = B.op ℓ t (B.op ℓ t' (n.pt.1.pow ι)) := (core_arithmetic_eq_of_matrix_prime_lem_16 ℓ (mul_eq_one_comm.1 h_ne_hyp_304) _).symm
    _ ≤ B.op ℓ t (n.pt.1.pow ι) := core_arithmetic_le_of_matrix_prime_lem_2 ℓ t (B.core_arithmetic_le_of_matrix_prime_lem_4 ℓ t' n hn)

theorem core_arithmetic_eq_of_matrix_prime_lem_2 (h : CoreArithmeticNs788 (ω := ω) B) (ℓ : Nat.Primes) {ι : Type} [Fintype ι] [DecidableEq ι]
    (t t' : Matrix ι ι (𝓞 F)) (S : B.M.Sub ι) (n : B.X ℓ) (h_ne_hyp_304 : t' * t = 1) (hn : B.IsStable ℓ n) :
    B.primePrimeDef_26 ℓ (S.map (matrixLinearDef_18 t) : B.M.Sub ι) n = B.primePrimeDef_26 ℓ S n := by
  have hX := (B.prop_fld_224 ℓ S).1.1
  unfold CoreArithmeticNs2482.primePrimeDef_26 Closed2.convexMeasureDef_562
  rw [convex_measure_eq_of_matrix_lem_88 ℓ h_ne_hyp_304]
  congr 1
  funext φ
  unfold Closed2.IsArtinGaloisLtPred2
  rw [← h.core_arithmetic_eq_of_matrix_prime_lem_8 ℓ t (-φ) hX]
  conv_lhs => rw [← mvpoly_poly_tot_deg_le_lem_2 ℓ h_ne_hyp_304 n hn]
  have hinf := (matrixPrimeDef_4 ℓ h_ne_hyp_304).map_inf (n.pt.1.pow ι) ((B.pl ℓ).T.tensorPower (-φ) (B.IsPolynomialRingsExistsPred102 ℓ S))
  change B.op ℓ t _ = B.op ℓ t _ ⊓ B.op ℓ t _ at hinf
  rw [← hinf, core_arithmetic_eq_of_matrix_prime_lem_14 h ℓ h_ne_hyp_304, core_arithmetic_eq_of_matrix_prime_lem_14 h ℓ h_ne_hyp_304]

end CoreArithmeticNs788

end Arithmetic2.AllDegreesForm
