import Proofs.CoreArithmetic.DCoreArithmeticStruct316
import Proofs.CoreArithmetic.MatrixLinearNs368CoreArithmeticEq
set_option autoImplicit false

namespace ProjectiveVarieties.D
open MvPolynomial SmoothHypersurfaces.ArtinGaloisNs412 Matrix
attribute [local irreducible] IsMatrixSumEqPred matrixSumMatrixDef_20 sumDef_518

theorem polynomial_rings_eq_lem_6756 : CoreArithmeticStruct316 → IsMatrixValExistsPred → IsValExistsPred76 := by
  intro o core_arithmetic_eq_lem_17954 s N n d a b K Ω _ _ _ _ _ T F F' g O σ e a0 f f' eg hT I abs_ne_zero_lem_124 ord
  have := IsAlgClosure.isAlgClosed (R := K) (K := Ω)
  have := MatrixLinearNs368.core_arithmetic_eq_lem_154 O
  have up : ∀ G : PolynomialRingsNs1434 s N K, IsArtinGaloisExistsPred546 n d a b T G → ∃ (u : Kˣ) (p : GL (Fin N) Ω), witt_subspace_eq_lem_6 σ p = p ∧ IsSuppSubsetPred d (C (algebraMap K Ω u) * matrixSumMatrixDef_20 p.val (map (algebraMap K Ω) G)) ∧
      IsMatrixLinearEqPred534 n d a b O (C (algebraMap K Ω u) * matrixSumMatrixDef_20 p.val (map (algebraMap K Ω) G)) := fun G k => by
    obtain ⟨u, γ, q⟩ := k.2 (O.comap (algebraMap K Ω)) hT
    have m := (((o.val_fld_1050 s N n d a b K _).1 (((o.val_fld_1050 s N n d a b K G).1 k.1).1 γ).1).2.1 u).1.matrix_linear_eq_zero_lem_420
    have e1 : map (algebraMap K Ω) (C (u : K) * matrixSumMatrixDef_20 γ.val G) = C (algebraMap K Ω u) * matrixSumMatrixDef_20 (GeneralLinearGroup.map (algebraMap K Ω) γ).val (map (algebraMap K Ω) G) := by
      rw [map_mul, map_C, ((o.matrixSumMatrixDef_20 s N K G).2.2.2.2.2.1 Ω (algebraMap K Ω)).1]
      rfl
    refine ⟨u, GeneralLinearGroup.map (algebraMap K Ω) γ, Units.ext (Matrix.ext fun i j => σ.commutes _), ?_⟩
    rw [← e1]
    exact ⟨((o.matrixSumMatrixDef_20 s N K _).2.2.2.2.2.1 Ω (algebraMap K Ω)).2.2.2.2 d m, ((o.val_fld_288 s N n d a b K _ _ m).2.2 q).2.2 Ω O rfl⟩
  obtain ⟨u, p, sp, m, q⟩ := up F f
  obtain ⟨u', p', h_exists_hyp_290, m', q'⟩ := up F' f'
  have CoreArithmeticNs646 : 0 < (s + 1) * d := Nat.mul_pos s.succ_pos f.1.pos
  obtain ⟨l, discrLogAbsDef_6⟩ := IsAlgClosed.exists_pow_nat_eq (algebraMap K Ω (u' / u)) CoreArithmeticNs646
  have convexMeasureDef_642 : l ≠ 0 := ne_zero_pow CoreArithmeticNs646.ne' (discrLogAbsDef_6.trans_ne ((_root_.map_ne_zero _).2 (div_ne_zero u'.ne_zero u.ne_zero)))
  obtain ⟨h, h1, h2⟩ := MatrixLinearNs368.matrix_linear_le_lem_2338 (p⁻¹ * g * p') convexMeasureDef_642
  refine MatrixLinearNs368.matrix_linear_prop_of_matrix_lem (fun A c => core_arithmetic_eq_lem_17954 N e Ω O A c abs_ne_zero_lem_124) I convexMeasureDef_642 CoreArithmeticNs646.ne' discrLogAbsDef_6 sp h_exists_hyp_290 h1 h2 ((o.val_fld_2512 s N n d a b Ω O _ 1 h a0 f.1.pos m q ?_).2 rfl) ord
  rw [Units.val_one, map_one, one_mul, h1, ((o.matrixSumMatrixDef_20 s N Ω _).2.2.2.1 d m).2.1, (o.matrixSumMatrixDef_20 s N Ω _).2.2.1, (o.matrixSumMatrixDef_20 s N Ω _).2.1, ← Units.val_mul, mul_assoc p⁻¹, mul_inv_cancel_left,
    Units.val_mul, ← (o.matrixSumMatrixDef_20 s N Ω _).2.1, ← eg, ← mul_assoc, ← map_mul, discrLogAbsDef_6, ← map_mul, div_mul_cancel₀ _ u.ne_zero]
  exact ((o.val_fld_288 s N n d a b Ω O _ m').2.2 q').1

end ProjectiveVarieties.D
