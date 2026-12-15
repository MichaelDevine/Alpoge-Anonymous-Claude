import Proofs.CoreArithmetic.AllDegreesFormCoreArithmeticLePart3

open scoped ENNReal
noncomputable section
namespace Arithmetic2.AllDegreesForm
open PlacedTensorLiouville NumberField Module

variable {A : MatrixLinearNs110} {F : Type} [Field F] [NumberField F] {ω : Basis (Fin (finrank ℚ F)) ℤ (𝓞 F)}
  {B : CoreArithmeticNs2482 A F}
namespace CoreArithmeticNs788

theorem core_arithmetic_prop_of_prime_lem_76 (h : CoreArithmeticNs788 (ω := ω) B) (ℓ : Nat.Primes) (y : B.M.F) (hy : B.ConvexMeasureReductionNs2 y) :
    B.IsStable ℓ ((B.pl ℓ).nu_2 y) := by
  intro a
  set v := B.pl ℓ
  set t : Matrix Unit Unit (𝓞 F) := Matrix.of fun _ _ => a
  set P := h.pow ℓ
  have h_eq_hyp_2112 := v.prop_fld_572 y.matrix_linear_eq_lem_3254 (FilteredRingGrading.convex_measure_eq_lem_798 hy.1 _)
  change B.op ℓ t (v.val_fld_6074 y.matrix_linear_eq_lem_3254).pt.1 ≤ (v.val_fld_6074 y.matrix_linear_eq_lem_3254).pt.1
  set N := (v.val_fld_6074 y.matrix_linear_eq_lem_3254).pt.1
  have hS : ∀ S, B.op ℓ t (v.IsPolynomialRingsExistsPred102 S) ≤ v.IsPolynomialRingsExistsPred102 S := fun S => by
    rw [← B.prop_fld_2220 ℓ S]
    refine (B.matrix_fld_12 ℓ t S).trans (B.IsPolynomialRingsExistsPred102 ℓ |>.monotone ?_)
    have ht : matrixLinearDef_18 t = (algebraMap (𝓞 F) F a) • (1 : Matrix Unit Unit F) := by
      ext i j; simp [t, matrixLinearDef_18]
    rw [ht]
    exact (CoreArithmeticNs170.Sub.core_arithmetic_le_lem_4274 _ _ S).trans_eq (CoreArithmeticNs170.Sub.matrix_eq_lem S)
  have hC : ∀ S, B.op ℓ t (v.IsPolynomialRingsExistsPred102 S) ∈ v.T.C Unit := fun S => by
    rw [P.mem, h.e_op]
    exact (A.pl ℓ).T.matrix_mem_fld_2 _ _ ((P.mem _).1 (v.pure S).1)
  have hX : ∀ β : ℝ, B.op ℓ t (v.T.tensorPower (-β) (v.IsPolynomialRingsExistsPred102 (y.matrix_linear_eq_lem_3254.step β))) ≤ N := fun β => by
    rw [h.core_arithmetic_eq_of_matrix_prime_lem_8 ℓ t (-β) (v.pure _).1]
    exact ((v.T.submodule_abs_le_lem_32 (-β) (hC _) (v.pure _).1).2 (hS _)).trans (h_eq_hyp_2112.1 ⟨β, rfl⟩)
  rw [← (P.e Unit).le_iff_le, h.e_op]
  have h1 := ((P.e Unit).isLUB_image' (s := Set.range _)).2 h_eq_hyp_2112
  have h2 := (CoreArithmeticNs170.Sub.submodule_matrix_iff_lem_2 (lin_indep_eq_lem ω t)).isLUB_l_image h1
  refine h2.2 ?_
  rintro _ ⟨_, ⟨_, ⟨β, rfl⟩, rfl⟩, rfl⟩
  rw [← h.e_op, (P.e Unit).le_iff_le]
  exact hX β

end CoreArithmeticNs788

end Arithmetic2.AllDegreesForm
