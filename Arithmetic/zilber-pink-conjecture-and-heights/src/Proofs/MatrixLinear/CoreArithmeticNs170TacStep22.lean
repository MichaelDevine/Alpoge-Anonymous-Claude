import Proofs.MatrixLinear.CoreArithmeticNs170SubmoduleAbsMem

set_option autoImplicit false
set_option maxSynthPendingDepth 3
noncomputable section
namespace PureShimura.MatrixLinearNs806.CoreArithmeticNs170
open Matrix Module PureShimura.L PureShimura.PolynomialRingsNs280

theorem tac_step_22 : IsMatrixLinearEqPred296 := by
  intro val_fld_3346 m0 k abs_exists_lem_148 matrix_linear_mem_lem_300 sp hx pc matrixLinearDef_1292 matrix_linear_eq_lem_1488 rc D D' C C' σ α y y' y'' u v h m m'
  obtain ⟨U, c, c', t⟩ := (sp D).1
  obtain ⟨a, a', -, matrix_linear_eq_lem_2250, -⟩ := C.wf _ _ _ _ m
  obtain ⟨b, b', -⟩ := C'.wf _ _ _ _ m'
  have ho := fun x => matrix_linear_eq_lem_1488 D' (matrixLinearDef_1564 C') σ _ _ v x (pc D' D' C' C') m'
  obtain ⟨β, logHeightFinrankDef_2, -, li, matrix_deriv_coeff_eq_lem, z, r⟩ := matrix_linear_prop_of_matrix_lem (T := matrixLinearDef_1564 C) (T' := matrixLinearDef_1564 C') m0 matrix_linear_mem_lem_300 hx matrixLinearDef_1292 (pc D D' C C') h m m' c c' t fun x p =>
    (ho _ (matrix_linear_eq_zero_lem_1210 h.1 ((c' x).1 p y a))).imp fun _ => And.right
  obtain ⟨v', w, -⟩ := (m0 D' (matrixLinearDef_1564 C') σ _ _ v m').1
  have d := ((val_fld_3346 D U y).2 (t y a).1).2.1
  have im : ∀ (γ : CombinatoricsGraphNs978 D'.n D.n ℚ), ∀ x ∈ D.X, submoduleMatrixMatrixDef_2 γ *ᵥ x ∈ matrixLinearDef_666 (U.map γ.mulVecLin) := fun γ x p => by
    rw [submodule_mem_lem_98]; exact ⟨x, (t x p).2.1, rfl⟩
  have c1 : CombinatoricsGraphNs26 v (U.map α.mulVecLin) (U.map β.mulVecLin) := matrix_linear_prop_lem_396 w.c (by
    rintro _ ⟨x, p, rfl⟩
    rw [mulVecLin_apply, ← inj_eq_lem_20, mulVec_mulVec, (matrix_iff_lem_62 matrix_linear_eq_lem_2250 w.c).1 li, ← mulVec_mulVec]
    exact matrix_linear_eq_zero_lem_158 (fun z q => Submodule.mem_map_of_mem q) ((matrix_linear_iff_lem_410 matrix_linear_eq_lem_2250).1 matrix_deriv_coeff_eq_lem _ (matrix_linear_iff_lem_934.2 p)))
  let W := LinearMap.ker (toBilin' (matrix_linear_mem_lem_2370 D'.L ℝ) y'')
  have c2 := (abs_exists_lem_148 D' v v' w).2.1 (D'.cen (U.map α.mulVecLin)) ((W.restrictScalars ℚ).comap
      ((Algebra.linearMap ℚ ℝ).compLeft _)) fun x p => by
    have q : CoreArithmeticNs3214 D' (submoduleMatrixMatrixDef_2 α *ᵥ y) x := matrix_linear_iff_lem_1038.1 (submodule_iff_lem_144 p) _ (im α y a)
    obtain ⟨x', -, l⟩ := ho x q
    have := rc D' C' σ (submoduleMatrixMatrixDef_2 α *ᵥ y) _ v x x' m' q l
    rw [((sp D').2 _ b).2.2 _ (submodule_eq_lem_32 h.1 d) _ (im α y a) _ (submodule_iff_lem_144 p), Complex.ofReal_zero, mul_zero, map_zero] at this
    exact ⟨x', (toBilin'_apply' _ _ _).trans (Complex.ofReal_eq_zero.1 ((mul_eq_zero.1 this.symm).resolve_left
      Complex.I_ne_zero)), l⟩
  have matrix_linear_eq_lem_12938 : matrixLinearDef_666 (D'.cen (U.map β.mulVecLin)) ≤ W := submodule_iff_lem_198.2 fun x p => by
    have := (matrix_linear_iff_lem_410 w.c).1 c2 _ ((matrix_linear_iff_lem_410 w.symm.c).1 (k D' v v' w _ _ c1).2.2.2.1 _ (matrix_linear_iff_lem_934.2 p))
    rwa [w.core_arithmetic_iff_lem_206, matrix_linear_iff_lem_934] at this
  have zc : y'' - submoduleMatrixMatrixDef_2 β *ᵥ y' ∈ matrixLinearDef_666 (D'.cen (U.map β.mulVecLin)) := matrix_linear_iff_lem_1038.2 fun x p => by
    rw [matrix_eq_lem_1910, neg_eq_zero]
    exact matrix_linear_mem_of_submodule_lem_232 (W := ⊥) (by rintro _ ⟨x, p, rfl⟩; exact z x p) x p
  have e : y'' = submoduleMatrixMatrixDef_2 β *ᵥ y' := sub_eq_zero.1 (((sp D').2 _ b').2.1 _ (by
    have := matrix_linear_eq_zero_lem_986 (L := D'.L) (y'' - submoduleMatrixMatrixDef_2 β *ᵥ y')
    rwa [matrix_linear_eq_lem_7996, sub_mulVec, matrix_linear_iff_lem_1038.1 zc _ (im β y' a'), sub_zero] at this) (by
    rw [matrixLinearDef_2, sub_dotProduct, ← toBilin'_apply', matrix_linear_eq_lem_12938 zc]
    exact (sub_eq_zero.2 (((sp D').2 _ b).2.2 _ (submodule_eq_lem_32 logHeightFinrankDef_2 d) _ (im β y' a') _ zc).symm).ge))
  exact ⟨β, (r e).1, li, e⟩

end PureShimura.MatrixLinearNs806.CoreArithmeticNs170
