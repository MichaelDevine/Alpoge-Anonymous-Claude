import Proofs.MatrixLinear.CoreArithmeticNs170SubmoduleAbsMem

set_option autoImplicit false
set_option maxSynthPendingDepth 3
noncomputable section
namespace PureShimura.MatrixLinearNs806.CoreArithmeticNs170
open Matrix Module PureShimura.L PureShimura.PolynomialRingsNs280

theorem core_arithmetic_eq_lem_134 (m0 : MatrixLinearNs14) (matrix_linear_mem_lem_300 : IsMatrixLinearExistsPred630) (sp : IsMvpolyPolyExistsPred266) (hx : IsMatrixLinearMemPred18) (matrixLinearDef_1292 : IsFinrankExistsPred54) (comm : IsMatrixExistsPred68) : IsMatrixLinearExistsPred430 := by
  intro D D' T T' σ α y y' y'' u v pa h m m'
  obtain ⟨U, c, c', t⟩ := (sp D).1
  have hd : ∀ a ∈ D.cen U, ∀ x ∈ D'.X, CoreArithmeticNs3214 D' x (α *ᵥ a) := fun a p x q => by
    obtain ⟨z, s, rfl⟩ := (bij_subset_lem h).2 q
    exact matrix_linear_eq_zero_lem_1210 h.2.2.1 ((c' a).1 p z s)
  obtain ⟨β, logHeightFinrankDef_2, rk, li, -, z, r⟩ := matrix_linear_prop_of_matrix_lem m0 matrix_linear_mem_lem_300 hx matrixLinearDef_1292 pa h.2.2 m m' c c' t fun a p => ⟨_, matrix_linear_eq_lem_5942 m' (hd a p)⟩
  obtain ⟨-, a', -, matrix_linear_eq_lem_2250, -⟩ := T.wf _ _ _ _ m
  obtain ⟨-, b', -, IsNormLePred22, -⟩ := T'.wf _ _ _ _ m'
  obtain ⟨β', i, -⟩ := complex_analytic_prop_lem_94 (rk.trans h.1) h.2.1
  have e : y'' = submoduleMatrixMatrixDef_2 β *ᵥ y' := sub_eq_zero.1 (matrix_linear_eq_zero_lem_210 D'.mem (mvpoly_poly_coeff_eq_lem_76 fun s x => by
    rw [show _ *ᵥ x = 0 from matrix_linear_mem_of_submodule_lem_232 (W := ⊥) (fun x _ => ?_) x matrix_linear_mem_lem_2534, zero_mulVec]
    obtain ⟨a, p, b, q, f⟩ := Submodule.mem_sup.1 (c.sup_eq_top.ge (Submodule.mem_top (x := β' *ᵥ x)))
    have g : α *ᵥ b = β *ᵥ b := core_arithmetic_eq_lem_23236 (by
      rw [← (matrix_linear_iff_lem_1148 IsNormLePred22).1 (matrix_linear_eq_lem_5942 m' (hd b q)), ← inj_eq_lem_20, mulVec_mulVec, (matrix_iff_lem_62 matrix_linear_eq_lem_2250 IsNormLePred22).1 li, ← mulVec_mulVec,
        (matrix_linear_iff_lem_1148 matrix_linear_eq_lem_2250).1 (matrix_linear_eq_lem_5942 m ((c' b).1 q)), inj_eq_lem_20])
    rw [← one_mulVec x, ← i, ← mulVec_mulVec, ← f, mulVec_add, matrix_linear_eq_lem_13676, mulVec_add, show _ *ᵥ matrix_linear_prop_of_prime_lem_26 _ = 0 from z a p, matrix_linear_eq_lem_7996,
      sub_mulVec, show _ *ᵥ matrix_linear_prop_of_prime_lem_26 _ = 0 from matrix_linear_eq_zero_lem_1210 logHeightFinrankDef_2 ((c' b).1 q y' a'), ← g, show _ *ᵥ matrix_linear_prop_of_prime_lem_26 _ = 0 from hd b q y'' b', sub_zero,
      add_zero]
    exact zero_mem _))
  obtain ⟨hb, r⟩ := r e
  have iso : D.MatrixLinearNs62 D' β := ⟨rk.trans h.1, h.2.1, hb⟩
  refine ⟨β, iso, li, e, fun M p => ?_⟩
  obtain ⟨M', p', d, k⟩ := (comm D D' β iso).2 (3 * M) (by omega)
  have d3 : 3 ∣ M' := (Dvd.intro _ rfl).trans d
  refine ⟨M', p', fun x x' q => ?_⟩
  obtain ⟨x₁, witt_subspace_eq_lem_336, core_arithmetic_exists_lem_182⟩ := r M' p' x (T.wf _ _ _ _ q.choose_spec.1).1
  obtain ⟨γ, g, _, rfl, rfl⟩ := (((m0 D T σ y y' u m).2.2.2 M' x x₁ p' d3 witt_subspace_eq_lem_336).2 x x' q).1 (WittSubspaceNs26.polynomial_rings_mem_lem_546 _ _ rfl)
  obtain ⟨γ', g', f⟩ := k γ g
  obtain ⟨w, n, s⟩ := ((m0 D' T' σ _ _ v m').2.2.2 M' _ _ p' d3 core_arithmetic_exists_lem_182).1 M ((Dvd.intro_left _ rfl).trans d)
  obtain ⟨g1, g2⟩ := ((card_abs_eq_lem_4 D' _).1 γ').1 g'
  rw [← WittSubspaceNs26.matrix_linear_eq_lem_8040, mulVec_mulVec, ← matrix_eq_lem_2850, ← f, matrix_eq_lem_2850, ← mulVec_mulVec, WittSubspaceNs26.matrix_linear_eq_lem_8040]
  refine ⟨_, ((m0 D' T' σ _ _ w n).2.2.1 γ' (((card_abs_eq_lem_4 D' 3).1 γ').2 ⟨g1, core_arithmetic_eq_lem_21510 (Dvd.intro _ rfl) g2⟩)).1, ?_⟩
  rw [← one_mul (v M)]
  exact matrix_dvd_lem_12 (core_arithmetic_eq_lem_21510 (Dvd.intro_left _ rfl) g2) s

end PureShimura.MatrixLinearNs806.CoreArithmeticNs170
