import Proofs.MatrixLinear.PolynomialRingsNs1072MatrixLinearEq

set_option autoImplicit false
set_option maxSynthPendingDepth 3
noncomputable section
namespace PureShimura.PolynomialRingsNs606.PolynomialRingsNs1072
open Matrix MvPolynomial PureShimura.L PureShimura.MatrixLinearNs806
variable {D : PolynomialRingsNs280} {V : MatrixLinearNs1520 D.n} {y : IsPolynomialRingsEqPred490 D.n ℝ}

theorem submodule_matrix_abs_exists_lem_2 (o : D.ArtinGaloisNs1668 V y) {N B : ℕ} (MatrixLinearNs996 : 0 < N) {v : CoreArithmeticNs1920 D.n ℤ} (b : ∀ i j, |v i j| ≤ B)
    (h : ∀ a, submoduleDef_248 (v *ᵥ a) ∈ V ∧ ∀ x ∈ V, ((N : ℚ) • submoduleDef_248 a - submoduleDef_248 (v *ᵥ a)) ⬝ᵥ matrix_linear_mem_lem_2370 D.L ℚ *ᵥ x = 0) : MatrixLinearNs1724 V B := fun a ha => by
  have e1 : (N : ℚ) • a = ∑ j, a j • (N : ℚ) • submoduleDef_248 (Pi.single j 1) :=
    ((congrArg ((N : ℚ) • ·) (pi_eq_sum_univ' a)).trans Finset.smul_sum).trans
      (Finset.sum_congr rfl fun j _ => by rw [complex_analytic_eq_zero_lem_32, smul_comm])
  have z := WittSubspaceNs26.matrix_linear_eq_zero_lem_812 o (sub_mem (V.smul_mem (N : ℚ) ha) (sum_mem fun j (_ : j ∈ Finset.univ) =>
    V.smul_mem (a j) (h (Pi.single j 1)).1)) fun x hx => by
      rw [e1, ← Finset.sum_sub_distrib, sum_dotProduct]
      exact Finset.sum_eq_zero fun j _ => by rw [← smul_sub, smul_dotProduct, (h _).2 x hx, smul_zero]
  rw [← inv_smul_smul₀ (Nat.cast_ne_zero.2 MatrixLinearNs996.ne' : (N : ℚ) ≠ 0) a, sub_eq_zero.1 z]
  exact Submodule.smul_mem _ _ (sum_mem fun j _ => Submodule.smul_mem _ _ (Submodule.subset_span ⟨(h _).1, _, rfl, fun i => by
    rw [mulVec_single_one]; exact b i j⟩))

theorem core_arithmetic_eq_lem_7248 (linear_recurrence_eq_lem_798 : artinGaloisDef_426) : ∃ c₁ c₂ : ℕ, ∀ (V : MatrixLinearNs1520 D.n) y (B : ℕ), D.ArtinGaloisNs1668 V y → MatrixLinearNs1724 V B → ∃ (m : ℕ) (a : Fin m → IsPolynomialRingsEqPred490 D.n ℤ), m ≤ D.n ∧
    (∀ l, submoduleDef_248 (a l) ∈ V ∧ (∀ i, |a l i| ≤ ((B + 3) ^ c₁ : ℕ)) ∧ ∃ G q μ, AbelianHeightsNs410 D (a l) (((B + 3) ^ c₁ + 2) ^ c₂) G q μ) ∧
    LinearIndependent ℚ (fun l => submoduleDef_248 (a l)) ∧ V ≤ Submodule.span ℚ (Set.range fun l => submoduleDef_248 (a l)) := by
  obtain ⟨c₁, h1⟩ := abs_exists_lem_410 D
  obtain ⟨c₂, h2⟩ := linear_recurrence_eq_lem_798 D
  refine ⟨c₁, c₂, fun V y B o sp => matrix_linear_eq_of_mvpoly_poly_lem (fun t => submoduleDef_248 t ∈ V ∧ (∀ i, |t i| ≤ ((B + 3) ^ c₁ : ℕ)) ∧
    ∃ G q μ, AbelianHeightsNs410 D t (((B + 3) ^ c₁ + 2) ^ c₂) G q μ) fun x hx => by_contra fun n => ?_⟩
  obtain ⟨f, f1, f2⟩ := Submodule.exists_dual_map_eq_bot_of_notMem n inferInstance
  have e : ∀ w, eval w (mvpolyPolyIdealDef_66 (0 : Unit → ℚ) (fun i _ => f fun j => if i = j then 1 else 0) (X ())) = f w := fun w => by
    rw [mvpoly_poly_tot_deg_eq_zero_lem_18, eval_X, zero_add, Finset.sum_apply]
    exact (f.pi_apply_eq_sum_univ w).symm
  obtain ⟨t, p, p1, p2, core_arithmetic_ne_zero_lem_70, matrix_linear_le_lem_512⟩ := h1 V y B 1 _ o sp ((mvpoly_poly_tot_deg_le_lem_96 _ _ _).trans (totalDegree_X _).le) ⟨x, hx, (e x).trans_ne f1⟩
  have s : ∀ i, |t i| ≤ ((B + 3) ^ c₁ : ℕ) := fun i => (matrix_linear_le_lem_512 i).trans_eq (by push_cast; ring)
  exact core_arithmetic_ne_zero_lem_70 ((e _).trans (f2.le (Submodule.mem_map_of_mem (Submodule.subset_span
    ⟨t, ⟨p2.1, s, (h2 p p1.1 t _ (p2.2 _ p2.1 (matrix_linear_eq_zero_lem_986 _))).1 s⟩, rfl⟩))))

end PureShimura.PolynomialRingsNs606.PolynomialRingsNs1072
