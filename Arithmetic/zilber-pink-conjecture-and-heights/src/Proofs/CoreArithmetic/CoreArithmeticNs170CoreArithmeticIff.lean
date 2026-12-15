import Proofs.PolynomialRings.CoreArithmeticNs170MatrixLinearEq
import Proofs.MatrixLinear.PureShimuraCoreArithmeticEq

set_option autoImplicit false
set_option maxSynthPendingDepth 3
noncomputable section
namespace PureShimura.MatrixLinearNs806.CoreArithmeticNs170
open Matrix Module PureShimura.L PureShimura.PolynomialRingsNs280
variable {D D' E : PolynomialRingsNs280} {e : Fin D.n ⊕ Fin D'.n ≃ Fin E.n} {α : CombinatoricsGraphNs978 D'.n D.n ℚ} {U : MatrixLinearNs1520 D.n}

theorem core_arithmetic_iff_lem_832 {G : MatrixLinearNs1520 E.n} (g : PolynomialRingsNs712 e U α G) {x : IsPolynomialRingsEqPred490 D.n MatrixLinearNs2008} {x' : IsPolynomialRingsEqPred490 D'.n MatrixLinearNs2008} :
    card_abs_prod_le_lem e x x' ∈ matrixLinearDef_1608 G ↔ x ∈ matrixLinearDef_1608 U ∧ x' = injDef_100 α *ᵥ x := by
  have k : ∀ φ : MatrixLinearNs2008 →ₗ[ℚ] ℚ, φ ∘ card_abs_prod_le_lem e x x' ∈ G ↔ φ ∘ x ∈ U ∧ φ ∘ x' = φ ∘ (injDef_100 α *ᵥ x) := fun φ => by
    rw [matrix_linear_eq_lem_12088, g, sum_eq_lem_1640]
    exact ⟨fun ⟨_, a, b⟩ => by rw [(schemes_curves_eq_of_inj_lem_14.1 b).1, (schemes_curves_eq_of_inj_lem_14.1 b).2]; exact ⟨a, rfl⟩, fun ⟨a, b⟩ => ⟨_, a, by rw [b]⟩⟩
  exact ⟨fun h => ⟨fun φ => ((k φ).1 (h φ)).1, sum_exists_lem_6 fun φ => ((k φ).1 (h φ)).2⟩, fun h φ => (k φ).2 ⟨h.1 φ, by rw [h.2]⟩⟩

theorem matrix_linear_prop_lem_2 (m0 : MatrixLinearNs14) (matrix_linear_le_lem_368 : IsMatrixLinearEqPred1664) (hx : IsMatrixLinearMemPred18) (complex_analytic_eq_lem_166 : IsMatrixLinearExistsPred392) : IsFinrankExistsPred54 := by
  rintro D D' T T' σ U α y y' u y₁ h_step_hyp_13088 v ⟨E, e, P, h, i, co⟩ r m m'
  obtain ⟨g1, g2, coreArithmeticDef_2204⟩ := complex_analytic_eq_lem_166 D D' E e h
  obtain ⟨G, g⟩ := g1 U α
  obtain ⟨u', w, -⟩ := (m0 D T σ y y' u m).1
  obtain ⟨v', w', -⟩ := (m0 D' T' σ y₁ h_step_hyp_13088 v m').1
  have mp := (i σ _ _ fun N => matrixLinearDef_486 e (u N) (v N)).2 ⟨y, y', u, y₁, h_step_hyp_13088, v, m, m', rfl, rfl, fun _ _ => artin_galois_eq_lem_6518⟩
  obtain ⟨G', t, c, f, -, k⟩ := matrix_linear_le_lem_368 E P σ _ _ _ G co mp (((coreArithmeticDef_2204 U α G g).2.2 y y₁).2 r)
  rw [matrix_linear_iff_lem_410 (P.wf _ _ _ _ mp).2.2.2.1, polynomial_rings_eq_lem_3518] at c
  have c' := (abs_le_of_sum_lem (g' := matrixLinearDef_486 e (artinGaloisDef_8 u') (artinGaloisDef_8 v')) (by rw [core_arithmetic_eq_of_matrix_lem_746, w.i, w'.i, matrix_eq_lem_1240]) c f.le).1
  obtain ⟨U', β, g'⟩ := g2 G' fun x a => by
    have := c' _ (matrix_linear_iff_lem_934.2 a)
    rw [show matrix_linear_prop_lem_860 (card_abs_prod_le_lem e 0 x) = card_abs_prod_le_lem e (matrix_linear_prop_lem_860 0) (matrix_linear_prop_lem_860 x) from matrix_linear_eq_lem_12088 (algebraMap ℚ MatrixLinearNs2008), abs_eq_lem_874, map_zero, mulVec_zero, core_arithmetic_iff_lem_832 g,
      mulVec_zero] at this
    exact core_arithmetic_eq_lem_23236 (by rw [← w'.core_arithmetic_iff_lem_206 (matrix_linear_prop_lem_860 x), this.2, mulVec_zero, map_zero])
  have s : ∀ z ∈ matrixLinearDef_1608 U, artinGaloisDef_8 u *ᵥ z ∈ matrixLinearDef_1608 U' ∧ artinGaloisDef_8 v *ᵥ injDef_100 α *ᵥ z = injDef_100 β *ᵥ artinGaloisDef_8 u *ᵥ z := fun z a => by
    rw [← core_arithmetic_iff_lem_832 g', ← abs_eq_lem_874]; exact c _ ((core_arithmetic_iff_lem_832 g).2 ⟨a, rfl⟩)
  refine ⟨U', β, ((coreArithmeticDef_2204 U' β G' g').2.2 _ _).1 t, (matrix_linear_iff_lem_410 w.c).2 fun z a => (s z a).1,
    (coreArithmeticDef_2204 U' β G' g').1.symm.trans (f.trans (coreArithmeticDef_2204 U α G g).1), (matrix_linear_iff_lem_916 w.c w'.c).2 fun z a => (s z a).2, fun N p x a => ?_⟩
  obtain ⟨z₀, b₀, w₁, n, q₀⟩ := k (card_abs_prod_le_lem e x (y₁ + submoduleMatrixMatrixDef_2 α *ᵥ (x - y))) ⟨(h.2.1 _ _).2 ⟨a.1, hx D D' U α y y₁ r x a⟩, by
    rw [convex_measure_ne_of_zmod_lem_2, add_sub_cancel_left]; exact ((coreArithmeticDef_2204 U α G g).2.1 _ _).2 ⟨a.2, rfl⟩⟩
  obtain ⟨γ, l, o, q⟩ := q₀ N p
  obtain ⟨z, b, rfl⟩ := o.symm.subset b₀
  obtain ⟨x', x₁, rfl⟩ := abs_exists_lem_418 e z
  have n' := ((m0 E P σ _ _ _ n).2.2.1 _ (inv_mem l)).1
  have q' := matrix_dvd_lem_12 (artin_galois_eq_lem_6518 (A := γ⁻¹.1)) q
  rw [← mul_assoc, γ.inv_mul, one_mul] at q'
  rw [← WittSubspaceNs26.core_arithmetic_eq_lem_24950, inv_mul_cancel, WittSubspaceNs26.core_arithmetic_eq_lem_248] at n'
  have b' := b.2
  rw [convex_measure_ne_of_zmod_lem_2, (coreArithmeticDef_2204 U' β G' g').2.1] at b'
  refine ⟨x', ⟨((h.2.1 _ _).1 b.1).1, b'.1⟩, ?_⟩
  rw [← b'.2, add_sub_cancel]
  exact polynomial_rings_prop_lem_390 (w := fun N => matrixLinearDef_486 e (u N) (v N)) i p artin_galois_eq_lem_6518 ⟨_, n', q'⟩

end PureShimura.MatrixLinearNs806.CoreArithmeticNs170
