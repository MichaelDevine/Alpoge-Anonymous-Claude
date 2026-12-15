import Proofs.PolynomialRings.BPolynomialRingsStruct240
import Proofs.PolynomialRings.PolynomialRingsNs736ModuleUnit
set_option autoImplicit false

namespace ProjectiveVarieties.B
open MvPolynomial
theorem polynomial_rings_eq_lem_5106 : PolynomialRingsStruct298 → IsPolynomialRingsEqPred454 → IsIdealEqPred18 := fun o go N n d K R _ _ _ _ O π I x val_iff_lem_160 ir finrankDef_12 matrix_linear_le_lem_2338 artin_galois_prop_of_ideal_lem_22 d' I' x' V V' md' matrix_linear_exists_lem_1100 h_step_hyp_61638 mvpolyPolyIdealDef_142 gt g g' => by
  obtain ⟨n', z, D, -, -, tb, du, -⟩ := gt.2
  obtain rfl : n' = n := by simpa [mvpolyPolyIdealDef_142] using tb.cardinalMk_eq_trdeg
  have f : UniformBounds.ArtinGaloisNs1316 (k := K) z D := ⟨gt.1, tb, fun a b => (congrFun (congrFun du a) b).trans Matrix.one_apply⟩
  obtain ⟨ρ, abelianHeightsDef_526, a, b⟩ := go N n' d K R O π I x val_iff_lem_160 ir finrankDef_12 matrix_linear_le_lem_2338 artin_galois_prop_of_ideal_lem_22 V z D g f
  obtain ⟨ρ', submodule_mem_lem_106, a', b'⟩ := go N n' d' K R O π I' x' val_iff_lem_160 ir md' matrix_linear_exists_lem_1100 h_step_hyp_61638 V' z D g' f
  have matrix_linear_eventually_lem_124 : ∀ J y W, ArtinGaloisNs1820 (N := N) (R := R) π J y W → ∀ c ∈ O, algebraMap K R c ∈ W := fun J y W k c m => by
    obtain ⟨-, q, -, -, -, s, -⟩ := k.2.2.2 0 W.zero_mem
    obtain ⟨l, -⟩ := not_forall.1 (show ¬ IsSaturated _ q from s)
    simpa using (k.2.2.1 (C ⟨c, m⟩) 0 l (isHomogeneous_C _ _)).1
  have h : ∀ m q, UniformBounds.ArtinGaloisNs636 D m (fun _ => 1) q → (V.valuation q ≤ V.valuation ρ ^ m ↔ V'.valuation q ≤ V'.valuation ρ' ^ m) := fun m q r =>
    ⟨fun l => (b m q r l V' (matrix_linear_eventually_lem_124 _ _ _ g')).elim fun u k => k.2.trans ((one_mul _).trans_le (pow_le_pow_left' (a' u k.1) m)),
      fun l => (b' m q r l V (matrix_linear_eventually_lem_124 _ _ _ g)).elim fun u k => k.2.trans ((one_mul _).trans_le (pow_le_pow_left' (a u k.1) m))⟩
  have matrix_linear_mem_of_mvpoly_poly_lem_134 := fun y : R => (o.matrix_linear_mem_of_mvpoly_poly_lem_134 K R gt.1 _ z D f _ ![y]).1 gt
  exact le_antisymm (PolynomialRingsNs736.le submodule_mem_lem_106 g'.1 g'.2.1 matrix_linear_mem_of_mvpoly_poly_lem_134 h) (PolynomialRingsNs736.le abelianHeightsDef_526 g.1 g.2.1 matrix_linear_mem_of_mvpoly_poly_lem_134 fun m q r => (h m q r).symm)
end ProjectiveVarieties.B
