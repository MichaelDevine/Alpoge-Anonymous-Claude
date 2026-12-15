import Proofs.PolynomialRings.UMatrixLinearMvpoly
import Proofs.PolynomialRings.PolynomialRingsNsNorm
import Proofs.CombinatoricsGraph.PolynomialRingsNsDerivDvd
set_option autoImplicit false
set_option maxSynthPendingDepth 3
noncomputable section
namespace ArtinGaloisNs2890.PolynomialRingsNs1370.U
open MvPolynomial Matrix
open Filter hiding map map_map map_id map_one map_mul map_add map_zero map_injective map_neg map_inv map_div map_smul
open PolynomialRingsNs (ArtinGaloisStruct462 MatrixLinearNs2040 PolynomialRingsNs232)
open ArtinGaloisNs2890.ArtinGaloisNs2840 (ArtinGaloisNs846 ArtinGaloisNs1262 PolynomialRingsNs1702)
open scoped Classical
open PolynomialRingsNs (deg_ne_lem Place)
abbrev Φ : Type := RatFunc ArtinGaloisStruct462
instance : PolynomialRingsNs.MatrixLinearNs232 ArtinGaloisStruct462 Φ := PolynomialRingsNs.finrank_sum_iff_lem RatFunc.transcendental_X RatFunc.adjoin_X
def coeff_abs_eq_zero_lem : Fin 2 → Φ := ![RatFunc.X, 1]
theorem polynomial_rings_ne_zero_lem_78 : coeff_abs_eq_zero_lem ≠ 0 := fun h => one_ne_zero (congrFun h 1)
theorem poly_eq_zero_lem_34 {G : MatrixLinearNs2040 ArtinGaloisStruct462 1} {d : ℕ} (h : G.IsHomogeneous d) (z : aeval coeff_abs_eq_zero_lem G = 0) : G = 0 := by
  rw [← Polynomial.homogenize_eq_of_isHomogeneous h rfl, transcendental_iff.1 RatFunc.transcendental_X _
    ((comp_aeval_apply _ (Polynomial.aeval RatFunc.X) G).trans ((congrArg (aeval · G) (funext fun i => by
      fin_cases i <;> simp [coeff_abs_eq_zero_lem])).trans z)), Polynomial.homogenize_zero]
theorem polynomial_rings_eq_lem_1240 {ι : Type} [Fintype ι] {G : ι → MatrixLinearNs2040 ArtinGaloisStruct462 1} {m : ℕ} (h : ∀ i, (G i).IsHomogeneous m)
    (z : ∀ t, (∀ i, eval t (G i) = 0) → t = 0) : PolynomialRingsNs.ht ArtinGaloisStruct462 (fun i => aeval coeff_abs_eq_zero_lem (G i)) = m * PolynomialRingsNs.ht ArtinGaloisStruct462 coeff_abs_eq_zero_lem := by
  have : ∀ v : Place ArtinGaloisStruct462 Φ, v.artinGaloisDef_1198 (fun i => aeval coeff_abs_eq_zero_lem (G i)) = m * v.artinGaloisDef_1198 coeff_abs_eq_zero_lem := fun v => by
    obtain ⟨x, hx⟩ := v.polynomial_rings_exists_lem_780 polynomial_rings_ne_zero_lem_78
    obtain ⟨i, hi⟩ := not_forall.1 fun h => hx.1 (z x h)
    exact Place.polynomial_rings_eq_lem_3142 (i := i) (fun j => ((Place.polynomial_rings_iff_lem_258 (h j)).1 (v.polynomial_rings_le_of_mvpoly_poly_lem_182 coeff_abs_eq_zero_lem _)).mono (add_zero _).ge)
      fun k => hi ((hx.polynomial_rings_iff_lem_258 (h i)).1 ((Place.polynomial_rings_iff_lem_258 (h i)).2 k))
  simp only [PolynomialRingsNs.ht, this, ← mul_neg]
  exact ((AddMonoidHom.mulLeft (m : ℤ)).map_finsum (PolynomialRingsNs.supp_sum_ne_zero_lem coeff_abs_eq_zero_lem)).symm
theorem polynomial_rings_eq_zero_lem_356 (c : ArtinGaloisStruct462) : deg_ne_lem ArtinGaloisStruct462 (algebraMap ArtinGaloisStruct462 Φ c) = 0 := by
  simpa [-RatFunc.algebraMap_eq_C] using (PolynomialRingsNs.artin_galois_eq_of_sum_lem_4 (k := ArtinGaloisStruct462) (algebraMap ArtinGaloisStruct462 Φ c)).symm
theorem polynomial_rings_eq_zero_lem_230 : deg_ne_lem ArtinGaloisStruct462 (1 : Φ) = 0 := map_one (algebraMap ArtinGaloisStruct462 Φ) ▸ polynomial_rings_eq_zero_lem_356 1
theorem polynomial_rings_eq_lem_598 (u : Φ) : deg_ne_lem ArtinGaloisStruct462 u⁻¹ = deg_ne_lem ArtinGaloisStruct462 u := by
  have := PolynomialRingsNs.artin_galois_eq_of_sum_lem_4 (k := ArtinGaloisStruct462) u⁻¹
  simp only [Place.artin_galois_eq_lem_9850, PolynomialRingsNs.artin_galois_le_of_sum_lem_14] at this
  exact_mod_cast this.symm
theorem polynomial_rings_eq_lem_2624 (u : Φ) : PolynomialRingsNs.ht ArtinGaloisStruct462 ![u, 1] = deg_ne_lem ArtinGaloisStruct462 u :=
  le_antisymm (by simpa [polynomial_rings_eq_zero_lem_230] using PolynomialRingsNs.sum_le_lem_412 (k := ArtinGaloisStruct462) ![u, 1] (j := 1) one_ne_zero)
    (by simpa using PolynomialRingsNs.artin_galois_le_lem_2252 (k := ArtinGaloisStruct462) ![u, 1] 0 1)
theorem polynomial_rings_le_lem_814 : 0 < PolynomialRingsNs.ht ArtinGaloisStruct462 coeff_abs_eq_zero_lem := (Nat.cast_pos.2 (PolynomialRingsNs.matrix_linear_lt_lem_2 RatFunc.transcendental_X)).trans_eq (polynomial_rings_eq_lem_2624 _).symm
theorem polynomial_rings_le_lem_24 (u w : Φ) : PolynomialRingsNs.ht ArtinGaloisStruct462 ![1, u, w] ≤ deg_ne_lem ArtinGaloisStruct462 u + deg_ne_lem ArtinGaloisStruct462 w := by
  simpa [polynomial_rings_eq_zero_lem_230, Fin.sum_univ_succ] using PolynomialRingsNs.sum_le_lem_412 (k := ArtinGaloisStruct462) ![1, u, w] (j := 0) one_ne_zero
theorem witt_subspace_le_lem_1044 (u w : Φ) : deg_ne_lem ArtinGaloisStruct462 (u + w) ≤ deg_ne_lem ArtinGaloisStruct462 u + deg_ne_lem ArtinGaloisStruct462 w := by
  exact_mod_cast (PolynomialRingsNs.artin_galois_le_lem_164 (k := ArtinGaloisStruct462) (y := ![1, u, w]) (u := u + w) (j := 0) fun h => ⟨one_ne_zero, fun v _ => by
    simpa using (v.artin_galois_iff_lem_16 h).1 ((v.artin_galois_eq_lem_4280 ![1, u, w] 1).add (v.artin_galois_eq_lem_4280 ![1, u, w] 2))⟩).trans (polynomial_rings_le_lem_24 u w)
theorem matrix_linear_eq_of_lin_indep_matrix_lem_8 (u w : Φ) : deg_ne_lem ArtinGaloisStruct462 (u * w) ≤ deg_ne_lem ArtinGaloisStruct462 u + deg_ne_lem ArtinGaloisStruct462 w := by
  have := (PolynomialRingsNs.artin_galois_le_lem_2252 (k := ArtinGaloisStruct462) ![1, u, w⁻¹] 1 2).trans (polynomial_rings_le_lem_24 u w⁻¹)
  rw [polynomial_rings_eq_lem_598, show ![1, u, w⁻¹] 1 / ![1, u, w⁻¹] 2 = u * w from div_inv_eq_mul u w] at this
  exact_mod_cast this

end ArtinGaloisNs2890.PolynomialRingsNs1370.U
