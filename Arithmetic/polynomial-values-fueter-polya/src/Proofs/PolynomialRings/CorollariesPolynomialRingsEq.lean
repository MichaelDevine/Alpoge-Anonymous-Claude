module
public import Proofs.PolynomialRings.CorollariesZmodEq588Part2
public import Proofs.PolynomialRings.CorollariesMvpolyPolyNe
public import Proofs.PolynomialRings.CorollariesMatrixLinearEq

@[expose] public section
namespace Corollaries

open UpperHalfPlane
open scoped MatrixGroups

private theorem polynomial_rings_eq_of_prime_zmod_lem (hE : IsPrimeZmodExistsPred2) (k : Fin 3) (p : ℕ) [Fact p.Prime]
    {v : Fin 2 → ZMod p} (core_arithmetic_eq_lem_15176 : v ≠ 0) :
    CoreArithmeticNs1940 p (matrixZmodPrimeDef p).toAddSubgroup fun τ => zmodDef_274 k p v τ := by
  obtain ⟨β, hβ, h⟩ := hE k p v core_arithmetic_eq_lem_15176
  exact ⟨p, β, hβ, h⟩

private theorem zmod_ne_zero_of_prime_lem_8 {p l : ℕ} [Fact p.Prime] (hl : l.Prime) (combinatorics_graph_ne_zero_lem_98 : l ≠ p) :
    (l : ZMod p) ≠ 0 := by
  rw [Ne, ZMod.natCast_eq_zero_iff]
  intro h
  exact combinatorics_graph_ne_zero_lem_98 ((Nat.prime_dvd_prime_iff_eq Fact.out hl).1 h).symm

private theorem zmod_ne_zero_of_prime_lem_12 {p l : ℕ} [Fact p.Prime] (hl : l.Prime) (combinatorics_graph_ne_zero_lem_98 : l ≠ p)
    {a : Fin 2 → ZMod p} (ha : a ≠ 0) :
    ((matrixAbsDef_12 l none).map ((↑) : ℤ → ZMod p)).mulVec a ≠ 0 := by
  intro h
  apply ha
  have h0 := congrFun h 0
  have h1 := congrFun h 1
  simp [matrixAbsDef_12, Matrix.mulVec, dotProduct, Fin.sum_univ_two] at h0 h1
  have hl' := zmod_ne_zero_of_prime_lem_8 (p := p) hl combinatorics_graph_ne_zero_lem_98
  funext i
  fin_cases i
  · simpa [hl'] using h0
  · simpa using h1

private theorem mvpoly_poly_ne_zero_of_prime_lem_8 (hE : IsPrimeZmodExistsPred2) (k : Fin 3) (p l : ℕ)
    [Fact p.Prime] (hl : l.Prime) (combinatorics_graph_ne_zero_lem_98 : l ≠ p) :
    PolynomialRingsNs242 p (matrixZmodPrimeDef p).toAddSubgroup fun τ =>
      MvPolynomial.X none - ∑ a ∈ Finset.univ.filter (fun a : Fin 2 → ZMod p => a ≠ 0),
          MvPolynomial.X (some a) * MvPolynomial.C (zmodDef_274 k p
            (((matrixAbsDef_12 l none).map ((↑) : ℤ → ZMod p)).mulVec a) (mvpolyPolyAbsDef_84 l none τ)) := by
  have hp : 0 < p := (Fact.out : p.Prime).pos
  refine (mvpoly_poly_coeff_eq_lem_92 _).core_arithmetic_prop_lem_12 (PolynomialRingsNs242.core_arithmetic_prop_lem_8 _ fun a ha => ?_)
  have ha : a ≠ 0 := (Finset.mem_filter.1 ha).2
  exact PolynomialRingsNs242.mul hp (fun x hx y hy => (matrixZmodPrimeDef p).mul_mem hx hy)
    (mvpoly_poly_coeff_eq_lem_92 _) (mvpoly_poly_eq_lem_952 ((polynomial_rings_eq_of_prime_zmod_lem hE k p
      (zmod_ne_zero_of_prime_lem_12 hl combinatorics_graph_ne_zero_lem_98 ha)).core_arithmetic_dvd_lem_158 hl.pos))

private theorem mvpoly_poly_ne_zero_of_prime_lem (hE : IsPrimeZmodExistsPred2) (k : Fin 3) (p l : ℕ)
    [Fact p.Prime] (hl : l.Prime) (combinatorics_graph_ne_zero_lem_98 : l ≠ p) :
    PolynomialRingsNs242 p (matrixZmodPrimeDef p).toAddSubgroup fun τ =>
      MvPolynomial.X none ^ l - ∑ a ∈ Finset.univ.filter (fun a : Fin 2 → ZMod p => a ≠ 0),
          MvPolynomial.X (some a) ^ l * MvPolynomial.C (zmodDef_274 k p ((l : ZMod p) • a) τ) := by
  have hp : 0 < p := (Fact.out : p.Prime).pos
  refine ((mvpoly_poly_coeff_eq_lem_92 _).pow hp l).core_arithmetic_prop_lem_12 (PolynomialRingsNs242.core_arithmetic_prop_lem_8 _ fun a ha => ?_)
  have ha : a ≠ 0 := (Finset.mem_filter.1 ha).2
  exact PolynomialRingsNs242.mul hp (fun x hx y hy => (matrixZmodPrimeDef p).mul_mem hx hy)
    ((mvpoly_poly_coeff_eq_lem_92 _).pow hp l)
    (mvpoly_poly_eq_lem_952 (polynomial_rings_eq_of_prime_zmod_lem hE k p
      (smul_ne_zero (zmod_ne_zero_of_prime_lem_8 hl combinatorics_graph_ne_zero_lem_98) ha)))

private theorem polynomial_rings_eq_of_prime_lem_14 (hW : IsPrimeZmodEqPred4) (hE : IsPrimeZmodExistsPred2) (hG : IsPrimeZmodNeZeroPred2)
    (k : Fin 3) (p l : ℕ) [Fact p.Prime] (hl : l.Prime) (combinatorics_graph_ne_zero_lem_98 : l ≠ p) :
    PolynomialRingsNs242 p (polynomialRingsDef_608 (matrixZmodPrimeDef p) l) fun τ => mvpolyPolyZmodDef k p l τ := by
  have hp : 0 < p := (Fact.out : p.Prime).pos
  have hI : ∀ x ∈ matrixZmodPrimeDef p, ∀ y ∈ polynomialRingsDef_608 (matrixZmodPrimeDef p) l,
      x * y ∈ polynomialRingsDef_608 (matrixZmodPrimeDef p) l := fun x hx y hy => polynomial_rings_mem_lem_560 hx hy
  have key := ((mvpoly_poly_ne_zero_of_prime_lem_2 hE hG k p l hl combinatorics_graph_ne_zero_lem_98).mul' hp hI
    (mvpoly_poly_ne_zero_of_prime_lem hE k p l hl combinatorics_graph_ne_zero_lem_98)).add
    ((mvpoly_poly_ne_zero_of_prime_lem_8 hE k p l hl combinatorics_graph_ne_zero_lem_98).mul hp hI
      (mvpoly_poly_ne_zero_of_prime_prod_lem hW hE hG k p l hl combinatorics_graph_ne_zero_lem_98))
  convert key using 2 with τ
  simp only [mvpolyPolyZmodDef, Fintype.prod_option, zmodDef_274]
  ring

theorem polynomial_rings_prop_lem_1724 (hW : IsPrimeZmodEqPred4) (hE : IsPrimeZmodExistsPred2) (hG : IsPrimeZmodNeZeroPred2) :
    IsMvpolyPolyPrimeExistsPred6 := by
  intro k p l _ hl h_le_hyp_9492
  have combinatorics_graph_ne_zero_lem_98 : l ≠ p := by
    rintro rfl
    exact h_le_hyp_9492 (dvd_mul_left l 6)
  refine ⟨mvpoly_poly_eq_of_prime_lem_22 hW k p l hl, fun m g => ?_⟩
  have diff_det_eq_of_matrix_lem_6 : (g.1.map ((↑) : ℤ → ZMod p)).det ≠ 0 := by
    rw [show (g.1.map ((↑) : ℤ → ZMod p)).det = 1 from
      (Matrix.SpecialLinearGroup.map (Int.castRingHom (ZMod p)) g).2]
    exact one_ne_zero
  have hinj : Function.Injective
      (Option.map ((g.1.map ((↑) : ℤ → ZMod p)).mulVec ·)) :=
    Option.map_injective (Matrix.mulVec_injective_of_det_ne_zero diff_det_eq_of_matrix_lem_6)
  have h := (polynomial_rings_eq_of_prime_lem_14 hW hE hG k p l hl combinatorics_graph_ne_zero_lem_98).rename hinj m
  obtain ⟨A, β, hβ, matrix_linear_eq_lem_5150⟩ := h
  refine ⟨A, β, fun n => hβ n, ?_⟩
  simpa only [mvpoly_poly_eq_of_prime_lem_22 hW k p l hl] using matrix_linear_eq_lem_5150

end Corollaries
