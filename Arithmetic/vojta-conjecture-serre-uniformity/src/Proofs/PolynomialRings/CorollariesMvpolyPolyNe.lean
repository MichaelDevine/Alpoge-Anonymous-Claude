module
public import Proofs.MatrixLinear.CorollariesCoeffEqPrimePart2
public import Proofs.PolynomialRings.CorollariesPolynomialRings1518
public import Proofs.PolynomialRings.CorollariesPolynomialRingsEqPart3

@[expose] public section
namespace Corollaries

open UpperHalfPlane

theorem mvpoly_poly_ne_zero_of_prime_lem_2 (hE : IsPrimeZmodExistsPred2) (hG : IsPrimeZmodNeZeroPred2) (k : Fin 3)
    (p l : ℕ) [Fact p.Prime] (hl : l.Prime) (combinatorics_graph_ne_zero_lem_98 : l ≠ p) :
    PolynomialRingsNs242 p (polynomialRingsDef_608 (matrixZmodPrimeDef p) l) fun τ =>
      (MvPolynomial.X none - ∑ a ∈ Finset.univ.filter (fun a : Fin 2 → ZMod p => a ≠ 0),
          MvPolynomial.X (some a) * MvPolynomial.C (zmodDef_274 k p
            (((matrixAbsDef_12 l none).map ((↑) : ℤ → ZMod p)).mulVec a) (mvpolyPolyAbsDef_84 l none τ))) -
        (MvPolynomial.X none - ∑ a ∈ Finset.univ.filter (fun a : Fin 2 → ZMod p => a ≠ 0),
          MvPolynomial.X (some a) * MvPolynomial.C (zmodDef_274 k p a τ ^ l)) := by
  have h_lt_hyp_802 : 0 < p := (Fact.out : p.Prime).pos
  have h_zmod_ne_zero_hyp_6 : ((l : ℕ) : ZMod p) ≠ 0 := by
    rw [Ne, ZMod.natCast_eq_zero_iff]
    intro h
    exact combinatorics_graph_ne_zero_lem_98 ((Nat.prime_dvd_prime_iff_eq Fact.out hl).mp h).symm
  obtain ⟨σ, hσ⟩ := polynomial_rings_eq_of_prime_coprime_lem p l ((Nat.coprime_primes hl Fact.out).mpr combinatorics_graph_ne_zero_lem_98)
  have hσ' : σ (zmodDef_408 p) = zmodDef_408 p ^ ((l : ZMod p)).val := by
    rw [hσ, ZMod.val_natCast]
    refine pow_eq_pow_mod l ?_
    rw [zmodDef_408, ← AddChar.map_nsmul_eq_pow, nsmul_eq_mul, mul_one, ZMod.natCast_self,
      AddChar.map_zero_eq_one]
  have hmul : ∀ a : Fin 2 → ZMod p,
      ((matrixAbsDef_12 l none).map ((↑) : ℤ → ZMod p)).mulVec a = ![(l : ZMod p) * a 0, a 1] := by
    intro a
    funext i
    fin_cases i <;> simp [matrixAbsDef_12, Matrix.mulVec, dotProduct, Fin.sum_univ_two]
  have key : ∀ a ∈ Finset.univ.filter (fun a : Fin 2 → ZMod p => a ≠ 0),
      CoreArithmeticNs1940 p (polynomialRingsDef_608 (matrixZmodPrimeDef p) l) fun τ =>
        zmodDef_274 k p a τ ^ l -
          zmodDef_274 k p ![(l : ZMod p) * a 0, a 1] (mvpolyPolyAbsDef_84 l none τ) := by
    intro a ha
    have ha : a ≠ 0 := (Finset.mem_filter.mp ha).2
    have ha' : ![(l : ZMod p) * a 0, a 1] ≠ 0 := by
      intro h
      apply ha
      funext i
      have h0 := congrFun h 0
      have h1 := congrFun h 1
      simp only [Matrix.cons_val_zero, Matrix.cons_val_one, Pi.zero_apply] at h0 h1
      fin_cases i
      · exact (mul_eq_zero.mp h0).resolve_left h_zmod_ne_zero_hyp_6
      · exact h1
    obtain ⟨β, hβ, hf⟩ := hE k p a ha
    obtain ⟨β', -, hf'⟩ := hE k p _ ha'
    have hββ' : (fun n => σ (β n)) = β' :=
      funext (hG k p a (l : ZMod p) σ β β' ha h_zmod_ne_zero_hyp_6 hσ' hf hf')
    exact CoreArithmeticNs1940.matrix_linear_eq_of_prime_lem_10 p l hl hσ hβ hf (hββ' ▸ hf')
  have H : PolynomialRingsNs242 p (polynomialRingsDef_608 (matrixZmodPrimeDef p) l) fun τ =>
      ∑ a ∈ Finset.univ.filter (fun a : Fin 2 → ZMod p => a ≠ 0),
        MvPolynomial.X (some a) * MvPolynomial.C (zmodDef_274 k p a τ ^ l -
          zmodDef_274 k p ![(l : ZMod p) * a 0, a 1] (mvpolyPolyAbsDef_84 l none τ)) :=
    PolynomialRingsNs242.core_arithmetic_prop_lem_8 _ fun a ha => PolynomialRingsNs242.mul h_lt_hyp_802
      (fun _ hx _ hy => polynomial_rings_mem_lem_560 hx hy) (mvpoly_poly_coeff_eq_lem_92 _)
      (mvpoly_poly_eq_lem_952 (key a ha))
  convert H using 1
  funext τ
  simp only [hmul, map_sub, mul_sub, Finset.sum_sub_distrib]
  ring

end Corollaries
