module
public import Proofs.CoreArithmetic.CorollariesMulPart2
public import Proofs.PolynomialRings.CorollariesPolynomialRingsMem

@[expose] public section
namespace Corollaries

open UpperHalfPlane

variable {σ : Type*} {N : ℕ} {S : Subring ℂ} {I : AddSubgroup ℂ} {P Q : ℍ → MvPolynomial σ ℂ}

private theorem polynomial_rings_prop_lem_1518 :
    PolynomialRingsNs242 (σ := σ) N S.toAddSubgroup fun _ => 1 := by
  simpa using mvpoly_poly_eq_lem_952 (σ := σ) (CoreArithmeticNs1940.const (N := N) (I := S.toAddSubgroup) S.one_mem)

theorem PolynomialRingsNs242.mul (hN : 0 < N) (hI : ∀ x ∈ S, ∀ y ∈ I, x * y ∈ I)
    (hP : PolynomialRingsNs242 N S.toAddSubgroup P) (hQ : PolynomialRingsNs242 N I Q) :
    PolynomialRingsNs242 N I fun τ => P τ * Q τ := by
  classical
  intro m
  change CoreArithmeticNs1940 N I fun τ => (P τ * Q τ).coeff m
  simp only [MvPolynomial.coeff_mul]
  exact CoreArithmeticNs1940.core_arithmetic_prop_lem_8 _ fun x _ =>
    CoreArithmeticNs1940.mul hN (fun a ha b hb => hI a ha b hb) (hP x.1) (hQ x.2)

theorem PolynomialRingsNs242.mul' (hN : 0 < N) (hI : ∀ x ∈ S, ∀ y ∈ I, x * y ∈ I)
    (hP : PolynomialRingsNs242 N I P) (hQ : PolynomialRingsNs242 N S.toAddSubgroup Q) :
    PolynomialRingsNs242 N I fun τ => P τ * Q τ := by
  rw [show (fun τ => P τ * Q τ) = fun τ => Q τ * P τ from funext fun τ => mul_comm _ _]
  exact hQ.mul hN hI hP


theorem PolynomialRingsNs242.pow (hN : 0 < N) (hP : PolynomialRingsNs242 N S.toAddSubgroup P) (n : ℕ) :
    PolynomialRingsNs242 N S.toAddSubgroup fun τ => P τ ^ n := by
  induction n with
  | zero => simpa using polynomial_rings_prop_lem_1518 (σ := σ) (N := N) (S := S)
  | succ n ih =>
    simp only [pow_succ]
    exact ih.mul hN (fun a ha b hb => S.mul_mem ha hb) hP

theorem PolynomialRingsNs242.eval₂ (hN : 0 < N) {ι : Type*} (Φ : MvPolynomial ι ℤ)
    {h : ι → ℍ → MvPolynomial σ ℂ} (hh : ∀ i, PolynomialRingsNs242 N S.toAddSubgroup (h i)) :
    PolynomialRingsNs242 N S.toAddSubgroup fun τ =>
      MvPolynomial.eval₂ (Int.castRingHom (MvPolynomial σ ℂ)) (fun i => h i τ) Φ := by
  induction Φ using MvPolynomial.induction_on with
  | C a =>
    have key : (fun τ => MvPolynomial.eval₂ (Int.castRingHom (MvPolynomial σ ℂ)) (fun i => h i τ)
        (MvPolynomial.C a)) = fun _ => MvPolynomial.C ((a : ℤ) : ℂ) :=
      funext fun _ => by rw [MvPolynomial.eval₂_C]; simp
    rw [key]
    exact mvpoly_poly_eq_lem_952 (CoreArithmeticNs1940.const (intCast_mem S a))
  | add p q hp hq =>
    simp only [MvPolynomial.eval₂_add]
    exact hp.add hq
  | mul_X p i hp =>
    simp only [MvPolynomial.eval₂_mul, MvPolynomial.eval₂_X]
    exact hp.mul hN (fun a ha b hb => S.mul_mem ha hb) (hh i)

end Corollaries
