module
public import Proofs.CoreArithmetic.CorollariesCoreArithmeticLePart45

@[expose] public section
namespace Corollaries

open UpperHalfPlane

variable {σ : Type*} {N : ℕ} {S : Subring ℂ} {I : AddSubgroup ℂ} {P Q : ℍ → MvPolynomial σ ℂ}

theorem polynomial_rings_mem_lem_560 {l : ℕ} {x y : ℂ} (hx : x ∈ S) (hy : y ∈ polynomialRingsDef_608 S l) :
    x * y ∈ polynomialRingsDef_608 S l := by
  obtain ⟨c, hc, rfl⟩ := hy
  exact ⟨x * c, S.mul_mem hx hc, by ring⟩

theorem PolynomialRingsNs242.add (hP : PolynomialRingsNs242 N I P) (hQ : PolynomialRingsNs242 N I Q) :
    PolynomialRingsNs242 N I fun τ => P τ + Q τ := by
  intro m
  have key : ∀ τ, (P τ + Q τ).coeff m = (P τ).coeff m + (Q τ).coeff m := fun τ => by simp
  simpa only [key] using (hP m).add (hQ m)

theorem PolynomialRingsNs242.core_arithmetic_prop_lem_12 (hP : PolynomialRingsNs242 N I P) (hQ : PolynomialRingsNs242 N I Q) :
    PolynomialRingsNs242 N I fun τ => P τ - Q τ := by
  intro m
  simpa only [MvPolynomial.coeff_sub] using (hP m).core_arithmetic_prop_lem_12 (hQ m)

theorem PolynomialRingsNs242.core_arithmetic_prop_lem_8 {ι : Type*} (s : Finset ι) {P : ι → ℍ → MvPolynomial σ ℂ}
    (h : ∀ i ∈ s, PolynomialRingsNs242 N I (P i)) : PolynomialRingsNs242 N I fun τ => ∑ i ∈ s, P i τ := by
  intro m
  simpa only [MvPolynomial.coeff_sum] using CoreArithmeticNs1940.core_arithmetic_prop_lem_8 s fun i hi => h i hi m

theorem mvpoly_poly_coeff_eq_lem_92 (i : σ) : PolynomialRingsNs242 N S.toAddSubgroup fun _ => MvPolynomial.X i := by
  intro m
  classical
  simp only [MvPolynomial.coeff_X]
  split_ifs
  · exact CoreArithmeticNs1940.const S.one_mem
  · exact CoreArithmeticNs1940.const S.zero_mem

theorem mvpoly_poly_eq_lem_952 {f : ℍ → ℂ} (hf : CoreArithmeticNs1940 N I f) :
    PolynomialRingsNs242 N I fun τ => (MvPolynomial.C (f τ) : MvPolynomial σ ℂ) := by
  intro m
  classical
  simp only [MvPolynomial.coeff_C]
  split_ifs
  · exact hf
  · exact CoreArithmeticNs1940.const I.zero_mem

theorem PolynomialRingsNs242.mvpoly_poly_eq_lem_1114 (l : ℕ) (hP : PolynomialRingsNs242 N S.toAddSubgroup P) :
    PolynomialRingsNs242 N (polynomialRingsDef_608 S l) fun τ => (l : MvPolynomial σ ℂ) * P τ := by
  intro m
  obtain ⟨A, β, hβ, h_finrank_le_hyp_74, hsum⟩ := hP m
  have key : ∀ τ, ((l : MvPolynomial σ ℂ) * P τ).coeff m = l * (P τ).coeff m := fun τ => by
    rw [← map_natCast (MvPolynomial.C (σ := σ) (R := ℂ)) l, MvPolynomial.coeff_C_mul]
  refine ⟨A, fun n => l * β n, fun n => ⟨β n, hβ n, rfl⟩, ?_, fun τ => ?_⟩
  · simp only [key]
    exact mdifferentiable_const.mul h_finrank_le_hyp_74
  · simp only [key]
    convert (hsum τ).mul_left (l : ℂ) using 1
    · ext n; ring
    · ring

theorem PolynomialRingsNs242.rename {σ' : Type*} {e : σ → σ'} (he : Function.Injective e)
    (hP : PolynomialRingsNs242 N I P) :
    PolynomialRingsNs242 N I fun τ => MvPolynomial.rename e (P τ) := by
  intro m
  by_cases hm : ∃ u, Finsupp.mapDomain e u = m
  · obtain ⟨u, rfl⟩ := hm
    simpa only [MvPolynomial.coeff_rename_mapDomain e he] using hP u
  · push Not at hm
    have h0 : ∀ τ, (MvPolynomial.rename e (P τ)).coeff m = 0 := fun τ =>
      MvPolynomial.coeff_rename_eq_zero e (P τ) m fun u hu => absurd hu (hm u)
    simp only [h0]
    exact CoreArithmeticNs1940.const I.zero_mem

end Corollaries
