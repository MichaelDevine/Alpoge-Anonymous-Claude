import Proofs.WittSubspace.WittSubspaceNs908InfPlaceFinrank

open scoped BigOperators
noncomputable section
namespace Arithmetic2.AllDegreesForm.WittSubspaceNs908
open PlacedTensorLiouville PlacedTensorLiouville.MatrixLinearNs1650.WittSubspaceNs1048 MvPolynomial NumberField
open Arithmetic2.E.WittSubspaceNs908 (PolynomialRingsStruct44 PolynomialRingsStruct392 coreArithmeticDef_1746 polynomialRingsDef_220 polynomialRingsDef_772 polynomialRingsDef_600 ackermannBound polynomialRingsDef_150 polynomialRingsDef_1130 absDef_50 mvpolyPolyDef_390 polynomialRingsDef_592 IsMvpolyPolyLtPred4 mvpolyPolyLogDef_4)

namespace PolynomialRingsHomNs

section Hom
variable {ι : Type} {s : ℕ}

theorem polynomial_rings_eq_lem_4224 {R A : Type} [CommSemiring R] [CommSemiring A] [Algebra R A] (x : ι → A) (T : A)
    (w : ι → ℕ) (a : ι →₀ ℕ) (c : R) :
    aeval (fun i => x i * T ^ w i) (monomial a c) = aeval x (monomial a c) * T ^ Finsupp.weight w a := by
  rw [aeval_monomial, aeval_monomial, Finsupp.prod, Finsupp.prod, Finsupp.weight_apply, Finsupp.sum]
  simp only [mul_pow, Finset.prod_mul_distrib, ← pow_mul, smul_eq_mul]
  rw [Finset.prod_pow_eq_pow_sum]
  have hs : ∑ i ∈ a.support, w i * a i = ∑ i ∈ a.support, a i * w i :=
    Finset.sum_congr rfl fun i _ => mul_comm _ _
  rw [hs]
  ring

theorem polynomial_rings_prop_of_mvpoly_poly_lem_178 {R : Type} [CommSemiring R] (w : ι → ℕ) (E : ℕ) (U : MvPolynomial ι R) :
    mvpolyPolySuppDef_24 (s := s) w E U = ∑ a ∈ U.support,
      rename Sum.inl (monomial a (U.coeff a)) * X (coreArithmeticDef_1746 : PolynomialRingsStruct44 ι Unit s) ^ (E - Finsupp.weight w a) := by
  unfold mvpolyPolySuppDef_24
  refine Finset.sum_congr rfl fun a _ => ?_
  rw [rename_monomial, X_pow_eq_monomial, monomial_mul_monomial, mul_one]

theorem polynomial_rings_prop_of_mvpoly_poly_lem_32 {R A : Type} [CommSemiring R] [CommSemiring A] [Algebra R A] (w : ι → ℕ) (E : ℕ)
    (U : MvPolynomial ι R) (x : PolynomialRingsStruct44 ι Unit s → A) (y : ι → A) (hx : ∀ i, x (Sum.inl i) = y i * x coreArithmeticDef_1746 ^ w i)
    (hE : ∀ a ∈ U.support, Finsupp.weight w a ≤ E) :
    aeval x (mvpolyPolySuppDef_24 (s := s) w E U) = x coreArithmeticDef_1746 ^ E * aeval y U := by
  have hxl : x ∘ Sum.inl = fun i => y i * x coreArithmeticDef_1746 ^ w i := funext hx
  conv_rhs => rw [U.as_sum]
  rw [polynomial_rings_prop_of_mvpoly_poly_lem_178, map_sum, map_sum, Finset.mul_sum]
  refine Finset.sum_congr rfl fun a ha => ?_
  rw [map_mul, map_pow, aeval_X, aeval_rename, hxl, polynomial_rings_eq_lem_4224, mul_assoc, ← pow_add,
    Nat.add_sub_cancel' (hE a ha), mul_comm]

end Hom

section Field
variable {F : Type} [Field F] [NumberField F] {ι κ : Type} {s : ℕ}

omit [NumberField F] in
theorem polynomial_rings_eq_of_mvpoly_poly_lem_6 (z : ι → 𝓞 F) (U : MvPolynomial ι (𝓞 F)) :
    aeval (fun i => (z i : F)) U = ((eval z U : 𝓞 F) : F) := by
  have h := aeval_algebraMap_apply F z U
  rw [← coe_aeval_eq_eval]
  exact h

def core_arithmetic_nonempty_lem (n k q : ℕ) (J : ℝ) (τ : ι → ℝ) (z : ι → 𝓞 F) (u : ℕ → ι) (c : ℕ → 𝓞 F) : PolynomialRingsStruct44 ι Unit s → F :=
  fun l => (absAbsDef_16 n k q J z u c l : F) / (q : F) ^ mvpolyPolyDef_1270 n k q J τ z u l

theorem polynomial_rings_prop_lem_94 (n k q : ℕ) (J : ℝ) (τ : ι → ℝ) (z : ι → 𝓞 F) (u : ℕ → ι) (c : ℕ → 𝓞 F) :
    core_arithmetic_nonempty_lem (s := s) n k q J τ z u c coreArithmeticDef_1746 = 1 / (q : F) ^ mvpolyPolyLogDef_4 n k q J := by
  simp [core_arithmetic_nonempty_lem, absAbsDef_16, mvpolyPolyDef_1270, coreArithmeticDef_1746]

theorem polynomial_rings_prop_lem_780 (n k q : ℕ) (J : ℝ) (τ : ι → ℝ) (z : ι → 𝓞 F) (u : ℕ → ι) (c : ℕ → 𝓞 F) (l : ι) :
    core_arithmetic_nonempty_lem (s := s) n k q J τ z u c (Sum.inl l) =
      (z l : F) * core_arithmetic_nonempty_lem (s := s) n k q J τ z u c coreArithmeticDef_1746 ^ ackermannBound n k τ l := by
  rw [polynomial_rings_prop_lem_94, div_pow, one_pow, mul_one_div, ← pow_mul]
  rfl

theorem polynomial_rings_prop_of_mvpoly_poly_lem_312 {n k q : ℕ} {J : ℝ} {τ : ι → ℝ} {z : ι → 𝓞 F} {u : ℕ → ι} {c : ℕ → 𝓞 F}
    {ρ : κ → MvPolynomial ι (𝓞 F)} (hρ : ∀ i, eval z (ρ i) = 0) (i : κ) :
    aeval (core_arithmetic_nonempty_lem (s := s) n k q J τ z u c) (mvpolyPolySuppDef_24 (s := s) (ackermannBound n k τ) (suppMvpolyPolyDef n k τ ρ i) (ρ i)) = 0 := by
  have hE : ∀ a ∈ (ρ i).support, Finsupp.weight (ackermannBound n k τ) a ≤ suppMvpolyPolyDef n k τ ρ i := fun a ha =>
    Finset.le_sup (f := fun a => Finsupp.weight (ackermannBound n k τ) a) ha
  rw [polynomial_rings_prop_of_mvpoly_poly_lem_32 (ackermannBound n k τ) (suppMvpolyPolyDef n k τ ρ i) (ρ i) _ (fun l => (z l : F)) (polynomial_rings_prop_lem_780 n k q J τ z u c) hE,
    polynomial_rings_eq_of_mvpoly_poly_lem_6, hρ i]
  simp

theorem polynomial_rings_prop_lem_1286 {n k q : ℕ} {J : ℝ} {τ : ι → ℝ} {z : ι → 𝓞 F} {u : ℕ → ι} {c : ℕ → 𝓞 F}
    (hq : (q : F) ≠ 0) (j : Fin s) :
    aeval (core_arithmetic_nonempty_lem (s := s) n k q J τ z u c)
      (X (Sum.inl (u j)) - X (polynomialRingsDef_220 j () 0) * X (polynomialRingsDef_220 j () 1) : MvPolynomial (PolynomialRingsStruct44 ι Unit s) (𝓞 F)) = 0 := by
  rw [map_sub, map_mul, aeval_X, aeval_X, aeval_X]
  simp [core_arithmetic_nonempty_lem, absAbsDef_16, mvpolyPolyDef_1270, polynomialRingsDef_220]
  field_simp
  ring

theorem polynomial_rings_prop_lem_1714 {n k q : ℕ} {J : ℝ} {τ : ι → ℝ} {z : ι → 𝓞 F} {u : ℕ → ι} {c : ℕ → 𝓞 F}
    (hq : (q : F) ≠ 0) (j : Fin s) :
    aeval (core_arithmetic_nonempty_lem (s := s) n k q J τ z u c)
      (X (polynomialRingsDef_220 j () 2) * X coreArithmeticDef_1746 + X (polynomialRingsDef_220 j () 3) * X (polynomialRingsDef_220 j () 0) - 1 : MvPolynomial (PolynomialRingsStruct44 ι Unit s) (𝓞 F)) = 0 := by
  rw [map_sub, map_add, map_mul, map_mul, aeval_X, aeval_X, aeval_X, aeval_X, map_one, polynomial_rings_prop_lem_94]
  simp [core_arithmetic_nonempty_lem, absAbsDef_16, mvpolyPolyDef_1270, polynomialRingsDef_220]
  field_simp
  ring

end Field

end PolynomialRingsHomNs

open PolynomialRingsHomNs in
theorem polynomial_rings_ne_zero_lem_256 : MvpolyPolyPrimeStruct6 := by
  intro F _ _ ι κ n s k J z ρ u τ q c hq hρ
  have polynomial_rings_eq_lem_1442 : (q : F) ≠ 0 := Nat.cast_ne_zero.mpr hq.ne_zero
  refine ⟨fun i => ?_, fun j hj => ?_⟩
  · change aeval (core_arithmetic_nonempty_lem n k q J τ z u c) (relativeLogHeight n k τ (suppMvpolyPolyDef n k τ ρ) ρ u i) = 0
    rcases i with i | ⟨⟨j, f⟩, a⟩
    · exact polynomial_rings_prop_of_mvpoly_poly_lem_312 hρ i
    · cases f
      fin_cases a
      · exact polynomial_rings_prop_lem_1286 polynomial_rings_eq_lem_1442 j
      · exact polynomial_rings_prop_lem_1714 polynomial_rings_eq_lem_1442 j
  · simp only [mvpolyPolyDef_1218, IsMvpolyPolyLtPred4, hj, ↓reduceDIte]
    rfl

end Arithmetic2.AllDegreesForm.WittSubspaceNs908
