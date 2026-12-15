module
public import Proofs.WittSubspace.IsValidWittAuxiliaryPolyWittSubspaceNs514

@[expose] public section

noncomputable section
namespace Arithmetic2.WittSubspaceWeightNs10.IsValidWittAuxiliaryPolynomial
open MvPolynomial

variable {p : ℕ} [Fact p.Prime] {K : Type} [Field K] [CharP K p]

theorem WittSubspaceNs68.polynomial_rings_eq_lem_6810 {R : Type} [CommRing R] [Algebra K R] {s H : ℕ} {Φ : PolynomialRingsLemmasNs K R s H} {g : ℕ} {y : R}
    {ξ : Fin s → R} (E : WittSubspaceNs68 p K Φ g y ξ) : E.M * E.M' = 1 := by
  have key : ∀ u u' a b : R, u * b = 1 → u' * a = 1 → -(u * a) * -(u' * b) = 1 :=
    fun u u' a b hb ha => by linear_combination (u' * a) * hb + ha
  exact key _ _ _ _ E.hu E.hu'

theorem polynomial_rings_eq_of_mvpoly_poly_lem_246 {R A σ : Type} [CommRing R] [CommRing A] (φ : R →+* A)
    (g : σ → MvPolynomial σ R) (x : σ → A) (Q : MvPolynomial σ R) :
    eval₂ φ x (aeval g Q) = eval₂ φ (fun v => eval₂ φ x (g v)) Q := by
  refine MvPolynomial.induction_on (motive := fun Q =>
    eval₂ φ x (aeval g Q) = eval₂ φ (fun v => eval₂ φ x (g v)) Q) Q ?_ ?_ ?_
  · intro a
    simp [aeval_C, algebraMap_eq, eval₂_C]
  · intro P Q hP hQ
    simp only [map_add, eval₂_add, hP, hQ]
  · intro P v hP
    simp only [map_mul, eval₂_mul, aeval_X, eval₂_X, hP]

theorem polynomial_rings_eq_lem_4582 {R A : Type} [CommRing R] [CommRing A] (φ : R →+* A) {s m : ℕ} (i₀ : Fin s)
    (η : Fin m → ArtinGaloisNs2104 R s m) (M' : R) (N : ℕ) (Q : ArtinGaloisNs2104 R s m) (x : Fin s × Fin m → A) :
    eval₂ φ x (wittSubspaceDef_10 i₀ η M' N Q) =
      φ M' ^ N * eval₂ φ (fun v => if v.1 = i₀ then eval₂ φ x (η v.2) else x v) Q := by
  rw [wittSubspaceDef_10, eval₂_mul, eval₂_C, map_pow, polynomial_rings_eq_of_mvpoly_poly_lem_246]
  congr 2
  funext v
  split_ifs <;> simp [eval₂_X]

end Arithmetic2.WittSubspaceWeightNs10.IsValidWittAuxiliaryPolynomial

open MvPolynomial Arithmetic2.WittSubspaceWeightNs10.IsValidWittAuxiliaryPolynomial in
theorem Arithmetic2.WittSubspaceWeightNs10.IsValidWittAuxiliaryPolynomial.prime_prop_lem_22 : ∀ (p : ℕ) [Fact p.Prime] (K : Type) [Field K] [CharP K p],
    Arithmetic2.WittSubspaceWeightNs10.IsValidWittAuxiliaryPolynomial.IsWittCoeffEqZeroPred p K := by
  intro p _ K _ _ s g H m N B R _ _ _ Φ 𝒯 η hη Q₀ A _ _ z β
  have key : ∀ n β, 𝒯.rk β ≤ n →
      eval₂ z.f.toRingHom (fun v => (z.x 𝒯.root v.1).coeff ((v.2 : ℕ) + 1)) Q₀ =
        z.f (𝒯.jac β) ^ N * eval₂ z.f.toRingHom (fun v => (z.x β v.1).coeff ((v.2 : ℕ) + 1))
          (IsAbsPropPred46 p K 𝒯 η N Q₀ n β) := by
    intro n
    induction n with
    | zero =>
      intro β hβ
      have hr : β = 𝒯.root := by
        by_contra h
        have hlt := (𝒯.step β h).1
        omega
      subst hr
      simp [IsAbsPropPred46, 𝒯.prod_eq_lem_36]
    | succ n ih =>
      intro β hβ
      by_cases hr : β = 𝒯.root
      · subst hr
        simp [IsAbsPropPred46, 𝒯.prod_eq_lem_36]
      · have hlt := (𝒯.step β hr).1
        have hsub : (fun v : Fin s × Fin m => if v.1 = 𝒯.pos β then
              eval₂ z.f.toRingHom (fun v => (z.x β v.1).coeff ((v.2 : ℕ) + 1)) (η β v.2)
            else (z.x β v.1).coeff ((v.2 : ℕ) + 1)) =
            fun v => (z.x (𝒯.par β) v.1).coeff ((v.2 : ℕ) + 1) := by
          funext v
          split_ifs with core_arithmetic_eq_lem_15176
          · rw [core_arithmetic_eq_lem_15176]
            exact (hη β hr A z.f (z.x (𝒯.par β) (𝒯.pos β)) (z.x β) (z.core_arithmetic_eq_of_matrix_lem_476 _ _) (z.core_arithmetic_eq_of_matrix_lem_476 β) (z.rel β hr) v.2).symm
          · exact (z.statement_type_bridge β hr v.1 core_arithmetic_eq_lem_15176 ((v.2 : ℕ) + 1) (by omega)).symm
        have h_le_hyp_6800 : z.f (𝒯.E β hr).M ^ N * z.f (𝒯.E β hr).M' ^ N = 1 := by
          rw [← mul_pow, ← map_mul, WittSubspaceNs68.polynomial_rings_eq_lem_6810, map_one, one_pow]
        have hfe : IsAbsPropPred46 p K 𝒯 η N Q₀ (n + 1) β =
            wittSubspaceDef_10 (𝒯.pos β) (η β) (𝒯.E β hr).M' N (IsAbsPropPred46 p K 𝒯 η N Q₀ n (𝒯.par β)) := by
          simp only [IsAbsPropPred46, dif_neg hr]
        rw [hfe, polynomial_rings_eq_lem_4582, hsub, ih (𝒯.par β) (by omega), 𝒯.prod_eq_lem_146 β hr, map_mul, mul_pow]
        linear_combination (-(z.f (𝒯.jac (𝒯.par β)) ^ N * eval₂ z.f.toRingHom
          (fun v => (z.x (𝒯.par β) v.1).coeff ((v.2 : ℕ) + 1)) (IsAbsPropPred46 p K 𝒯 η N Q₀ n (𝒯.par β)))) * h_le_hyp_6800
  exact key _ β le_rfl
