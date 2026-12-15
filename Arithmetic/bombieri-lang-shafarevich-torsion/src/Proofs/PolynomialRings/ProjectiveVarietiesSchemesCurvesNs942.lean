import Proofs.CoreArithmetic.ProjectiveVarietiesCoreArithmeticNs14
import Proofs.MatrixLinear.MatrixLinearNs352Flat

set_option autoImplicit false
namespace ProjectiveVarieties
open MvPolynomial
theorem SchemesCurvesNs942 : CoreArithmeticNs14 → WittSubspaceVanishingNs2 := by
  intro o N c A E J _ _ _ _ ι G f inj matrix_linear_le_lem_2338 hs k _ φ x on
  obtain ⟨l, xl⟩ := Function.ne_iff.1 on.1
  obtain ⟨e, he⟩ := hs l
  obtain ⟨μ, κ, h, hG, n⟩ := matrix_linear_le_lem_2338 k φ x on
  rw [eval₂_mul] at n
  have := RingHom.ker_isPrime (eval₂Hom φ x)
  obtain ⟨Q, polynomialRingsDef_1072, le, submoduleDef_162, c0⟩ := MatrixLinearNs352.ideal_prime_eq_zero_lem (G ∘ μ) κ (RingHom.ker (eval₂Hom φ x)) (fun i => on.2 _ (Ideal.subset_span ⟨μ i, rfl⟩)) (right_ne_zero_of_mul n)
  obtain ⟨ψ, hψ⟩ : ∃ ψ : CombinatoricsGraphNs8 N A →+* Q.ResidueField, ∀ g, ψ g = 0 ↔ g ∈ Q := ⟨algebraMap _ _, fun _ => Ideal.algebraMap_residueField_eq_zero⟩
  obtain ⟨χ, hχ⟩ : ∃ χ : FractionRing A →+* Q.ResidueField, ∀ a, χ (algebraMap A _ a) = (ψ.comp C) a :=
    ⟨_, IsFractionRing.lift_algebraMap ((injective_iff_map_eq_zero _).2 fun a z => c0 a ((hψ _).1 z))⟩
  obtain ⟨ι', hι⟩ : ∃ ι' : FractionRing A →+* E, ∀ a, ι' (algebraMap A _ a) = ι a := ⟨_, IsFractionRing.lift_algebraMap inj⟩
  let _ := ι'.toAlgebra
  have mm : ∀ g : CombinatoricsGraphNs8 N A, map (algebraMap (FractionRing A) E) (map (algebraMap A (FractionRing A)) g) = map ι g := fun g =>
    (map_map _ _ g).trans (congrArg (map · g) (RingHom.ext hι))
  have ev : ∀ g : CombinatoricsGraphNs8 N A, eval₂Hom χ (fun i => ψ (X i)) (map (algebraMap A (FractionRing A)) g) = ψ g := fun g => by
    rw [eval₂Hom_map_hom, show χ.comp (algebraMap A (FractionRing A)) = ψ.comp C from RingHom.ext hχ]
    exact (map_mvPolynomial_eq_eval₂ ψ g).symm
  have m : map (algebraMap A (FractionRing A)) (X l ^ e * f) ∈ gen (complexAnalyticDef_134 (algebraMap A (FractionRing A)) G) := (o.field N _ E _).1.le (by
    rw [Ideal.mem_comap, mm, map_mul, map_pow, map_X]
    exact Ideal.span_le.2 (Set.range_subset_iff.2 fun j => by
      rw [complexAnalyticDef_134, ← mm]
      exact Ideal.mem_map_of_mem _ (Ideal.subset_span ⟨j, rfl⟩)) he)
  have z : eval₂Hom φ x (X l ^ e * f) = 0 := le ((hψ _).1 ((ev _).symm.trans ((Ideal.span_le (I := RingHom.ker (eval₂Hom χ fun i => ψ (X i)))).2
    (Set.range_subset_iff.2 fun j => (ev _).trans ((hψ _).2 ((polynomialRingsDef_1072.mem_or_mem (submoduleDef_162 (hG j))).resolve_left fun q => left_ne_zero_of_mul n (le q)))) m)))
  rw [map_mul, map_pow, eval₂Hom_X'] at z
  exact (mul_eq_zero.1 z).resolve_left (pow_ne_zero e xl)
end ProjectiveVarieties
