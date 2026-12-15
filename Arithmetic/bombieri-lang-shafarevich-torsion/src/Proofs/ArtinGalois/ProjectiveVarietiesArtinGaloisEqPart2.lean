import Proofs.CoreArithmetic.ProjectiveVarietiesCoreArithmeticNs14
import Proofs.PolynomialRings.PolynomialRingsNs1630MatrixLinearMvpoly

set_option autoImplicit false
namespace ProjectiveVarieties
open MvPolynomial PolynomialRingsNs1630
theorem artin_galois_eq_lem_9304 : CoreArithmeticNs14 → CoreArithmeticStruct16 → IsArtinGaloisExistsPred108 := by
  intro _ u N n d E R J _ _ _ _ _ G l S x D hd p Ω R' _ _ _ φ j polynomial_rings_eq_lem_2166 ⟨h1, h2, h3⟩
  let _ := φ.toAlgebra
  let _ := ((algebraMap Ω R').comp φ).toAlgebra
  have : IsScalarTower E Ω R' := .of_algebraMap_eq fun _ => rfl
  have : CharZero Ω := charZero_of_injective_ringHom φ.injective
  let j' : R →ₐ[E] R' := ⟨j, h1⟩
  have ld := (u.sum_iff_lem_44.1 E Ω R' R j' p.frame.fg polynomial_rings_eq_lem_2166 ⟨h2, h3⟩).2.1
  have t := top j' p.top h2
  have x1 : (j ∘ x) l = 1 := (congrArg j p.one).trans (map_one j)
  obtain ⟨D', polynomial_rings_iff_lem_218, -⟩ := (u.matrixLinearDef_1116 Ω R' (t ▸ IntermediateField.fg_adjoin_of_finite (Set.finite_range _) :) (Fin n) _ (MatrixLinearStruct10 j' ld p.frame.tb h3)).1
  refine ⟨D', ⟨Function.ne_iff.2 ⟨l, x1.trans_ne one_ne_zero⟩, fun f k hf => ⟨fun s => ?_, fun z => ideal_prime_eq_zero_lem j' ld x f z (IsAbsExistsPred10 (gen (complexAnalyticDef_134 φ G))) fun g sub q l' => ?_⟩⟩, x1, t, polynomial_rings_iff_lem_218⟩
  · obtain ⟨e, he⟩ := s l
    have z : aeval (j ∘ x) (X l ^ e * f) = 0 := (Ideal.span_le (I := RingHom.ker (aeval (j ∘ x) : CombinatoricsGraphNs8 N Ω →ₐ[Ω] R'))).2 (Set.range_subset_iff.2 fun i =>
      (ev j' x (G i)).trans ((congrArg j' ((p.generic.2 _ d (hd i)).1 fun _ => ⟨0, Ideal.mul_mem_left _ _ (Ideal.subset_span ⟨i, rfl⟩)⟩)).trans (map_zero _))) he
    rwa [map_mul, map_pow, aeval_X, x1, one_pow, one_mul] at z
  · obtain ⟨e, he⟩ := (p.generic.2 g k fun α m => hf (mem_support_iff.1 (sub (mem_support_iff.2 m)))).2 q l'
    have m : map φ (X l' ^ e * g) ∈ gen (complexAnalyticDef_134 φ G) := (Ideal.span_le (I := (gen (complexAnalyticDef_134 φ G)).comap (map φ))).2
      (Set.range_subset_iff.2 fun i => Ideal.subset_span ⟨i, rfl⟩) he
    rw [map_mul, map_pow, map_X] at m
    exact ⟨e, m⟩
end ProjectiveVarieties
