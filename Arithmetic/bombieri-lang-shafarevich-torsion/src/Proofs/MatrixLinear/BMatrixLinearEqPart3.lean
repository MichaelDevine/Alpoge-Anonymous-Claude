import Proofs.PolynomialRings.BPolynomialRingsStruct240
import Proofs.MatrixLinear.MatrixLinearNs1886Fin
import Proofs.ArtinGalois.ArtinGaloisNs3142ConvexMeasureMem

set_option autoImplicit false
namespace ProjectiveVarieties.B
open ArtinGaloisNs3142
theorem matrix_linear_eq_lem_5752 : PolynomialRingsStruct298 → MatrixLinearNs24 → ConvexMeasureNs56 := by
  intro o sec K Ω _ _ _ _ _ _ p τ E fg ind hE σ _ _ A _ z D D' B ι _ s coreArithmeticDef_1330 schemesCurvesDef_832 polynomial_rings_iff_lem_218 polynomial_rings_eq_lem_3802 coreArithmeticDef_430 coreArithmeticDef_2880
  have : IsAlgClosed Ω := IsAlgClosure.isAlgClosed K
  have := IsSubmoduleIffPred _ E hE
  obtain ⟨φ₀⟩ := convexMeasureDef_606 B schemesCurvesDef_832
  have := (Subalgebra.fg_iff_finiteType A).1 coreArithmeticDef_1330
  have := Algebra.FiniteType.isNoetherianRing ℚ A
  have : Module.Finite A (integralClosure A K) := o.val_fld_3980 ℚ K A coreArithmeticDef_1330
  have := IsNoetherianRing.of_finite A (integralClosure A K)
  have : IsFractionRing (integralClosure A K) K := integralClosure.isFractionRing_of_finite_extension K K
  have : IsIntegrallyClosed (integralClosure A K) := integralClosure.isIntegrallyClosedOfFiniteExtension K
  obtain ⟨T, f, hT⟩ : ∃ T : (B →ₐ[E] E) → Set Ω, (∀ φ, (T φ).Finite) ∧ ∀ φ (O : ValuationSubring Ω), T φ ⊆ O ↔ ∀ a, (φ (s a) : Ω) ∈ O ∧ ∀ b, D' b (φ (s a) : Ω) ∈ O :=
    ⟨fun φ => Set.range (fun a => (φ (s a) : Ω)) ∪ Set.range fun q : ι × σ => D' q.2 (φ (s q.1) : Ω), fun _ => (Set.finite_range _).union (Set.finite_range _), fun φ O => by
      simp only [Set.union_subset_iff, Set.range_subset_iff, Prod.forall, forall_and, SetLike.mem_coe]⟩
  obtain ⟨F, IsArtinGaloisExistsPred252, hF⟩ := artin_galois_mem_lem_1100 (R := integralClosure A K) (K := K) φ₀ T (f φ₀) (fun q h => o.matrix_linear_mem_of_val_lem _ K q fun O a b => h O ⟨a, b⟩) (fun S => o.val_fld_6454 Ω _ S T f) fun O l => by
    have abs_ne_zero_lem_140 := fun b => (MatrixLinearNs1886.core_arithmetic_eq_lem_236 A (D b) (o.val_fld_6650 ℚ K A coreArithmeticDef_1330 _ (polynomial_rings_eq_lem_3802 b)) _ l.2).2
    refine (o.val_iff_lem_404 ℚ K fg σ z D polynomial_rings_iff_lem_218 _ ⟨l.1, (MatrixLinearNs1886.core_arithmetic_eq_lem_236 A 0 (fun _ _ => isIntegral_zero) _ l.2).1⟩).imp (fun h a => ?_) fun ⟨u, i, d, _⟩ => ?_
    · obtain ⟨u, h1, h2⟩ := h a
      have j : MatrixLinearNs2160.MatrixLinearNs718.J.IsDerivExistsPred14 D u ∈ O.comap (algebraMap K Ω) := by
        rw [MatrixLinearNs2160.MatrixLinearNs718.J.IsDerivExistsPred14, Matrix.det_apply']
        exact sum_mem fun t _ => mul_mem (intCast_mem _ _) (prod_mem fun i _ => abs_ne_zero_lem_140 (t i) _ (h1 i))
      rw [one_mul, pow_one] at h2
      exact (ValuationSubring.valuation_le_one_iff (O.comap (algebraMap K Ω)) a).1 (h2.trans ((ValuationSubring.valuation_le_one_iff _ _).2 j))
    · obtain ⟨φ, h⟩ := sec K Ω p τ E fg ind hE σ O u i B ι s schemesCurvesDef_832 d fun a => by
        obtain ⟨x, m, e⟩ := coreArithmeticDef_2880 a
        rw [← e]
        exact ⟨l.core_arithmetic_prop_lem_12 (algebraMap A _ ⟨x, m⟩), x, rfl⟩
      refine ⟨φ, (hT φ O).2 fun a => ⟨(h a).1, fun b => (h a).2 _ ?_⟩⟩
      rintro _ ⟨x, rfl⟩ m
      rw [coreArithmeticDef_430]
      exact abs_ne_zero_lem_140 b x m
  obtain ⟨q, φ, -, rfl⟩ := IsArtinGaloisExistsPred252.fin_param
  refine ⟨q, φ, fun c h O u => convex_measure_mem_lem_12 (R := integralClosure A K) O (fun r => convex_measure_mem_lem_12 (R := A) (O.comap (algebraMap K Ω)) (fun a => u ⟨a, a.2, rfl⟩) r.2) (hF c ?_)⟩
  rintro V _ ⟨j, rfl⟩ a b
  exact h V j (Set.image_subset_iff.2 fun x m => a (algebraMap A _ ⟨x, m⟩)) ((hT _ V).1 b)
end ProjectiveVarieties.B
