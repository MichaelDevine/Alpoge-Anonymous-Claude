import Proofs.ArtinGalois.CoreArithmeticNs3954MvpolyPolyExists
import Proofs.ArtinGalois.ArtinGaloisNs3142ConvexMeasureMem
import Proofs.MatrixLinear.MatrixLinearNs1886Fin
set_option autoImplicit false

namespace ProjectiveVarieties.K

theorem CoreArithmeticNs3954.ex (o : CoreArithmeticStruct478) {k E : Type} [Field k] [CharZero k] [Field E] [Algebra k E] (A : Subalgebra k E) (fg : A.FG)
    (fr : IsFractionRing A E) : ∃ 𝓛, CoreArithmeticNs3954.CoreArithmeticNs812 A 𝓛 := by
  have artin_galois_mem_lem_526 := o.val_fld_3980 k E A fg
  have : Algebra.FiniteType k A := (Subalgebra.fg_iff_finiteType A).1 fg
  have : IsNoetherianRing A := Algebra.FiniteType.isNoetherianRing k A
  have : Module.Finite A (integralClosure A E) := artin_galois_mem_lem_526
  have : IsNoetherianRing (integralClosure A E) := Algebra.FiniteType.isNoetherianRing A _
  have : IsFractionRing (integralClosure A E) E := integralClosure.isFractionRing_of_finite_extension E E
  refine ⟨{O | ProjectiveVarieties.B.ArtinGaloisNs3142.PolynomialRingsNs2010 (integralClosure A E) O}, fun O h => ⟨⟨h.1, (ProjectiveVarieties.MatrixLinearNs1886.core_arithmetic_eq_lem_236 A 0 (fun _ _ => isIntegral_zero) O h.2).1⟩,
    fun a ha => ProjectiveVarieties.B.ArtinGaloisNs3142.PolynomialRingsNs2010.core_arithmetic_prop_lem_12 h (algebraMap A (integralClosure A E) ⟨a, ha⟩)⟩, fun f => ?_,
    fun δ hδ O h => (ProjectiveVarieties.MatrixLinearNs1886.core_arithmetic_eq_lem_236 A δ (o.val_fld_6650 k E A fg δ hδ) O h.2).2, fun q hq O hO => ?_⟩
  · obtain ⟨a, b, hb, rfl⟩ := IsFractionRing.div_surjective (A := integralClosure A E) f
    have matrix_linear_eq_lem_4104 := nonZeroDivisors.ne_zero hb
    refine (ProjectiveVarieties.B.ArtinGaloisNs3142.fin (K := E) matrix_linear_eq_lem_4104).subset fun O h => ⟨h.1, fun h1 => h.2 ((h.1.2 _).2 ⟨a, b, h1, ?_⟩)⟩
    exact div_mul_cancel₀ _ ((map_ne_zero_iff _ (IsFractionRing.injective (integralClosure A E) E)).2 matrix_linear_eq_lem_4104)
  · exact ProjectiveVarieties.B.ArtinGaloisNs3142.convex_measure_mem_lem_12 (R := A) O (fun r => hO r r.2)
      (ProjectiveVarieties.MatrixLinearNs1886.artin_galois_prop_lem_1672 A fg artin_galois_mem_lem_526 q fun _ _ _ => o.matrix_linear_mem_of_val_lem (integralClosure A E) E q fun O' val_iff_lem_160 h => hq O' ⟨val_iff_lem_160, h⟩)

theorem core_arithmetic_eq_lem_22418 : CoreArithmeticStruct478 → ArtinGaloisNs2148 → MatrixLinearNs52 := fun o _ _ _ _ _ _ _ _ _ _ _ y μ F abelian_heights_le_lem_94 => CoreArithmeticNs3954.ideal_exists_of_prime_lem o (CoreArithmeticNs3954.ex o) y μ F abelian_heights_le_lem_94

end ProjectiveVarieties.K
