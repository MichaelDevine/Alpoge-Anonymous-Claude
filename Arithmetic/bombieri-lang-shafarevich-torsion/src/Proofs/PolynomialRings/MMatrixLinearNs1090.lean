import Proofs.PolynomialRings.CoreArithmeticNs1970PolynomialRingsExists
import Proofs.PolynomialRings.MWittSubspaceNs304Part2
import Proofs.PolynomialRings.BMvpolyPolyEqPart2
set_option autoImplicit false

namespace MatrixLinearNs2554.M
end MatrixLinearNs2554.M
namespace CoreArithmeticNs1970.M
open MatrixLinearNs2554 MatrixLinearNs2554.M
variable [MatrixLinearNs16]
open MvPolynomial ArtinGaloisNs3042 PolynomialRingsNs MatrixLinearNs2160 PolynomialRingsNs1172 Arithmetic2.V.EffectiveForm PolynomialRingsNs1172.B.Z
attribute [local irreducible] PolynomialRingsNs1172.absDef_436

theorem MatrixLinearNs1090 (a b k : ℕ) : T a (T b k) ≤ T (a + b + 1) k := tensorLiouvilleDef_134 (a + 1) b (Le.T a (j := 0) (.coreArithmeticDef_56 le_rfl))
theorem PolynomialRingsNs104.map {ι K F K' F' : Type} [Field K] [Field F] [Field K'] [Field F'] {g : ℕ} {β : ι → K} {b : ι → F} (h : PolynomialRingsNs104 g β b)
    (φ : K →+* K') (ψ : F →+* F') : PolynomialRingsNs104 g (φ ∘ β) (ψ ∘ b) := by
  refine ⟨fun R => ?_, fun R r => ?_⟩ <;> rw [← mvpoly_poly_supp_le_lem_98, ← mvpoly_poly_supp_le_lem_98, map_eq_zero φ, map_eq_zero ψ]
  exacts [h.1 R, h.2 R r]
theorem polynomial_rings_eq_lem_7424 : IsPolynomialRingsEqPred680 := fun sc matrix_linear_eq_lem_14106 polynomial_rings_eq_lem_3176 artin_galois_eq_lem_6632 polynomial_rings_le_lem_1006 polynomial_rings_eq_lem_2166 matrix_linear_nonempty_lem_12 M κ δ D k G ok hG U G₀ u1 lo mvpolyPolyDef_182 matrixLinearDef_936 => by
  obtain ⟨σ, b, l, lb, abs_exists_lem_148⟩ := matrix_linear_eq_lem_14106 M κ δ D k G ok hG U u1 lo
  obtain ⟨hy, hm, core_arithmetic_eq_lem_4396⟩ := polynomial_rings_eq_lem_3176 M κ δ D σ _ abs_exists_lem_148
  have id : ∀ x, x ≤ G₀ x := fun x => (core_arithmetic_le_lem_3080 60 x).trans (matrixLinearDef_936 x)
  have l' : M + δ + σ.s + σ.d + σ.t ≤ T 30 k := l
  have t1 : 2 * T 30 k + 2 ≤ T 40 k := tensorLiouvilleDef_134 2 30 (.add (.mul (j := 0) .abelian_heights_le_lem_14 (.coreArithmeticDef_56 le_rfl)) .abelian_heights_le_lem_14)
  obtain ⟨k', S, linear_recurrence_eq_lem_486, linear_recurrence_eq_lem_500, ne, al⟩ := sc G₀^[2] (mvpolyPolyDef_182.iterate 2) (fun x => (id x).trans (id _)) PolynomialRingsStruct12 _ b (T 40 k) (by omega)
  have up : ∀ a ≤ 60, T a k' ≤ G₀ k' := fun a h => (core_arithmetic_le_lem_3260 h le_rfl).trans (matrixLinearDef_936 k')
  rw [Fintype.card_fin] at linear_recurrence_eq_lem_500
  obtain ⟨Ω, _, _, β, top, lin_indep_exists_lem, ty⟩ := artin_galois_eq_lem_6632 _ b S k' (T 20 k') (by rw [Fintype.card_fin]; omega) (core_arithmetic_le_lem_3260 (by omega) le_rfl) al
    fun h => ne (polynomial_rings_le_lem_1924 h (((MatrixLinearNs1090 10 20 k').trans (up _ (by omega))).trans (id _)))
  have matrixLinearDef_184 : σ.Ab β := fun L _ _ _ =>
    have := charZero_of_injective_algebraMap (algebraMap Ω L).injective
    polynomial_rings_le_lem_1006 M κ δ σ L ArtinGaloisStruct462 k' _ _ (l'.trans (by omega)) (ty.map _ (algebraMap PolynomialRingsStruct12 ArtinGaloisStruct462)) hy
  obtain ⟨I, core_arithmetic_le_lem_4728, core_arithmetic_le_lem_2850, core_arithmetic_le_lem_3670, core_arithmetic_le_lem_3792, core_arithmetic_le_lem_5312⟩ := polynomial_rings_eq_lem_2166 M κ δ σ Ω β matrixLinearDef_184
  let ε := S.equivFin.symm
  let S' : Fin S.card ↪ Fin σ.s := ε.toEmbedding.trans (.subtype _)
  have polynomial_rings_iff_lem_218 : ∀ j, T 2 k' ≤ j → B.ConvexMeasureNs1988 j (β ∘ S') β := fun j h => ⟨lin_indep_exists_lem.1.comp ε ε.injective, by
    have := lin_indep_exists_lem.2.1
    rw [Fintype.card_coe] at this
    rw [Fintype.card_fin]; omega, fun i => IsSumPrimeExistsPred2 (f := Option.map ε.symm) (Option.map_injective ε.symm.injective) (by
      refine Eq.mpr (congrArg (Exceptional _) (funext ?_)) (lin_indep_exists_lem.2.2 i)
      rintro (_ | o)
      exacts [rfl, congrArg (fun t : S => β t) (ε.apply_symm_apply o)]) h⟩
  have linear_recurrence_eq_lem_320 := core_arithmetic_le_lem_3080 2 k'
  refine ⟨T 30 k', linear_recurrence_eq_lem_486.trans (core_arithmetic_le_lem_3080 _ _), ?_, ⟨⟨σ.s, σ.t, _, by omega, b, lb, S', fun h => ne (IsSumPrimeExistsPred2 (t := fun t : S => b t) ε.injective h
    (mvpolyPolyDef_182 (up _ (by omega)))), Ω, β, top, polynomial_rings_iff_lem_218 _ (core_arithmetic_le_lem_3260 (by omega) le_rfl), I, core_arithmetic_le_lem_4728.1, core_arithmetic_le_lem_2850, core_arithmetic_le_lem_3670, σ.f, σ.c, core_arithmetic_le_lem_3792, core_arithmetic_le_lem_5312, abs_exists_lem_148.sp, σ.e, abs_exists_lem_148.par.ind, _,
    ⟨abs_exists_lem_148.par.off, _, by omega, hm⟩, fun m => ?_⟩⟩⟩
  · refine ((up _ (by omega)).trans (mvpolyPolyDef_182 (linear_recurrence_eq_lem_500.trans ((mvpolyPolyDef_182.iterate 2).iterate _ ((core_arithmetic_le_lem_3260 (by omega) le_rfl).trans (matrixLinearDef_936 k)))))).trans ?_
    rw [← Function.iterate_mul, ← Function.iterate_succ_apply, ← Function.iterate_succ_apply' G₀]
    exact Function.monotone_iterate_of_id_le id (le_trans (by omega) (core_arithmetic_le_lem_3260 (j := 40) (by omega) le_rfl)) k
  obtain ⟨L, _, _, _, _, x, a1, a2, a3, polynomial_rings_le_lem_1128, polynomial_rings_le_lem_1056⟩ := matrix_linear_nonempty_lem_12 M κ δ σ Ω β matrixLinearDef_184 I core_arithmetic_le_lem_4728 _ S' (T 2 k') m (l'.trans (by omega)) (polynomial_rings_iff_lem_218 _ le_rfl)
  exact ⟨L, _, ‹_›, ‹_›, _, x, a1, a2, a3, fun i l => polynomial_rings_le_lem_1924 (polynomial_rings_le_lem_1128 i l) ((MatrixLinearNs1090 25 2 k').trans (core_arithmetic_le_lem_3260 (by omega) le_rfl)), fun z h =>
    polynomial_rings_le_lem_1056 _ z (ty.map (RingHom.id Ω) (algebraMap PolynomialRingsStruct12 ArtinGaloisStruct462)).1 fun i => core_arithmetic_eq_lem_4396 _ (h i).1 (h i).2.1 (h i).2.2⟩

end CoreArithmeticNs1970.M
