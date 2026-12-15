import Proofs.CoreArithmetic.ProjectiveVarietiesCoreArithmeticNs14
import Proofs.ArtinGalois.SmoothHypersurfacesArtinGaloisNs42

set_option autoImplicit false
namespace ProjectiveVarieties
open MvPolynomial

theorem polynomial_rings_eq_lem_6502 : CoreArithmeticNs14 → IsMatrixLinearExistsPred146 → IsMvpolyPolyIdealExistsPred182 := by
  intro o fb N n d a b K _ _ I 𝒯 a0 matrix_linear_eq_lem_4104 mvpolyPolyDef_182 ln fin matrixLinearDef_1292
  have convexMeasureDef_662 := o.val_fld_1050
  rcases o.val_fld_4302 N n d a b K I a0 mvpolyPolyDef_182 ln with rfl | ⟨t, -, F, polynomial_rings_eq_lem_2166, rfl⟩
  · refine ⟨0, 0, Fin.elim0, fun _ => 1, 1, ∅, algebraicIndependent_empty_type, fun z => one_ne_zero (congrFun z Fin.elim0), fun _ h => h.elim, fun f => ?_,
      fun O _ => ⟨0, Fin.elim0, Fin.elim0, fun i => i.elim0, fun _ i => i.elim0, fun i J => ?_⟩⟩
    · have s0 : IsAbsExistsPred10 (⊥ : Ideal (CombinatoricsGraphNs8 N K)) = ⊥ := le_bot_iff.1 fun f h => (mvpolyPolyDef_182.cut f).2 ((o.sat N K ⊥).2.2.1 _ bot_le h)
      have s1 := (o.field N K (AlgebraicClosure K) ⊥).2.1
      rw [s0, Ideal.map_bot] at s1
      rw [(o.move N _ _ 1).1, Ideal.map_bot, Ideal.span_empty]
      exact ⟨fun h => s1.ge h, fun h => s1.le h⟩
    · refine O.mul_mem _ _ ?_ (by simpa [convexMeasureDef_624] using O.one_mem)
      refine Fin.cases ?_ (fun i => i.elim0) i
      exact O.one_mem
  obtain ⟨q, q0, hq⟩ := o.val_fld_5452 t N d
  have h_eq_hyp_5642 := ((convexMeasureDef_662 t N n d a b K F).2 _ (algebraMap K (AlgebraicClosure K))).2 polynomial_rings_eq_lem_2166
  obtain ⟨p, m, τ, π, h, h1, h2, h3, h4⟩ := fb t N n d a b K F 𝒯 a0 matrix_linear_eq_lem_4104 polynomial_rings_eq_lem_2166 fin fun T hT O hO h_step_hyp_24344 => by
    obtain ⟨g₁, m₁⟩ := matrixLinearDef_1292 T hT O hO h_step_hyp_24344
    obtain ⟨r₁, i₁⟩ := ((convexMeasureDef_662 t N n d a b K F).1 polynomial_rings_eq_lem_2166).1 g₁
    obtain ⟨u, pu⟩ := ((o.val_fld_288 t N n d a b K O _ r₁.matrix_linear_eq_zero_lem_420).1 r₁.ne).1
    obtain ⟨r₂, i₂⟩ := ((convexMeasureDef_662 t N n d a b K _).1 r₁).2.1 u
    have v : O.valuation (q : K) = 1 := (SmoothHypersurfaces.MatrixLinearNs1876.val_iff_lem_72 O _).2 ⟨Nat.cast_ne_zero.2 q0.ne', natCast_mem O q, by simpa using hO (q : ℚ)⁻¹⟩
    obtain ⟨ρ, hρ⟩ := IsAlgClosed.exists_pow_nat_eq (algebraMap K (AlgebraicClosure K) u) (Nat.mul_pos t.succ_pos polynomial_rings_eq_lem_2166.pos)
    have IsCoreArithmeticExistsPred468 : ρ ≠ 0 := fun z => (_root_.map_ne_zero _).2 u.ne_zero (by rw [← hρ, z, zero_pow (Nat.mul_pos t.succ_pos polynomial_rings_eq_lem_2166.pos).ne'])
    refine ⟨_, Units.mk0 ρ IsCoreArithmeticExistsPred468 • Matrix.GeneralLinearGroup.map (algebraMap K (AlgebraicClosure K)) g₁,
      hq n a b K O _ a0 v r₂ ⟨pu, by rw [i₂, i₁]; exact m₁⟩, ?_⟩
    rw [map_mul, map_C, ((o.matrixSumMatrixDef_20 t N K F).2.2.2.2.2.1 _ _).1, ← hρ]
    exact (((o.matrixSumMatrixDef_20 t N _ _).2.2.2.1 d h_eq_hyp_5642.matrix_linear_eq_zero_lem_420).2.1 ρ _).symm
  obtain ⟨j, -, hj⟩ := (o.mvpoly_poly_log_height_le_lem_8 t N d).1
  refine ⟨p, m, τ, π, h, Set.range (mvpoly_poly_log_height_le_lem_8 d (matrixSumMatrixDef_20 h.val (map (algebraMap K (AlgebraicClosure K)) F))), h1, h2, ?_, fun f => ?_, h4⟩
  · rintro _ ⟨β, rfl⟩ α
    rw [hj]
    exact h3 _
  · have e₁ : mvpoly_poly_log_height_le_lem_8 d (map (algebraMap K (AlgebraicClosure K)) F) = complexAnalyticDef_134 (algebraMap K _) (mvpoly_poly_log_height_le_lem_8 d F) :=
      _root_.funext fun β => MvPolynomial.ext _ _ fun α => by rw [hj, complexAnalyticDef_134, coeff_map, coeff_map, hj]
    have e₂ : (polyIdealPrimeDef d F).map (map (algebraMap K (AlgebraicClosure K))) = polyIdealPrimeDef d (map (algebraMap K (AlgebraicClosure K)) F) := by
      rw [polyIdealPrimeDef, polyIdealPrimeDef, e₁, ((o.gen N K _ (mvpoly_poly_log_height_le_lem_8 d F)).2.2.2 _ _).1, (o.field N K _ _).2.1]
    rw [e₂, ← (((convexMeasureDef_662 t N n d a b _ _).1 h_eq_hyp_5642).1 h).2]
    exact Iff.rfl

end ProjectiveVarieties
