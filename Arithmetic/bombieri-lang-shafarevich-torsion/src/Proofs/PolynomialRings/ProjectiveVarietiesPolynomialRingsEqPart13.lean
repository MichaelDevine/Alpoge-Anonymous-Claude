import Proofs.ComplexAnalytic.ProjectiveVarietiesMvpolyPolyIdeal
import Proofs.ArtinGalois.ArtinGaloisNs472ArtinGaloisIff

set_option autoImplicit false
namespace ProjectiveVarieties
open MvPolynomial

theorem polynomial_rings_eq_lem_4502 : CoreArithmeticStruct302 → IsComplexAnalyticIffPred2 → IsValExistsPred22 → IsValExistsPred94 → IsIdealCardExistsPred → IsTensorLiouvilleEventuallyPred6 → PolynomialRingsNs368 → SmoothHypersurfaces.MatrixLinearNs2330 →
    ∀ a b, 0 < a → MatrixLinearNs206 a b → IsMvpolyPolyIdealExistsPred154 a b := by
  intro matrix_linear_eq_lem_7804 convexMeasureDef_662 fl fg artinGaloisDef_1108 co fb polynomial_rings_eq_lem_3886 a b a0 hm N n d M s e k K _ _ _ _ x g I hx _ mvpolyPolyDef_182 ln matrixLinearDef_1292
  have : CharZero k := (algebraMap k ℂ).charZero
  have : CharZero K := charZero_of_injective_algebraMap (algebraMap k K).injective
  rcases artinGaloisDef_1108 N n d a b K I a0 mvpolyPolyDef_182 ln with rfl | ⟨t, -, F, polynomial_rings_eq_lem_2166, rfl⟩
  · refine Or.inl ⟨1, ∅, fun _ h => h.elim, fun f => ?_⟩
    have s0 : IsAbsExistsPred10 (⊥ : Ideal (CombinatoricsGraphNs8 N K)) = ⊥ := le_bot_iff.1 fun f h => (mvpolyPolyDef_182.cut f).2 ((matrix_linear_eq_lem_7804.sat N K ⊥).2.2.1 _ bot_le h)
    have s1 := (matrix_linear_eq_lem_7804.field N K (AlgebraicClosure K) ⊥).2.1
    rw [s0, Ideal.map_bot] at s1
    rw [(matrix_linear_eq_lem_7804.move N _ _ 1).1, Ideal.map_bot, Ideal.span_empty]
    exact ⟨fun h => s1.ge h, fun h => s1.le h⟩
  obtain ⟨c, θ, polynomial_rings_mem_lem_312, tr⟩ := hm N n d (CoreArithmeticNs30 t N d)
  obtain ⟨𝒞, hC⟩ := co t N n d a b θ tr
  obtain ⟨q, q0, hq⟩ := fg t N d
  have h_eq_hyp_5642 := ((convexMeasureDef_662 t N n d a b K F).2 _ (algebraMap K (AlgebraicClosure K))).2 polynomial_rings_eq_lem_2166
  have key := SmoothHypersurfaces.ArtinGaloisNs472.val_iff_lem_464 e x (fun l => aeval x (g l)) hx
  obtain ⟨p, m, τ, f, h, h1, h2, h3, h4⟩ := fb t N n d a b c θ 𝒞 polynomial_rings_mem_lem_312 k K F _ ((hC K F).2 polynomial_rings_eq_lem_2166) (SmoothHypersurfaces.ArtinGaloisNs472.val_iff_lem_440 e x fun l => aeval x (g l))
    fun T hT O hO h_step_hyp_24344 => by
      obtain ⟨g₁, m₁⟩ := matrixLinearDef_1292 O hO ((key O).1 ⟨T, hT, h_step_hyp_24344⟩)
      obtain ⟨r₁, i₁⟩ := ((convexMeasureDef_662 t N n d a b K F).1 polynomial_rings_eq_lem_2166).1 g₁
      obtain ⟨u, pu⟩ := ((fl t N n d a b K O _ r₁.matrix_linear_eq_zero_lem_420).1 r₁.ne).1
      obtain ⟨r₂, i₂⟩ := ((convexMeasureDef_662 t N n d a b K _).1 r₁).2.1 u
      have v : O.valuation (q : K) = 1 := by
        have z : (q : K) ≠ 0 := Nat.cast_ne_zero.2 q0.ne'
        have w := (SmoothHypersurfaces.ArtinGaloisNs472.val_iff_lem_438 O z one_ne_zero).2 (by simpa using hO (q : k)⁻¹)
        rw [div_one] at w
        exact le_antisymm ((O.valuation_le_one_iff _).2 (natCast_mem O q)) w
      obtain ⟨ρ, hρ⟩ := IsAlgClosed.exists_pow_nat_eq (algebraMap K (AlgebraicClosure K) u) (Nat.mul_pos t.succ_pos polynomial_rings_eq_lem_2166.pos)
      have IsCoreArithmeticExistsPred468 : ρ ≠ 0 := fun z => (_root_.map_ne_zero _).2 u.ne_zero (by rw [← hρ, z, zero_pow (Nat.mul_pos t.succ_pos polynomial_rings_eq_lem_2166.pos).ne'])
      refine ⟨_, Units.mk0 ρ IsCoreArithmeticExistsPred468 • Matrix.GeneralLinearGroup.map (algebraMap K (AlgebraicClosure K)) g₁,
        hq n a b K O _ a0 v r₂ ⟨pu, by rw [i₂, i₁]; exact m₁⟩, ?_⟩
      rw [map_mul, map_C, ((matrix_linear_eq_lem_7804.matrixSumMatrixDef_20 t N K F).2.2.2.2.2.1 _ _).1, ← hρ]
      exact (((matrix_linear_eq_lem_7804.matrixSumMatrixDef_20 t N _ _).2.2.2.1 d h_eq_hyp_5642.matrix_linear_eq_zero_lem_420).2.1 ρ _).symm
  rcases Nat.eq_zero_or_pos p with rfl | hp
  · obtain ⟨j, -, hj⟩ := (matrix_linear_eq_lem_7804.mvpoly_poly_log_height_le_lem_8 t N d).1
    refine Or.inl ⟨h, Set.range (mvpoly_poly_log_height_le_lem_8 d (matrixSumMatrixDef_20 h.val (map (algebraMap K (AlgebraicClosure K)) F))), ?_, fun f => ?_⟩
    · rintro _ ⟨β, rfl⟩ α
      rw [hj]
      exact SmoothHypersurfaces.ArtinGaloisNs472.schemes_curves_eq_zero_lem_10 _ _ (h3 _)
    · have e₁ : mvpoly_poly_log_height_le_lem_8 d (map (algebraMap K (AlgebraicClosure K)) F) = complexAnalyticDef_134 (algebraMap K _) (mvpoly_poly_log_height_le_lem_8 d F) :=
        _root_.funext fun β => MvPolynomial.ext _ _ fun α => by rw [hj, complexAnalyticDef_134, coeff_map, coeff_map, hj]
      have e₂ : (polyIdealPrimeDef d F).map (map (algebraMap K (AlgebraicClosure K))) = polyIdealPrimeDef d (map (algebraMap K (AlgebraicClosure K)) F) := by
        rw [polyIdealPrimeDef, polyIdealPrimeDef, e₁, ((matrix_linear_eq_lem_7804.gen N K _ (mvpoly_poly_log_height_le_lem_8 d F)).2.2.2 _ _).1, (matrix_linear_eq_lem_7804.field N K _ _).2.1]
      rw [e₂, ← (((convexMeasureDef_662 t N n d a b _ _).1 h_eq_hyp_5642).1 h).2]
      exact Iff.rfl
  refine Or.inr ⟨p, m, τ, fun i => f * SmoothHypersurfaces.mvpoly_poly_eq_lem τ i, hp, (polynomial_rings_eq_lem_3886 k K p m τ f).1 h1 h2, fun i O hO => ?_⟩
  obtain ⟨ρ, h5, core_arithmetic_eq_lem_23628⟩ := h4 O hO
  obtain ⟨t, c, z, h7, h_dvd_hyp_98, h_eq_hyp_32⟩ := (polynomial_rings_eq_lem_3886 k K p m τ (f * SmoothHypersurfaces.mvpoly_poly_eq_lem τ i)).2 O _ ρ hO h5 (core_arithmetic_eq_lem_23628 i)
  exact ⟨t, c, z, h7, fun a e i => ⟨(h_dvd_hyp_98 a e i).1, fun hb => (h_dvd_hyp_98 a e i).2 ((key O).2 hb)⟩, h_eq_hyp_32⟩

end ProjectiveVarieties
