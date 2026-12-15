import Proofs.PolynomialRings.ArtinGaloisNs1838PolynomialRingsExists
import Proofs.ArtinGalois.CoreArithmeticNs3352PolyIffInj
import Proofs.CoreArithmetic.ArtinGaloisNs1838CoreArithmeticMem
set_option synthInstance.maxSize 9999
set_option exponentiation.threshold 999
set_option linter.all false
variable [PureShimuraBounds.CoreArithmeticNs3352.MvpolyPolyStruct20]
set_option autoImplicit false
noncomputable section
namespace PureShimura.ArtinGaloisNs1838
open Matrix CoreArithmeticNs1734 CoreArithmeticNs1734.K CoreArithmeticNs1734.A CoreArithmeticNs1734.CoreArithmeticNs2402 PolynomialRingsNs280
open MvPolynomial (X)
open Ideal (mem_span_singleton)
variable {p : ℕ} {O K : Type} [CommRing O] [Field K]
theorem abs_lt_lem_266 (w : IsNcardAbsExistsPred22) (el : IsIdealExistsPred70) (core_arithmetic_ne_zero_lem_632 : IsInjMemPred) (hc : IsPolynomialRingsExistsPred430) (polynomial_rings_iff_lem_218 : IsPolynomialRingsExistsPred92) (measurableDef_2 : IsCoreArithmeticEqPred1028) : IsSurjExistsPred10 := PureShimura.CoreArithmeticNs1734.CoreArithmeticNs3250.up ( core_arithmetic_eq_lem_10648 core_arithmetic_ne_zero_lem_632 <| core_arithmetic_eq_lem_10648 hc <| core_arithmetic_eq_lem_10648 polynomial_rings_iff_lem_218 <| core_arithmetic_eq_lem_10648 measurableDef_2 <|
    core_arithmetic_eq_of_prime_lem_110 fun D 𝒞 p _ e _ h3 _ measurableDef_2 _ polynomial_rings_iff_lem_218 _ hc _ core_arithmetic_ne_zero_lem_632 N k M matrixDef_390 a m U φ I _ _ n a' κ V π x' g ⟨m', h_mem_hyp_2852, hm, complex_analytic_eq_lem_432, F⟩ O K _ _ _ ρ z pa mvpoly_poly_ideal_mem_lem_34 ke tensorLiouvilleDef_126 => by
  have IsMatrixLinearLePred76 : (polynomial_rings_eq_lem_4420 p O).IsMaximal := ke ▸ RingHom.ker_isMaximal_of_surjective ρ mvpoly_poly_ideal_mem_lem_34
  have p0 : (p : O) ∈ RingHom.ker ρ := ke.ge (Ideal.mem_span_singleton_self _)
  obtain ⟨Q, _, ι, 𝒪, mvpolyPolyAbsDef_78, h_step_hyp_35128⟩ := InjStruct30 pa IsMatrixLinearLePred76 ke
  have IsMvpolyPolyLtPred22 := core_arithmetic_eq_lem_20546 w e.toLoc
  have : CharZero e.W := (e.w.V.subtype.comp e.ι).charZero
  have : CharZero Q := charZero_of_injective_ringHom (f := ι.comp (z.comp V.j))
    (mvpolyPolyAbsDef_78.comp (inj_ne_lem_6 (ideal_eq_lem_392 IsMvpolyPolyLtPred22.2.2.1 IsMatrixLinearLePred76.ne_top _) IsMvpolyPolyLtPred22.2.1 pa.1))
  have : CharP K p := (CharP.charP_iff_prime_eq_zero combinatorics_graph_prop_lem_2).2 ((algebraMap K (LaurentSeries K)).injective (by
    rw [map_natCast, map_zero, ← map_natCast ρ]; exact p0))
  have P := polynomial_rings_iff_lem_218 M matrixDef_390 a m a' m' N κ V _ x' _ F
  have core_arithmetic_ne_zero_lem_632 := core_arithmetic_ne_zero_lem_632 _ N a m a' m' κ _ V.j (π.comp I.x) x' (g * n.map V.j * I.e.map π)
  have H := ((core_arithmetic_ne_zero_lem_632.2 P.1).2.1 V.pad).1
  obtain ⟨i, f, o, -⟩ := e.val_fld_2590.fn _ a' m'
  have f1 : x' (f i) = 1 := sub_eq_zero.1 (by
    simpa [val] using H (X (.inr (.inl (f i))) - 1) fun α y ξ val_fld_48 Γ ⟨_, _, _, _, _, u, _⟩ => by simp [val, polynomial_rings_mem_lem_62 o u])
  obtain ⟨T, hT, t⟩ := ((hc M matrixDef_390 a m a' m' N κ).2 Q _ _ _ _ ((core_arithmetic_ne_zero_lem_632.1 Q (ι.comp z)).1 H)).2.2 i f 𝒪 o fun r => (h_step_hyp_35128 _).2 ⟨_, tensorLiouvilleDef_126 r, rfl⟩
  obtain ⟨b, coreArithmeticDef_2492, c, polynomial_rings_eq_of_matrix_lem_166, η, η', g₁, g₂, ξ, ζ, o₁, o₂, e₁, e₂⟩ := e.val_fld_2590.abs_ne_zero_of_mvpoly_poly_lem_22 _ a' m' i f o K (ρ.comp (z.comp x')) ⟨T, hT, fun l u => by
    have k : ∀ l', ∃ s, ρ (z (x' (f l'))) = mvpolyPolyIdealDef_138 K s * ρ (z (x' (f l))) := fun l' => by
      obtain ⟨r, ⟨s, h⟩, v⟩ := (h_step_hyp_35128 _).1 ((t l u).2 l')
      refine ⟨s, ?_⟩
      rw [h, ← map_mul]
      exact congrArg ρ (mvpolyPolyAbsDef_78 (((map_mul ι _ _).trans ((eq_div_iff (t l u).1).1 v)).symm))
    refine ⟨fun h => ?_, fun l' h => ?_⟩
    · obtain ⟨s, k⟩ := k i
      rw [f1, map_one, map_one, show ρ (z (x' (f l))) = 0 from h, mul_zero] at k
      exact one_ne_zero k
    · obtain ⟨s, k⟩ := k l'
      exact (val_eq_zero_lem_8 (k ▸ h)).trans_eq (congrArg _ k.symm)⟩
  let q := RingHom.quotientKerEquivOfSurjective mvpoly_poly_ideal_mem_lem_34
  obtain ⟨ζ₁, ⟨matrix_linear_mem_lem_1776, matrix_linear_ne_zero_lem_38⟩, -⟩ := el p _ _ O η combinatorics_graph_prop_lem_2 ⟨c.matrix_linear_eq_zero_of_norm_lem_2, c.tendsto_eq_lem_400⟩ (measurableDef_2 M matrixDef_390 c polynomial_rings_eq_of_matrix_lem_166 M matrixDef_390 a' m' η g₁ 1 ⟨1, Nat.coprime_one_left p, complex_analytic_ne_zero_lem_18⟩ o₁)
    (RingHom.ker ρ) (ke ▸ pa.2) p0 (z.comp x') (q.symm.toRingHom.comp ξ)
    (RingHom.ext fun r => q.symm_apply_eq.2 (RingHom.congr_fun e₁ r))
  have matrix_linear_le_lem_2040 : CoreArithmeticNs3762.matrixMatrixDef_106 (1 : matrixLinearDef_768 D.n).1 = 1 := matrix_eq_lem_350
  obtain ⟨V', π', ζ', z', h', v1, v2, -, F'⟩ := P.2.2.2.2.2.2 b coreArithmeticDef_2492 c polynomial_rings_eq_of_matrix_lem_166 1 (one_mem _) η g₁ η' g₂ o₁ (matrix_linear_le_lem_2040 ▸ o₂) O z ζ₁ pa.2 matrix_linear_ne_zero_lem_38
  rw [matrix_linear_le_lem_2040, convex_measure_eq_lem_3208, one_mul, Matrix.map_mul, Matrix.map_mul, ← mul_assoc, ← mul_assoc, Matrix.map_map, ← RingHom.coe_comp, h'.1] at F'
  refine ⟨V', z', b, π', _, _, h', ⟨coreArithmeticDef_2492, h_mem_hyp_2852, hm.comp h', ?_, F'⟩, v1, fun r => ⟨ζ r, ?_⟩⟩
  · rw [Units.val_mul, coe_units_inv]
    exact (linear_recurrence_eq_lem_954 (polynomial_rings_prop_lem_392 (linear_recurrence_eq_lem_954 (polynomial_rings_exists_lem_10 (schemes_curves_eq_lem_948 o₂).1) (linear_recurrence_eq_lem_872 (polynomial_rings_exists_lem_10 (schemes_curves_eq_lem_948 o₁).1))) _) (polynomial_rings_prop_lem_392 (polynomial_rings_exists_lem_10 complex_analytic_eq_lem_432) _)).1
  · rw [← RingHom.comp_assoc, v2]
    exact (RingHom.congr_fun e₂ r).symm.trans (q.symm_apply_eq.1 (RingHom.congr_fun matrix_linear_mem_lem_1776 (η' r)).symm))
end PureShimura.ArtinGaloisNs1838
