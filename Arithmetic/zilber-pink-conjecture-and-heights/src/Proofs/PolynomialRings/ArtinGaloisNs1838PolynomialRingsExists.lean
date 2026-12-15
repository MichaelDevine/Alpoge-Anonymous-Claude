import Proofs.CoreArithmetic.ArtinGaloisNs1838CoreArithmeticEqPart2
import Proofs.PolynomialRings.ArtinGaloisNs1838PolynomialRingsMem

set_option autoImplicit false
noncomputable section
namespace PureShimura.ArtinGaloisNs1838
open Matrix CoreArithmeticNs1734 CoreArithmeticNs1734.K CoreArithmeticNs1734.A CoreArithmeticNs1734.CoreArithmeticNs2402 PolynomialRingsNs280
open MvPolynomial (X)
open Ideal (mem_span_singleton)
variable {p : ℕ} {O K : Type} [CommRing O] [Field K]

theorem polynomial_rings_exists_lem_566 (pa : MatrixLinearNs1720 p O) (m : (polynomial_rings_eq_lem_4420 p O).IsMaximal) {a : O} (n : a ≠ 0) : ∃ (i : ℕ) (u : O), IsUnit u ∧ a = p ^ i * u := by
  have f : FiniteMultiplicity (p : O) a := by_contra fun h => n (witt_subspace_eq_zero_lem_8 pa (FiniteMultiplicity.not_iff_forall.1 h))
  obtain ⟨c, h, k⟩ := f.exists_eq_pow_mul_and_not_dvd
  exact ⟨_, c, schemes_curves_eq_lem_502 pa m k, h⟩
theorem polynomial_rings_eq_lem_4234 (pa : MatrixLinearNs1720 p O) (m : (polynomial_rings_eq_lem_4420 p O).IsMaximal) : IsDomain O := by
  have : Nontrivial O := nontrivial_of_ne 1 0 fun h => m.ne_top ((Ideal.eq_top_iff_one _).2 (h ▸ zero_mem _))
  have : NoZeroDivisors O := ⟨fun {a b} h => or_iff_not_imp_left.2 fun n => by
    obtain ⟨i, u, v, rfl⟩ := polynomial_rings_exists_lem_566 pa m n
    exact ((pa.1.pow i).mul v.isRegular).1 (h.trans (mul_zero _).symm)⟩
  exact NoZeroDivisors.to_isDomain O
theorem polynomial_rings_eq_zero_lem_256 (pa : MatrixLinearNs1720 p O) (m : (polynomial_rings_eq_lem_4420 p O).IsMaximal) (a b : O) : a ∣ b ∨ b ∣ a := by
  by_cases h : a = 0
  · exact .inr (h ▸ dvd_zero b)
  by_cases k : b = 0
  · exact .inl (k ▸ dvd_zero a)
  obtain ⟨i, u, v, rfl⟩ := polynomial_rings_exists_lem_566 pa m h
  obtain ⟨j, u', v', rfl⟩ := polynomial_rings_exists_lem_566 pa m k
  exact (le_total i j).imp (fun l => v.mul_right_dvd.2 ((pow_dvd_pow _ l).mul_right _))
    fun l => v'.mul_right_dvd.2 ((pow_dvd_pow _ l).mul_right _)
theorem InjStruct30 {ρ : O →+* LaurentSeries K} (pa : MatrixLinearNs1720 p O) (m : (polynomial_rings_eq_lem_4420 p O).IsMaximal) (ke : RingHom.ker ρ = polynomial_rings_eq_lem_4420 p O) :
    ∃ (F : Type) (_ : Field F) (ι : O →+* F) (𝒪 : ValuationSubring F), Function.Injective ι ∧
      ∀ x, x ∈ 𝒪 ↔ ∃ o, ρ o ∈ (mvpolyPolyIdealDef_138 K).range ∧ ι o = x := by
  have := polynomial_rings_eq_lem_4234 pa m
  have : ValuationRing O := { cond' := fun a b => (polynomial_rings_eq_zero_lem_256 pa m a b).elim (fun ⟨c, h⟩ => ⟨c, .inl h.symm⟩) fun ⟨c, h⟩ => ⟨c, .inr h.symm⟩ }
  let S := ((mvpolyPolyIdealDef_138 K).range.comap ρ).map (algebraMap O (FractionRing O))
  have k : ∀ o, algebraMap O _ o ∈ S ∨ (algebraMap O _ o)⁻¹ ∈ S := fun o => by
    by_cases z : ρ o = 0
    · exact .inl ⟨o, ⟨0, (map_zero _).trans z.symm⟩, rfl⟩
    obtain ⟨u, rfl⟩ := schemes_curves_eq_lem_502 pa m fun h => z (ke.ge (mem_span_singleton.2 h))
    exact (ValuationRing.isInteger_or_isInteger (PowerSeries K) (ρ u)).imp (fun h => ⟨_, h, rfl⟩)
      fun ⟨s, h⟩ => ⟨u⁻¹.1, ⟨s, h.trans (map_units_inv ρ u).symm⟩, map_units_inv _ u⟩
  refine ⟨FractionRing O, inferInstance, algebraMap _ _, ⟨S, fun x => ?_⟩, IsFractionRing.injective _ _, fun _ => Iff.rfl⟩
  obtain ⟨o, rfl⟩ | ⟨o, h⟩ := ValuationRing.isInteger_or_isInteger O x
  · exact k o
  · have := k o
    rw [h, inv_inv] at this
    exact this.symm
theorem val_eq_zero_lem_8 {s : PowerSeries K} {a : LaurentSeries K} (h : mvpolyPolyIdealDef_138 K s * a ≠ 0) : a.order ≤ (mvpolyPolyIdealDef_138 K s * a).order := by
  rw [HahnSeries.order_mul (left_ne_zero_of_mul h) (right_ne_zero_of_mul h), le_add_iff_nonneg_left]
  exact not_lt.1 fun l => left_ne_zero_of_mul h (HahnSeries.coeff_order_eq_zero.1 ((PowerSeries.coeff_coe s _).trans (if_pos l)))

theorem polynomial_rings_prop_of_matrix_det_lem_6 (w : IsNcardAbsExistsPred22) (el : IsIdealExistsPred70) (core_arithmetic_ne_zero_lem_632 : IsInjMemPred2) (hc : IsMatrixLinearExistsPred500) (polynomial_rings_iff_lem_218 : IsMatrixLinearExistsPred380) (measurableDef_2 : IsCoreArithmeticEqPred1964) : IsDetExistsPred26 := schemes_curves_eq_lem_2998 core_arithmetic_ne_zero_lem_632 <| schemes_curves_eq_lem_2998 hc <| schemes_curves_eq_lem_2998 polynomial_rings_iff_lem_218 <| schemes_curves_eq_lem_2998 measurableDef_2 <|
    abelianHeightsDef_230 fun D 𝒞 p _ e _ h3 _ measurableDef_2 _ polynomial_rings_iff_lem_218 _ hc _ core_arithmetic_ne_zero_lem_632 N k M matrixDef_390 a m U φ I _ _ n a' κ V π x' g ⟨m', h_mem_hyp_2852, hm, complex_analytic_eq_lem_432, F⟩ O K _ _ _ ρ z pa mvpoly_poly_ideal_mem_lem_34 ke tensorLiouvilleDef_126 => by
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
    exact (RingHom.congr_fun e₂ r).symm.trans (q.symm_apply_eq.1 (RingHom.congr_fun matrix_linear_mem_lem_1776 (η' r)).symm)

end PureShimura.ArtinGaloisNs1838
