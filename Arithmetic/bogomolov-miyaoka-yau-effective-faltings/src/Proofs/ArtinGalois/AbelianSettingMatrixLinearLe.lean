import Proofs.CoreArithmetic.AbelianSettingArtinGaloisNs2900
import Proofs.SchemesCurves.AbelianSettingPolynomialRingsEq
import Proofs.ArtinGalois.AbelianSettingArtinGaloisEqPart3
import Proofs.CoreArithmetic.EffectiveFormWittSubspaceLe

namespace AbelianSetting

open CategoryTheory AlgebraicGeometry MonObj NumberField Height Module MvPolynomial Corollaries.LogCotangent
  Arithmetic2.V.EffectiveForm

namespace ArtinGaloisNs1722

theorem matrix_linear_le_lem_2 {G G' : ℕ → ℕ} (matrix_eq_zero_lem_168 : CoreArithmeticNs78 1 G G') (g : ℕ) : G (G g) ≤ G' g :=
  matrix_eq_zero_lem_168.lift.le (i := 2) le_rfl (by norm_num)

theorem polynomial_rings_le_lem_68 {G G' : ℕ → ℕ} (matrix_eq_zero_lem_168 : CoreArithmeticNs78 1 G G') {g d e : ℕ} {h Z L : ℝ} (hh : 0 ≤ h) (hL : 1 ≤ L)
    (hz : ((e : ℝ) - 1 / ((G g : ℕ) + 1 : ℝ)) * h ≤ Z + (wittSubspaceDef_390 G (G g) d : ℝ) * L) :
    ((e : ℝ) - 1 / (g + 1 : ℝ)) * h ≤ Z + (G' (g + d) : ℝ) * L := by
  have hG := matrix_eq_zero_lem_168.1
  have h_le_hyp_13138 : (g : ℝ) ≤ (G g : ℕ) := by exact_mod_cast (hG.core_arithmetic_le_lem_36 g).le
  have hε : 1 / ((G g : ℕ) + 1 : ℝ) ≤ 1 / (g + 1 : ℝ) :=
    one_div_le_one_div_of_le (by positivity) (by linarith)
  have hc : wittSubspaceDef_390 G (G g) d ≤ G' (g + d) := by
    have h1 : G g ≤ G^[1] (g + d) := hG.1 (by omega)
    have h2 : d ≤ G^[1] (g + d) := (hG.core_arithmetic_le_lem_262 1 (g + d)).trans' (by omega)
    have h3 : G (G g + d) ≤ G^[3] (g + d) := hG.abelian_heights_le_lem_2 (hG.log_le_lem_14 h1 h2)
    exact matrix_eq_zero_lem_168.lift.le h3 (by norm_num)
  have hc' : (wittSubspaceDef_390 G (G g) d : ℝ) ≤ G' (g + d) := by exact_mod_cast hc
  calc ((e : ℝ) - 1 / (g + 1 : ℝ)) * h ≤ ((e : ℝ) - 1 / ((G g : ℕ) + 1 : ℝ)) * h :=
        mul_le_mul_of_nonneg_right (by linarith) hh
    _ ≤ Z + (wittSubspaceDef_390 G (G g) d : ℝ) * L := hz
    _ ≤ Z + (G' (g + d) : ℝ) * L := by gcongr

theorem discr_log_abs_le_lem_24 (F : Type) [Field F] [NumberField F] : 1 ≤ 1 + Real.log |(discr F : ℝ)| := by
  have h : (1 : ℝ) ≤ |(discr F : ℝ)| := by
    rw [← Int.cast_abs]
    exact_mod_cast Int.one_le_abs (discr_ne_zero F)
  have := Real.log_nonneg h
  linarith

end ArtinGaloisNs1722

open SchemesCurvesNs818 MatrixLinearNs2172 ArtinGaloisNs1722 SchemesCurvesNs834 in
theorem artin_galois_eq_lem_9796 : ArtinGaloisNs1722 := by
  intro val_fld_2044 presentation core_arithmetic_eq_lem_16682 artin_galois_exists_lem_614 convex_measure_eq_of_cont_lem_46 G G' matrix_eq_zero_lem_168 resize core_arithmetic_eq_lem_20108 g K _ θ A r c hc s e hs hsS coeff_ne_zero_of_val_lem h_step_hyp_26672
  obtain ⟨n, ρ, ω, G₁, f, _, _, _, _, _, hρ, span, closed, hΛ, h_step_hyp_17138, _, _, hf⟩ :=
    matrix_linear_prop_lem val_fld_2044 presentation core_arithmetic_eq_lem_16682 resize hc
  have hirr := polynomial_rings_prop_lem_1138 core_arithmetic_eq_lem_16682 hρ hΛ hf
  obtain ⟨MvpolyPolyStruct378, _, _, o, ξ, h_step_hyp_59752, h_step_hyp_7446, hadj, hξ⟩ := mvpoly_poly_eq_zero_lem_108 (E := Algebraic2) hρ hirr
  have h_mem_hyp_992 : ∀ (q : MvPolynomial (Fin (r + 1)) K) (m : ℕ), q.IsHomogeneous m →
      (aeval ξ q = 0 ↔ ∀ y : Fin (r + 1) → Algebraic2, MatrixLinearNs134 ρ y → aeval y q = 0) :=
    fun q m hq => artin_galois_eq_zero_of_mvpoly_poly_lem_80 hρ hirr h_step_hyp_59752 hξ hq
  have hgen := artin_galois_eq_lem_10544 (ω := ω) hρ hΛ h_step_hyp_59752 h_step_hyp_7446 hadj h_mem_hyp_992
  have matrix_linear_eq_lem_10524 := polynomial_rings_iff_lem_156 hρ hΛ hf
  have h_ne_zero_hyp_1376 : aeval ξ s ≠ 0 := by
    obtain ⟨P, y, hy, hsy⟩ := coeff_ne_zero_of_val_lem
    exact fun h => hsy ((h_mem_hyp_992 s e hs).1 h y ((matrix_linear_eq_lem_10524 y).1 ⟨P, hy⟩))
  have h_step_hyp_15110 : ω.CombinatoricsGraphNs10 ξ s := fun b _ hb => matrix_linear_prop_of_mvpoly_poly_lem_4 hρ (hξ b hb) hs fun g m hg hgs j => by
    obtain ⟨t, ht⟩ := h_step_hyp_26672 g m hg (fun P y hy hsy => hgs y ((matrix_linear_eq_lem_10524 y).1 ⟨P, hy⟩) hsy) j
    exact ⟨t, fun y hy h_step_hyp_59288 => by obtain ⟨P, hP⟩ := (matrix_linear_eq_lem_10524 y).2 hy; exact ht P y hP h_step_hyp_59288⟩
  have h_eq_hyp_1240 := artin_galois_exists_lem_614 K r (Fin n) ρ hρ ω G₁ span closed MvpolyPolyStruct378 o ξ hgen hΛ Unit (fun _ => s) (fun _ => ⟨e, hs⟩)
    ⟨(), h_ne_zero_hyp_1376⟩
  have h_eq_hyp_5008 := convex_measure_eq_of_cont_lem_46 K r (Fin n) ρ hρ ω G₁ span closed MvpolyPolyStruct378 o ξ hgen hΛ
  obtain ⟨q, m, h_mem_hyp_2486, hq, h_eq_hyp_4006, h⟩ := core_arithmetic_eq_lem_20108 (G g) K θ r (Fin n) ρ hρ ω G₁ span closed h_step_hyp_17138 MvpolyPolyStruct378 o ξ hgen h_eq_hyp_5008 s e hs
    (polynomial_rings_prop_lem_1226 (matrix_eq_zero_lem_168.1.core_arithmetic_le_lem_36 g).le hsS) h_step_hyp_15110 h_eq_hyp_1240
  refine ⟨q, m, polynomial_rings_prop_lem_1226 (matrix_linear_le_lem_2 matrix_eq_zero_lem_168 g) h_mem_hyp_2486, hq, ?_, fun F _ h_le_hyp_5402 P z hz => ?_⟩
  · by_contra hno
    push_neg at hno
    exact h_eq_hyp_4006 ((h_mem_hyp_992 q m hq).2 fun y hy => by obtain ⟨P, hP⟩ := (matrix_linear_eq_lem_10524 y).2 hy; exact hno P y hP)
  letI : Algebra K F := (IntermediateField.inclusion h_le_hyp_5402).toRingHom.toAlgebra
  haveI : IsScalarTower K F Algebraic2 := IsScalarTower.of_algebraMap_eq fun _ => rfl
  haveI : IsAlgClosure F Algebraic2 := ⟨inferInstance, Algebra.IsAlgebraic.tower_top (K := ℚ) F⟩
  rcases h F Algebraic2 z (f (.ofMul P)) ((hf P _).2 hz) with ⟨H, hH, hb⟩ | hz'
  · refine .inl ⟨matrixLinearDef_40 f H, ?_, fun b hb' y hy => ?_⟩
    · exact Infinite.of_injective (β := H) (fun h => ⟨(f.symm h.1).toMul, by simp [schemes_curves_iff_of_ideal_scheme_lem_32, h.2]⟩)
        fun h h' e => Subtype.ext (f.symm.injective (by simpa using congrArg (fun x => Additive.ofMul x.1) e))
    · have hPb := hb _ ((schemes_curves_iff_of_ideal_scheme_lem_32 f H b).1 hb')
      rw [← map_add, ← ofMul_mul] at hPb
      exact (tensor_liouville_iff_of_mvpoly_poly_lem_6 ((hf _ _).2 hy) hq).1 (hPb ())
  · rw [schemes_curves_eq_zero_lem_146 hΛ, mul_zero, add_zero] at hz'
    exact .inr (polynomial_rings_le_lem_68 matrix_eq_zero_lem_168 (logHeight_nonneg z) (discr_log_abs_le_lem_24 F) hz')

end AbelianSetting
