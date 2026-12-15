import Proofs.SchemesCurves.ArtinGaloisNs780SchemesCurvesLt

namespace Arithmetic2.ArtinGaloisNs780
open Arithmetic2.CoreArithmeticNs2070

namespace PolynomialRingsNs712
variable {κ : Type} [Field κ] {G : PolynomialRingsNs712 κ} {t : κ}

theorem core_arithmetic_le_lem_2090 {X y y' : κ} (hX : G.H t 4 X) (hy : G.H t 3 y) (hy' : G.H t 3 y') (e : t ^ 3 * X = t ^ 7 * y + y') :
    ∃ n1 ∈ G.C, ∃ polynomial_rings_not_lem_24 ∈ G.C, X = n1 * t ^ 4 + polynomial_rings_not_lem_24 := by
  have e1 : y' = t ^ 3 * (X + t ^ 4 * y) := by linear_combination -e - t ^ 7 * y * G.two
  have g1 : G.H t 7 (X + t ^ 4 * y) := (hX.add (H.coeff_abs_eq_zero_lem.pow 4 |>.mul hy)).mono (by norm_num)
  have h0 : G.H t 0 (X + t ^ 4 * y) := witt_subspace_prop_lem_2 (n := 3) (j := 0) (core_arithmetic_eq_lem_3956 3) g1 hy' e1
  have matrix_linear_eq_lem_9940 : X + (X + t ^ 4 * y) = t ^ 4 * y := by linear_combination X * G.two
  have hy0 : G.H t 0 y := witt_subspace_prop_lem_2 (n := 4) (j := 0) (core_arithmetic_eq_lem_3956 4) hy ((hX.add h0).mono (by norm_num)) matrix_linear_eq_lem_9940
  exact ⟨y, hy0.toC, X + t ^ 4 * y, h0.toC, by linear_combination -(t ^ 4 * y) * G.two⟩

theorem core_arithmetic_exists_lem_880 {r1 r2 μ y y' : κ} (hr1 : G.H t 2 r1) (norm_le_lem_480 : G.H t 2 r2) (val_fld_852 : μ ∈ G.C) (hy : G.H t 3 y)
    (hy' : G.H t 3 y') (e : t ^ 3 * (μ * t ^ 2 + r1 + t ^ 2 * r2) = t ^ 7 * y + y') :
    ∃ j ∈ G.C, ∃ n1 ∈ G.C, ∃ polynomial_rings_not_lem_24 ∈ G.C, r1 = j * t ^ 2 + polynomial_rings_not_lem_24 ∧ r2 = n1 * t ^ 2 + (j + μ) := by
  have mvpolyPolyDef_502 : G.H t 4 (μ * t ^ 2 + r1 + t ^ 2 * r2) :=
    ((((H.mvpoly_poly_eq_lem_10 val_fld_852).mul (H.coeff_abs_eq_zero_lem.pow 2)).add hr1).add ((H.coeff_abs_eq_zero_lem.pow 2).mul norm_le_lem_480)).mono (by norm_num)
  obtain ⟨n1, d1, polynomial_rings_not_lem_24, d2, zmodDef_180⟩ := core_arithmetic_le_lem_2090 mvpolyPolyDef_502 hy hy' e
  have e1 : r1 + polynomial_rings_not_lem_24 = t ^ 2 * (n1 * t ^ 2 + r2 + μ) := by
    linear_combination zmodDef_180 + (polynomial_rings_not_lem_24 - t ^ 2 * r2 - μ * t ^ 2) * G.two
  have g2 : G.H t 4 (n1 * t ^ 2 + r2 + μ) := ((((H.mvpoly_poly_eq_lem_10 d1).mul (H.coeff_abs_eq_zero_lem.pow 2)).add norm_le_lem_480).add (H.mvpoly_poly_eq_lem_10 val_fld_852)).mono (by norm_num)
  have hj := (witt_subspace_prop_lem_2 (n := 2) (j := 0) (core_arithmetic_eq_lem_3956 2) g2 ((hr1.add (H.mvpoly_poly_eq_lem_10 d2)).mono (by norm_num)) e1).toC
  exact ⟨_, hj, n1, d1, polynomial_rings_not_lem_24, d2, by linear_combination e1 - polynomial_rings_not_lem_24 * G.two,
    by linear_combination -(n1 * t ^ 2 + μ) * G.two⟩
end PolynomialRingsNs712

theorem artin_galois_le_lem_2354 (p q : ℝ) : convex_measure_le_lem_54 p * convex_measure_le_lem_54 q = convex_measure_le_lem_54 (p + q) := by
  unfold convex_measure_le_lem_54; rw [← Real.rpow_add two_pos]; congr 1; ring

variable {K : Type} {F : Type} [NormedField K] [Field F] [Algebra K F] {t : F} [CoreArithmeticTypeclass2 K t]
local notation "A" => coreArithmeticDef_1030 K t
local notation "T" => coeff_abs_eq_zero_lem K t

namespace CoreArithmeticNs104
variable (C : CoreArithmeticNs104 K t)
include C

theorem core_arithmetic_exists_lem_204 {k₀ k k' : A} (c0 : ArtinGaloisNs2926 k₀) (coreArithmeticDef_926 : ArtinGaloisNs2926 k) (h_computable_hyp_40 : ArtinGaloisNs2926 k') :
    ∃ y y', SchemesCurvesNs400 3 y ∧ SchemesCurvesNs400 3 y' ∧ k₀ * C.x * C.z ^ 9 - (T ^ 7 * y + y') =
      -((C.z ^ 8 - k * T ^ 8 - k') * (C.p - k₀ * C.x * C.z)) := by
  have convexMeasureDef_464 := C.convexMeasureDef_464
  have submoduleZmodDef_2 := C.submoduleZmodDef_2
  have gp := C.gp
  have val_fld_5336 := C.val_fld_5336
  have val_fld_1648 := C.val_fld_1648
  refine ⟨-(C.z * (T * C.x' - C.x * C.t')) - k * T * (C.p - k₀ * C.x * C.z),
    C.x * C.z' + C.p - k' * (C.p - k₀ * C.x * C.z), by gg, by gg, ?_⟩
  linear_combination C.artinGaloisDef_44

theorem core_arithmetic_exists_lem_1340 {k₀ k k' : A} (c0 : ArtinGaloisNs2926 k₀) (coreArithmeticDef_926 : ArtinGaloisNs2926 k) (h_computable_hyp_40 : ArtinGaloisNs2926 k') :
    ∃ y y', SchemesCurvesNs400 3 y ∧ SchemesCurvesNs400 3 y' ∧ k₀ * C.x ^ 9 * C.z - (T ^ 7 * y + y') =
      -((C.z ^ 8 - k * T ^ 8 - k') * (C.p - k₀ * C.x * C.z)) := by
  have convexMeasureDef_464 := C.convexMeasureDef_464
  have submoduleZmodDef_2 := C.submoduleZmodDef_2
  have gp := C.gp
  have val_fld_5336 := C.val_fld_5336
  have val_fld_1648 := C.val_fld_1648
  refine ⟨-(C.z * (T * C.x' - C.x * C.t')) + T * C.p - (k + 1) * T * (C.p - k₀ * C.x * C.z),
    C.x * C.z' - (k' - 1) * (C.p - k₀ * C.x * C.z), by gg, by gg, ?_⟩
  linear_combination C.artinGaloisDef_44 + k₀ * C.x * C.z * C.eq

theorem tendstoDef (k₀ k k' : A) (h1 : polynomial_rings_eq_lem_2 (C.z ^ 8 - k * T ^ 8 - k') ≤ convex_measure_le_lem_54 (7 / 4)) (h2 : polynomial_rings_eq_lem_2 (C.p - k₀ * C.x * C.z) ≤ convex_measure_le_lem_54 (3 / 2)) :
    polynomial_rings_eq_lem_2 (-((C.z ^ 8 - k * T ^ 8 - k') * (C.p - k₀ * C.x * C.z))) ≤ convex_measure_le_lem_54 (13 / 4) := by
  rw [schemes_curves_eq_lem_2264]
  calc _ ≤ _ := abs_le_lem_2278 _ _
    _ ≤ convex_measure_le_lem_54 (7 / 4) * convex_measure_le_lem_54 (3 / 2) := mul_le_mul h1 h2 (sum_exists_lem_68 _) (polynomial_rings_lt_lem_236 _).le
    _ = convex_measure_le_lem_54 (13 / 4) := by rw [artin_galois_le_lem_2354]; norm_num

theorem core_arithmetic_exists_lem_22 {k₀ k k' : A} (c0 : ArtinGaloisNs2926 k₀) (coreArithmeticDef_926 : ArtinGaloisNs2926 k) (h_computable_hyp_40 : ArtinGaloisNs2926 k')
    (h1 : polynomial_rings_eq_lem_2 (C.z ^ 8 - k * T ^ 8 - k') ≤ convex_measure_le_lem_54 (7 / 4)) (h2 : polynomial_rings_eq_lem_2 (C.p - k₀ * C.x * C.z) ≤ convex_measure_le_lem_54 (3 / 2)) :
    (∃ y y', SchemesCurvesNs400 3 y ∧ SchemesCurvesNs400 3 y' ∧ polynomial_rings_eq_lem_2 (k₀ * C.x * C.z ^ 9 - (T ^ 7 * y + y')) ≤ convex_measure_le_lem_54 (13 / 4)) ∧
    ∃ y y', SchemesCurvesNs400 3 y ∧ SchemesCurvesNs400 3 y' ∧ polynomial_rings_eq_lem_2 (k₀ * C.x ^ 9 * C.z - (T ^ 7 * y + y')) ≤ convex_measure_le_lem_54 (13 / 4) := by
  obtain ⟨y, y', g, g', e⟩ := C.core_arithmetic_exists_lem_204 c0 coreArithmeticDef_926 h_computable_hyp_40
  obtain ⟨u, u', f, f', e'⟩ := C.core_arithmetic_exists_lem_1340 c0 coreArithmeticDef_926 h_computable_hyp_40
  exact ⟨⟨y, y', g, g', by rw [e]; exact C.tendstoDef k₀ k k' h1 h2⟩, u, u', f, f', by rw [e']; exact C.tendstoDef k₀ k k' h1 h2⟩
end CoreArithmeticNs104

end Arithmetic2.ArtinGaloisNs780
