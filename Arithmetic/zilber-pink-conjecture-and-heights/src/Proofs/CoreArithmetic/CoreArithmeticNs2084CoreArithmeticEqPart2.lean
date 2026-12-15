import Proofs.CoreArithmetic.CoreArithmeticNs2084CoreArithmeticNs1236
import Proofs.ArtinGalois.CoreArithmeticNs3352PolyIffInj
import Proofs.PolynomialRings.ArtinGaloisNs1838PolynomialRingsEq
import Proofs.ArtinGalois.TensorLiouvilleNs180MatrixDetExists
import Proofs.CoreArithmetic.SchemesCurvesNs592CoreArithmeticLtPart2
import Proofs.CoreArithmetic.XCoreArithmeticExists
set_option synthInstance.maxSize 9999
set_option exponentiation.threshold 999
set_option linter.all false
variable [PureShimuraBounds.CoreArithmeticNs3352.MvpolyPolyStruct20]
set_option autoImplicit false
noncomputable section
namespace PureShimura.ArtinGaloisNs1838.CoreArithmeticNs2084
open Matrix CoreArithmeticNs1734 CoreArithmeticNs1734.CoreArithmeticNs2402 CoreArithmeticNs1734.K CoreArithmeticNs1734.X SchemesCurvesNs592 IsLocalRing
open Lie (MatrixLinearNs34)
open CoreArithmeticNs3762 (ArtinGaloisNs3002 mvpoly_poly_eq_lem_4 coeff_deg_sum_mem_lem Over)
open MatrixLinearNs1452 (G T)
open MatrixLinearNs1452.CoreArithmeticNs1874 (combinatorics_graph_mem_lem_60)
variable {D : PolynomialRingsNs280} {𝒞 : D.LinearRecurrenceNs6} {p : ℕ} [Fact p.Prime] {e : ConvexMeasureNs1330 D 𝒞 p} {A : Type} [CommRing A] {L L' L'' M : ℕ} {a : CoreArithmeticNs3552 e L} {b : CoreArithmeticNs3552 e L'}
  {c : CoreArithmeticNs3552 e L''} {α β θ : CoreArithmeticNs1920 D.n ℚ} {y : IsPolynomialRingsEqPred490 D.n ℝ} {E E' : ArtinGaloisNs1316 e} {ξ : a.R →+* e.w.V}
theorem core_arithmetic_eq_lem_6866 (k : CoreArithmeticNs1752 (h_step_hyp_11836 := (PureShimuraBounds.Y.convex_measure_le_lem_54 4)) (Sₜ := PureShimuraBounds.Y.CoreArithmeticNs2664.top) WittSubspaceNs754) (aut : MatrixLinearNs1452.IsCoreArithmeticIffPred38) : CoreArithmeticNs1752 (h_step_hyp_11836 := (PureShimuraBounds.Y.convex_measure_le_lem_54 5)) (Sₜ := PureShimuraBounds.Y.CoreArithmeticNs2664.top) CoreArithmeticNs1236 := PureShimura.CoreArithmeticNs1734.X.CoreArithmeticNs1752.up ( (k.core_arithmetic_eq_lem_264 (core_arithmetic_exists_lem_334 (h_step_hyp_34174 := PureShimuraBounds.Y.convex_measure_le_lem_54 3) (h_step_hyp_34014 := .top) (Q := fun H c _ => CoreArithmeticNs1482 H c) fun _ _ _ σ =>
  (core_arithmetic_lt_lem_484 aut σ).core_arithmetic_eq_lem_240 fun _ h => ⟨h.1, fun _ => h.2⟩)).mono fun _ ⟨κ, c, l, u⟩ => ⟨κ, c, core_arithmetic_eq_of_prime_lem_112 combinatorics_graph_prop_lem_2 l (SchemesCurvesNs592.matrix_linear_eq_lem_128 κ.matrix_linear_eq_lem_7568), u⟩)
namespace CoreArithmeticNs1236
variable (κ : CoreArithmeticNs1236 e)
include κ
end CoreArithmeticNs1236
theorem core_arithmetic_eq_lem_4788 (k : CoreArithmeticNs1752 (h_step_hyp_11836 := (PureShimuraBounds.Y.convex_measure_le_lem_54 4)) (Sₜ := PureShimuraBounds.Y.CoreArithmeticNs2664.top) WittSubspaceNs754) (aut : MatrixLinearNs1452.IsCoreArithmeticIffPred38) (lb : MatrixLinearNs1452.IsCoreArithmeticExistsPred184) (reg : MatrixLinearNs1452.IsIdealExistsPred60) (normSumDef_16 : TensorLiouvilleNs180.IsMatrixDetExistsPred40) : IsPolynomialRingsExistsPred20 := PureShimura.CoreArithmeticNs1734.CoreArithmeticNs3250.up ( ((core_arithmetic_eq_lem_6866 k aut).core_arithmetic_eq_lem_264 ((core_arithmetic_exists_lem_334 lb).core_arithmetic_eq_lem_264
    ((core_arithmetic_exists_lem_334 reg).core_arithmetic_eq_lem_264 normSumDef_16))).mono fun {D _ p _} e ⟨κ, ⟨_, l₁, lb⟩, ⟨_, l₂, reg⟩, normSumDef_16⟩ M matrixDef_390 a ha θ y E l ξ g hg o ⟨pp, fx, fr, dg, sp, matrix_linear_le_lem_2040, pm⟩ => by
  obtain ⟨M', -, c, hc, η, g₁, η', g₂, ζ, E', o₁, o₂, rfl, e₂, core_arithmetic_eq_lem_3926⟩ := κ.submodule_abs_le_of_matrix_lem matrixDef_390 ha o pp fx
  obtain ⟨_, u₀, inf_place_fld_8⟩ := κ.core_arithmetic_ne_zero_lem_632
  have v1 : ∀ i, e.H.wt i ≠ 0 → IsUnit (l i - 1) := fun i h => let ⟨j, z⟩ := combinatorics_graph_exists_lem_186 e.hH.1 h; matrix_linear_le_lem_2040 j z ▸ sp i j (z ▸ h)
  have v2 : ∀ i, e.H.wt i ≠ 0 → IsUnit (e.ι (l i) - 1) := fun i h => by simpa using (v1 i h).map e.ι
  have artinGaloisDef_260 := linear_recurrence_eq_lem_954 (matrix_linear_eq_lem_2590 o₂) (inv_eq_right_inv g₁.mul_inv ▸ linear_recurrence_eq_lem_872 (matrix_linear_eq_lem_2590 o₁))
  obtain ⟨t, ht, k, hk, e₃, e₄⟩ := matrix_linear_eq_zero_lem_376 inf_place_fld_8 (core_arithmetic_eq_lem_15074 u₀ e.ι) (fun η h u g a k b f => by
    simpa using lb ℂ e.w.V (linear_recurrence_exists_lem_90 κ.coeff_nat_deg_sum_iff_lem l₁ (IsDerivExistsPred14 e) fun w => (e.ι w).2) 1 (one_mem _) η h (fun i z _ => u i z) g a k b f) hg (polynomial_rings_prop_lem_392 artinGaloisDef_260 ζ).1 v2
    (matrix_linear_eq_of_ideal_lem o (by rw [Matrix.mul_assoc, Matrix.mul_assoc, ← κ.matrixDef core_arithmetic_le_lem_1308 core_arithmetic_le_lem_1308 o₁ o₂ core_arithmetic_eq_lem_3926 fx e₂ o, ← Matrix.mul_assoc g, dg, ← diagonal_map (map_zero _)]; rfl))
  have fg : ∀ t ∈ T e.H (⊤ : Subring ℂ), CoreArithmeticNs3732 e.H e.μ (t * g) := fun t h => let ⟨_, z⟩ := MatrixLinearNs1452.matrix_linear_exists_lem_568 h; matrix_linear_le_lem_816 (z ▸ schemes_curves_eq_lem_3642 _) ((matrix_linear_iff_lem_1058 e.toPolynomialRingsNs1658).1
    (matrix_linear_prop_lem_2470 e.toPolynomialRingsNs1658 (a.fr _ _ _ o).2.1 ((matrix_linear_ne_zero_lem_240 y).symm ▸ fr) coeff_eq_zero_lem_218 (c := 1) (by rw [one_smul, matrix_mem_lem_142, Matrix.mul_one])))
  obtain ⟨z, rfl⟩ := normSumDef_16 _ c hc ζ (fun j => η' (a.t j) - η (a.t j)) (by
    have h₁ := congrArg ζ.mapMatrix (κ.det_deriv_eq_lem_6 o₁)
    have h₂ := congrArg ζ.mapMatrix (κ.det_deriv_eq_lem_6 o₂)
    simp only [map_mul, RingHom.mapMatrix_apply, Matrix.map_map, ← RingHom.coe_comp, e₂] at h₁ h₂
    have h := congrArg det (congrArg₂ (· - ·) h₂ h₁)
    simp only [← sub_mul, ← mul_sub, det_mul, transpose_map, ← transpose_sub, det_transpose] at h
    have u₁ := c.sumDef_80.map ζ
    rw [RingHom.map_det] at u₁
    have u := (u₁.mul (det_prop_lem_6 CoreArithmeticNs1236.lin_indep_eq_of_matrix_lem (fun c => (abs_le.1 (polynomial_rings_le_lem_1686 e.toPolynomialRingsNs1658 c)).1) CoreArithmeticNs1236.convexMeasureDef_42
      (g' := g₂.1.map ζ) (fun i j h => Subtype.ext ((congrFun₂ e₃ i j).trans (fg t ht i j h))) (IsCoreArithmeticEqPred1214 (matrix_linear_eq_lem_9084 o₁) ζ)
      (((κ.convexMeasureDef_464 e.ι).1.matrix_linear_prop_lem_1686 hk).1.mul (g₁.isUnit.map ζ.mapMatrix)) v2 (by
        rw [← mul_assoc, e₄, mul_assoc, ← Matrix.map_mul, Units.inv_mul_cancel_right])))
    rw [RingHom.map_det]
    convert isUnit_of_mul_isUnit_left (h.symm ▸ u :) using 2
    ext; simp) fun j => ⟨0, by rw [map_zero, map_sub, ← RingHom.comp_apply, e₂, RingHom.comp_apply, sub_self]⟩
  obtain ⟨ρ, r⟩ := κ.rho
  have := κ.matrix_linear_eq_lem_7568.2
  obtain ⟨deriv_coeff_nat_deg_le_lem_2, ε, hε, s, hs, e₅⟩ := combinatorics_graph_prop_of_ideal_inj_lem inf_place_fld_8 u₀ κ.IsMatrixLinearLePred76 (inj_eq_lem_352 e.toLoc) r (fun t h u => (reg _ _ (linear_recurrence_exists_lem_90 κ.coeff_nat_deg_sum_iff_lem l₂ (.id _) fun _ => trivial)).1 t h
    fun i z _ => u i z) (polynomial_rings_prop_lem_392 artinGaloisDef_260 z).1 v1 sp hk ((congrArg (· * k) (diagonal_map (map_zero _))).trans e₄)
  have h_step_hyp_38604 : s.map e.w.V.subtype * t ∈ T e.H ⊤ := mul_mem (tor (κ.convexMeasureDef_464 (IsDerivExistsPred14 e)).2 (matrix_exists_lem_160 ((κ.convexMeasureDef_464 e.ι).1.matrix_linear_prop_lem_1686 (Λ := ⊤) (MatrixLinearNs1452.matrix_linear_ne_zero_lem_222 hs)) _) (by
    obtain ⟨_, rfl⟩ := MatrixLinearNs1452.matrix_linear_exists_lem_568 hs
    rw [diagonal_map (map_zero _)]; exact card_eq_lem_558)) ht
  have e₆ : mvpolyPolyDef_574 e ε = s.map e.w.V.subtype * t * g := by rw [mul_assoc, ← e₃, ← Matrix.map_mul, ← e₅]; rfl
  have h_step_hyp_14492 : CoreArithmeticNs3732 e.H e.μ ε := fun i j h => matrix_inj_eq_lem_10 (((congrFun₂ e₆ i j).trans (fg _ h_step_hyp_38604 i j h)).trans (map_zero _).symm)
  refine ⟨z.comp η, ε, _, h_step_hyp_38604, rfl, κ.polynomial_rings_le_lem_456 hε, h_step_hyp_14492, e₆, fun P hP => ?_⟩
  obtain ⟨d, cd, hθ⟩ := pp
  obtain ⟨Q, hQ⟩ := κ.matrix_linear_exists_lem_1400 hc κ.matrix_linear_eq_lem_7568 κ.ideal_mem_lem_64 z
  have cm := matrix_eq_lem_252 (matrix_eq_lem_2564 (matrix_eq_lem_1006 z) (κ.matrix_linear_eq_lem_13480 hc κ.matrix_linear_eq_lem_7568 κ.ideal_mem_lem_64 ha cd (matrix_iff_lem_14 hθ.1) o₁ hQ hP))
    (κ.matrix_linear_eq_lem_13480 hc κ.matrix_linear_eq_lem_7568 κ.ideal_mem_lem_64 ha cd hθ o₂ hQ ((core_arithmetic_dvd_lem_90 e₂ : z.comp η' = z.comp η) ▸ hP))
  have e₇ : ε * (g₂.1.map z * g₁⁻¹.1.map z) = diagonal l * ε := Matrix.map_injective (inj_eq_lem_352 e.toLoc) (by
    obtain ⟨_, rfl⟩ := MatrixLinearNs1452.matrix_linear_exists_lem_568 hs
    simp only [← Matrix.map_mul (f := z), Matrix.map_mul (f := e.ι), e₅, diagonal_map (map_zero e.ι)]
    rw [← mul_assoc, commute_diagonal, mul_assoc, mul_assoc, e₄]; rfl)
  obtain ⟨g₀, a₀, rfl⟩ := κ.ideal_eq_lem_368 ha κ.matrix_linear_eq_lem_7568 κ.ideal_mem_lem_64 hP
  have h_eq_hyp_7986 := core_arithmetic_eq_lem_4420 κ.convexMeasureDef_860 hε
  have γ := κ.tac_step_4 κ.matrix_linear_eq_lem_7568
  have sq := γ.witt_subspace_eq_lem_622 (p := p) (IsCoreArithmeticEqPred1214 h_step_hyp_14492 e.artinGaloisDef_1360)
  have c₁ : ConvexMeasureCellNs6 e.artinGaloisDef_1360 (coeffDef_30 p e.H e.μ _ * g₀) (coeffDef_30 p e.H e.μ _ * (mvpolyPolyDef_12 p e.H e.μ (ε.map e.artinGaloisDef_1360) * g₀ * ε⁻¹)) ε := by
    rw [ConvexMeasureCellNs6, mul_assoc, nonsing_inv_mul_cancel_right _ _ (det_eq_of_matrix_lem_126 h_eq_hyp_7986), ← mul_assoc, ← sq, mul_assoc]
  have h_mem_hyp_4186 := linear_recurrence_eq_lem_954 (linear_recurrence_eq_lem_954 (γ.matrix_linear_eq_lem_12074 κ.matrix_linear_eq_lem_7568.1 (polynomial_rings_prop_lem_392 h_eq_hyp_7986 _) sq) a₀) (linear_recurrence_eq_lem_872 h_eq_hyp_7986)
  generalize mvpolyPolyDef_12 p e.H e.μ _ * g₀ * ε⁻¹ = u at c₁ h_mem_hyp_4186
  have e₈ : diagonal (e.artinGaloisDef_1360 ∘ l) * u = u * diagonal l := matrix_eq_lem_2368 (H := e.H) (μ := e.μ) κ.matrix_linear_eq_lem_7568.1 (h_eq_hyp_7986.1.1.mul_right_cancel (by
    have := matrix_eq_lem_252 cm c₁
    rw [e₇, ConvexMeasureCellNs6, Matrix.map_mul, mul_assoc _ _ (_ * g₀), ← c₁, diagonal_map (map_zero _)] at this
    rw [← mul_assoc, coeffDef_30, commute_diagonal, ← coeffDef_30, ← mul_assoc, mul_assoc _ _ ε, mul_assoc _ _ ε, this]
    simp only [mul_assoc]; rfl))
  refine ⟨u, ⟨h_mem_hyp_4186.1, fun i j h => core_arithmetic_iff_lem_902.2 ?_⟩, c₁, e₈⟩
  obtain ⟨j', s₁, s₂⟩ := pm i
  have : e.H.wt j' = e.H.wt j := by_contra fun f => (sp _ _ f).ne_zero (sub_eq_zero.2 (mul_left_cancel₀ h (by
    simpa [s₁, mul_comm] using congrFun₂ e₈ i j)))
  have h₁ := e.hH.2.2 i
  rw [s₂, ← e.hH.2.2, this] at h₁
  rw [sub_dotProduct]; omega)
end PureShimura.ArtinGaloisNs1838.CoreArithmeticNs2084
