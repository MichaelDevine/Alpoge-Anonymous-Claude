import Proofs.ComplexAnalytic.ProjectiveVarietiesMvpolyPolyIdeal
import Proofs.MatrixLinear.SchemesCurvesNs568CoreArithmeticNonempty
set_option autoImplicit false

noncomputable section
open MvPolynomial Arithmetic2 Arithmetic2.V.SchemeSetting Arithmetic2.Hyperbolic
namespace ProjectiveVarieties

theorem polynomial_rings_eq_lem_6318 : PolynomialRingsShiftNs → MvpolyPolyNormStruct → SmoothHypersurfaces.MvpolyPolyStruct206 → AnalyticMatrixDetStruct → SmoothHypersurfaces.Below → SmoothHypersurfaces.PolynomialRingsNs246 →
    NormStruct10 := by
  intro core_arithmetic_eq_lem_22208 IsMvpolyPolyCardExistsPred10 poly_eq_of_mvpoly_lem_20 h_step_hyp_21538 h_step_hyp_1504 sys k E J _ _ _ _ _ p A _ τ δ W κ _ a b p0 fg tb du ex pos hb
  have := (algebraMap k ℂ).charZero
  rcases isEmpty_or_nonempty J with _ | _
  · exact ⟨1, 1, one_pos, one_ne_zero, fun _ _ _ j => isEmptyElim j⟩
  have := (Subalgebra.fg_iff_finiteType A).1 fg
  obtain ⟨q, z, Y, T, z0, gen, hx, up, back⟩ := sys k E J p A τ κ a b fg fun j => ⟨(hb j).1, by_contra fun n => by
    obtain ⟨φ, h⟩ := SmoothHypersurfaces.SchemesCurvesNs568.core_arithmetic_nonempty_lem (k := k) (hb j).1
    obtain ⟨B, l⟩ := (hb j).2
    have e : ∀ β, a j β = 0 := fun β => not_not.1 fun r => n ⟨β, r⟩
    exact ((l φ).trans_eq (by simp [e])).not_gt (mul_pos (pos.1 φ) (pow_pos (norm_pos_iff.2 h) 2))⟩
  have matrix_linear_mem_lem_1776 : (z 0 : E) ≠ 0 := fun e => z0 (Subtype.ext e)
  have MatrixLinearNs2180 : (T 0 : E) ≠ 0 := fun e => Y.x_ne 0 (by rw [hx, e, div_zero])
  obtain ⟨ζ, sp, h_step_hyp_4124, h_step_hyp_22388, dom⟩ := core_arithmetic_eq_lem_22208 k E _ p (fun i => (z i : E)) 0 ⟨_, tb⟩ matrix_linear_mem_lem_1776 gen
  obtain ⟨ξ, h_step_hyp_10866, cs⟩ : ∃ ξ : Fin p → E, IsTranscendenceBasis k ξ ∧ ∀ j, (Fin.cons 1 ξ : Fin (p + 1) → E) j = ζ j / ζ 0 := ⟨_, h_step_hyp_22388, SmoothHypersurfaces.SchemesCurvesNs568.computable_eq_lem_6 h_step_hyp_4124⟩
  obtain ⟨B, hB⟩ := up W (fun φ => (pos.1 φ).le) fun j => (hb j).2
  obtain ⟨t, Δ, Z, R, h, ev, polynomial_rings_iff_lem_290, hu, matrix_linear_eq_of_mvpoly_poly_lem_12, sh⟩ := poly_eq_of_mvpoly_lem_20 k E _ p A τ δ ξ
    (Sum.elim Y.x (Sum.elim (fun i => (z i : E) / ζ 0) ![(ζ 0)⁻¹, ζ 0 / T 0])) ⟨Y⟩ fg tb du ex h_step_hyp_10866
  choose mem S hS using hu
  have coreArithmeticDef_2404 : ∀ P : MvPolynomial (Fin p) k, mvpolyPolyDef_778 ξ t (Polynomial.C P) = aeval ξ P := fun P => Polynomial.eval₂_C _ _
  have polynomialRingsDef_244 : ∀ (P : MvPolynomial (Fin p) k) y, abelianHeightsDef_36 (mvpolyPolyMvpolyDef_172 (Polynomial.C P)) y = eval y.1 (map (algebraMap k ℂ) P) := fun P y => by
    rw [mvpolyPolyMvpolyDef_172, Polynomial.map_C, abelianHeightsDef_36, Polynomial.eval₂_C]
  have key : ∀ (F : Polynomial (MvPolynomial (Fin p) k)) (r : R), mvpolyPolyDef_778 ξ t F = aeval ξ Δ * (r : E) →
      ∀ y ∈ Z.matrix_linear_nonempty_lem_12, abelianHeightsDef_36 (mvpolyPolyMvpolyDef_172 F) y = eval y.1 Z.matrix_linear_eq_lem_10600 * ev y r := fun F r e y m => by
    obtain ⟨_, e1⟩ := matrix_linear_eq_of_mvpoly_poly_lem_12 F
    obtain ⟨_, e2⟩ := matrix_linear_eq_of_mvpoly_poly_lem_12 (Polynomial.C Δ)
    rw [← e1 y m, polynomial_rings_iff_lem_290.1, ← polynomialRingsDef_244, ← e2 y m, ← map_mul]
    exact congrArg (ev y) (Subtype.ext (e.trans (congrArg (· * (r : E)) (coreArithmeticDef_2404 Δ).symm)))
  obtain ⟨Q, CoreArithmeticNs3418, hQ⟩ : ∃ Q : Fin (Y.M + 1) → Polynomial (MvPolynomial (Fin p) k), Q 0 = Polynomial.C Δ ∧ ∀ b, mvpolyPolyDef_778 ξ t (Q b) = aeval ξ Δ * Y.x b :=
    ⟨Fin.cons (Polynomial.C Δ) fun i => S (.inl i.succ), rfl, Fin.cases (by rw [Y.x_zero, mul_one]; exact coreArithmeticDef_2404 Δ) fun i => hS (.inl i.succ)⟩
  obtain ⟨G, g1, g2⟩ : ∃ G : Fin (p + 1) → MvPolynomial (Fin p) k, (∀ j, aeval ξ (G j) = ζ j / ζ 0) ∧
      ∀ (y : Fin p → ℂ) j, eval y (map (algebraMap k ℂ) (G j)) = (Fin.cons 1 y : Fin (p + 1) → ℂ) j :=
    ⟨Fin.cons 1 X, fun j => by rw [← cs]; refine Fin.cases ?_ (fun i => ?_) j <;> simp, fun y j => by refine Fin.cases ?_ (fun i => ?_) j <;> simp⟩
  obtain ⟨c, hc⟩ : ∃ c : R, (c : E) = (ζ 0)⁻¹ := ⟨⟨_, mem (.inr (.inr 0))⟩, rfl⟩
  obtain ⟨c', hc'⟩ : ∃ c' : R, (c' : E) = ζ 0 / T 0 := ⟨⟨_, mem (.inr (.inr 1))⟩, rfl⟩
  obtain ⟨x, coreArithmeticDef_1180⟩ : ∃ x : Fin (Y.M + 1) → R, ∀ b, (x b : E) = Y.x b := ⟨fun b => ⟨_, mem (.inl b)⟩, fun _ => rfl⟩
  let ι := Subalgebra.inclusion h
  have matrixLinearDef_936 : ∀ y, ev y (ι (T 0) * c) ≠ 0 := fun y => left_ne_zero_of_mul_eq_one (b := ev y c') (by
    rw [← map_mul, show ι (T 0) * c * c' = 1 from Subtype.ext (by
      show (T 0 : E) * c * c' = 1
      rw [hc, hc']
      field_simp), map_one])
  choose D hD using fun i => IsMvpolyPolyCardExistsPred10 k E _ p ξ t Δ Z (S (.inr (.inl i))) (fun j => Polynomial.C (Δ * G j)) polynomial_rings_iff_lem_290 fun O o => (dom i O o).imp fun j l => by
    have e : mvpolyPolyDef_778 ξ t (Polynomial.C (Δ * G j)) = aeval ξ Δ * (ζ j / ζ 0) := by rw [coreArithmeticDef_2404, map_mul, g1]
    show O.valuation (mvpolyPolyDef_778 ξ t (S _)) ≤ O.valuation (mvpolyPolyDef_778 ξ t (Polynomial.C (Δ * G j)))
    rw [hS, e, map_mul, map_mul]
    refine mul_le_mul' le_rfl ?_
    show O.valuation ((z i : E) / ζ 0) ≤ _
    rw [div_eq_mul_inv, div_eq_mul_inv, map_mul, map_mul]
    exact mul_le_mul' l le_rfl
  obtain ⟨m, s, s0, sec⟩ := h_step_hyp_1504 k E p Y ξ t Δ Z Q (fun y => Real.log (W ((ev y).comp ι) * ‖ev y (ι (T 0) * c)‖ ^ 2)) (|B| * ∑ i, D i) p0 h_step_hyp_10866 polynomial_rings_iff_lem_290 CoreArithmeticNs3418 hQ
    (fun U σ u => by
      obtain ⟨matrix_linear_eq_lem_6810, V, -, hV⟩ := sh U σ u
      exact h_step_hyp_21538 k A p δ W U (fun y => (ev (y, σ y)).comp ι) (fun y => ev (y, σ y) (ι (T 0) * c)) V p0 pos u.1 (fun a => matrix_linear_eq_lem_6810 (ι a)) (matrix_linear_eq_lem_6810 _)
        fun y m => ⟨matrixLinearDef_936 _, hV y m⟩) fun y m => by
      have r : Z.artin_galois_eq_lem_56 (fun b => mvpolyPolyMvpolyDef_172 (Q b)) 1 y = fun b => ev y (x b) := funext fun b => by
        show abelianHeightsDef_36 (mvpolyPolyMvpolyDef_172 (Q b)) y / eval y.1 Z.matrix_linear_eq_lem_10600 ^ 1 = _
        rw [key _ (x b) ((hQ b).trans (by rw [coreArithmeticDef_1180])) y m, pow_one, mul_div_cancel_left₀ _ m.2]
      rw [r]
      refine SmoothHypersurfaces.SchemesCurvesNs568.bound (o := 0) (c := ev y c) (x := fun b => ev y (x b)) (X := fun b => ev y (ι (T b))) (z := fun i => ev y (ι (z i))) (pos.1 _) (matrixLinearDef_936 y)
        (Finset.sum_nonneg fun _ _ => sq_nonneg _) ?_ (fun b => ?_) (hB ((ev y).comp ι)) fun i => SmoothHypersurfaces.SchemesCurvesNs568.witt_subspace_prop_lem_2 (ξ := y.1) m.2 ?_
      · show ev y (x 0) ≠ 0
        rw [show x 0 = 1 from Subtype.ext ((coreArithmeticDef_1180 0).trans Y.x_zero), map_one]
        exact one_ne_zero
      · show _ * ev y (x b) = ev y (ι (T b)) * _
        rw [← map_mul, ← map_mul]
        refine congrArg (ev y) (Subtype.ext ?_)
        show (T 0 : E) * c * x b = T b * c
        rw [coreArithmeticDef_1180, hx]
        field_simp
      · have := hD i y m
        rw [key _ (ι (z i) * c) ((hS _).trans (by
          show _ * ((z i : E) / ζ 0) = _ * ((z i : E) * c)
          rw [hc, div_eq_mul_inv])) y m] at this
        simp only [matrixNormSumDef, polynomialRingsDef_244] at this
        simp only [map_mul, g2, ← polynomial_rings_iff_lem_290.1] at this
        exact this
  refine ⟨m + 1, s * ζ 0 ^ m / (T 0 : E) ^ (m + 1) * z 0, m.succ_pos,
    mul_ne_zero (div_ne_zero (mul_ne_zero s0 (pow_ne_zero _ h_step_hyp_4124)) (pow_ne_zero _ MatrixLinearNs2180)) matrix_linear_mem_lem_1776, fun O o => back O m _ fun i => ?_⟩
  obtain ⟨i', l⟩ := SmoothHypersurfaces.SchemesCurvesNs568.submodule_abs_le_of_matrix_lem O o fun i => (z i : E)
  obtain ⟨j, n⟩ := sec i O o
  have n' : O.valuation (s * Y.x i ^ (m + 1)) ≤ O.valuation ((ζ j / ζ 0) ^ m) := by rw [← cs]; exact n
  refine ⟨i', le_trans ?_ (pow_le_pow_left' (l _ (sp j)) m)⟩
  rw [← map_pow, show s * ζ 0 ^ m / (T 0 : E) ^ (m + 1) * (T i : E) ^ (m + 1) = ζ 0 ^ m * (s * Y.x i ^ (m + 1)) by rw [hx, div_pow]; ring,
    show ζ j ^ m = ζ 0 ^ m * (ζ j / ζ 0) ^ m by rw [div_pow]; field_simp, map_mul, map_mul _ (ζ 0 ^ m)]
  exact mul_le_mul' le_rfl n'

end ProjectiveVarieties
