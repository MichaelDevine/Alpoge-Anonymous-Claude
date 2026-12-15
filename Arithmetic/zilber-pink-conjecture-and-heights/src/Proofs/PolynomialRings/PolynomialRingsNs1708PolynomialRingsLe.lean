import Proofs.SchemesCurves.CMatrixLinearNs2678
import Proofs.PolynomialRings.KCoreArithmeticExists
import Proofs.MatrixLinear.PMatrixLinearEqPart5
import Proofs.LinearRecurrence.MatrixLinearNs2048LinearRecurrenceIff

set_option autoImplicit false
set_option synthInstance.maxSize 9999
set_option synthInstance.maxHeartbeats 400000
noncomputable section
namespace PureShimuraBounds.C.PolynomialRingsNs1708
open Matrix MvPolynomial PureShimura PureShimura.MatrixLinearNs2048 PureShimura.MatrixLinearNs2048.P PureShimuraBounds.K PureShimuraBounds.PolynomialRingsNs274 PureShimuraBounds.K.P
open ArtinGaloisNs1350 (CombinatoricsGraphNs618 ArtinGaloisNs300 AlgebraicNumbers)
open CoreArithmeticNs3762 (WittSubspaceNs8 coeff_deg_sum_mem_lem)
open M (polynomial_rings_eq_lem_4492 MatrixLinearNs14 IsMatrixLinearEqPred1538 IsMultiplicativeSpectrumPoint GeneralPosition IsPolynomialRingsExistsPred142 IsMatrixLinearExistsPred330)
variable {T : CombinatoricsGraphNs618} {m : T.MatrixLinearNs1644} {R R' : ℕ} {ξ : T.X} {ε : T.F →+* ℂ}
theorem polynomial_rings_le_lem_500 (h : MatrixLinearNs14 m R) (l : R ≤ R') : MatrixLinearNs14 m R' :=
  ⟨h.1.trans l, h.2.1.trans l, h.2.2.1.trans l, h.2.2.2.1.trans l, h.2.2.2.2.1.trans l, matrix_linear_eq_lem_5486 h.2.2.2.2.2 l⟩
theorem polynomial_rings_eq_lem_2570 {f : T.R} (h : IsMultiplicativeSpectrumPoint m R f) (l : R ≤ R') : IsMultiplicativeSpectrumPoint m R' f := h.imp fun _ p => ⟨polynomial_rings_eq_lem_1320 p.1 l, p.2⟩
theorem mvpolyPolySumDef (h : GeneralPosition ξ) : ∃ ε, CoreArithmeticNs4008 ξ ε := by
  have v : ∀ f : T.F, f ∈ linearRecurrenceDef_30 T ⊥ ξ := fun f => by
    obtain ⟨j, p, q, dp, dq, e⟩ := (T.matrix_linear_iff_lem_150 (T.φ f)).1 ⟨f, rfl⟩
    by_cases z : q = 0
    · rw [z, map_zero, div_zero, _root_.map_eq_zero] at e
      exact e ▸ zero_mem _
    have z' : T.ev ξ q ≠ 0 := fun e => z (h (e.trans (map_zero _).symm))
    exact ⟨T.ev ξ p / T.ev ξ q, j, p, linear_recurrence_mem_lem_104 p, q, linear_recurrence_mem_lem_104 q, dp, dq, z', by
      rw [e]; exact div_mul_cancel₀ _ fun e => z (inj_eq_lem_352 (e.trans (map_zero _).symm)), div_mul_cancel₀ _ z'⟩
  exact ⟨(linearRecurrenceDef_204 T ⊥ ξ).comp ((RingHom.id _).codRestrict _ v), h, fun f => linear_recurrence_iff_lem_72 ⟨f, v f⟩⟩
theorem matrix_linear_eventually_lem_124 (h : CoreArithmeticNs4008 ξ ε) {f : T.F} {u Φ : T.R} {e : ℕ} (q : T.φ f * T.ι u ^ e = T.ι Φ) : ε f * T.ev ξ u ^ e = T.ev ξ Φ := by
  obtain ⟨j, p, -, r, -, -, -, z, e1, e2⟩ := h.2 f
  have : Φ * r = p * u ^ e := inj_eq_lem_352 (by rw [map_mul, map_mul, map_pow, ← q, ← e1]; ring)
  have := congrArg (T.ev ξ) this
  rw [map_mul, map_mul, map_pow, ← e2] at this
  exact mul_right_cancel₀ z (by rw [this]; ring)
theorem polynomial_rings_eq_lem_1348 (h : MatrixLinearNs14 m R) {f : T.R} (p : IsMultiplicativeSpectrumPoint m R f) (x : T.X) : ArtinGaloisNs2632 ℂ (A 1 R) (polynomial_rings_eq_lem_4492 m x) (T.ev x f) := by
  classical
  obtain ⟨P, p, rfl⟩ := p
  refine poly_nat_deg_eq_lem_22 h.1 h.2.1 (P := MvPolynomial.map (algebraMap AlgebraicNumbers ℂ) P) (Q := C ((1 : ℤ) : ℂ))
    ⟨(Finset.sup_mono (support_map_subset _ P)).trans p.1, fun i => by
      rw [MvPolynomial.coeff_map]; exact coeff_ne_zero_lem_18 _ (p.2 i)⟩ (mvpoly_poly_le_lem_318 (polynomial_rings_le_of_abs_lem_8 (by exact_mod_cast IsCoreArithmeticEqPred2 h.1 (k := 1)) (IsCoreArithmeticEqPred2 h.1))) (by simp) ?_
  rw [eval_C, Int.cast_one, mul_one, eval_map, ← aeval_def, ← AlgHom.comp_apply, comp_aeval]
  rfl
theorem matrix_linear_exists_lem_980 (h : MatrixLinearNs14 m R) (i : m.κ) : IsMultiplicativeSpectrumPoint m R (m.z i) := ⟨X i, mvpoly_poly_eq_lem_2430 (IsCoreArithmeticEqPred2 h.1) i, (aeval_X _ _).symm⟩
variable {D : PolynomialRingsNs280} {K : MatrixLinearNs826.CoreArithmeticNs812 D} {μ : MatrixLinearNs186 K} {n N : ℕ} (c : MatrixLinearNs2048.MatrixLinearNs44 μ n) {y : IsPolynomialRingsEqPred490 D.n ℝ}
theorem core_arithmetic_eq_lem_4392 (w w' : Fin N → List (Fin n)) (b b' : Fin N → Fin n) (i j) : ((of fun i => c.row (w i) (b i)) * (matrix_linear_mem_lem_2370 D.L μ.M)⁻¹ *
    (of fun i => c.row (w' i) (b' i))ᵀ) i j = matrixMatrixDef_4 c (w i) (b i) (w' j) (b' j) := by
  rw [Matrix.mul_assoc]; rfl
theorem mvpoly_poly_surj_eq_lem_4 (hy : y ∈ D.X) {S : CoreArithmeticNs1920 N μ.M} {S'} (h : MatrixLinearNs1360 μ y S S') (Q : MvPolynomial (Fin N) ℤ) (e) :
    μ.val y ((artin_galois_le_lem_2234 (Int.castRingHom μ.M) S Q).coeff e) = (artin_galois_le_lem_2234 (Int.castRingHom ℂ) S' Q).coeff e := by
  obtain ⟨η, q⟩ := (μ.hom y hy).1
  obtain ⟨W, rfl, rfl⟩ := lift hy h q
  rw [RingHom.ext_int (Int.castRingHom μ.M) ((μ.O y).val.toRingHom.comp (Int.castRingHom _)),
    RingHom.ext_int (Int.castRingHom ℂ) (η.toRingHom.comp (Int.castRingHom _)), ← mvpoly_poly_eq_lem_1088, ← mvpoly_poly_eq_lem_1088, MvPolynomial.coeff_map,
    MvPolynomial.coeff_map]
  exact (q _).symm
end PureShimuraBounds.C.PolynomialRingsNs1708
