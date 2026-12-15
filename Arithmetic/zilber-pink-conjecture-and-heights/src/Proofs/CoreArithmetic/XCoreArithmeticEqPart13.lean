import Proofs.CoreArithmetic.XCoreArithmetic792
import Proofs.ArtinGalois.CoreArithmeticNs3352PolyIffInj
import Proofs.CoreArithmetic.CoreArithmeticNs1734CoreArithmeticNs3068
import Proofs.CoreArithmetic.XCoreArithmeticExists
set_option synthInstance.maxSize 9999
set_option exponentiation.threshold 999
set_option linter.all false
variable [PureShimuraBounds.CoreArithmeticNs3352.MvpolyPolyStruct20]
set_option autoImplicit false
noncomputable section
namespace PureShimura.CoreArithmeticNs1734.X
open Matrix PolynomialRingsNs280 K CoreArithmeticNs2402 IsLocalRing
open CoreArithmeticNs3762 (ArtinGaloisNs3002 mvpoly_poly_eq_lem_4 coeff_deg_sum_mem_lem ComplexAnalyticNs64 Over)
open MatrixLinearNs1452.CoreArithmeticNs1874 (combinatorics_graph_mem_lem_60)
variable {D : PolynomialRingsNs280} {𝒞 : D.LinearRecurrenceNs6} {p : ℕ} [Fact p.Prime] {e : ConvexMeasureNs1330 D 𝒞 p} {L L' M d : ℕ} {a : ComplexAnalyticNs64 e.w 𝒞 e.s L}
  {a' : ComplexAnalyticNs64 e.w 𝒞 e.s L'} {η : a'.R →+* a.R} {g : GL (Fin e.s.N) a.R} {α : CoreArithmeticNs1920 D.n ℚ} {P P' Q : ArtinGaloisNs1088 e} {b h h' : CoreArithmeticNs1920 e.s.N e.K}
  {G G₀ k : CoreArithmeticNs1920 e.s.N e.W} {x : a.R →+* e.W}
theorem core_arithmetic_eq_lem_13124 (w : IsNcardAbsExistsPred22) (n : IsIdealMemPred16) : CoreArithmeticNs1752 (h_step_hyp_11836 := (PureShimuraBounds.Y.convex_measure_le_lem_54 3)) (Sₜ := PureShimuraBounds.Y.CoreArithmeticNs2664.top) IdealStruct8 := PureShimura.CoreArithmeticNs1734.X.CoreArithmeticNs1752.up ( (core_arithmetic_exists_lem_334 n).mono fun _ ⟨_, l, u⟩ A _ _ j => u A (linear_recurrence_exists_lem_90 w l j fun _ => trivial))
def IsCoreArithmeticEqPred1524 {h_step_hyp_34174 : ℕ} {h_step_hyp_34014 : PureShimuraBounds.Y.CoreArithmeticNs2664} {X : Prop} {S : MatrixLinearNs776} (_ : X = CoreArithmeticNs1752 (h_step_hyp_11836 := h_step_hyp_34174) (Sₜ := h_step_hyp_34014) S) (e : ConvexMeasureNs1330 D 𝒞 p) : Prop := S e
namespace WittSubspaceNs754
variable (κ : WittSubspaceNs754 e)
include κ
variable (red : IsCoreArithmeticEqPred1524 (rfl : IsCoreArithmeticExistsPred260 = CoreArithmeticNs1752 (h_step_hyp_11836 := _) (Sₜ := _) _) e) (core_arithmetic_eq_lem_1400 : IsCoreArithmeticEqPred1524 (rfl : IsCoreArithmeticExistsPred36 = CoreArithmeticNs1752 (h_step_hyp_11836 := _) (Sₜ := _) _) e)
include core_arithmetic_eq_lem_1400
theorem core_arithmetic_mem_lem_1290 (f : MatrixLinearNs718 P h b) : b ∈ MatrixLinearNs1452.G e.H ⊤ ⊤ := by
  obtain ⟨k, -, -, m⟩ := f
  obtain ⟨k', u, t⟩ := (core_arithmetic_eq_lem_1400.2 P _ b m).2.1
  have := mul_mem (mul_mem m.1 (t ▸ mul_mem (artinGaloisDef_1138 u) (MatrixLinearNs1452.matrix_linear_ne_zero_lem_222 (MatrixLinearNs1452.matrix_linear_ne_zero_lem_494 _ trivial trivial)))) (κ.convexMeasureDef_680 (abs_mem_lem_262 m.1)).2.2
  rwa [mul_assoc, mul_assoc _ _ _⁻¹, (κ.convexMeasureDef_680 (abs_mem_lem_262 m.1)).1, mul_one, ← mul_assoc, (κ.convexMeasureDef_680 m.1).1, one_mul] at this
include red
theorem core_arithmetic_eq_lem_22444 (f : MatrixLinearNs718 P h b) {θ} (m : θ ∈ e.IsAbsExistsPred234) : MatrixLinearNs718 (P.core_arithmetic_eq_lem_134 θ) h b := by
  obtain ⟨k, mk, matrix_linear_le_lem_842, w⟩ := f
  obtain ⟨_, w', k', mk', rfl⟩ := (core_arithmetic_eq_lem_1400.2 P _ b w).2.2.1 θ m
  obtain ⟨log_height_discr_finrank_exists_lem, c, x, t, -⟩ := w
  obtain ⟨-, c', x', t', -⟩ := id w'
  obtain ⟨k₁, -, f₁, s⟩ := (red.2.2 P c _ _ t).2.2.2.2 θ m c' _ _ t'
  have s : e.C k' * k₁ = 1 := ((IsUnit.of_mul_eq_one _ (κ.convexMeasureDef_680 log_height_discr_finrank_exists_lem).1).map e.K.subtype.mapMatrix).mul_left_cancel
    (((mul_assoc _ _ _).symm.trans (congrArg (· * k₁) (nat_deg_eq_lem _ _ _).symm)).trans (s.symm.trans (mul_one _).symm))
  exact ⟨k * k', mul_mem mk mk', matrix_linear_le_lem_816 matrix_linear_le_lem_842 fun i j l => Subtype.ext
    (linear_recurrence_eq_of_det_lem_2 f₁ (isUnit_det_of_left_inverse s).isRegular (s ▸ CoreArithmeticNs3984.witt_subspace_eq_lem_3268) i j l), mul_assoc h k k' ▸ w'⟩
omit core_arithmetic_eq_lem_1400
theorem core_arithmetic_exists_lem_1082 (core_arithmetic_eq_lem_15832 : IdealStruct8 e) (m : MatrixLinearNs2044 P h b) (s : e.CoreArithmeticNs2776 h h') (w : e.CoreArithmeticNs2910 ⊤ b h' G) : ∃ Q, ArtinGaloisNs2082 P Q ∧ MatrixLinearNs718 Q h' b := by
  obtain ⟨log_height_discr_finrank_exists_lem, c, x, t, φ, G₁, l, fb, z⟩ := m
  obtain ⟨k, mk, rfl⟩ := s
  obtain ⟨mk', k, rfl, abelian_heights_le_lem_112⟩ := κ.IsConvexMeasureExistsPred54 mk
  have cm := matrix_eq_lem_2070 (κ.core_arithmetic_prop_lem_1208 log_height_discr_finrank_exists_lem z w.2.2) (det_eq_of_matrix_lem_126 abelian_heights_le_lem_112)
  obtain ⟨g, complex_analytic_eq_lem_432, rfl⟩ := w.2.1
  obtain ⟨g₁, h_step_hyp_60820, s⟩ := κ.ideal_eq_lem_368 t.1 κ.matrix_linear_eq_lem_7568 κ.ideal_mem_lem_64 ⟨φ, l, fb⟩
  have artinGaloisDef_1108 := κ.k.artinGaloisDef_1108 _ _ _ (CoreArithmeticNs3984.witt_subspace_eq_lem_834 e t.1 l) _ _ _ x (κ.matrix_eq_lem_36 κ.matrix_linear_eq_lem_7568)
  obtain ⟨Z, ⟨lo, f⟩, -⟩ := artinGaloisDef_1108.2 _ (linear_recurrence_eq_lem_872 abelian_heights_le_lem_112) fun i j q => CoreArithmeticNs2402.zmodZmodDef κ.ideal_mem_lem_64 (fun a h => Ideal.mem_span_singleton.1
    ((κ.ideal_eq_lem_440 ▸ maximalIdeal.isMaximal e.W).isPrime.mem_of_pow_mem p (Ideal.mem_span_singleton.2 h))) (by
      have : k⁻¹.map e.artinGaloisDef_1360 * coeffDef_30 p e.H e.μ e.W = coeffDef_30 p e.H e.μ e.W * (g * k⁻¹ * g₁⁻¹) := by
        rw [← mul_assoc, ← mul_assoc, cm, s, ← mul_assoc, mul_nonsing_inv_cancel_right _ _ (det_eq_of_matrix_lem_126 h_step_hyp_60820)]
      have := congrFun₂ this i j
      obtain ⟨n, hn⟩ : ∃ n, (1 - e.H.wt i ⬝ᵥ e.μ).toNat = (1 - e.H.wt j ⬝ᵥ e.μ).toNat + (1 + n) :=
        ⟨(e.H.wt j ⬝ᵥ e.μ - e.H.wt i ⬝ᵥ e.μ - 1).toNat, by have := abs_le.1 (polynomial_rings_le_lem_1686 e.toPolynomialRingsNs1658 j); omega⟩
      rw [coeffDef_30, mul_diagonal, diagonal_mul, hn, mul_comm, pow_add, mul_assoc, pow_add, pow_one, mul_assoc] at this
      exact ⟨_, (κ.matrix_linear_eq_lem_7568.1.pow _).left this⟩)
  obtain ⟨x', ⟨m, Y, ty, f'⟩, -⟩ := artinGaloisDef_1108.1 Z lo
  obtain ⟨IsAbsLePred194, abelianHeightsDef_244⟩ := κ.core_arithmetic_dvd_lem_104 t.1 (κ.matrix_eq_lem_36 κ.matrix_linear_eq_lem_7568) m (ideal_le_lem_14 ty)
  have ae := (κ.tac_step_4 κ.matrix_linear_eq_lem_7568).linear_recurrence_eq_lem_116 (Z := (p : e.W) • Z) fun i q => lo i (right_ne_zero_of_mul q)
  have f := matrix_linear_le_lem_816 f (det_eq_lem f' (det_eq_of_matrix_lem_126 (linear_recurrence_eq_lem_954 IsAbsLePred194 ae)))
  rw [Matrix.mul_inv_rev, mul_assoc, mul_nonsing_inv_cancel_left _ _ (det_eq_of_matrix_lem_126 ae)] at f
  have sumDef_106 : Y⁻¹.map e.W.subtype ∈ _ := sum_iff_lem_76 (det_eq_of_matrix_lem_126 IsAbsLePred194) e.W.subtype ▸ (κ.IsConvexMeasureExistsPred54 (combinatorics_graph_mem_lem_60 e.W.subtype (isUnit_of_mul_isUnit_left (y := 3)
    (by norm_num; exact (κ.tac_step_4 κ.matrix_linear_eq_lem_7568).complex_analytic_ne_zero_lem_6)) (fun w _ => w.2) (core_arithmetic_eq_lem_15832 _ (.id _) Y IsAbsLePred194 (κ.ideal_eq_lem_440 ▸ abelianHeightsDef_244)))).1
  obtain ⟨Q, matrix_linear_exists_lem_470, t'⟩ := (red.2.2 P c _ _ t).2.2.1 (e.ι.comp x') (fun r => (IsMatrixLinearLePred76 _ _).1 (matrix_det_deriv_eq_lem_10 m _ κ.val_mem_lem.ge r))
    (e.C (h * Y⁻¹.map e.W.subtype))
  obtain ⟨G', φ', l', h_step_hyp_35278⟩ := κ.matrix_linear_exists_lem_1400 t.1 κ.matrix_linear_eq_lem_7568 κ.ideal_mem_lem_64 x'
  refine ⟨Q, ⟨matrix_linear_exists_lem_470, c, _, _, _, φ, p, _, ?_, t', ?_, witt_subspace_eq_of_ideal_lem_12 ty e.ι (ideal_iff_lem_100 _)⟩, _, mul_mem mk' sumDef_106, ?_, ?_⟩
  · rwa [← mvpoly_poly_coeff_le_lem_92, ← nat_deg_eq_lem, mul_assoc, ← Matrix.map_mul, nonsing_inv_mul _ (det_eq_of_matrix_lem_126 IsAbsLePred194), Matrix.map_one _ (map_zero _) (map_one _), mul_one]
  · have := κ.core_arithmetic_eq_lem_106
    rw [show e.v.ν (p : e.w.V).1 = _ from e.v.hp.2]
    exact pow_lt_self_of_lt_one₀ (by positivity) (inv_lt_one_of_one_lt₀ (by exact_mod_cast combinatorics_graph_prop_lem_2.one_lt)) (by omega)
  · rw [← sum_iff_lem_76 (det_eq_of_matrix_lem_126 abelian_heights_le_lem_112), ← Matrix.map_mul]; exact IsCoreArithmeticEqPred1214 f _
  · rw [mul_assoc, ← mul_assoc (k.map _), (κ.convexMeasureDef_680 (artinGaloisDef_1138 mk)).1, one_mul]
    exact ⟨mul_mem log_height_discr_finrank_exists_lem (artinGaloisDef_1138 sumDef_106), c, x', t', φ', G', l', h_step_hyp_35278, core_arithmetic_eq_lem_10190 z
      (matrix_eq_lem_2070 (κ.matrix_linear_eq_of_ideal_lem_60 t.1 κ.matrix_linear_eq_lem_7568 κ.ideal_mem_lem_64 ⟨φ, l, fb⟩ ⟨φ', l', h_step_hyp_35278⟩ (ideal_le_lem_14 ty)) (det_eq_of_matrix_lem_126 IsAbsLePred194))⟩
end WittSubspaceNs754
theorem core_arithmetic_eq_lem_2966 (k : CoreArithmeticNs1752 (h_step_hyp_11836 := (PureShimuraBounds.Y.convex_measure_le_lem_54 4)) (Sₜ := PureShimuraBounds.Y.CoreArithmeticNs2664.top) WittSubspaceNs754) (core_arithmetic_eq_lem_15832 : CoreArithmeticNs1752 (h_step_hyp_11836 := (PureShimuraBounds.Y.convex_measure_le_lem_54 3)) (Sₜ := PureShimuraBounds.Y.CoreArithmeticNs2664.top) IdealStruct8) (red : IsCoreArithmeticExistsPred260) (core_arithmetic_eq_lem_1400 : IsCoreArithmeticExistsPred36) : IsCoreArithmeticExistsPred192 := PureShimura.CoreArithmeticNs1734.CoreArithmeticNs3250.up ( (k.core_arithmetic_eq_lem_264 (core_arithmetic_eq_lem_15832.core_arithmetic_eq_lem_264 (CoreArithmeticNs1752.core_arithmetic_eq_lem_264 red core_arithmetic_eq_lem_1400))).mono
  fun _ ⟨κ, n, r, s⟩ _ _ _ => ⟨fun f => ⟨κ.core_arithmetic_exists_lem_270 f, fun _ t => convex_measure_eq_of_zmod_lem_38 t f, fun _ => κ.core_arithmetic_eq_lem_22444 r s f,
    fun N _ _ w => matrix_abs_eq_lem_44 (κ.core_arithmetic_mem_lem_1290 s f) w N⟩, fun _ _ => κ.core_arithmetic_exists_lem_1082 r n⟩)
end PureShimura.CoreArithmeticNs1734.X
