import Proofs.SchemesCurves.PolynomialRingsNs410SchemesCurvesNs44
import Proofs.ArtinGalois.PolynomialRingsNs410Congr
import Proofs.WittSubspace.PolynomialRingsNs410MatrixLinearEq
import Proofs.SchemesCurves.PolynomialRingsNs410SchemesCurvesEq
import Proofs.ArtinGalois.PolynomialRingsNs410ArtinGaloisEq
import Proofs.WittSubspace.TWittSubspace234
import Proofs.CoreArithmetic.CoreArithmeticNs3620CoreArithmeticStep
import Proofs.CoreArithmetic.KConvexMeasureNs1594
import Proofs.PolynomialRings.CoreArithmeticNs896PolynomialRings266

set_option linter.unusedSectionVars false
namespace CoreArithmeticNs1650.CoreArithmeticNs896

open ArtinGaloisNs790 SchemesCurvesNs36 PolynomialRingsNs410 CoreArithmeticNs3620 CoreArithmeticNs1168.K Matrix CoreArithmeticNs1650.K
variable {g : ℕ} {e : AlgebraicNumbers →+* ℂ} {ε : ℚ → AlgebraicNumbers} {L : AlgClosureLoc10} {Ω : Matrix (Fin g) (Fin g) ℂ} {c : ℂ}
  {θ : PolynomialRingsStruct384 (Fin g) → AlgebraicNumbers} {Φ : ConvexMeasureNs1594 L (Fin g)}

noncomputable def ArtinGaloisNs394 (Ω : Matrix (Fin g) (Fin g) ℂ) : AddSubgroup (Fin g → ℂ) :=
  (AddMonoidHom.mk' (fun l => convex_measure_exists_lem_240 Ω (polynomial_rings_ne_zero_of_matrix_abs_lem l)) fun l l' => by rw [PolynomialRingsNs1402.matrix_linear_lt_lem_124, matrix_linear_eq_lem_7036]).range

theorem core_arithmetic_eq_lem_1276 (h : MatrixLinearNs1644 e Ω c ε θ) (a : PolynomialRingsStruct384 (Fin g)) (b : MatrixLinearNs1568 (Fin g) 4) :
    CoreArithmeticNs1168.K.suppCoeffDef 4 Ω (linear_recurrence_eq_of_computable_lem a) b = c * e (polynomialRingsDef_1212 4 ε θ a b) := by
  rw [← SchemesCurvesNs286.T.SchemesCurvesNs448.witt_subspace_eq_lem_2528, polynomialRingsDef_1212, polynomialRingsDef_1212, map_mul, h.ex, h.mvpolyPolyDef_720, mul_left_comm]

theorem witt_subspace_eq_of_matrix_lem_138 (h : MatrixLinearNs1644 e Ω c ε θ) (a : PolynomialRingsStruct384 (Fin g)) : ∃ t : ℂ, t ≠ 0 ∧
    abelianHeightsDef_556 4 Ω (convex_measure_exists_lem_240 Ω (linear_recurrence_eq_of_computable_lem a)) = t • fun b => e (polynomialRingsDef_1212 4 ε θ a b) := by
  have k := h.sg.complex_analytic_eq_lem_190 4 (linear_recurrence_eq_of_computable_lem a)
  refine ⟨_, mul_ne_zero (inv_ne_zero (matrix_linear_ne_zero_lem_362 _)) fun z : c = 0 => h.sg.abelian_heights_ne_zero_lem_360 (m := 4) (by decide)
    four_ne_zero (linear_recurrence_eq_of_computable_lem a) (funext fun b => by rw [core_arithmetic_eq_lem_1276 h, z, zero_mul, Pi.zero_apply]),
    ((eq_inv_smul_iff₀ (matrix_linear_ne_zero_lem_362 _)).2 k.symm).trans (Eq.trans (congrArg _ ?_) (mul_smul _ _ _).symm)⟩
  exact funext (core_arithmetic_eq_lem_1276 h a)

theorem core_arithmetic_exists_lem_660 (h : MatrixLinearNs1282 Ω) (z : Fin g → ℂ) (n : ℕ) (n0 : n ≠ 0) (m : n • z ∈ ArtinGaloisNs394 Ω) :
    ∃ a, convex_measure_exists_lem_240 Ω (linear_recurrence_eq_of_computable_lem a) = z := by
  obtain ⟨P, hP⟩ := h.polynomial_rings_prop_lem_1754
  obtain ⟨a, rfl⟩ := P.surjective z
  obtain ⟨l, hl⟩ := m
  obtain ⟨a, rfl⟩ := CoreArithmeticNs2794.core_arithmetic_exists_lem_1158 (x := a) ⟨n, l, n0, P.injective (by
    rw [Nat.cast_smul_eq_nsmul, map_nsmul, ← hl, hP]
    rfl)⟩
  exact ⟨a, by rw [hP]⟩

theorem tor (h : MatrixLinearNs1644 e Ω c ε θ) : WittSubspaceNs24 e (ArtinGaloisNs394 Ω) (abelianHeightsDef_556 4 Ω) := by
  obtain ⟨P, hP⟩ := h.sg.polynomial_rings_prop_lem_1754
  obtain ⟨Λ, m, k⟩ := SchemesCurvesNs286.T.witt_subspace_iff_lem_84 h.sg
  obtain rfl : Λ = ArtinGaloisNs394 Ω := AddSubgroup.ext fun z => by
    obtain ⟨a, rfl⟩ := P.surjective z
    rw [hP, m]
    constructor
    · intro t
      rw [← hP]
      refine (AddSubgroup.closure_le ((ArtinGaloisNs394 Ω).comap (P : V (Fin g) →+ _))).2 ?_ t
      rintro _ ⟨l, rfl⟩
      exact ⟨l, (congrFun hP _).symm⟩
    · rintro ⟨l, t⟩
      exact AddSubgroup.subset_closure ⟨l, P.injective (hP ▸ t)⟩
  refine ⟨k.diff, k.ne, k.inj, k.core_arithmetic_eq_lem_19028, k.matrix_linear_exists_lem_198, fun z n n0 m => ?_⟩
  obtain ⟨a, rfl⟩ := core_arithmetic_exists_lem_660 h.sg z n n0 m
  obtain ⟨t, -, ht⟩ := witt_subspace_eq_of_matrix_lem_138 h a
  exact ⟨t, _, ht⟩

theorem witt_subspace_exists_lem_108 (h : MatrixLinearNs1644 e Ω c ε θ) (co : MatrixLinearNs44 ε θ Φ) :
    ∃ (A : SchemesCurvesNs602 L) (d u : _) (π : PolynomialRingsStruct384 (Fin g) ⧸ MatrixLinearNs2444 (Fin g) →+ CoreArithmeticNs1034 A),
      SchemesCurvesNs866 e A d (ArtinGaloisNs394 Ω) (abelianHeightsDef_556 4 Ω) u ∧ (∀ a : PolynomialRingsStruct384 (Fin g), ArtinGaloisNs1088.map A e rfl (π a) = u (convex_measure_exists_lem_240 Ω (linear_recurrence_eq_of_computable_lem a))) ∧
      Function.Injective π ∧ (∀ P, IsOfFinAddOrder P → P ∈ π.range) ∧
      ∀ τ y, π (Φ τ y) = τ • π y := by
  obtain ⟨P, hP⟩ := h.sg.polynomial_rings_prop_lem_1754
  refine polynomial_rings_exists_lem_736 (tor h) (.mk' (fun a => convex_measure_exists_lem_240 Ω (linear_recurrence_eq_of_computable_lem a)) fun a b => by
    rw [← matrix_linear_eq_lem_7036]
    refine congrArg (convex_measure_exists_lem_240 Ω) ?_
    ext <;> simp [PolynomialRingsNs410.linear_recurrence_eq_of_computable_lem]) (fun a => ?_) (core_arithmetic_exists_lem_660 h.sg) CoreArithmeticNs2794.core_arithmetic_ne_zero_lem_692 Φ fun τ σ s a a' q => ?_
  · refine (exists_congr fun l => ?_).trans CoreArithmeticNs2794.core_arithmetic_iff_lem_564.symm
    change convex_measure_exists_lem_240 Ω _ = convex_measure_exists_lem_240 Ω _ ↔ _
    rw [← hP, P.injective.eq_iff, eq_comm]
  · obtain ⟨x, -, hx⟩ := co τ a a' q
    obtain ⟨t, -, ht⟩ := witt_subspace_eq_of_matrix_lem_138 h a
    obtain ⟨t', t0, ht'⟩ := witt_subspace_eq_of_matrix_lem_138 h a'
    refine ⟨σ t * e x / t', funext fun b => ?_⟩
    change σ (abelianHeightsDef_556 4 Ω (convex_measure_exists_lem_240 Ω (linear_recurrence_eq_of_computable_lem a)) b) = _ * abelianHeightsDef_556 4 Ω (convex_measure_exists_lem_240 Ω (linear_recurrence_eq_of_computable_lem a')) b
    simp only [ht, ht', Pi.smul_apply, smul_eq_mul, map_mul, s, congrFun hx b]
    field_simp

end CoreArithmeticNs1650.CoreArithmeticNs896
