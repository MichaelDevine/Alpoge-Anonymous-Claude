import Proofs.PolynomialRings.YPolynomialRings528
import Proofs.ArtinGalois.CoreArithmeticNs3352PolyIffInj
import Proofs.CoreArithmetic.CoreArithmeticNs1734CoreArithmeticNs2820
import Proofs.CoreArithmetic.CoreArithmeticNs3984IdealEq218
set_option synthInstance.maxSize 9999
set_option exponentiation.threshold 999
set_option linter.all false
variable [PureShimuraBounds.CoreArithmeticNs3352.MvpolyPolyStruct20]
set_option autoImplicit false
noncomputable section
namespace PureShimura.CoreArithmeticNs1734.Y
open Matrix K A MvPowerSeries
open CoreArithmeticNs2402 (polynomial_rings_prop_lem_392 linear_recurrence_eq_lem_872 det_eq_of_matrix_lem_126 linear_recurrence_eq_lem_954 linear_recurrence_eq_lem_854 IsCoreArithmeticEqPred1214 sum_iff_lem_76 linear_recurrence_eq_lem_474)
open CoreArithmeticNs3984 (WittSubspaceNs754 witt_subspace_eq_of_ideal_lem_12 witt_subspace_eq_lem_2896 ideal_le_lem_10 ideal_eq_of_prime_lem_26 witt_subspace_eq_lem_834 witt_subspace_exists_lem_64)
open CoreArithmeticNs3762 (ArtinGaloisNs3002 mvpoly_poly_eq_lem_4 coeff_deg_sum_mem_lem ComplexAnalyticNs64)
variable {D : PolynomialRingsNs280} {𝒞 : D.LinearRecurrenceNs6} {p M N L L' : ℕ} [Fact p.Prime] {e : ConvexMeasureNs1330 D 𝒞 p} {y y' z z' : IsPolynomialRingsEqPred490 D.n ℝ} {α β : CoreArithmeticNs1920 D.n ℚ}
  {u u' v v' κ : CoreArithmeticNs1920 D.n (PolynomialRingsNs402 p)} {τ' : e.w.V →+* e.w.V} {a a' b b' : ComplexAnalyticNs64 e.w 𝒞 e.s L} {ι : b.R ≃+* a.R} {ι' : b'.R ≃+* a'.R}
  {A : Type} [CommRing A]
section
variable (K : WittSubspaceNs754 p e.H e.μ ⊤) (T : CombinatoricsGraphNs618 u τ' ι)
include T
include K
end
variable (h3 : 3 < p) (G : ArtinGaloisNs636 e e.v.σ τ')
include G
include h3
variable (fn : IsZetaLseriesExistsPred2) (mkPlacedTensor : IsMatrixLinearEqPred1402) (c : M.Coprime p) {a a' b b' : ComplexAnalyticNs64 e.w 𝒞 e.s (3 * M)} {ι : b.R ≃+* a.R} {ι' : b'.R ≃+* a'.R}
  (T : CombinatoricsGraphNs618 u τ' ι) (T' : CombinatoricsGraphNs618 u' τ' ι') (h_mem_hyp_2852 : κ ∈ matrix_linear_exists_lem_1216 D p 3)
include fn mkPlacedTensor
include c T T' h_mem_hyp_2852
omit h3 G fn mkPlacedTensor c T T' h_mem_hyp_2852
theorem core_arithmetic_prop_lem_2178 (fn : IsZetaLseriesExistsPred2) (mkPlacedTensor : IsMatrixLinearEqPred1402) (coeff_nat_deg_sum_iff_lem : IsNcardAbsExistsPred22) (mvpolyPolyIdealDef_138 : IsIdealPrimeExistsPred12) (ty : IsIdealExistsPred38) (nat : IsIdealEqPred) (artinGaloisDef_1108 : IsIdealExistsPred10) (grp : IsPrimeCoprimeAbsExistsPred2) (core_arithmetic_eq_lem_4600 : IsCoreArithmeticExistsPred286) :
    IsCoreArithmeticExistsPred414 := fun D 𝒞 g IsCoreArithmeticExistsPred526 => by
  obtain ⟨c1, -, K⟩ := CoreArithmeticNs3984.ideal_eq_lem_218 ty nat artinGaloisDef_1108 _ _ g.H g.hH.1
  obtain ⟨c2, -, grp⟩ := grp D 𝒞 g IsCoreArithmeticExistsPred526
  obtain ⟨matrix_linear_eq_lem_12938, -, core_arithmetic_eq_lem_4600⟩ := core_arithmetic_eq_lem_4600 D 𝒞 g IsCoreArithmeticExistsPred526
  refine ⟨c1 + c2 + matrix_linear_eq_lem_12938 + 1, by omega, fun p _ e he hc r N 𝔞 P Q P' Q' ⟨⟨k, linear_recurrence_eq_lem_486, linear_recurrence_eq_lem_500, linear_recurrence_eq_lem_320⟩, ⟨k', linear_recurrence_eq_lem_844, linear_recurrence_eq_lem_372, core_arithmetic_le_of_matrix_zmod_lem⟩, st⟩ mvpoly_poly_eq_lem_1628 IsZmodLePred10 => ?_⟩
  replace grp := (grp p e he (by omega)).2.2.2.1
  replace core_arithmetic_eq_lem_4600 := fun P => (core_arithmetic_eq_lem_4600 p e he (by omega) 1 P).2
  subst he
  replace K := K ⊤ p e.μ combinatorics_graph_prop_lem_2 (by omega) (CoreArithmeticNs3984.core_arithmetic_le_lem_4040 e.toPolynomialRingsNs1658)
  have h3 := K.hp.2
  simp only [pow_one] at core_arithmetic_eq_lem_4600
  obtain ⟨τ', G⟩ := (deriv_zmod_eq_of_mvpoly_poly_lem_2 h3 fn grp).1
  have bij := (coeff_nat_deg_sum_iff_lem.2 p e.toLoc).2.2.2.2.1
  refine ⟨⟨_, _, _, _, _, _, polynomial_rings_prop_of_bij_lem_2 mvpolyPolyIdealDef_138 bij 𝔞.ok⟩, rfl, rfl, ⟨_, abs_mem_lem_262 (.inr rfl) linear_recurrence_eq_lem_486, IsCoreArithmeticEqPred1214 linear_recurrence_eq_lem_500 e.σ.toRingHom,
    ?_⟩, ⟨_, abs_mem_lem_262 (.inr rfl) linear_recurrence_eq_lem_844, IsCoreArithmeticEqPred1214 linear_recurrence_eq_lem_372 e.σ.toRingHom, ?_⟩, fun M c => ?_⟩
  · have := (core_arithmetic_eq_lem_4600 P P' mvpoly_poly_eq_lem_1628).2.2.2.2 _ _ linear_recurrence_eq_lem_320
    rwa [Matrix.map_mul] at this
  · have := (core_arithmetic_eq_lem_4600 Q Q' IsZmodLePred10).2.2.2.2 _ _ core_arithmetic_le_of_matrix_zmod_lem
    rwa [Matrix.map_mul, matrix_abs_mem_lem_2] at this
  obtain ⟨P₁, Q₁, a, a', _, _, e1, e2, matrix_eq_lem_2602, ma', polynomialRingsDef_192, h_eq_hyp_6208, f, k, f', k', rfl, rfl, t, t', x, Y, ty, ψ⟩ := st M c
  obtain ⟨y, u, m⟩ := G.ex (t.2.elim fun _ o => matrix_linear_lt_lem_42 (matrix_linear_eq_lem_3546 o.1))
  obtain ⟨y', u', m'⟩ := G.ex (t'.2.elim fun _ o => matrix_linear_lt_lem_42 (matrix_linear_eq_lem_3546 o.1))
  obtain ⟨b, ι, T⟩ := polynomial_rings_exists_of_coprime_lem_2 h3 G (c.pow_left 2) matrix_eq_lem_2602 m
  obtain ⟨b', ι', T'⟩ := polynomial_rings_exists_of_coprime_lem_2 h3 G (c.pow_left 2) ma' m'
  obtain ⟨P₂, a1, mvpolyPolyDef_950, t1⟩ := polynomial_rings_eq_lem_1060 G mvpolyPolyIdealDef_138 K T m polynomialRingsDef_192 t
  obtain ⟨Q₂, a2, core_arithmetic_eq_lem_9840, t2⟩ := polynomial_rings_eq_lem_1060 G mvpolyPolyIdealDef_138 K T' m' h_eq_hyp_6208 t'
  obtain ⟨s, s1, -⟩ := r.sg
  have q := core_arithmetic_le_lem mvpolyPolyIdealDef_138 combinatorics_graph_prop_lem_2 r.tensorPower.1
  rw [matrix_abs_mem_lem_2, ← complexAnalyticDef_6 _ (abs_eq_lem_1032 q N)] at t2
  have ψ' := polynomial_rings_prop_of_bij_lem h3 G fn mkPlacedTensor (c.pow_left 2) T T' (matrix_mem_lem_130 h_eq_hyp_6208 (coprime_exists_lem_14 h3 polynomialRingsDef_192)) bij (s := s) (by
    rw [← RingHom.comp_assoc, s1]; exact RingHom.ext fun w => congrArg r.ι (map_C _ _)) ψ
  have ty' := T'.polynomial_rings_eq_lem_72 K r.core_arithmetic_dvd_lem_44.1 fun φ => witt_subspace_eq_of_ideal_lem_12 s (ty φ) (ideal_le_lem_10 s)
  obtain ⟨_, -, z, -⟩ := t'.1
  rw [← RingHom.comp_assoc _ r.ι, s1] at ψ' ty'
  rw [Matrix.map_mul, complexAnalyticDef_6 _ s1, Matrix.map_mul (f := MvPowerSeries.map e.artinGaloisDef_1360), Matrix.map_mul (f := MvPowerSeries.map e.artinGaloisDef_1360),
    sum_iff_lem_76 (det_eq_of_matrix_lem_126 z), core_arithmetic_eq_lem_22916 q] at ψ'
  refine ⟨P₂, Q₂, b, b', _, _, ((core_arithmetic_eq_lem_4600 P P' mvpoly_poly_eq_lem_1628).1 _ _ mvpolyPolyDef_950).1 e1, ((core_arithmetic_eq_lem_4600 Q Q' IsZmodLePred10).1 _ _ core_arithmetic_eq_lem_9840).1 e2, T.m.2, T'.m.2, a1 ▸ matrix_mem_lem_130 m.1 polynomialRingsDef_192,
    a2 ▸ matrix_mem_lem_130 m'.1 h_eq_hyp_6208, _, _, _, _, rfl, rfl, t1, t2, _, _, ty', ?_⟩
  rw [a1, a2, Matrix.mul_inv_rev, ← mul_assoc, mul_assoc u']
  exact ψ'
end PureShimura.CoreArithmeticNs1734.Y
