import Proofs.CoreArithmetic.CoreArithmeticNs2084IdealEq134
import Proofs.ArtinGalois.CoreArithmeticNs3352PolyIffInj
import Proofs.CoreArithmetic.BCoreArithmeticExists
import Proofs.CoreArithmetic.CoreArithmeticNs2084CoreArithmeticEqPart2
set_option synthInstance.maxSize 9999
set_option exponentiation.threshold 999
set_option linter.all false
variable [PureShimuraBounds.CoreArithmeticNs3352.MvpolyPolyStruct20]
set_option autoImplicit false
noncomputable section
namespace PureShimura.ArtinGaloisNs1838.CoreArithmeticNs2084
open Matrix CoreArithmeticNs1734 CoreArithmeticNs1734.CoreArithmeticNs2402 CoreArithmeticNs1734.K CoreArithmeticNs1734.X SchemesCurvesNs592 IsLocalRing
open CoreArithmeticNs1984 (polynomial_rings_eq_zero_of_mvpoly_poly_lem_152 polynomial_rings_eq_lem_4762 polynomial_rings_eq_lem_6320 polynomial_rings_eq_lem_6474 polynomial_rings_eq_lem_6806 polynomial_rings_eq_lem_4968 polynomial_rings_eq_lem_4678 matrix_eq_lem_1314 matrixMatrixDef_208)
open Lie (MatrixLinearNs34)
open CoreArithmeticNs3762 (ArtinGaloisNs3002 mvpoly_poly_eq_lem_4 coeff_deg_sum_mem_lem Over)
open MatrixLinearNs1452 (G T)
open Ideal (mem_span_singleton mem_span_singleton_self)
variable {D : PolynomialRingsNs280} {𝒞 : D.LinearRecurrenceNs6} {p : ℕ} [Fact p.Prime] {e : ConvexMeasureNs1330 D 𝒞 p}
theorem CoreArithmeticNs1236.core_arithmetic_prop_lem_3152 (κ : CoreArithmeticNs1236 e) (matrix_linear_ne_zero_lem_760 : MatrixLinearNs1452.IsAbsLePred72) (artin_galois_exists_lem_268 : IsPolyDetAbsExistsPred) (combinatoricsGraphDef_234 : IsCoreArithmeticExistsPred448) {F t S α L} {a : CoreArithmeticNs3552 e L} {ξ y E} {ε : ArtinGaloisNs1350 e} (f : SchemesCurvesNs856 e F) (ht : t ∈ T e.H ⊤)
    (al : CoreArithmeticNs3762.CoreArithmeticNs3258 D e.r 3 S α) (ha : a ∈ e.𝒜 L) (o : a.ArtinGaloisNs2186 ξ y E) (b : MatrixLinearNs34 e.H.L ε) (u : mvpolyPolyDef_574 e ε * E * coeff_deg_sum_mem_lem α = t * mvpolyPolyDef_574 e F) : IsSchemesCurvesMemPred4 e.H ε := by
  obtain ⟨⟨j, h⟩, q, -⟩ := al
  obtain ⟨g₁, m₁, e₁⟩ := B.core_arithmetic_exists_lem_566 combinatoricsGraphDef_234 e (B.submodule_iff_of_lin_indep_lem.1 (B.core_arithmetic_mem_of_norm_lem_12 κ.core_arithmetic_eq_lem_106 matrix_linear_ne_zero_lem_760 artin_galois_exists_lem_268 (prime_mem_lem_40 h) (q := ⟨⟨3, Nat.prime_three⟩, κ.core_arithmetic_eq_lem_106.ne⟩) (j := 1)
    one_lt_two fun i j => by
      rw [pow_one, ← convex_measure_eq_lem_3208]
      exact core_arithmetic_eq_of_prime_lem_62 e.tac_step_26.1 q i j ⟨⟨3, Nat.prime_three⟩, fun c => e.matrix_linear_le_lem_238 (Eq.dvd (Eq.symm c))⟩)) o
  obtain ⟨g₀, m₀, e₀⟩ := f.sum_eq_lem_2258 _ a ha _ _ E o
  have : mvpolyPolyDef_574 e ε * g₁ = t * g₀⁻¹ := matrix_linear_eq_of_ideal_lem o (by
    rw [Matrix.mul_assoc, ← e₁, ← Matrix.mul_assoc, u, e₀, ← Matrix.mul_assoc, nonsing_inv_mul_cancel_right _ _ (core_arithmetic_le_lem_1128 (κ.poly_analytic_eq_lem.matrix_linear_prop_lem_1686 m₀).1)]
    rfl)
  refine κ.polynomial_rings_le_lem_456 (κ.core_arithmetic_eq_lem_236 b ?_)
  rw [← mul_nonsing_inv_cancel_right g₁ (mvpolyPolyDef_574 e ε) (core_arithmetic_le_lem_1128 (κ.poly_analytic_eq_lem.matrix_linear_prop_lem_1686 m₁).1), this]
  exact mul_mem (mul_mem (MatrixLinearNs1452.matrix_linear_ne_zero_lem_222 ht) (polynomial_rings_mem_lem_516 κ.poly_analytic_eq_lem m₀)) (polynomial_rings_mem_lem_516 κ.poly_analytic_eq_lem m₁)
def IsPrimeExistsPred220 {h_step_hyp_34174 : ℕ} {h_step_hyp_34014 : PureShimuraBounds.Y.CoreArithmeticNs2664} {X : Prop} {S : MatrixLinearNs776} (_ : X = CoreArithmeticNs1752 (h_step_hyp_11836 := h_step_hyp_34174) (Sₜ := h_step_hyp_34014) S) (e : ConvexMeasureNs1330 D 𝒞 p) : Prop := S e
variable {M k : ℕ} {a : CoreArithmeticNs3552 e (3 * M)} {φ : a.R →+* a.R} {U J : mvpolyPolySuppDef_14 e} {S : MatrixLinearNs1520 D.n} {F : Matrix (Fin e.s.N) (Fin D.n) e.W} {t₀ : CoreArithmeticNs1920 e.s.N ℂ}
  {y : IsPolynomialRingsEqPred490 D.n ℝ} {E : ArtinGaloisNs1316 e} {P : ArtinGaloisNs1350 e}
namespace CoreArithmeticNs1236
variable (κ : CoreArithmeticNs1236 e)
include κ
theorem core_arithmetic_exists_of_coprime_lem_8 (matrix_linear_ne_zero_lem_760 : MatrixLinearNs1452.IsAbsLePred72) (artin_galois_exists_lem_268 : IsPolyDetAbsExistsPred) (combinatoricsGraphDef_234 : IsCoreArithmeticExistsPred448) (el : IsIdealExistsPred70) (eps : SumStruct6) (sum_eq_lem_1098 : IsAbsSumLePred38) (matrix_linear_eq_lem_9940 : IsMvpolyPolyDetExistsPred6) (nb : IsPrimeExistsPred220 (rfl : IsPrimeExistsPred236 = CoreArithmeticNs1752 (h_step_hyp_11836 := _) (Sₜ := _) _) e) (f : SchemesCurvesNs856 e F)
    (ht₀ : t₀ ∈ T e.H ⊤) (r : ArtinGaloisNs2632 e (t₀ * mvpolyPolyDef_574 e F)) (matrixDef_390 : M.Coprime p) (ha : a ∈ e.𝒜 _) (mvpoly_poly_le_of_submodule_lem : CoreArithmeticNs3762.Lift a φ) (rk : CoreArithmeticNs3762.IsFinrankEqZeroPred D.y₀ e.𝔱 S)
    (hy : y ∈ D.submoduleAbsDef S D.y₀) {x₀} (o : a.ArtinGaloisNs2186 (e.ι.comp x₀) y E) (hP : MatrixLinearNs1196 e a e.artinGaloisDef_1360 x₀ P) (IsCombinatoricsGraphLePred42 : CoreArithmeticNs3732 e.H e.μ P) (k : ℕ) :
    ∃ (U J : mvpolyPolySuppDef_14 e) (I : matrixLinearDef_1556 a J φ k) (ϖ : U.S →+* J.S), ∃ x, ∃ z ∈ J.CoreArithmeticStepNs2, IsMatrixInjIffPred I ϖ x ∧ CoreArithmeticNs1070 a J I.x ∧ z.comp I.x = x₀ ∧
      ∀ b, (∀ z ∈ submoduleDef_258 I S (t₀ * mvpolyPolyDef_574 e F), (p : e.W) ∣ z b) → (p : e.W) ∣ z b := by
  have w := core_arithmetic_eq_lem_20546 κ.coeff_nat_deg_sum_iff_lem e.toLoc
  obtain ⟨-, ⟨U₀, x', n₀, un⟩, convexMeasureDef_106⟩ := nb M matrixDef_390 a ha
  obtain ⟨y₁, ⟨rfl, s₁⟩, -⟩ := un _ (.id _) x₀ κ.matrix_linear_eq_lem_7568.2 ⟨_, _, _, o, fun c _ => ⟨x₀ c, rfl, rfl⟩⟩
  obtain ⟨U, π₁, hm, h_matrix_eq_hyp_8, -, -, un⟩ := (sum_eq_lem_1098 p _ _ U₀ w).2.2.2.2.1 (artin_galois_exists_of_poly_lem e.H e.μ ((e.Φ a φ).map x'))
  obtain ⟨y₀, rfl, -⟩ := un _ y₁ κ.matrix_linear_eq_lem_7568.2 (det_abs_le_lem_6 y₁ ▸ CoreArithmeticNs1984.polynomial_rings_eq_lem_2004 w.1 κ.matrix_linear_eq_lem_7568 κ.core_arithmetic_eq_lem_192 (CoreArithmeticNs3984.witt_subspace_eq_lem_834 e ha mvpoly_poly_le_of_submodule_lem) (κ.matrix_linear_eq_lem_11320 ha κ.matrix_linear_eq_lem_7568 κ.ideal_mem_lem_64 hP mvpoly_poly_le_of_submodule_lem)
    (schemes_curves_eq_of_abs_lem_8 (polynomial_rings_le_lem_1686 e.toPolynomialRingsNs1658) κ.matrix_linear_eq_lem_7568.1 (κ.ideal_eq_lem_368 ha κ.matrix_linear_eq_lem_7568 κ.ideal_mem_lem_64 hP) IsCombinatoricsGraphLePred42))
  have pull : ∀ {U V : mvpolyPolySuppDef_14 e} {x π}, CoreArithmeticNs1070 a U x → MatrixLinearNs2814 U V π → CoreArithmeticNs1070 a V (RingHom.comp π x) := fun h k =>
    ⟨fun i => (congrArg _ (h.1 i)).trans (k.2 i), fun z u => h.2 (z.comp _) ((k.combinatoricsGraphDef_306 z).trans u)⟩
  have n₁ := pull n₀ hm
  have s₀ : y₀ ∈ U.CoreArithmeticStepNs2 := (hm.combinatoricsGraphDef_306 y₀).symm.trans s₁
  obtain ⟨-, deriv_norm_integral_le_lem_2, core_arithmetic_eq_lem_17954⟩ := convexMeasureDef_106 U _ n₁
  obtain ⟨J, I, ϖ, core_arithmetic_eq_lem_17954⟩ := core_arithmetic_eq_lem_17954 φ k mvpoly_poly_le_of_submodule_lem (det_abs_le_lem_6 π₁ ▸ h_matrix_eq_hyp_8 :)
  rw [RingHom.comp_assoc] at o ⊢
  generalize π₁.comp x' = x at o n₁ deriv_norm_integral_le_lem_2 core_arithmetic_eq_lem_17954 ⊢
  have primeDef_258 := core_arithmetic_eq_lem_17954.hm.2.1
  obtain ⟨z, sz, rfl, cl⟩ := tensor_liouville_iff_of_ideal_lem w sum_eq_lem_1098 matrix_linear_eq_lem_9940 el core_arithmetic_eq_lem_17954.hm.1 core_arithmetic_eq_lem_17954.hm.2.2.1 (𝒪 := submoduleDef_258 I S (t₀ * mvpolyPolyDef_574 e F)) s₀ fun b v => by_contra fun c => by
    obtain ⟨α, E', z', al, matrixDetDef_42, o', val_eq_lem_462⟩ := deriv_norm_integral_le_lem_2 S (.inr rk) y₀ s₀ y hy E b o (schemes_curves_eq_lem_502 w.2.1 w.2.2.1 c)
    obtain ⟨x₁, ε₁, f1, f2, linear_recurrence_eq_lem_228, linear_recurrence_eq_lem_836, linear_recurrence_eq_lem_360⟩ := r.2 M matrixDef_390 a ha α _ E' (core_arithmetic_eq_lem_10286 al) o'
    obtain ⟨z₁, s, rfl⟩ := CoreArithmeticNs1984.polynomial_rings_exists_of_ideal_lem_2 el eps (κ.coeff_nat_deg_sum_iff_lem.2 p e.toLoc).2.2.1 w sum_eq_lem_1098 (fun v => ((κ.coeff_nat_deg_sum_iff_lem.2 p e.toLoc).2.2.2.2.2.2.1 v).imp
      fun _ => (X.IsMatrixLinearLePred76 _ _).2) matrixDetDef_42 fun i => (congrArg z' (n₁.1 i)).symm.trans (DFunLike.congr_fun f1 _)
    obtain rfl : z₁.comp x = x₁ := core_arithmetic_dvd_lem_90 f1
    obtain ⟨P₁, h₁⟩ := κ.matrix_linear_exists_lem_1400 ha κ.matrix_linear_eq_lem_7568 κ.ideal_mem_lem_64 (z₁.comp x)
    obtain ⟨z₂, ⟨rfl, c₂⟩, -⟩ := core_arithmetic_eq_lem_17954.un _ _ z₁ P₁ _ ε₁ κ.matrix_linear_eq_lem_7568 κ.ideal_mem_lem_64 (κ.matrix_linear_eq_lem_11320 ha κ.matrix_linear_eq_lem_7568 κ.ideal_mem_lem_64 h₁ mvpoly_poly_le_of_submodule_lem) (κ.core_arithmetic_prop_lem_3152 matrix_linear_ne_zero_lem_760 artin_galois_exists_lem_268 combinatoricsGraphDef_234 f ht₀ al ha o' f2 linear_recurrence_eq_lem_836) linear_recurrence_eq_lem_228
      polynomial_rings_eq_lem_4678 (linear_recurrence_eq_lem_360 _ h₁)
    exact κ.polynomial_rings_dvd_of_mvpoly_poly_lem val_eq_lem_462 (v z₂ ⟨(core_arithmetic_eq_lem_17954.hm.1.combinatoricsGraphDef_306 z₂).symm.trans s, α, E', ε₁, al, primeDef_258 ▸ o', linear_recurrence_eq_lem_836, c₂⟩)
  exact ⟨U, J, I, ϖ, x, z, sz, core_arithmetic_eq_lem_17954, primeDef_258 ▸ pull n₁ core_arithmetic_eq_lem_17954.hm.1, primeDef_258 ▸ rfl, cl⟩
variable {I : matrixLinearDef_1556 a J φ k} {z : J.S →+* e.W} (sz : z ∈ J.CoreArithmeticStepNs2)
include sz
end CoreArithmeticNs1236
theorem core_arithmetic_prop_lem_2990 (k : CoreArithmeticNs1752 (h_step_hyp_11836 := (PureShimuraBounds.Y.convex_measure_le_lem_54 4)) (Sₜ := PureShimuraBounds.Y.CoreArithmeticNs2664.top) WittSubspaceNs754) (aut : MatrixLinearNs1452.IsCoreArithmeticIffPred38) (matrix_linear_ne_zero_lem_760 : MatrixLinearNs1452.IsAbsLePred72) (artin_galois_exists_lem_268 : IsPolyDetAbsExistsPred) (combinatoricsGraphDef_234 : IsCoreArithmeticExistsPred448) (el : IsIdealExistsPred70) (eps : SumStruct6) (sum_eq_lem_1098 : IsAbsSumLePred38) (matrix_linear_eq_lem_9940 : IsMvpolyPolyDetExistsPred6) (polynomial_rings_eq_lem_3320 : IsCoreArithmeticIffPred54)
    (nb : IsPrimeExistsPred236) (artin_galois_eq_lem_1714 : IsPolynomialRingsExistsPred438) (core_arithmetic_eq_lem_17266 : IsPolynomialRingsExistsPred20) (combinatorics_graph_eq_lem_2818 : IsPolynomialRingsMemPred14) : IsPolynomialRingsExistsPred406 := PureShimura.CoreArithmeticNs1734.CoreArithmeticNs3250.up ( ((core_arithmetic_eq_lem_6866 k aut).core_arithmetic_eq_lem_264 ((core_arithmetic_prop_lem_3628 polynomial_rings_eq_lem_3320).core_arithmetic_eq_lem_264 (CoreArithmeticNs1752.core_arithmetic_eq_lem_264 nb (CoreArithmeticNs1752.core_arithmetic_eq_lem_264 artin_galois_eq_lem_1714 (CoreArithmeticNs1752.core_arithmetic_eq_lem_264 core_arithmetic_eq_lem_17266 combinatorics_graph_eq_lem_2818))))).mono
    fun {D _ p _} e 𝔥 k E₀ linear_recurrence_eq_lem_476 r i wi h_step_hyp_57160 => by
  obtain ⟨κ, ⟨_, polynomial_rings_eq_lem_3320⟩, nb, artin_galois_eq_lem_1714, core_arithmetic_eq_lem_17266, combinatorics_graph_eq_lem_2818⟩ := 𝔥
  replace combinatorics_graph_eq_lem_2818 := (combinatorics_graph_eq_lem_2818 k E₀ r).2.2
  obtain ⟨F, t₀, ht₀, f, rfl⟩ := r.1
  obtain ⟨S, θ', l, π, y, hy, g, hg, rk, linear_recurrence_eq_zero_of_submodule_matrix_lem_4, sr, ⟨j, fj, complex_analytic_eq_of_nat_deg_lem⟩, hθ⟩ := artin_galois_eq_lem_1714 F f i wi h_step_hyp_57160
  have w := core_arithmetic_eq_lem_20546 κ.coeff_nat_deg_sum_iff_lem e.toLoc
  have : NeZero (p ^ 1) := ⟨pow_ne_zero _ w.1.ne_zero⟩
  let R : CoreArithmeticNs1920 e.s.N (ZMod (p ^ 1)) → CoreArithmeticNs1920 D.n ℚ → Prop := fun x θ => ∃ t ∈ IsMeasurableAbsEqZeroPred2 e, CoreArithmeticNs170 D p θ ∧ mvpolyPolyDef_574 e F * coeff_deg_sum_mem_lem θ = mvpolyPolyDef_574 e (t * F) ∧ LinearRecurrenceNatNs8 p 1 t (matrixMatrixDef_208 _ x) ∧
    Commute θ θ' ∧ (∀ x ∈ D.submoduleAbsDef S D.y₀, mvpoly_poly_eq_lem_4 θ x = x) ∧ ∀ α, CoreArithmeticNs3762.CoreArithmeticNs3258 D e.r 3 S α → Commute α θ
  choose! ϑ val_fld_2606 using fun x (h : ∃ θ, R x θ) => h
  obtain ⟨M, matrixDef_390, a, ha, ξ, E, o, q⟩ := κ.deep eps ((e.prod_mem_of_submodule_lem_12.dense.2 S rk).2 y hy) (((Set.toFinite {x | ∃ θ, R x θ}).image ϑ).insert θ')
    (Set.forall_mem_insert.2 ⟨⟨sr.1, sr.2.1⟩, Set.forall_mem_image.2 fun x h => let ⟨_, _, a, _, _, _, b, _⟩ := val_fld_2606 x h; ⟨a, b y hy⟩⟩)
  obtain ⟨g₁, m₁, e₁⟩ := f.sum_eq_lem_2258 _ a ha _ _ _ o
  have e₂ : g * g₁⁻¹ * E = g * mvpolyPolyDef_574 e F := by rw [e₁, ← Matrix.mul_assoc, nonsing_inv_mul_cancel_right _ _ (core_arithmetic_le_lem_1128 (κ.poly_analytic_eq_lem.matrix_linear_prop_lem_1686 m₁).1)]
  obtain ⟨x₀, ε, t₁, ht₁, rfl, h_eq_hyp_7986, h_step_hyp_14492, e₃, h⟩ := core_arithmetic_eq_lem_17266 M matrixDef_390 a ha θ' y E l ξ _ (mul_mem hg (polynomial_rings_mem_lem_516 κ.poly_analytic_eq_lem m₁)) o (e₂ ▸ sr)
  obtain ⟨φ, mvpoly_poly_le_of_submodule_lem⟩ := CoreArithmeticNs3984.witt_subspace_exists_lem_64 e ha
  have ok := CoreArithmeticNs3984.witt_subspace_eq_lem_834 e ha mvpoly_poly_le_of_submodule_lem
  obtain ⟨P, hP⟩ := κ.matrix_linear_exists_lem_1400 ha κ.matrix_linear_eq_lem_7568 κ.ideal_mem_lem_64 x₀
  obtain ⟨u, artinGaloisDef_260, matrix_linear_eq_lem_2250, du⟩ := h P hP
  have IsCombinatoricsGraphLePred42 := schemes_curves_exists_lem_158 h_eq_hyp_7986.1.1 h_step_hyp_14492 (matrix_linear_le_lem_816 (schemes_curves_eq_lem_3642 _) (CoreArithmeticNs1984.polynomial_rings_eq_lem_2178 artinGaloisDef_260)) matrix_linear_eq_lem_2250
  have IsConvexMeasureLtPred50 := κ.matrix_linear_eq_lem_11320 ha κ.matrix_linear_eq_lem_7568 κ.ideal_mem_lem_64 hP mvpoly_poly_le_of_submodule_lem
  obtain ⟨U, J, I, ϖ, x, z, sz, core_arithmetic_eq_lem_17954, polynomialRingsDef_988, rfl, cl⟩ := κ.core_arithmetic_exists_of_coprime_lem_8 matrix_linear_ne_zero_lem_760 artin_galois_exists_lem_268 combinatoricsGraphDef_234 el eps sum_eq_lem_1098 matrix_linear_eq_lem_9940 nb f ht₀ r matrixDef_390 ha mvpoly_poly_le_of_submodule_lem rk hy o hP IsCombinatoricsGraphLePred42 k
  have artinGaloisDef_324 := CoreArithmeticNs1984.polynomial_rings_prop_lem_2042 w.1 κ.matrix_linear_eq_lem_7568 κ.core_arithmetic_eq_lem_192 ok I IsConvexMeasureLtPred50 ((((polynomial_rings_eq_lem_3320 _ _ _ ok _ rfl _ J w κ.ideal_mem_lem_64).2 k I).2 _ _ z P κ.matrix_linear_eq_lem_7568 κ.ideal_mem_lem_64 IsConvexMeasureLtPred50).1 IsCombinatoricsGraphLePred42)
  clear polynomial_rings_eq_lem_3320 nb artin_galois_eq_lem_1714 core_arithmetic_eq_lem_17266 h
  obtain ⟨ω, Γ, h_step_hyp_2962, h_step_hyp_36856, hΓ⟩ := q θ' (.inl rfl)
  replace hΓ := core_arithmetic_eq_lem_16994 (hΓ _ _ _ o sr.2.1 h_step_hyp_2962)
  replace h_step_hyp_36856 := (polynomial_rings_prop_lem_392 h_step_hyp_36856 (z.comp I.x)).1
  generalize Γ.map (z.comp I.x) = c' at hΓ h_step_hyp_36856
  have e₄ : ε * c' = diagonal l * ε := matrix_mem_lem_186 (matrix_linear_eq_of_ideal_lem o (by
    rw [matrix_eq_lem_114, matrix_eq_lem_114, Matrix.mul_assoc, ← hΓ, ← Matrix.mul_assoc, e₃, Matrix.mul_assoc (mvpolyPolyDef_574 e _), Matrix.mul_assoc t₁, e₂,
      Matrix.mul_assoc t₁, sr.2.2.2.1, ← Matrix.mul_assoc t₁, core_arithmetic_eq_lem_11578 ht₁, Matrix.mul_assoc]))
  have h_eq_hyp_318 := core_arithmetic_le_lem_1128 h_eq_hyp_7986.1.1
  have core_arithmetic_le_lem_4580 : MatrixLinearNs34 e.H.L (diagonal l) := by
    rw [← mul_nonsing_inv_cancel_right ε (diagonal l) h_eq_hyp_318, ← e₄]; exact combinatorics_graph_eq_lem_5190 (combinatorics_graph_eq_lem_5190 h_eq_hyp_7986.1 h_step_hyp_36856) (combinatorics_graph_ne_zero_lem_258 h_eq_hyp_7986.1)
  have δ := (κ.convexMeasureDef_464 (.id _)).2
  have h_step_hyp_26452 := κ.core_arithmetic_eq_lem_236 h_eq_hyp_7986.1 (h_eq_hyp_7986.2 ℂ (IsDerivExistsPred14 e))
  have ge := κ.core_arithmetic_eq_lem_236 (matrix_exists_lem_160 I.fr.1.1 z) (I.fr.1.2 ℂ ((IsDerivExistsPred14 e).comp z))
  obtain rfl : ε⁻¹ * (diagonal l * ε) = c' := by rw [← e₄, nonsing_inv_mul_cancel_left _ _ h_eq_hyp_318]
  obtain ⟨h, log_height_discr_finrank_exists_lem, c₄⟩ := κ.artin_galois_exists_of_submodule_lem sz core_arithmetic_eq_lem_17954 IsConvexMeasureLtPred50 artinGaloisDef_324 (mul_mem (polynomial_rings_mem_lem_516 κ.convexMeasureDef_860 h_step_hyp_26452) (mul_mem (MatrixLinearNs1452.matrix_linear_ne_zero_lem_222 (tor δ core_arithmetic_le_lem_4580 card_eq_lem_558)) h_step_hyp_26452))
    (matrix_linear_le_lem_816 (det_eq_lem h_step_hyp_14492 h_eq_hyp_318) (matrix_linear_le_lem_816 (schemes_curves_eq_lem_3642 l) h_step_hyp_14492)) (matrix_eq_lem_252 (matrix_eq_lem_252 matrix_linear_eq_lem_2250 (by
      rw [ConvexMeasureCellNs6, mul_assoc, ← du, ← mul_assoc, ← mul_assoc, coeffDef_30, commute_diagonal, diagonal_map (map_zero _)]; rfl))
      (matrix_eq_lem_2564 (mul_nonsing_inv _ h_eq_hyp_318) matrix_linear_eq_lem_2250))
  refine ⟨h, combinatorics_graph_eq_lem_2818 M matrixDef_390 a ha J φ I mvpoly_poly_le_of_submodule_lem polynomialRingsDef_988 z ⟨sz, fun b v => cl b fun z' ⟨s, α, E, ε, al, o, u, c⟩ =>
    v z' ⟨s, α, E, ε, core_arithmetic_eq_lem_10286 al, o, u, (one_mul ε).symm ▸ c⟩⟩ θ' y E _ h log_height_discr_finrank_exists_lem sr.1 sr.2.1 o hΓ c₄, π, linear_recurrence_eq_zero_of_submodule_matrix_lem_4, fun ν v tensorKronecker schemesCurvesDef_666 => ?_,
    κ.suppCoeffDef (mul_mem ge (polynomial_rings_mem_lem_516 κ.convexMeasureDef_860 h_step_hyp_26452)) core_arithmetic_le_lem_4580.1 fj complex_analytic_eq_of_nat_deg_lem
      (polynomial_rings_eq_lem_6474 (polynomial_rings_eq_lem_4762 (by simp only [mul_assoc, mul_nonsing_inv _ h_eq_hyp_318, mul_one])) (polynomial_rings_eq_lem_4968 ε⁻¹ (ideal_eq_lem_134 linear_recurrence_eq_lem_476 c₄)))⟩
  obtain ⟨θ, s, hs, a1, a2, a3, polynomial_rings_le_lem_1128⟩ := hθ ν v tensorKronecker schemesCurvesDef_666
  obtain ⟨n, hn⟩ := CoreArithmeticNs1984.convex_measure_eq_lem_4656 (k := 1) (f := s) w.1 κ.matrix_linear_eq_lem_7568 κ.ideal_mem_lem_64 (polynomial_rings_le_lem_1686 e.toPolynomialRingsNs1658) w.2.2.1.isPrime polynomial_rings_eq_lem_4678 polynomial_rings_eq_lem_4678 (let ⟨_, z⟩ := MatrixLinearNs1452.matrix_linear_exists_lem_568 hs.1; z ▸ schemes_curves_eq_lem_3642 _) (by
    obtain ⟨_, z⟩ := MatrixLinearNs1452.matrix_linear_exists_lem_568 hs.1
    rw [ConvexMeasureCellNs6, hs.2, z]; exact commute_diagonal _ _)
  have ex : ∃ θ, R n θ := ⟨θ, s, hs, a1, a2, hn, polynomial_rings_le_lem_1128⟩
  obtain ⟨t, ht, -, polynomial_rings_eq_lem_4406, polynomial_rings_eq_lem_3516, polynomial_rings_exists_lem_690, core_arithmetic_le_lem_4402, val_fld_2500⟩ := val_fld_2606 n ex
  obtain ⟨c, h₁, h₂⟩ := κ.convexMeasureDef_2 sz linear_recurrence_eq_lem_476 ht₀ cl ht polynomial_rings_eq_lem_4406 core_arithmetic_le_lem_4402 val_fld_2500 hy o (q _ (.inr ⟨n, ex, rfl⟩))
  generalize ε⁻¹ * (diagonal l * ε) = c' at hΓ h_step_hyp_36856 c₄
  have h₅ : c * c' = c' * c := matrix_mem_lem_186 (matrix_linear_eq_of_ideal_lem o (by
    rw [matrix_eq_lem_114, matrix_eq_lem_114, Matrix.mul_assoc, ← hΓ, ← Matrix.mul_assoc, ← h₁, Matrix.mul_assoc, ← matrix_eq_lem_2252, polynomial_rings_exists_lem_690.eq, matrix_eq_lem_2252, ← Matrix.mul_assoc,
      hΓ, Matrix.mul_assoc, h₁, Matrix.mul_assoc]))
  have h₆ := polynomial_rings_eq_zero_of_mvpoly_poly_lem_152.1 (polynomial_rings_eq_lem_6474 (polynomial_rings_eq_lem_6320 a3) (polynomial_rings_eq_lem_6474 hn (polynomial_rings_eq_lem_6320 polynomial_rings_eq_lem_3516)))
  have h₇ := polynomial_rings_eq_zero_of_mvpoly_poly_lem_152.1 (ideal_eq_lem_134 linear_recurrence_eq_lem_476 c₄)
  replace h₂ := polynomial_rings_eq_zero_of_mvpoly_poly_lem_152.1 h₂
  rw [polynomial_rings_eq_zero_of_mvpoly_poly_lem_152, map_mul, map_mul, h₆]
  simp only [map_mul] at h₂ h₇
  exact swap (((κ.convexMeasureDef_860.matrix_linear_prop_lem_1686 ge).1.map _).mul (h_step_hyp_36856.1.map _)) h₇ h₂ (by rw [← map_mul, h₅, map_mul]))
end PureShimura.ArtinGaloisNs1838.CoreArithmeticNs2084
