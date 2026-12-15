import Proofs.CoreArithmetic.ArtinGaloisNs1838CoreArithmeticEqPart2
import Proofs.ArtinGalois.CoreArithmeticNs3352PolyIffInj
import Proofs.PolynomialRings.ArtinGaloisNs1838PolynomialRingsEq
import Proofs.CoreArithmetic.ArtinGaloisNs1838CoreArithmeticExists
import Proofs.CoreArithmetic.CoreArithmeticNs1734CoreArithmeticNs2820
import Proofs.CoreArithmetic.CoreArithmeticNs1734PrimeExistsPred202
import Proofs.CoreArithmetic.ArtinGaloisNs1838CoreArithmeticEq
set_option synthInstance.maxSize 9999
set_option exponentiation.threshold 999
set_option linter.all false
variable [PureShimuraBounds.CoreArithmeticNs3352.MvpolyPolyStruct20]
set_option autoImplicit false
noncomputable section
namespace PureShimura.ArtinGaloisNs1838
open Matrix CoreArithmeticNs1734 CoreArithmeticNs1734.K CoreArithmeticNs1734.A CoreArithmeticNs1734.CoreArithmeticNs2402 PolynomialRingsNs280
open Lie (MatrixLinearNs34)
open PolynomialRingsNs1684 (ArtinGaloisNs1828)
open CoreArithmeticNs3762 (ArtinGaloisNs3002 mvpoly_poly_eq_lem_4 coeff_deg_sum_mem_lem Over IsDisjointExistsPred12)
open Ideal (mem_span_singleton)
open PureShimura.SchemesCurvesNs588 (combinatorics_graph_eq_lem_798)
variable {p : ℕ} {A B : Type} [CommRing A] [CommRing B]
variable {D : PolynomialRingsNs280} {𝒞 : D.LinearRecurrenceNs6} [Fact p.Prime] {e : ConvexMeasureNs1330 D 𝒞 p} {α β : CoreArithmeticNs1920 D.n ℚ} {L L' N : ℕ}
  {a a' c : CoreArithmeticNs3552 e L} {b : CoreArithmeticNs3552 e L'} {κ κ' : CoreArithmeticNs1920 D.n (PolynomialRingsNs402 p)} {y y' : IsPolynomialRingsEqPred490 D.n ℝ} {U V : mvpolyPolySuppDef_14 e} {γ : matrixLinearDef_768 D.n}
def IsCoreArithmeticMemPred54 : Prop := CoreArithmeticNs3250 (h_step_hyp_11836 := (PureShimuraBounds.Y.convex_measure_le_lem_54 5)) (Sₜ := PureShimuraBounds.Y.CoreArithmeticNs2664.top) fun {_ _ p _} e _ => ∀ L, ∀ a ∈ e.𝒜 L, ∀ (A : Type) [CommRing A] φ (x : a.R →+* A) G ψ, MatrixLinearNs1720 p A → Lift p φ →
  CoreArithmeticNs3762.Lift a ψ → MatrixLinearNs1196 e a φ x G → IsUnit (artin_galois_exists_of_poly_lem e.H e.μ G) → IsUnit (artin_galois_exists_of_poly_lem e.H e.μ ((e.Φ a ψ).map x))
theorem abs_lt_lem_506 (ty : IsIdealExistsPred38) (coreArithmeticDef_926 : IsCoreArithmeticExistsPred110) : IsCoreArithmeticMemPred54 := PureShimura.CoreArithmeticNs1734.CoreArithmeticNs3250.up ( core_arithmetic_eq_lem_10648 (core_arithmetic_eq_lem_15234 (core_arithmetic_prop_lem_3550 ty)) <| core_arithmetic_eq_lem_10648 coreArithmeticDef_926 <| core_arithmetic_eq_of_prime_lem_110 fun D C p _ e _ h3 _ coreArithmeticDef_926 _ ty L a m A _ φ x G ψ pa l l' ⟨χ, k, f⟩ u => by
  obtain ⟨Y, t, rfl⟩ := ((coreArithmeticDef_926 L a m).2 χ k).2 ψ l' A φ x G pa l f
  have := ((ty _ _ _ ((coreArithmeticDef_926 L a m).2 ψ l').1 A _ _ _ _ (PureShimura.SchemesCurvesNs588.core_arithmetic_eq_of_prime_lem_26 combinatorics_graph_prop_lem_2 (by omega) pa) (PureShimura.SchemesCurvesNs588.ideal_le_lem_62 l l')).2 Y t).2.1
  refine schemes_curves_eq_lem_1380 pa.2 u (mem_span_singleton.1 (Ideal.Quotient.eq.1 ?_))
  rw [← det_abs_le_lem_6, ← det_abs_le_lem_6, Matrix.map_mul, show Y.map (Ideal.Quotient.mk (polynomial_rings_eq_lem_4420 p A)) = (1 : CoreArithmeticNs1920 _ A).map (Ideal.Quotient.mk (polynomial_rings_eq_lem_4420 p A)) from
    Matrix.ext fun i j => Ideal.Quotient.eq.2 (this i j), Matrix.map_one _ (map_zero _) (map_one _), one_mul]
  rfl)
def IsCoreArithmeticMemPred64 : Prop := CoreArithmeticNs3250 (h_step_hyp_11836 := (PureShimuraBounds.Y.convex_measure_le_lem_54 8)) (Sₜ := PureShimuraBounds.Y.CoreArithmeticNs2664.top) fun e _ => IsPrimePrimeLtPred e fun {L} a => ∀ a' ∈ e.𝒜 L, ∀ N κ U x x' Γ, CoreArithmeticNs1898 a N a' κ U x x' Γ → CoreArithmeticNs782 a a' x x' Γ ∧
  ∀ φ, CoreArithmeticNs3762.Lift a' φ → IsUnit (artin_galois_exists_of_poly_lem e.H e.μ ((e.Φ a' φ).map x'))
theorem abs_lt_lem_310 (w : IsNcardAbsExistsPred22) (sumZmodDef_10 : IsIdealPrimeAbsExistsPred2) (h : IsCoreArithmeticMemPred54) (coreArithmeticDef_926 : IsCoreArithmeticExistsPred110) (fb : IsIdealExistsPred2) (cn : IsCoreArithmeticIffPred54) (cm : IsCoreArithmeticEqPred1174) (IsMvpolyPolyCoeffNeZeroPred : IsPolynomialRingsExistsPred264) : IsCoreArithmeticMemPred64 := PureShimura.CoreArithmeticNs1734.CoreArithmeticNs3250.up (
  core_arithmetic_eq_lem_10648 h <| core_arithmetic_eq_lem_10648 coreArithmeticDef_926 <| core_arithmetic_eq_lem_10648 (core_arithmetic_eq_lem_15234 (core_arithmetic_prop_lem_3550 fb)) <| core_arithmetic_eq_lem_10648 (core_arithmetic_eq_lem_15234 (core_arithmetic_prop_lem_3550 cn)) <| core_arithmetic_eq_lem_10648 (core_arithmetic_eq_lem_15234 (core_arithmetic_prop_lem_3550 cm)) <| core_arithmetic_eq_lem_10648 IsMvpolyPolyCoeffNeZeroPred <|
    core_arithmetic_eq_of_prime_lem_110 fun D C p _ e _ h3 _ ⟨E₀, IsMvpolyPolyCoeffNeZeroPred⟩ _ cm _ cn _ fb _ coreArithmeticDef_926 _ h M c a m a' m' N κ U x x' Γ F => by
  obtain ⟨⟨φ₀, l₀⟩, k₀⟩ := coreArithmeticDef_926 _ a m
  obtain ⟨⟨φ₁, l₁⟩, k₁⟩ := coreArithmeticDef_926 _ a' m'
  obtain ⟨-, tensorPower, -, h_le_hyp_12734, -⟩ := w.2 p e.toLoc
  have ok := (k₀ _ l₀).1
  have h_eq_hyp_5822 := (k₁ _ l₁).1
  obtain ⟨c1, c2⟩ := cn _ _ _ ok e.W rfl e.artinGaloisDef_1360 U (core_arithmetic_eq_lem_20546 w _) h_le_hyp_12734
  obtain ⟨I, rfl⟩ := c1 x F.nb.1.1 (F.nb.2 _ l₀)
  obtain ⟨⟨⟨u, -⟩, -⟩, -, core_arithmetic_le_lem_3670, G, g1, g2⟩ := I.fr
  obtain ⟨⟨G', coreArithmeticDef_2204, -⟩, artin_galois_eq_lem_10278⟩ := fb _ _ _ h_eq_hyp_5822 U.S I.c.φ x' U.pad I.ok.1.pad.2
  have deriv_norm_integral_le_lem_2 : U.CoreArithmeticNs3878 {z | (G' * Γ).map z = (Γ.map I.c.φ * G).map z ∧ CoreArithmeticNs3732 e.H e.μ (G'.map z)} := F.deriv_norm_integral_le_lem_2.mono fun z s ⟨α, y, o, t⟩ => by
    obtain ⟨-, x₀, x₁, ε, ε', ν, r, hr, e1, e2, -, matrix_linear_eq_lem_9940, ⟨a1, a2, a3⟩, mvpoly_poly_eq_lem_1986, polynomial_rings_eq_lem_4406, polynomial_rings_eq_lem_3516⟩ := IsMatrixLinearMemPred30 IsMvpolyPolyCoeffNeZeroPred c m m' o t
    obtain rfl : z.comp I.x = x₀ := RingHom.ext fun f => inj_eq_lem_368 _ (DFunLike.congr_fun e1 f)
    obtain rfl : z.comp x' = x₁ := RingHom.ext fun f => inj_eq_lem_368 _ (DFunLike.congr_fun e2 f)
    obtain ⟨⟨Z, q, -⟩, -⟩ := fb _ _ _ ok e.W e.artinGaloisDef_1360 (z.comp I.x) tensorPower h_le_hyp_12734
    have v := ((c2 0 I).2 _ _ z Z tensorPower h_le_hyp_12734 q).1 (schemes_curves_exists_lem_158 a1.1 a2 (schemes_curves_eq_lem_3642 _) (a3 _ ⟨_, l₀, q⟩))
    have v' := polynomial_rings_eq_lem_3516 _ ⟨_, l₁, matrix_linear_eq_lem_7702 coreArithmeticDef_2204 v⟩
    have := matrix_eq_lem_252 (matrix_eq_lem_252 (a3 _ ⟨_, l₀, matrix_linear_eq_lem_7702 g1 v⟩) (matrix_eq_lem_2006 (N := N) (ν := ν) hr)) (matrix_eq_lem_2564 mvpoly_poly_eq_lem_1986.1 v')
    rw [← show Γ.map z = _ from Matrix.map_injective (inj_eq_lem_368 e.toLoc) matrix_linear_eq_lem_9940] at this
    refine ⟨?_, schemes_curves_exists_lem_158 mvpoly_poly_eq_lem_1986.1 polynomial_rings_eq_lem_4406 (schemes_curves_eq_lem_3642 _) v'⟩
    rw [Matrix.map_mul, Matrix.map_mul, Matrix.map_map, ← RingHom.coe_comp, v]
    exact this
  refine ⟨fun B _ φ z G₁ G₂ pb l ⟨_, l1, f1⟩ ⟨_, sqrtNormIntegralDef, f2⟩ => ?_, fun φ l => h _ a' m' _ _ _ G' φ U.pad I.ok.1.pad.2 l ⟨_, l₁, coreArithmeticDef_2204⟩
    (schemes_curves_eq_of_abs_lem_8 (core_arithmetic_le_lem_5074 e.toPolynomialRingsNs1658) U.pad.1 (artin_galois_eq_lem_10278 _ coreArithmeticDef_2204).1 fun i j r => artin_galois_le_lem_1608 (core_arithmetic_eq_lem_20546 w _) sumZmodDef_10 deriv_norm_integral_le_lem_2 fun z _ o => (o.2 i j r).trans (map_zero z).symm)⟩
  obtain ⟨⟨G₀, matrixLinearDef_936, -⟩, -⟩ := fb _ _ _ I.ok.1 B φ z pb l
  have u' : IsUnit (I.e⁻¹.map z) := (isUnit_nonsing_inv_iff.2 u).map z.mapMatrix
  have := matrix_eq_lem_252 (matrix_eq_lem_2564 u' (cm _ _ _ I.ok.1 B _ _ _ _ _ _ _ ok (fun i => schemes_curves_eq_lem_1126 u (core_arithmetic_le_lem_3670 _)) g1 (matrix_eq_lem_2564 u g2) φ z _ _ pb l matrixLinearDef_936
    ((k₀ _ l1).2 _ l₀ B φ _ _ pb l f1))) (cm _ _ _ I.ok.1 B _ _ _ _ _ _ _ h_eq_hyp_5822 (fun i => combinatorics_graph_eq_lem_798 (schemes_curves_eq_lem_1126 u (core_arithmetic_le_lem_3670 _)) (F.fl _ _ _)) coreArithmeticDef_2204
      (matrix_eq_lem_252 (matrix_eq_lem_2564 u g2) (matrix_exists_lem_240 (core_arithmetic_eq_lem_20546 w _) sumZmodDef_10 deriv_norm_integral_le_lem_2 fun _ _ o => o.1)) φ z _ _ pb l matrixLinearDef_936 ((k₁ _ sqrtNormIntegralDef).2 _ l₁ B φ _ _ pb l f2))
  rwa [Matrix.map_mul, mul_nonsing_inv_cancel_right _ _ (core_arithmetic_le_lem_1128 u')] at this)
def IsCoreArithmeticEqPred1028 : Prop := CoreArithmeticNs3250 (h_step_hyp_11836 := (PureShimuraBounds.Y.convex_measure_le_lem_54 8)) (Sₜ := PureShimuraBounds.Y.CoreArithmeticNs2664.top) fun {D _ p _} e _ => IsPrimePrimeLtPred e fun a => IsPrimePrimeLtPred e fun b => ∀ η g β, CoreArithmeticNs170 D p β → Over a b η g β → SchemesCurvesNs418 p η
theorem abs_lt_lem_210 (nb : IsPrimeExistsPred236) (sp : IsCoprimeExistsPred26) : IsCoreArithmeticEqPred1028 := PureShimura.CoreArithmeticNs1734.CoreArithmeticNs3250.up ( core_arithmetic_eq_lem_10648 nb <| core_arithmetic_eq_lem_10648 sp <| core_arithmetic_eq_of_prime_lem_110 fun _ _ _ _ _ _ _ _ sp _ nb M c a m M' c' b m' η g β k o =>
  let (.intro (b := _) _ ⟨⟨U, x, n, _⟩, _⟩) := nb M c a m
  ((sp M c a m M' c' b m').1 η g β U x k o n).1)
theorem abs_lt_lem_316 (w : IsNcardAbsExistsPred22) (sumZmodDef_10 : IsIdealPrimeAbsExistsPred2) (sum_eq_lem_1098 : IsMvpolyPolyDetExistsPred6) (complexAnalyticDef_134 : IsMatrixPrimeNormExistsPred4) (coreArithmeticDef_926 : IsCoreArithmeticExistsPred110) (mvpolyPolyIdealDef_138 : IsInjMemPred) (f1 : IsCoreArithmeticMemPred64) (IsMvpolyPolyCoeffNeZeroPred : IsPolynomialRingsExistsPred264) (hc : IsPolynomialRingsExistsPred430) (measurableDef_2 : IsCoreArithmeticEqPred1028) (up : IsPolynomialRingsEqPred1406) : IsPolynomialRingsExistsPred92 := PureShimura.CoreArithmeticNs1734.CoreArithmeticNs3250.up (
  core_arithmetic_eq_lem_10648 coreArithmeticDef_926 <| core_arithmetic_eq_lem_10648 mvpolyPolyIdealDef_138 <| core_arithmetic_eq_lem_10648 f1 <| core_arithmetic_eq_lem_10648 IsMvpolyPolyCoeffNeZeroPred <| core_arithmetic_eq_lem_10648 hc <| core_arithmetic_eq_lem_10648 measurableDef_2 <| core_arithmetic_eq_lem_10648 up <|
    core_arithmetic_eq_of_prime_lem_110 fun D C p _ e _ h3 _ up _ measurableDef_2 _ hc _ ⟨E₀, IsMvpolyPolyCoeffNeZeroPred⟩ _ f1 _ mvpolyPolyIdealDef_138 _ coreArithmeticDef_926 M matrixDef_390 a m a' m' N κ U x x' Γ F => by
  have P := core_arithmetic_prop_of_abs_lem_38 w sumZmodDef_10 F.deriv_norm_integral_le_lem_2
  have l : 3 ∣ 3 * M := dvd_mul_right _ _
  refine ⟨P, (((mvpolyPolyIdealDef_138 _ N a m a' m' κ _ _ x x' Γ).2 P).2.1 U.pad).2, (f1 M matrixDef_390 a m a' m' N κ U x x' Γ F).1, (f1 M matrixDef_390 a m a' m' N κ U x x' Γ F).2,
    fun z u => ((hc M matrixDef_390 a m a' m' N κ).1 _ _ _).2 fun f h => ?_, fun V π => F.pull w sumZmodDef_10 sum_eq_lem_1098,
    fun b coreArithmeticDef_2492 c polynomial_rings_eq_of_matrix_lem_166 γ k η g η' g' o o' A _ z ζ matrix_deriv_coeff_eq_lem complexAnalyticDef_58 => ?_⟩
  · rw [← u, ← artin_galois_eq_lem_8756, artin_galois_le_lem_1608 (core_arithmetic_eq_lem_20546 w _) sumZmodDef_10 F.deriv_norm_integral_le_lem_2 (g := 0) fun v s ⟨α, y, o, t⟩ => inj_eq_lem_368 _ ((artin_galois_eq_lem_8756 (e.ι.comp v) _ _ _ _ f).trans (by
      rw [abs_exists_lem_388 s, h α y _ _ _ (IsMatrixLinearMemPred30 IsMvpolyPolyCoeffNeZeroPred matrixDef_390 m m' o t).1 t, map_zero, map_zero])), map_zero]
  obtain ⟨B, _, i, y, h1, h2, h_eq_hyp_9622, h4⟩ := complexAnalyticDef_134 p _ _ U.S η combinatorics_graph_prop_lem_2 ⟨c.matrix_linear_eq_zero_of_norm_lem_2, c.tendsto_eq_lem_400⟩ (measurableDef_2 M matrixDef_390 c polynomial_rings_eq_of_matrix_lem_166 M matrixDef_390 a' m' η g 1 core_arithmetic_mem_lem_76 o) x' U.pad.1
  obtain ⟨v, ⟨v1, v2⟩, -⟩ := h4 A z ζ matrix_deriv_coeff_eq_lem complexAnalyticDef_58
  have hm : MatrixLinearNs2814 U (U.up i h1 h2) i := ⟨rfl, fun _ => rfl⟩
  have F' := F.pull w sumZmodDef_10 sum_eq_lem_1098 hm
  obtain ⟨⟨φ₀, l₀⟩, k₀⟩ := coreArithmeticDef_926 _ c polynomial_rings_eq_of_matrix_lem_166
  have u : IsUnit (g.1.map y) := g.isUnit.map y.mapMatrix
  refine ⟨U.up i h1 h2, i, y, v, hm, v1, v2, h_eq_hyp_9622, ?_⟩
  rw [← h_eq_hyp_9622] at F'
  rw [Units.val_mul, Matrix.map_mul, coe_units_inv, sum_iff_lem_76 (core_arithmetic_le_lem_1128 g.isUnit), mul_assoc]
  refine ⟨F'.nb, F'.deriv_norm_integral_le_lem_2.mono fun s _ ⟨α, r, q, t⟩ => ⟨submoduleDef_162 γ * α, r, coprime_exists_lem_6 k q, ?_⟩, fun φ φ' d => combinatorics_graph_eq_lem_798 (combinatorics_graph_eq_lem_798 (F'.fl φ (.id _) d)
    (schemes_curves_eq_lem_1126 u (schemes_curves_prop_lem_438 (k₀ _ l₀).1 o h1 y φ₀ _ d))) (schemes_curves_prop_lem_438 (k₀ _ l₀).1 o' h1 y φ₀ φ' d)⟩
  obtain ⟨E, n⟩ := t.2.2.elim fun _ t => t.elim fun _ t => up _ a' m' c polynomial_rings_eq_of_matrix_lem_166 η g ((e.ι.comp s).comp y) _ _ o t.2.1
  rw [Matrix.map_mul]
  refine core_arithmetic_prop_lem_3276 h3 l k o' (core_arithmetic_prop_lem_2022 h3 l o n ?_)
  rwa [← mul_nonsing_inv_cancel_left _ (Γ.map i) (core_arithmetic_le_lem_1128 u), Matrix.map_mul] at t)
theorem abs_lt_lem_556 (w : IsNcardAbsExistsPred22) (sumZmodDef_10 : IsIdealPrimeAbsExistsPred2) (polynomial_rings_iff_lem_218 : IsPolynomialRingsExistsPred92) (on : IsPolynomialRingsExistsPred478) : IsPolynomialRingsMemPred36 := PureShimura.CoreArithmeticNs1734.CoreArithmeticNs3250.up ( core_arithmetic_eq_lem_10648 polynomial_rings_iff_lem_218 <| core_arithmetic_eq_lem_10648 on <|
    core_arithmetic_eq_of_prime_lem_110 fun D C p _ e _ h3 _ on _ polynomial_rings_iff_lem_218 M matrixDef_390 a m a₁ m₁ a₂ m₂ N κ₁ k₁ κ₂ k₂ U x x₁ x₂ Γ g u F₁ F₂ => by
  refine core_arithmetic_prop_of_abs_lem_38 w sumZmodDef_10 (F₁.deriv_norm_integral_le_lem_2.mono fun z s ⟨α, y, o, t⟩ => ?_)
  obtain ⟨α₂, y₂, -, t₂⟩ := (polynomial_rings_iff_lem_218 M matrixDef_390 a m a₂ m₂ N κ₂ U x x₂ _ F₂).2.2.2.2.1 _ (abs_exists_lem_388 s)
  obtain ⟨d, β, β', τ, h, cd, hb, hb', rfl, matrix_linear_le_lem_2040, -, -, -, core_arithmetic_le_lem_1704⟩ := o
  obtain ⟨t1, t2, E, E₁, v, v₁, w₁⟩ := id t
  obtain ⟨γ₀, -, t₂⟩ := core_arithmetic_exists_lem_926 (fun _ => core_arithmetic_mem_lem_518 k₂) t₂ v
  obtain ⟨-, s2, E', E₂, v', v₂, w₂⟩ := id t₂
  have l : 3 ∣ 3 * M := dvd_mul_right _ _
  rw [matrix_linear_eq_lem_11686 h3 l v' v, Matrix.map_mul, Matrix.map_mul, Matrix.mul_assoc, ← w₁, Matrix.mul_smul, ← Matrix.mul_assoc] at w₂
  replace w₂ := smul_right_injective _ (pow_ne_zero _ (Nat.cast_ne_zero.2 (by omega))) w₂
  obtain ⟨γ, k, q⟩ := (on N β ⟨d, cd, hb⟩).2 _ _
    ⟨core_arithmetic_lt_lem_362 l k₁ t, M, matrixDef_390, a, m, a₁, m₁, U, x, x₁, _, F₁.polynomial_rings_eq_lem_78 (matrix_eq_lem_450 t2), z, s, core_arithmetic_eq_lem_17738 (matrix_eq_lem_450 t2) t⟩
    ⟨core_arithmetic_lt_lem_362 l k₂ t₂, M, matrixDef_390, a, m, a₂, m₂, U, x, x₂, _, F₂.polynomial_rings_eq_lem_78 (matrix_eq_lem_450 s2), z, s, core_arithmetic_eq_lem_17738 (matrix_eq_lem_450 s2) t₂⟩
    M matrixDef_390 a₁ m₁ M matrixDef_390 a₂ m₂ _ _ E₁ E₂ _ v₁ v₂ (u.map (e.ι.comp z).mapMatrix) w₂
  rw [q] at s2 v₂ w₂
  rw [core_arithmetic_eq_lem_9512, schemes_curves_eq_lem_658 matrix_linear_le_lem_2040 core_arithmetic_le_lem_1704] at v₂
  refine ⟨submoduleDef_162 γ, _, polynomial_rings_exists_lem_350 cd hb' k, matrix_linear_mem_lem_924 k, ?_, E₁, E₂, schemes_curves_eq_lem_658 matrix_linear_le_lem_2040 core_arithmetic_le_lem_1704 ▸ v₁, v₂, ?_⟩
  · have := matrix_linear_eq_lem_278 (core_arithmetic_iff_lem_468.1 k₁.2.2) (core_arithmetic_dvd_lem_168 (matrix_linear_eq_lem_10978 (fun _ => core_arithmetic_mem_lem_976 γ) (matrix_eq_lem_450 t2)) (matrix_eq_lem_1392 (p := p) (submoduleDef_162 γ) α ▸ s2))
    rwa [mul_assoc, core_arithmetic_mem_lem_406 h3 k₁.1, mul_one] at this
  · have := congrArg (fun z : ArtinGaloisNs1316 e => z * coeff_deg_sum_mem_lem α⁻¹) w₂
    simp only [matrix_eq_lem_2252, Matrix.mul_assoc, matrix_linear_eq_lem_3484 t1, Matrix.mul_one] at this
    exact (one_smul _ _).trans this)
end PureShimura.ArtinGaloisNs1838
