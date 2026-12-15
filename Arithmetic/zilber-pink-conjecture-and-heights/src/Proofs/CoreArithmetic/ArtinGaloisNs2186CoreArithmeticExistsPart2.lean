import Proofs.CoreArithmetic.ArtinGaloisNs2186LinIndepEq
import Proofs.ArtinGalois.CoreArithmeticNs3352PolyIffInj
import Proofs.PolynomialRings.ArtinGaloisNs1838PolynomialRingsEq
import Proofs.CoreArithmetic.ArtinGaloisNs1838CoreArithmeticExists
import Proofs.CoreArithmetic.ArtinGaloisNs1838CoreArithmeticEqPart3
import Proofs.CoreArithmetic.CoreArithmeticNs1734PrimeExistsPred202
import Proofs.CoreArithmetic.ArtinGaloisNs1838CoreArithmeticEq
import Proofs.CoreArithmetic.ArtinGaloisNs2186CoprimeExistsPred20
set_option synthInstance.maxSize 9999
set_option exponentiation.threshold 999
set_option linter.all false
variable [PureShimuraBounds.CoreArithmeticNs3352.MvpolyPolyStruct20]
set_option autoImplicit false
noncomputable section
namespace PureShimura.ArtinGaloisNs1838.ArtinGaloisNs2186
open Matrix CoreArithmeticNs1734 CoreArithmeticNs1734.K CoreArithmeticNs1734.A CoreArithmeticNs1734.CoreArithmeticNs2402 PolynomialRingsNs280
open CoreArithmeticNs3762 (ArtinGaloisNs3002 mvpoly_poly_eq_lem_4 coeff_deg_sum_mem_lem Over IsDisjointExistsPred12 matrixMatrixDef_106)
variable {p d N M M' : ℕ} [Fact p.Prime] {D : PolynomialRingsNs280} {𝒞 : D.LinearRecurrenceNs6} {α α' β β' : CoreArithmeticNs1920 D.n ℚ} {e : ConvexMeasureNs1330 D 𝒞 p} {E E' Z Z' : ArtinGaloisNs1316 e}
  {y : IsPolynomialRingsEqPred490 D.n ℝ} {b : CoreArithmeticNs3552 e (3 * M)} {b' : CoreArithmeticNs3552 e (3 * M')} {n n' : ArtinGaloisNs1350 e} {x : ℂ}
section
variable (h3 : 3 < p) (up : CoreArithmeticNs3762.TensorLiouvilleNs96 e.𝒜)
include h3 up
end
def IsCoreArithmeticExistsPred282 : Prop := CoreArithmeticNs3250 (h_step_hyp_11836 := (PureShimuraBounds.Y.convex_measure_le_lem_54 11)) (Sₜ := PureShimuraBounds.Y.CoreArithmeticNs2664.top) fun {D _ p _} e _ => (∀ N α y β β' α', ArtinGaloisNs636 e N α y → CoreArithmeticNs170 D p β → CoreArithmeticNs170 D p β' → α' * β = β' * α →
    ArtinGaloisNs3002 D D (p ^ (2 * N)) α' → CoreArithmeticNs3762.Eqv p 3 α' 1 → ArtinGaloisNs636 e N α' (mvpoly_poly_eq_lem_4 β y)) ∧
  ∀ N α β y, ArtinGaloisNs636 e N α (mvpoly_poly_eq_lem_4 β y) → CoreArithmeticNs170 D p β → ∃ β' α₀, CoreArithmeticNs170 D p β' ∧ β' * α₀ = α * β ∧ ArtinGaloisNs636 e N α₀ y
theorem abs_lt_lem_186 (core_arithmetic_eq_lem_17954 : IsPolynomialRingsExistsPred116) (gp : IsPrimeCoprimeAbsExistsPred2) : IsCoreArithmeticExistsPred282 := PureShimura.CoreArithmeticNs1734.CoreArithmeticNs3250.up ( core_arithmetic_eq_lem_10648 core_arithmetic_eq_lem_17954 <| core_arithmetic_eq_lem_10648 gp <| core_arithmetic_eq_of_prime_lem_110 fun D C p _ e _ h3 _ gp _ core_arithmetic_eq_lem_17954 => by
  refine (fun h k => ⟨h, k h⟩ : _ → (_ → _) → _) (fun N α y β β' α' g k k' q h v => ?_) fun t N α β y g k => ?_
  · have c := Nat.coprime_one_left p
    have i := e.IsMvpolyPolyCardExistsPred10 _ _ _ k.choose_spec.2 (core_arithmetic_exists_lem_540 g).2.1
    obtain ⟨a, m, ξ, E, o⟩ := e.val_fld_2590.cover 1 _ c i
    obtain ⟨a', m', val_fld_48, E', o'⟩ := e.val_fld_2590.cover 1 _ c (e.IsMvpolyPolyCardExistsPred10 _ _ _ h i)
    obtain ⟨U, x, x', Γ, f, z, s, rfl, rfl, t⟩ := core_arithmetic_eq_lem_17954 N α y β β' α' g k k' q h 1 c a m a' m' ξ val_fld_48 E E' o o'
    exact ⟨v, 1, c, a, m, a', m', U, x, x', Γ, f, z, s, t⟩
  have h := (core_arithmetic_exists_lem_540 g).1
  have b := k.choose_spec.2
  obtain ⟨-, d, β', c, b', u⟩ := gp.2.2.1 _ (prime_mem_lem_40 (complex_analytic_prop_lem_10 h b))
  have k' : CoreArithmeticNs170 D p β' := ⟨d, c, b'⟩
  rw [norm_lt_lem_98 b', ← matrix_eq_lem_1392] at u
  have := t N α _ _ _ (β'⁻¹ * (α * β)) g (core_arithmetic_eq_lem_3408 k) (core_arithmetic_eq_lem_3408 k') (by rw [mul_assoc, mul_assoc, core_arithmetic_eq_lem_13728 b, mul_one])
    (polynomial_rings_exists_of_coprime_lem e.w (complex_analytic_prop_lem_10 (core_arithmetic_eq_lem_25606 b') (complex_analytic_prop_lem_10 h b)) u (by
      rw [matrix_eq_lem_2252, matrix_eq_lem_2252, ← mul_smul_comm, ← smul_mul_assoc]
      exact (core_arithmetic_eq_lem_21140 _ (core_arithmetic_eq_lem_3408 k')).mul ((core_arithmetic_eq_lem_12254 _ h).mul (core_arithmetic_eq_lem_21140 _ k))) (by
      rw [inv_eq_right_inv (MatrixLinearNs1452.MatrixLinearNs2.matrix_linear_exists_lem_1462 (core_arithmetic_eq_lem_21856 b') (MatrixLinearNs1452.MatrixLinearNs2.matrix_linear_exists_lem_1462 (core_arithmetic_eq_lem_13728 h) (core_arithmetic_eq_lem_13728 b))), matrix_eq_lem_2252, matrix_eq_lem_2252, ← smul_mul_assoc, ← mul_smul_comm]
      exact ((core_arithmetic_eq_lem_21140 _ (core_arithmetic_eq_lem_3408 k)).mul (core_arithmetic_eq_lem_12254 _ (core_arithmetic_eq_lem_25606 h))).mul (core_arithmetic_eq_lem_21140 _ k'))) (polynomial_rings_prop_of_abs_lem_30 three_pos (by rw [convex_measure_eq_lem_3208]; exact u.2.1))
  rw [← core_arithmetic_eq_lem_9512, core_arithmetic_eq_lem_21856 b, matrix_linear_ne_zero_lem_240] at this
  exact ⟨β', _, k', by rw [← mul_assoc, core_arithmetic_eq_lem_13728 b', one_mul], this⟩)
def IsCoreArithmeticExistsPred416 : Prop := CoreArithmeticNs3250 (h_step_hyp_11836 := (PureShimuraBounds.Y.convex_measure_le_lem_54 25)) (Sₜ := PureShimuraBounds.Y.CoreArithmeticNs2664.top) fun {D _ p _} e _ => ∀ N E₀, ArtinGaloisNs2632 e E₀ → ∀ n ∈ AbelianHeightsNs22 p e.H e.μ e.artinGaloisDef_1360 N,
  ∃ α, ArtinGaloisNs636 e N α D.y₀ ∧ ArtinGaloisNs842 α (mvpolyPolyDef_574 e n * E₀) (p ^ (2 * N))
theorem abs_lt_lem_362 (w : IsNcardAbsExistsPred22) (sum_eq_lem_1098 : IsAbsSumLePred38) (coreArithmeticDef_926 : IsCoreArithmeticExistsPred110) (cn : IsCoreArithmeticIffPred54) (nb : IsPrimeExistsPred236) (polynomial_rings_eq_lem_4404 : IsPolynomialRingsMemPred10) (ge : IsPolynomialRingsExistsPred232) (polynomial_rings_iff_lem_218 : IsPolynomialRingsExistsPred92) (tr : IsCoreArithmeticExistsPred282) : IsCoreArithmeticExistsPred416 := PureShimura.CoreArithmeticNs1734.CoreArithmeticNs3250.up (
  core_arithmetic_eq_lem_10648 coreArithmeticDef_926 <| core_arithmetic_eq_lem_10648 (core_arithmetic_eq_lem_15234 (core_arithmetic_prop_lem_3550 cn)) <| core_arithmetic_eq_lem_10648 nb <| core_arithmetic_eq_lem_10648 polynomial_rings_eq_lem_4404 <| core_arithmetic_eq_lem_10648 ge <| core_arithmetic_eq_lem_10648 polynomial_rings_iff_lem_218 <| core_arithmetic_eq_lem_10648 tr <| core_arithmetic_eq_lem_10648 (core_arithmetic_eq_lem_15234 (core_arithmetic_prop_lem_3550 core_arithmetic_eq_lem_7884)) <|
    core_arithmetic_eq_of_prime_lem_110 fun D C p _ e _ h3 _ K _ tr _ polynomial_rings_iff_lem_218 _ ge _ polynomial_rings_eq_lem_4404 _ nb _ cn _ coreArithmeticDef_926 N E₀ IsMvpolyPolyCoeffNeZeroPred n hn => by
  have c := Nat.coprime_one_left p
  have W := core_arithmetic_eq_lem_20546 w e.toLoc
  obtain ⟨-, tensorPower, -, h_le_hyp_12734, -⟩ := w.2 p e.toLoc
  obtain ⟨-, -, -, ⟨i, ch, -⟩, -⟩ := e.prod_mem_of_submodule_lem_12.polynomial_rings_prop_of_mvpoly_poly_lem_702.2
  obtain ⟨a₀, m₀, h_poly_hyp_58, F, h_eq_hyp_7248⟩ := e.val_fld_2590.cover 1 _ c ⟨i, ch⟩
  obtain ⟨φ₀, l₀⟩ := (coreArithmeticDef_926 _ a₀ m₀).1
  have t := (matrix_linear_ne_zero_lem_240 D.y₀).symm
  obtain ⟨a, m, -, -, ξ, φ, -, ⟨F', o⟩, -, l, fl⟩ := e.val_fld_2590.can _ a₀ m₀ φ₀ h_poly_hyp_58 _ F l₀ h_eq_hyp_7248 (e.val_fld_2590.hs _ a₀ m₀ φ₀ 1 1 h_poly_hyp_58 F l₀ c complex_analytic_ne_zero_lem_18 (t ▸ h_eq_hyp_7248))
  have ok := ((coreArithmeticDef_926 _ a m).2 φ l).1
  obtain ⟨x₀, -, rfl, -⟩ := IsMvpolyPolyCoeffNeZeroPred.2 1 c a m 1 ξ F' core_arithmetic_mem_lem_76 (t ▸ o)
  obtain ⟨-, ⟨U, x, n1, polynomial_rings_not_lem_24⟩, convexMeasureDef_106⟩ := nb 1 c a m
  obtain ⟨y, -⟩ := polynomial_rings_not_lem_24 e.W (.id _) x₀ tensorPower.2 ⟨_, _, _, o, fun c _ => ⟨_, rfl, rfl⟩⟩
  obtain ⟨J, I, π, ⟨h1, h2, -, h4⟩, -, -⟩ := (convexMeasureDef_106 U x n1).2.2 φ (4 * N + 1) l (det_abs_le_lem_6 x ▸ (schemes_curves_eq_of_abs_lem_8 (core_arithmetic_le_lem_5074 e.toPolynomialRingsNs1658) a.matrix_linear_eq_zero_of_norm_lem_2 ok.wn fun i j h =>
    fl i j (by
      have := e.hH.2.2 i
      have := e.hH.2.2 j
      rw [Fin.lt_def]
      omega)).map x)
  have pt : ∀ {V : mvpolyPolySuppDef_14 e} {𝒪}, V.CoreArithmeticNs3878 𝒪 → ¬ (p : V.S) ∣ 1 → ∃ z, z ∈ 𝒪 := fun h k => by_contra fun q => k (h 1 fun z _ o => (q ⟨z, o⟩).elim)
  have polynomial_rings_exists_of_coeff_lem_6 : ∀ {A : Type} [CommRing A], (polynomial_rings_eq_lem_4420 p A).IsPrime → ¬ (p : A) ∣ 1 := fun h k =>
    h.ne_top ((Ideal.eq_top_iff_one _).2 (Ideal.mem_span_singleton.2 k))
  obtain ⟨z₀, -⟩ := pt (sum_eq_lem_1098 p _ _ J W).2.2.2.1 fun k => polynomial_rings_exists_of_coeff_lem_6 W.2.2.1.isPrime (map_one y ▸ schemes_curves_dvd_lem_12 y (h4 1 (by rwa [map_one])))
  obtain ⟨V₀, π₀, -, g1, g2, -⟩ := val_mem_lem W sum_eq_lem_1098 tensorPower.2 W.2.2.1.isPrime z₀
  have pl := fun U I => ((cn _ _ _ ok e.W rfl e.artinGaloisDef_1360 U W h_le_hyp_12734).2 (4 * N + 1) I).1
  obtain ⟨I₀, -, core_arithmetic_le_lem_4728, -⟩ := pl J I V₀ π₀ g1
  obtain ⟨a', κ, V, π', x', g, ⟨m', h_mem_hyp_2852, s1, s2, fa⟩, matrixLinearDef_510⟩ := ge N 1 c a m V₀ φ I₀ l (by rw [core_arithmetic_le_lem_4728, h2]; exact (n1.pull h1).pull g1) g2 n hn
  obtain ⟨I₁, -, mvpolyPolyDef_950, core_arithmetic_eq_lem_9840, -⟩ := pl V₀ I₀ V π' s1
  rw [← mvpolyPolyDef_950, ← core_arithmetic_eq_lem_9840] at fa
  obtain ⟨z, s, β, E, ε, h_eq_hyp_3810, v, rfl, cp⟩ := pt (polynomial_rings_eq_lem_4404 _ E₀ IsMvpolyPolyCoeffNeZeroPred 1 c a m V φ I₁ l fa.nb.1 1 ⟨one_mem _, map_one e.artinGaloisDef_1360.mapMatrix⟩) (polynomial_rings_exists_of_coeff_lem_6 matrixLinearDef_510)
  obtain ⟨α, y, -, t⟩ := (polynomial_rings_iff_lem_218 1 c a m a' m' N κ V _ x' _ fa).2.2.2.2.1 _ (abs_exists_lem_388 s)
  obtain ⟨γ, -, t⟩ := core_arithmetic_exists_lem_926 (fun _ => core_arithmetic_mem_lem_518 h_mem_hyp_2852) t v
  obtain ⟨-, t2, E₁, E', v₁, v₂, q⟩ := id t
  obtain ⟨β', α₀, k', r, tac_step_4⟩ := tr.2 N _ β _
    ⟨core_arithmetic_lt_lem_362 dvd_rfl h_mem_hyp_2852 t, 1, c, a, m, a', m', V, _, x', _, fa.polynomial_rings_eq_lem_78 (matrix_eq_lem_450 t2), z, s, core_arithmetic_eq_lem_17738 (matrix_eq_lem_450 t2) t⟩ h_eq_hyp_3810
  refine ⟨α₀, tac_step_4, β', k', 1, c, a', m', _, E', by rwa [r, core_arithmetic_eq_lem_9512], ?_⟩
  obtain ⟨n', -, a1⟩ := polynomial_rings_exists_of_abs_lem (K _ e.W (matrix_linear_eq_lem_2250 e.w e.K.subtype)).1 hn
  obtain ⟨k, u, a2⟩ := core_arithmetic_exists_lem_382 tensorPower a1 (I₁.fr.1.1.1.map z.mapMatrix) cp
  rw [one_mul] at a2
  change _ = mvpolyPolyDef_574 e (Matrix.map _ z) * E₁ at q
  rw [Matrix.map_mul, Matrix.map_mul, Matrix.map_map, ← RingHom.coe_comp, s, matrix_linear_eq_lem_11686 h3 dvd_rfl v₁ v, mul_assoc, matrix_eq_lem_114, Matrix.mul_assoc] at q
  rw [r, matrix_eq_lem_2252 _ β, ← Matrix.mul_assoc E', ← Matrix.smul_mul, q, ← Matrix.mul_assoc, ← Matrix.mul_assoc (mvpolyPolyDef_574 e n), ← matrix_eq_lem_114, a2, matrix_eq_lem_114 k,
    Matrix.mul_assoc (mvpolyPolyDef_574 e k)]
  exact ((core_arithmetic_exists_of_matrix_lem_4 u).symm.trans (core_arithmetic_exists_of_matrix_lem_4 (s2.1.map z.mapMatrix))).mul _)
theorem abs_lt_lem_400 (w : IsNcardAbsExistsPred22) (convexMeasureDef_662 : IsCoreArithmeticExistsPred390) (IsMvpolyPolyCoeffNeZeroPred : IsPolynomialRingsExistsPred264) (matrixLinearDef_1292 : IsPolynomialRingsExistsPred416) (up : IsCoreArithmeticEqPred2620) (tr : IsCoreArithmeticExistsPred282) (mvpoly_poly_ideal_mem_lem_34 : IsCoreArithmeticExistsPred416) : IsPolynomialRingsExistsPred478 := PureShimura.CoreArithmeticNs1734.CoreArithmeticNs3250.up (
  core_arithmetic_eq_lem_10648 (core_arithmetic_eq_lem_15234 convexMeasureDef_662) <| core_arithmetic_eq_lem_10648 IsMvpolyPolyCoeffNeZeroPred <| core_arithmetic_eq_lem_10648 matrixLinearDef_1292 <| core_arithmetic_eq_lem_10648 up <| core_arithmetic_eq_lem_10648 tr <| core_arithmetic_eq_lem_10648 mvpoly_poly_ideal_mem_lem_34 <| core_arithmetic_eq_lem_10648 (core_arithmetic_eq_lem_15234 (core_arithmetic_prop_lem_3550 core_arithmetic_eq_lem_7884)) <|
    core_arithmetic_eq_of_prime_lem_110 fun D C p _ e _ h3 _ K _ mvpoly_poly_ideal_mem_lem_34 _ tr _ up _ matrixLinearDef_1292 _ ⟨E₀, IsMvpolyPolyCoeffNeZeroPred⟩ _ convexMeasureDef_662 N β h_eq_hyp_3810 => by
  obtain ⟨-, tensorPower, -⟩ := w.2 p e.toLoc
  obtain ⟨g1, s, sl, g2⟩ := convexMeasureDef_662 N
  choose! A A1 A2 using mvpoly_poly_ideal_mem_lem_34 N E₀ IsMvpolyPolyCoeffNeZeroPred
  obtain ⟨F, t, ht, f, rfl⟩ := IsMvpolyPolyCoeffNeZeroPred.1
  obtain ⟨S, hS⟩ := f.sec
  obtain ⟨t', -, tt⟩ := MatrixLinearNs1452.MatrixLinearNs2.matrix_linear_exists_lem_478 ht
  have sum_eq_lem_636 : ∀ n ∈ s, ∀ n' ∈ s, PolynomialRingsNs756 e.w.V (mvpolyPolyDef_574 e n * (t * mvpolyPolyDef_574 e F)) (mvpolyPolyDef_574 e n' * (t * mvpolyPolyDef_574 e F)) → n = n' := fun n a n' a' r => by
    have := (r.mul (mvpolyPolyDef_574 e S)).mul t'
    simp only [Matrix.mul_assoc _ _ (mvpolyPolyDef_574 e S), norm_ne_zero_of_deriv_inj_lem hS, mul_one, mul_assoc, tt] at this
    obtain ⟨_, b, -⟩ := polynomial_rings_exists_of_abs_lem (K _ e.W (matrix_linear_eq_lem_2250 e.w e.K.subtype)).1 (sl a)
    obtain ⟨_, b', -⟩ := polynomial_rings_exists_of_abs_lem (K _ e.W (matrix_linear_eq_lem_2250 e.w e.K.subtype)).1 (sl a')
    exact (g2 n' (sl a')).unique ⟨a, core_arithmetic_exists_lem_882 b b' this⟩ ⟨a', 1, isUnit_one, (one_mul _).symm⟩
  have artin_galois_le_lem_820 : ∀ {x Z}, x ∈ AbelianHeightsNs22 p e.H e.μ e.artinGaloisDef_1360 N → PolynomialRingsNs756 e.w.V (mvpolyPolyDef_574 e x * mvpolyPolyDef_574 e F) Z → ∃ n : s, PolynomialRingsNs756 e.w.V (mvpolyPolyDef_574 e n.1 * mvpolyPolyDef_574 e F) Z := fun a r => by
    obtain ⟨n, ⟨b, g, u, rfl⟩, -⟩ := g2 _ a
    rw [matrix_eq_lem_114, Matrix.mul_assoc] at r
    exact ⟨⟨n, b⟩, (core_arithmetic_exists_of_matrix_lem_4 u).trans r⟩
  have B : ∀ α, ArtinGaloisNs636 e N α D.y₀ → ∃ n : s, PolynomialRingsNs756 e.w.V (mvpolyPolyDef_574 e n.1 * mvpolyPolyDef_574 e F) ((p : ℂ) ^ (2 * N) • (mvpolyPolyDef_574 e F * coeff_deg_sum_mem_lem α)) := fun α g => by
    obtain ⟨-, h1, j, ideal_zmod_eventually_lem, h2⟩ := matrixLinearDef_1292 N α g
    obtain ⟨Γ, a, b, r⟩ := core_arithmetic_eq_lem_236 hS f tensorPower (K _ _ (matrix_linear_eq_lem_2250 e.w _)).2 (core_arithmetic_exists_lem_540 g).1 h1 ideal_zmod_eventually_lem h2
    obtain ⟨x, c, k, u, q⟩ := g1 Γ a fun i j => by rw [b, sub_self]; exact zero_mem _
    rw [q, matrix_eq_lem_114, Matrix.mul_assoc] at r
    exact artin_galois_le_lem_820 c ((core_arithmetic_exists_of_matrix_lem_4 u.1).trans r)
  choose φ hφ using fun n : s => B _ (A1 n (sl n.2))
  have mvpolyPolyAbsDef_78 : ∀ {d α} (n : s), ArtinGaloisNs3002 D D d α → IsDisjointExistsPred12 e.w D α → matrix_linear_prop_lem_860 p α ∈ matrix_linear_exists_lem_1216 D p 3 →
      PolynomialRingsNs756 e.w.V (mvpolyPolyDef_574 e (φ n).1 * mvpolyPolyDef_574 e F) ((p : ℂ) ^ (2 * N) • (mvpolyPolyDef_574 e F * coeff_deg_sum_mem_lem α)) → ∃ γ ∈ D.core_arithmetic_eq_of_matrix_lem_476 3, α = submoduleDef_162 γ * A n := fun n h o k r =>
    have g := A1 n (sl n.2)
    inj hS f h3 (core_arithmetic_exists_lem_540 g).1 h (matrixLinearDef_1292 N _ g).1 o (core_arithmetic_exists_lem_540 g).2.2 k (.matrix_linear_eq_of_ideal_lem (tensorLiouvilleDef_20 _) ((hφ n).symm.trans r))
  have sj : Function.Surjective φ := Finite.surjective_of_injective fun n n' q => by
    have g := A1 n' (sl n'.2)
    obtain ⟨γ, m, z⟩ := mvpolyPolyAbsDef_78 n (core_arithmetic_exists_lem_540 g).1 (matrixLinearDef_1292 N _ g).1 (core_arithmetic_exists_lem_540 g).2.2 (q ▸ hφ n')
    exact Subtype.ext (sum_eq_lem_636 _ n.2 _ n'.2 ((A2 n (sl n.2)).cont_eq_zero_lem h3 up (.convexMeasureDef_16 (prime_ne_zero_lem_36 m) (z ▸ A2 n' (sl n'.2)))))
  refine ⟨fun α ⟨d, β₁, β', τ, h, cd, hb, hb', y, matrix_linear_le_lem_2040, polynomial_rings_le_lem_1078, core_arithmetic_le_lem_1400, core_arithmetic_le_lem_2942, core_arithmetic_le_lem_1704⟩ k v => ?_, fun α α' g g' M c b m M' c' b' m' ξ val_fld_48 E E' k o o' u q => ?_⟩
  · obtain ⟨q, ν, r, hr, l, z⟩ := f.ty1 N τ ⟨h, matrix_linear_le_lem_2040, polynomial_rings_le_lem_1078, core_arithmetic_le_lem_1400, core_arithmetic_le_lem_2942⟩
    have h_step_hyp_47786 := abs_eq_lem_482 f.del.1 f.del.2 N
    obtain ⟨n, a⟩ := artin_galois_le_lem_820 (x := r * cont_eq_lem_108 p e.H e.μ N ν e.W) ⟨ν, r, ⟨MatrixLinearNs1452.matrix_linear_ne_zero_lem_222 hr.1, hr.2⟩, l, by
      obtain ⟨r, rfl⟩ := abs_exists_lem_176 hr.1
      exact commute_diagonal _ _⟩ .core_arithmetic_eq_lem_114
    obtain ⟨n, rfl⟩ := sj n
    obtain ⟨γ, m, i⟩ := mvpolyPolyAbsDef_78 n (complex_analytic_prop_lem_10 polynomial_rings_le_lem_1078 h_step_hyp_47786.1) (schemes_curves_eq_lem_2610 h_step_hyp_47786.1 q h_step_hyp_47786.2) (matrix_eq_lem_1392 τ _ ▸ matrix_mem_lem_130 (coprime_lt_lem_4 polynomial_rings_le_lem_1078 matrix_linear_le_lem_2040.2.2.1) (N.rec
      (by rw [pow_zero, convex_measure_eq_lem_3208]; exact core_arithmetic_mem_lem_1244) fun N ih => by
        rw [pow_succ, matrix_eq_lem_1392]; exact matrix_mem_lem_130 ih (coprime_lt_lem_4 e.prod_mem_of_submodule_lem_12.core_arithmetic_eq_lem_18274.1.choose_spec e.prod_mem_of_submodule_lem_12.core_arithmetic_eq_lem_18274.2.2.1))) (by rwa [z, matrix_eq_lem_114 _ F])
    exact y ▸ tr.1 N _ _ β₁ _ α (A1 n (sl n.2)) ⟨d, cd, hb⟩ (core_arithmetic_mem_lem_1090 ⟨d, cd, hb'⟩ (prime_ne_zero_lem_36 m)) (by rw [core_arithmetic_le_lem_1704, i, mul_assoc]) k v
  have T : ∀ {α M} {b : CoreArithmeticNs3552 e (3 * M)} {ξ E}, ArtinGaloisNs636 e N α (CoreArithmeticNs3762.mvpoly_poly_eq_lem_4 β D.y₀) → M.Coprime p → b ∈ e.𝒜 _ → b.ArtinGaloisNs2186 ξ (CoreArithmeticNs3762.mvpoly_poly_eq_lem_4 α (CoreArithmeticNs3762.mvpoly_poly_eq_lem_4 β D.y₀)) E →
      ∃ n ∈ s, ∃ β', CoreArithmeticNs170 D p β' ∧ β' * A n = α * β ∧ PolynomialRingsNs756 e.w.V (mvpolyPolyDef_574 e n * (t * mvpolyPolyDef_574 e F)) ((p : ℂ) ^ (2 * N) • (E * coeff_deg_sum_mem_lem α * coeff_deg_sum_mem_lem β)) :=
    fun {α M b ξ E} g c m o => by
      obtain ⟨β', α₀, k', r, g⟩ := tr.2 N α β _ g h_eq_hyp_3810
      obtain ⟨n, a⟩ := B _ g
      obtain ⟨n, rfl⟩ := sj n
      obtain ⟨γ, l, rfl⟩ := mvpolyPolyAbsDef_78 n (core_arithmetic_exists_lem_540 g).1 (matrixLinearDef_1292 N _ g).1 (core_arithmetic_exists_lem_540 g).2.2 a
      rw [← mul_assoc] at r
      have k := core_arithmetic_mem_lem_1090 k' (prime_ne_zero_lem_36 l)
      exact ⟨n, n.2, _, k, r, (A2 n (sl n.2)).cont_eq_zero_lem h3 up ⟨_, k, M, c, b, m, ξ, E, by rwa [r, core_arithmetic_eq_lem_9512], by
        rw [r, matrix_eq_lem_2252, Matrix.mul_assoc]; exact .core_arithmetic_eq_lem_114⟩⟩
  obtain ⟨n, a, β₁, k₁, r₁, s₁⟩ := T g c m o
  obtain ⟨n', a', β₂, k₂, r₂, s₂⟩ := T g' c' m' o'
  rw [q, Matrix.mul_assoc _ E] at s₂
  obtain rfl := sum_eq_lem_636 n a n' a' ((s₁.trans (((core_arithmetic_eq_lem_13306 (f := e.w.V.subtype) (fun w => w.2) u).mul _).smul _)).trans s₂.symm)
  have h := (core_arithmetic_exists_lem_540 g).1
  have z : β₂ * β₁⁻¹ = α' * α⁻¹ := by
    rw [← mul_one (β₂ * β₁⁻¹), ← MatrixLinearNs1452.MatrixLinearNs2.matrix_linear_exists_lem_1462 (core_arithmetic_eq_lem_13728 h) (core_arithmetic_eq_lem_13728 h_eq_hyp_3810.choose_spec.2), ← r₁, ← mul_assoc, ← mul_assoc, ← mul_assoc, mul_assoc β₂,
      core_arithmetic_eq_lem_21856 k₁.choose_spec.2, mul_one, r₂, mul_assoc α', core_arithmetic_eq_lem_13728 h_eq_hyp_3810.choose_spec.2, mul_one]
  obtain ⟨d, cd, i⟩ := core_arithmetic_mem_lem_1090 k₂ (core_arithmetic_eq_lem_3408 k₁)
  obtain ⟨γ, l, y⟩ := artin_galois_le_lem_2804 i cd three_pos (matrix_linear_eq_lem_12938 h3) (by rw [z, matrix_eq_lem_1392, ← norm_lt_lem_98 h]; exact matrix_mem_lem_130 (core_arithmetic_exists_lem_540 g').2.2 (coprime_exists_lem_14 h3 (core_arithmetic_exists_lem_540 g).2.2))
  exact ⟨γ, l, (by rw [← y, z, mul_assoc, core_arithmetic_eq_lem_21856 h, mul_one] : α' = submoduleDef_162 γ * α)⟩)
theorem core_arithmetic_prop_lem_338 (w : IsNcardAbsExistsPred22) (sum_eq_lem_1098 : IsAbsSumLePred38) (coreArithmeticDef_926 : IsCoreArithmeticExistsPred110) (gp : IsPrimeCoprimeAbsExistsPred2) (cn : IsCoreArithmeticIffPred54) (convexMeasureDef_662 : IsCoreArithmeticExistsPred390) (up : IsCoreArithmeticEqPred2620) (nb : IsPrimeExistsPred236) (IsMvpolyPolyCoeffNeZeroPred : IsPolynomialRingsExistsPred264) (polynomial_rings_eq_lem_4404 : IsPolynomialRingsMemPred10) (polynomial_rings_iff_lem_218 : IsPolynomialRingsExistsPred92)
    (ge : IsPolynomialRingsExistsPred232) (core_arithmetic_eq_lem_17954 : IsPolynomialRingsExistsPred116) (matrixLinearDef_1292 : IsPolynomialRingsExistsPred416) : IsPolynomialRingsExistsPred478 := abs_lt_lem_400 w convexMeasureDef_662 IsMvpolyPolyCoeffNeZeroPred matrixLinearDef_1292 up (abs_lt_lem_186 core_arithmetic_eq_lem_17954 gp) (abs_lt_lem_362 w sum_eq_lem_1098 coreArithmeticDef_926 cn nb polynomial_rings_eq_lem_4404 ge polynomial_rings_iff_lem_218 (abs_lt_lem_186 core_arithmetic_eq_lem_17954 gp))
end PureShimura.ArtinGaloisNs1838.ArtinGaloisNs2186
