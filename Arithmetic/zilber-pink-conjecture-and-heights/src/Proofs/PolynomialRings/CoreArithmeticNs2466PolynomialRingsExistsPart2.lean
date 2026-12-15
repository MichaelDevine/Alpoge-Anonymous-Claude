import Proofs.PolynomialRings.CoreArithmeticNs2466CoreArithmeticNs2740
import Proofs.ArtinGalois.CoreArithmeticNs3352PolyIffInj
import Proofs.CoreArithmetic.ArtinGaloisNs1838CoreArithmeticExists
import Proofs.CoreArithmetic.CoreArithmeticNs1734CoreArithmeticNs2820
import Proofs.CoreArithmetic.CoreArithmeticNs2466CoreArithmeticExists
import Proofs.PolynomialRings.CoreArithmeticNs2466PolynomialRingsMem
set_option synthInstance.maxSize 9999
set_option exponentiation.threshold 999
set_option linter.all false
variable [PureShimuraBounds.CoreArithmeticNs3352.MvpolyPolyStruct20]
set_option autoImplicit false
noncomputable section
namespace PureShimura.ArtinGaloisNs1838.CoreArithmeticNs2466
open Matrix CoreArithmeticNs1734 CoreArithmeticNs1734.K CoreArithmeticNs1734.A CoreArithmeticNs1734.CoreArithmeticNs2402 PolynomialRingsNs280 MvPolynomial
open Lie (MatrixLinearNs34)
open Ideal (mem_span_singleton)
def IsPolynomialRingsExistsPred328 : Prop := CoreArithmeticNs3250 (h_step_hyp_11836 := (PureShimuraBounds.Y.convex_measure_le_lem_54 28)) (Sₜ := PureShimuraBounds.Y.CoreArithmeticNs2664.top) fun {_ _ p _} e _ => ∀ N, ∃ s : Finset (ArtinGaloisNs1350 e), ↑s ⊆ AbelianHeightsNs22 p e.H e.μ e.artinGaloisDef_1360 N ∧ IsMatrixLinearEqPred1472 e (4 * N + 1) fun {L _ U _} I =>
  ∀ a' ∈ e.𝒜 L, ∀ κ (z : U.S →+* e.W) x' Γ, IsCoreArithmeticExistsPred412 N a' κ (z.comp I.x) x' Γ → ∃ n ∈ s, ∃ g, IsUnit g ∧ Γ = g * n * I.e.map z
theorem abs_lt_lem_200 (w : IsNcardAbsExistsPred22) (witt_subspace_eq_lem_2366 : IsCoreArithmeticExistsPred304) (coreArithmeticDef_926 : IsCoreArithmeticExistsPred110) (fb : IsIdealExistsPred2) (cn : IsCoreArithmeticIffPred54) (convexMeasureDef_662 : IsCoreArithmeticExistsPred390) (lt : IsCoreArithmeticExistsPred480) (IsMvpolyPolyCoeffNeZeroPred : IsPolynomialRingsExistsPred264) : IsPolynomialRingsExistsPred328 := PureShimura.CoreArithmeticNs1734.CoreArithmeticNs3250.up ( core_arithmetic_eq_lem_10648 (core_arithmetic_eq_lem_15234 witt_subspace_eq_lem_2366) <| core_arithmetic_eq_lem_10648 coreArithmeticDef_926 <|
    core_arithmetic_eq_lem_10648 (core_arithmetic_eq_lem_15234 (core_arithmetic_prop_lem_3550 fb)) <| core_arithmetic_eq_lem_10648 (core_arithmetic_eq_lem_15234 (core_arithmetic_prop_lem_3550 cn)) <| core_arithmetic_eq_lem_10648 (core_arithmetic_eq_lem_15234 convexMeasureDef_662) <| core_arithmetic_eq_lem_10648 (core_arithmetic_eq_lem_15234 lt) <| core_arithmetic_eq_lem_10648 IsMvpolyPolyCoeffNeZeroPred <|
    core_arithmetic_eq_of_prime_lem_110 fun D C p _ e _ h3 _ ⟨E₀, IsMvpolyPolyCoeffNeZeroPred⟩ _ lt _ convexMeasureDef_662 _ cn _ fb _ coreArithmeticDef_926 _ witt_subspace_eq_lem_2366 N => by
  obtain ⟨s, abs_lt_lem_204, s2⟩ := (convexMeasureDef_662 N).2
  refine ⟨s, abs_lt_lem_204, fun M c a m U φ I l _ a' m' κ z x' Γ ⟨α, y, o, t⟩ => ?_⟩
  obtain ⟨-, tensorPower, -, h_le_hyp_12734, -⟩ := w.2 p e.toLoc
  have ok := ((coreArithmeticDef_926 _ a m).2 _ l).1
  obtain ⟨⟨u, -⟩, -, -, G, abs_lt_lem_386, g2⟩ := I.fr
  obtain ⟨v, v1, v2, v3⟩ := I.ok.2.2
  obtain ⟨-, x₀, x₁, ε, ε', ν, r, hr, e1, -, hν, matrix_linear_eq_lem_9940, ⟨a1, a2, a3⟩, mvpoly_poly_eq_lem_1986, -⟩ := IsMatrixLinearMemPred30 IsMvpolyPolyCoeffNeZeroPred c m m' o t
  obtain rfl : z.comp I.x = x₀ := RingHom.ext fun f => inj_eq_lem_368 _ (DFunLike.congr_fun e1 f)
  obtain rfl : Γ = ε'⁻¹ * (r * cont_eq_lem_108 p e.H e.μ N ν e.W * ε) := Matrix.map_injective (inj_eq_lem_368 e.toLoc) matrix_linear_eq_lem_9940
  obtain ⟨⟨Z, q, -⟩, -⟩ := fb _ _ _ ok e.W e.artinGaloisDef_1360 (z.comp I.x) tensorPower h_le_hyp_12734
  have k := (((cn _ _ _ ok e.W rfl e.artinGaloisDef_1360 U (core_arithmetic_eq_lem_20546 w _) h_le_hyp_12734).2 _ I).2 _ _ z Z tensorPower h_le_hyp_12734 q).1 (schemes_curves_exists_lem_158 a1.1 a2 (schemes_curves_eq_lem_3642 _) (a3 _ ⟨_, l, q⟩))
  have ae := polynomial_rings_prop_lem_392 (polynomial_rings_exists_lem_10 u) z
  have ar := polynomial_rings_exists_lem_10 (witt_subspace_eq_lem_2366.1 r (Submonoid.mem_sup_left hr.1))
  have wn : coreArithmeticDef_382 p e.H e.μ ⊤ (coeffDef_30 p e.H e.μ e.W) := ⟨1, linear_recurrence_eq_lem_854, (mul_one _).symm⟩
  have hσ := hr.2
  obtain ⟨r, rfl⟩ := abs_exists_lem_176 hr.1
  have cm : ConvexMeasureCellNs6 e.artinGaloisDef_1360 (coeffDef_30 p e.H e.μ e.W * ex e.H 0 * v.map z) (coeffDef_30 p e.H e.μ e.W)
      (diagonal r * (diagonal fun i => (p : e.W) ^ (N - e.H.wt i ⬝ᵥ ν).toNat) * (ε * (I.e.map z)⁻¹)) := by
    have := matrix_eq_lem_252 (matrix_eq_lem_2564 ae.1.1 (matrix_eq_lem_2914 g2 k)) (a3 _ ⟨_, l, matrix_linear_eq_lem_7702 abs_lt_lem_386 k⟩)
    rw [v3, Matrix.map_mul, linear_recurrence_eq_lem_474] at this
    rw [ArtinGaloisNs636.torus_fourier_ne_zero_lem, mul_one]
    refine matrix_eq_lem_252 this ?_
    rw [ConvexMeasureCellNs6, Matrix.map_mul, hσ, diagonal_map (map_zero _), diagonal_mul_diagonal, diagonal_mul_diagonal]
    simp only [map_pow, map_natCast]
    exact commute_diagonal _ _
  obtain ⟨x, x1, g, core_arithmetic_le_lem_5742, core_arithmetic_le_lem_5916⟩ : ∃ x ∈ AbelianHeightsNs22 p e.H e.μ e.artinGaloisDef_1360 N, ∃ g, MatrixLinearNs34 e.H.L g ∧ abelianHeightsDef_598 e.artinGaloisDef_1360 (coeffDef_30 p e.H e.μ e.W * ex e.H 0 * v.map z)
      (diagonal r * (diagonal fun i => (p : e.W) ^ (N - e.H.wt i ⬝ᵥ ν).toNat) * (ε * (I.e.map z)⁻¹)) N = g * x := lt e.W (.id _) e.artinGaloisDef_1360 N 0 (v.map z) _ _ ⟨tensorPower, (core_arithmetic_eq_lem_20546 w _).2.2.1, h_le_hyp_12734, rfl, schemes_curves_eq_lem_3090⟩ (fun _ h => absurd rfl h) (polynomial_rings_prop_lem_392 v1 z)
    (fun i j => mem_span_singleton.2 (by
      rw [← Matrix.map_one z (map_zero z) (map_one z), ← Matrix.map_sub _ (map_sub z)]; exact computable_dvd_lem_2 z (mem_span_singleton.1 (v2 i j))))
    (schemes_curves_eq_of_abs_lem_8 (core_arithmetic_le_lem_5074 e.toPolynomialRingsNs1658) tensorPower.1 wn (schemes_curves_eq_lem_3642 _)) ⟨⟨⟨_, polynomial_rings_exists_lem_10 (polynomial_rings_prop_lem_392 v1 z).1, by rw [ArtinGaloisNs636.torus_fourier_ne_zero_lem, mul_one]⟩, wn⟩,
      core_arithmetic_eq_lem_4844 ar (core_arithmetic_eq_of_abs_lem_52 hν) (linear_recurrence_eq_lem_954 (polynomial_rings_exists_lem_10 a1) (linear_recurrence_eq_lem_872 ae)), cm⟩
  have it : ∀ N, IsAbsPropPred12 e.artinGaloisDef_1360 (coeffDef_30 p e.H e.μ e.W) N = coeffDef_30 p e.H e.μ e.W ^ N := fun N => by
    induction N with
    | zero => rfl
    | succ N ih => rw [matrix_abs_eq_lem_30, linear_recurrence_eq_lem_474, ih, pow_succ']
  have mvpoly_poly_det_exists_lem_2 : coeffDef_30 p e.H e.μ e.W ^ N * (diagonal r * diagonal fun i => (p : e.W) ^ (N - e.H.wt i ⬝ᵥ ν).toNat) =
      diagonal r * cont_eq_lem_108 p e.H e.μ N ν e.W := by
    rw [coeffDef_30, cont_eq_lem_108, diagonal_pow, diagonal_mul_diagonal, diagonal_mul_diagonal, diagonal_mul_diagonal]
    congr 1; funext i
    rw [Pi.pow_apply, mul_left_comm, ← pow_mul, ← pow_add, dotProduct_add, dotProduct_smul, smul_eq_mul]
    congr 2
    have h1 := abs_le.1 (hν i)
    have h2 := abs_le.1 (core_arithmetic_le_lem_5074 e.toPolynomialRingsNs1658 i)
    obtain h | h | h : e.H.wt i ⬝ᵥ e.μ = -1 ∨ e.H.wt i ⬝ᵥ e.μ = 0 ∨ e.H.wt i ⬝ᵥ e.μ = 1 := by omega
    all_goals rw [h]; norm_num; omega
  rw [abelianHeightsDef_598, ← matrix_abs_eq_lem_48 cm, it, ← mul_assoc, mvpoly_poly_det_exists_lem_2] at core_arithmetic_le_lem_5916
  obtain ⟨n, ⟨n1, g', polynomial_rings_not_lem_24, rfl⟩, -⟩ := s2 x x1
  refine ⟨n, n1, ε'⁻¹ * (g * g'), (linear_recurrence_eq_lem_872 (polynomial_rings_exists_lem_10 mvpoly_poly_eq_lem_1986)).1.1.mul (core_arithmetic_le_lem_5742.1.mul polynomial_rings_not_lem_24), ?_⟩
  rw [← nonsing_inv_mul_cancel_right _ ε (det_eq_of_matrix_lem_126 ae), ← mul_assoc _ _ (I.e.map z), core_arithmetic_le_lem_5916]
  simp only [mul_assoc])
theorem polynomial_rings_prop_lem_884 (w : IsNcardAbsExistsPred22) (tensor_liouville_eq_lem : SumStruct6) (cl : IsAbsEventuallyPred4) (complexAnalyticDef_134 : IsMatrixPrimeNormExistsPred4) (sum_eq_lem_1098 : IsMvpolyPolyDetExistsPred6) (un : IsPolyValExistsPred2) (nb : IsPrimeExistsPred236) (IsMvpolyPolyCoeffNeZeroPred : IsPolynomialRingsExistsPred264) (mvpolyPolyIdealDef_138 : IsInjMemPred) (polynomial_rings_iff_lem_218 : IsPolynomialRingsExistsPred92) (sp : IsSumExistsPred98) (polynomial_rings_eq_lem_3886 : IsIdealExistsPred60)
    (pr : IsPolynomialRingsMemPred28) (witt_subspace_eq_lem_336 : IsPolynomialRingsMemPred20) (core_arithmetic_exists_lem_182 : IsPolynomialRingsExistsPred328) : IsPolynomialRingsExistsPred356 := PureShimura.CoreArithmeticNs1734.CoreArithmeticNs3250.up ( core_arithmetic_eq_lem_10648 nb <| core_arithmetic_eq_lem_10648 IsMvpolyPolyCoeffNeZeroPred <| core_arithmetic_eq_lem_10648 mvpolyPolyIdealDef_138 <| core_arithmetic_eq_lem_10648 polynomial_rings_iff_lem_218 <| core_arithmetic_eq_lem_10648 sp <| core_arithmetic_eq_lem_10648 polynomial_rings_eq_lem_3886 <| core_arithmetic_eq_lem_10648 pr <| core_arithmetic_eq_lem_10648 witt_subspace_eq_lem_336 <| core_arithmetic_eq_lem_10648 core_arithmetic_exists_lem_182 <|
    core_arithmetic_eq_of_prime_lem_110 fun D _ p _ e _ h3 _ core_arithmetic_exists_lem_182 _ witt_subspace_eq_lem_336 _ pr _ polynomial_rings_eq_lem_3886 _ sp _ polynomial_rings_iff_lem_218 _ mvpolyPolyIdealDef_138 _ ⟨E₀, IsMvpolyPolyCoeffNeZeroPred⟩ _ nb N M c a m U φ I l wittSubspaceDef_592 a' m' κ h_eq_hyp_7416 O _ χ z x' Γ o h => by
  have core_arithmetic_eq_lem_20546 := core_arithmetic_eq_lem_20546 w e.toLoc
  obtain ⟨s, s1, s2⟩ := core_arithmetic_exists_lem_182 N
  haveI := o.2.1.isPrime
  choose b κ' V π y g sh Q using fun n : s => (polynomial_rings_eq_lem_3886 N M c a m U φ I l wittSubspaceDef_592 n (s1 n.2) ((polynomial_rings_eq_lem_4420 p O).comap z) (Ideal.comap_isPrime _ _))
    (PureShimura.SchemesCurvesNs588.matrix_linear_le_lem z (Ideal.mem_span_singleton_self _))
  obtain ⟨T, _, ψ, i, galois_mem_lem, core_arithmetic_eq_lem_15176⟩ := schemes_curves_eq_of_ideal_prime_lem_16 core_arithmetic_eq_lem_20546 sum_eq_lem_1098 un o z V π (fun n => ⟨(sh n).2.2.1, Q n⟩) .univ
  choose v core_arithmetic_eq_lem_15176 using fun n => core_arithmetic_eq_lem_15176 n (Finset.mem_univ n)
  by_contra ne
  have hT := ((mvpolyPolyIdealDef_138 _ N a m a' m' κ O _ _ x' Γ).2 h).1 T i
  have P0 : ∀ n b κ' V π y g, PolynomialRingsNs1658 N b κ' I n V π y g → ∀ t ∈ V.CoreArithmeticStepNs2, ∀ ξ u, IsUnit u → IsCoreArithmeticExistsPred412 N a' κ (t.comp (π.comp I.x)) ξ
      (u * n * I.e.map (t.comp π)) → ∃ r, (g * n.map V.j * I.e.map π).map t = r * (u * n * I.e.map (t.comp π)) ∧
        ArtinGaloisNs2456 e 0 a' b (κ' * κ⁻¹) (.id _) ξ (t.comp y) r := fun n b κ' V π y g k t t0 ξ u u0 q => by
    have : (g * n.map V.j * I.e.map π).map t = g.map t * u⁻¹ * (u * n * I.e.map (t.comp π)) := by
      rw [Matrix.map_mul, Matrix.map_mul, show (n.map V.j).map t = n from Matrix.ext fun _ _ => DFunLike.congr_fun t0 _, mul_assoc u,
        mul_assoc _ u⁻¹, nonsing_inv_mul_cancel_left _ _ (core_arithmetic_le_lem_1128 u0), mul_assoc]
      rfl
    exact ⟨_, this, witt_subspace_eq_lem_336 M c a m a' m' b k.1 N κ h_eq_hyp_7416 κ' k.2.1 V _ y _ k.2.2.2.2 t t0 ξ _ _
      ((k.2.2.2.1.1.map t.mapMatrix).mul (isUnit_nonsing_inv_iff.2 u0)) this q⟩
  obtain ⟨g₀, hg⟩ := core_arithmetic_eq_lem_1748 e.ι (inj_eq_lem_368 _) e.ι.range.subtype fun r => r.2
  have PolynomialRingsNs244 : ∀ (b : CoreArithmeticNs3552 e (3 * M)) (j : e.W →+* T) ξ, CoreArithmeticInjNs2 e b j ξ ↔ CoreArithmeticNs3762.IsCoreArithmeticExistsPred318 b (j.comp g₀) ξ := fun b j ξ => exists₃_congr fun x y E =>
    and_congr_right fun _ => forall₂_congr fun r _ => ⟨fun ⟨u, k, k'⟩ => ⟨⟨_, u, rfl⟩, k, k'.trans
      (congrArg j (inj_eq_lem_368 _ (DFunLike.congr_fun hg ⟨_, u, rfl⟩)).symm)⟩, fun ⟨u, k, k'⟩ => ⟨g₀ u, (DFunLike.congr_fun hg u).trans k, k'⟩⟩
  have W : ∀ n : s, ∃ (V : mvpolyPolySuppDef_14 e) (π : _) (v : V.S →+* T) (d : ℕ) (F : ℕ → MvPolynomial (a'.R ⊕ Fin e.s.N × Fin e.s.N) V.S), MatrixLinearNs2814 U V π ∧
      v.comp π = i.comp z ∧ ∀ k, (F k).eval₂ v (Sum.elim (i.comp x') fun r => Γ.map i r.1 r.2) ∣ (p : T) ^ d ∧ ∀ t ∈ V.CoreArithmeticStepNs2, ∀ ξ u, IsUnit u →
        IsCoreArithmeticExistsPred412 N a' κ (t.comp (π.comp I.x)) ξ (u * n.1 * I.e.map (t.comp π)) →
          (p : e.W) ^ k ∣ (F k).eval₂ t (Sum.elim ξ fun r => (u * n.1 * I.e.map (t.comp π)) r.1 r.2) := fun n => by
    obtain ⟨coreArithmeticDef_2492, mk', hm, complex_analytic_eq_lem_432, fa⟩ := id (sh n)
    obtain ⟨i₁, f₁, c₁, -⟩ := e.val_fld_2590.fn _ a' m'
    obtain ⟨i₂, f₂, c₂, -⟩ := e.val_fld_2590.fn _ _ coreArithmeticDef_2492
    by_cases polynomial_rings_eq_lem : ∀ r r', (v n).comp (y n) (f₂ r) * i.comp x' (f₁ r') = (v n).comp (y n) (f₂ r') * i.comp x' (f₁ r)
    swap
    · obtain ⟨r, polynomial_rings_eq_lem⟩ := not_forall.1 polynomial_rings_eq_lem
      obtain ⟨r', polynomial_rings_eq_lem⟩ := not_forall.1 polynomial_rings_eq_lem
      obtain ⟨d, hd⟩ := ideal_exists_lem_86 galois_mem_lem.1 galois_mem_lem.2.1 (sub_ne_zero.2 polynomial_rings_eq_lem)
      refine ⟨V n, π n, v n, d, fun _ => C (y n (f₂ r)) * X (.inl (f₁ r')) - C (y n (f₂ r')) * X (.inl (f₁ r)), hm, core_arithmetic_eq_lem_15176 n, fun k =>
        ⟨by simpa using hd, fun t t0 ξ u u0 q => ?_⟩⟩
      obtain ⟨_, -, q⟩ := P0 _ _ _ _ _ _ _ (sh n) t t0 ξ u u0 q
      have := (sp M c a' m' _ _ core_arithmetic_eq_lem_20546.2.1 _ (matrix_mem_lem_130 mk' (coprime_exists_lem_14 h3 h_eq_hyp_7416))).1 _ coreArithmeticDef_2492 _ _ _ _ _ _ _ q c₁ c₂ r' r
      simp only [eval₂_sub, eval₂_mul, eval₂_C, eval₂_X, Sum.elim_inl, mul_comm (t _)]
      exact sub_eq_zero.2 this ▸ dvd_zero _
    have matrix_linear_le_lem_842 := polynomial_rings_iff_lem_218 M c a m _ coreArithmeticDef_2492 N _ _ _ _ _ fa
    have combinatoricsGraphDef_306 : i.comp (z.comp U.j) = (v n).comp (V n).j := by rw [← hm.combinatoricsGraphDef_306, core_arithmetic_eq_lem_15176 n]; rfl
    haveI := galois_mem_lem.2.1
    obtain ⟨γ, hγ, c', polynomial_rings_eq_of_matrix_lem_166, η, η', G, G', ζ, matrix_linear_le_lem_2040, polynomial_rings_le_lem_1078, core_arithmetic_le_lem_1400, core_arithmetic_le_lem_2942, core_arithmetic_le_lem_1704⟩ := e.val_fld_2590.polynomial_rings_iff_of_mvpoly_poly_lem_42 M c _ coreArithmeticDef_2492 a' m' i₂ f₂ i₁ f₁ c₂ c₁ T _ _ _ _ galois_mem_lem.1.2 inferInstance
      (fun c' polynomial_rings_eq_of_matrix_lem_166 x _ _ r _ k => ((nb M c c' polynomial_rings_eq_of_matrix_lem_166).1 r k).1 x) ((PolynomialRingsNs244 _ _ _).1 (pr M c a m _ coreArithmeticDef_2492 N _ T _ _ _ _ galois_mem_lem.1 galois_mem_lem.2.1
        (((mvpolyPolyIdealDef_138 _ N a m _ coreArithmeticDef_2492 _ _ _ _ _ _).2 matrix_linear_le_lem_842.1).1 T (v n)))) ((PolynomialRingsNs244 _ _ _).1 (combinatoricsGraphDef_306 ▸ pr M c a m a' m' N κ T _ _ _ _ galois_mem_lem.1 galois_mem_lem.2.1 hT)) polynomial_rings_eq_lem
    obtain ⟨V', π', ζ', v', r1, r2, rfl, -, fa'⟩ := matrix_linear_le_lem_842.2.2.2.2.2.2 a' m' c' polynomial_rings_eq_of_matrix_lem_166 γ hγ η G η' G' matrix_linear_le_lem_2040 polynomial_rings_le_lem_1078 T (v n) ζ galois_mem_lem.1.2 core_arithmetic_le_lem_1400
    have log_sum_prod_exists_lem := matrix_mem_lem_130 (core_arithmetic_mem_lem_744 h3 (core_arithmetic_mem_lem_1154 hγ)) mk'
    have h_step_hyp_1910 : PolynomialRingsNs1658 N a' _ I n V' (π'.comp (π n)) (ζ'.comp η') ((G' * G⁻¹).1.map ζ' * (g n).map π') := ⟨m', log_sum_prod_exists_lem, hm.comp r1, (linear_recurrence_eq_lem_954 (polynomial_rings_prop_lem_392 (by
      rw [Units.val_mul, coe_units_inv]; exact linear_recurrence_eq_lem_954 (polynomial_rings_exists_lem_10 (schemes_curves_eq_lem_948 polynomial_rings_le_lem_1078).1) (linear_recurrence_eq_lem_872 (polynomial_rings_exists_lem_10 (schemes_curves_eq_lem_948 matrix_linear_le_lem_2040).1))) _) (polynomial_rings_prop_lem_392 (polynomial_rings_exists_lem_10 complex_analytic_eq_lem_432) _)).1, by
      rw [Matrix.map_mul, Matrix.map_mul, ← mul_assoc, ← mul_assoc] at fa'
      rw [← r1.1]; exact fa'⟩
    replace r2 : v'.comp (π'.comp (π n)) = i.comp z := by rw [← core_arithmetic_eq_lem_15176 n, ← r2]; rfl
    generalize (G' * G⁻¹).1.map ζ' * (g n).map π' = g' at h_step_hyp_1910
    obtain ⟨k, u, u', e1, e2⟩ := (sp M c a' m' _ (.id _) core_arithmetic_eq_lem_20546.2.1 _ (matrix_mem_lem_130 log_sum_prod_exists_lem (coprime_exists_lem_14 h3 h_eq_hyp_7416))).2
    obtain ⟨Z, matrix_linear_mem_lem_1776, matrix_linear_ne_zero_lem_38⟩ : ∃ Z : MvPolynomial (a'.R ⊕ Fin e.s.N × Fin e.s.N) V'.S,
        Z.eval₂ v' (Sum.elim (i.comp x') fun r => Γ.map i r.1 r.2) ≠ 0 ∧ (IsNormLePred52 (3 * M) (matrix_linear_prop_lem_860 p (submoduleDef_162 γ) * κ' n * κ⁻¹) 1 → ∀ (t : V'.S →+* e.W) ξ,
          Z.eval₂ t (Sum.elim ξ fun r => (g' * n.1.map V'.j * I.e.map (π'.comp (π n))).map t r.1 r.2) = 0) := by
      by_cases cg : IsNormLePred52 (3 * M) (matrix_linear_prop_lem_860 p (submoduleDef_162 γ) * κ' n * κ⁻¹) 1
      · replace cg := matrix_linear_eq_lem_278 (fun _ => core_arithmetic_mem_lem_518 h_eq_hyp_7416) cg
        rw [mul_assoc, core_arithmetic_mem_lem_1310 h3 h_eq_hyp_7416.1, mul_one, one_mul] at cg
        obtain ⟨r, q⟩ := not_forall.1 fun q => ne ⟨T, _, ψ, i, n, s1 n.2, V', v', _, _, g', galois_mem_lem,
          ⟨m', h_eq_hyp_7416, h_step_hyp_1910.2.2.1, h_step_hyp_1910.2.2.2.1, h_step_hyp_1910.2.2.2.2.polynomial_rings_eq_lem_78 cg⟩, r2, core_arithmetic_le_lem_2942, Matrix.ext q⟩
        obtain ⟨r', q⟩ := not_forall.1 q
        exact ⟨C ((g' * n.1.map V'.j * I.e.map (π'.comp (π n))) r r') - X (.inr (r, r')), by simpa [sub_eq_zero] using q,
          fun _ _ _ => by simp⟩
      · exact ⟨1, fun q => galois_mem_lem.2.1.ne_top ((Ideal.eq_top_iff_one _).2 (by rw [eval₂_one] at q; rw [q]; exact zero_mem _)),
          fun q => absurd q cg⟩
    obtain ⟨d, hd⟩ := ideal_exists_lem_86 galois_mem_lem.1 galois_mem_lem.2.1 matrix_linear_mem_lem_1776
    refine ⟨V', _, v', d, fun j => (∑ r, X (.inl (u r)) * C (ζ' (η' (u' r)))) ^ j * Z, h_step_hyp_1910.2.2.1, r2, fun j => ⟨?_, fun t t0 ξ u u0 q => ?_⟩⟩ <;>
      simp only [eval₂_mul, eval₂_pow, eval₂_sum, eval₂_C, eval₂_X, Sum.elim_inl]
    · exact ((schemes_curves_eq_lem_1380 galois_mem_lem.1.2 isUnit_one (by rw [← core_arithmetic_le_lem_2942]; simpa using schemes_curves_dvd_lem_12 ((v'.comp ζ').comp η') e1)).pow j).mul_left_dvd.2 hd
    · obtain ⟨r, witt_subspace_eq_lem_336, core_arithmetic_exists_lem_182⟩ := P0 _ _ _ _ _ _ _ h_step_hyp_1910 t t0 ξ u u0 q
      refine by_contra fun nd => ?_
      obtain ⟨-, rfl, cg⟩ := e2 _ _ _ core_arithmetic_exists_lem_182 (schemes_curves_eq_lem_502 core_arithmetic_eq_lem_20546.2.1 core_arithmetic_eq_lem_20546.2.2.1 fun k => nd ((pow_dvd_pow_of_dvd k j).mul_right _)) inferInstance
      rw [← one_mul (u * _ * _), ← witt_subspace_eq_lem_336, matrix_linear_ne_zero_lem_38 cg, mul_zero] at nd
      exact nd (dvd_zero _)
  choose V π v d F abelianHeightsDef_260 complexAnalyticDef_38 complexAnalyticDef_128 using W
  obtain ⟨V', τ, ρ, t1, t2, matrix_linear_le_lem_2088⟩ := matrix_linear_eq_of_lin_indep_nat_deg_lem_2 core_arithmetic_eq_lem_20546 complexAnalyticDef_134 sum_eq_lem_1098 V π abelianHeightsDef_260 .univ
  obtain ⟨t, matrix_linear_lt_lem_352, matrix_linear_eq_lem_12402⟩ := matrix_linear_le_lem_2088 T _ v galois_mem_lem.1.2 complexAnalyticDef_38
  have := zmod_exists_lem_22 core_arithmetic_eq_lem_20546 tensor_liouville_eq_lem cl a.measurableDef_2 (ideal_eq_lem_138 w m) (x := τ.comp I.x) (wittSubspaceDef_592.pull t1).1 t galois_mem_lem.1 galois_mem_lem.2.1 (Sum.elim (i.comp x') fun r => Γ.map i r.1 r.2)
    (fun ξ o => ∃ val_fld_48 Γ', IsCoreArithmeticExistsPred412 N a' κ ξ val_fld_48 Γ' ∧ o = Sum.elim val_fld_48 fun r => Γ' r.1 r.2) (∑ n, d n + 1) (fun f k => by
      rw [← t1.combinatoricsGraphDef_306, ← RingHom.comp_assoc, matrix_linear_lt_lem_352]
      exact schemes_curves_dvd_of_coprime_lem IsMvpolyPolyCoeffNeZeroPred c m m' hT _ f fun ξ val_fld_48 Γ' q => k _ _ ⟨val_fld_48, Γ', q, rfl⟩)
    (∏ n, MvPolynomial.map (ρ n (Finset.mem_univ n)) (F n (∑ n, d n + 1))) (by
      rintro r abelianHeightsDef_526 _ ⟨ξ, Γ', q, rfl⟩
      obtain ⟨n, n1, u, u0, rfl⟩ := s2 M c a m U φ I l wittSubspaceDef_592 a' m' κ (r.comp τ) ξ Γ' q
      rw [eval₂_prod]
      refine Dvd.dvd.trans ?_ (Finset.dvd_prod_of_mem _ (Finset.mem_univ ⟨n, n1⟩))
      rw [← t2 ⟨n, n1⟩ (Finset.mem_univ _)] at q t1 ⊢
      rw [eval₂_map]
      exact (complexAnalyticDef_128 ⟨n, n1⟩ _).2 _ (((abelianHeightsDef_260 _).combinatoricsGraphDef_306 _).symm.trans ((t1.combinatoricsGraphDef_306 r).trans abelianHeightsDef_526)) ξ u u0 q)
  simp only [eval₂_prod, eval₂_map, matrix_linear_eq_lem_12402] at this
  obtain ⟨r, hr⟩ := this.trans ((Finset.prod_dvd_prod_of_dvd _ _ fun n _ => (complexAnalyticDef_128 n _).1).trans (Finset.prod_pow_eq_pow_sum _ _ _).dvd)
  exact galois_mem_lem.2.1.ne_top ((Ideal.eq_top_iff_one _).2 (mem_span_singleton.2 ⟨r, (galois_mem_lem.1.1.pow _).1
    ((mul_one _).trans (hr.trans (by rw [pow_succ, mul_assoc])))⟩)))
theorem polynomial_rings_prop_lem_2028 (w : IsNcardAbsExistsPred22) (rel : MatrixLinearNs1452.IsAbsExistsPred212) (tensor_liouville_eq_lem : SumStruct6) (cl : IsAbsEventuallyPred4) (complexAnalyticDef_134 : IsMatrixPrimeNormExistsPred4) (e1 : IsAbsSumLePred38) (sum_eq_lem_1098 : IsMvpolyPolyDetExistsPred6) (un : IsPolyValExistsPred2) (fb : IsIdealExistsPred2) (coreArithmeticDef_926 : IsCoreArithmeticExistsPred110) (mvpolyPolyIdealDef_138 : IsInjMemPred)
    (cn : IsCoreArithmeticIffPred54) (convexMeasureDef_662 : IsCoreArithmeticExistsPred390) (lt : IsCoreArithmeticExistsPred480) (nb : IsPrimeExistsPred236) (IsMvpolyPolyCoeffNeZeroPred : IsPolynomialRingsExistsPred264) (polynomial_rings_iff_lem_218 : IsPolynomialRingsExistsPred92) (on : IsPolynomialRingsExistsPred478) (sp : IsSumExistsPred98) (polynomial_rings_eq_lem_3886 : IsIdealExistsPred60) : IsPolynomialRingsExistsPred356 :=
  polynomial_rings_prop_lem_884 w tensor_liouville_eq_lem cl complexAnalyticDef_134 sum_eq_lem_1098 un nb IsMvpolyPolyCoeffNeZeroPred mvpolyPolyIdealDef_138 polynomial_rings_iff_lem_218 sp polynomial_rings_eq_lem_3886 (abs_lt_lem_20 w tensor_liouville_eq_lem cl complexAnalyticDef_134 e1 nb IsMvpolyPolyCoeffNeZeroPred) (abs_lt_lem_204 polynomial_rings_iff_lem_218 on) (abs_lt_lem_200 w (core_arithmetic_eq_lem_3580 w rel) coreArithmeticDef_926 fb cn convexMeasureDef_662 lt IsMvpolyPolyCoeffNeZeroPred)
end PureShimura.ArtinGaloisNs1838.CoreArithmeticNs2466
