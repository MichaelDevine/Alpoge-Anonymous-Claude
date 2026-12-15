import Proofs.MatrixLinear.AbelianHeightsNs490DetDerivEq
import Proofs.ArtinGalois.CoreArithmeticNs3352PolyIffInj
import Proofs.ArtinGalois.CoreArithmeticNs1968ArtinGaloisIff
import Proofs.CoreArithmetic.CoreArithmeticNs3984CoreArithmeticEq
set_option synthInstance.maxSize 9999
set_option exponentiation.threshold 999
set_option linter.all false
variable [PureShimuraBounds.CoreArithmeticNs3352.MvpolyPolyStruct20]
set_option autoImplicit false
noncomputable section
namespace PureShimura.CoreArithmeticNs1968.AbelianHeightsNs490
open Matrix PureShimura.CoreArithmeticNs1734 PureShimura.CoreArithmeticNs1734.CoreArithmeticNs3984 PureShimura.CoreArithmeticNs1734.CoreArithmeticNs2402 PureShimura.CoreArithmeticNs1734.K Filter Topology
open PureShimura.CoreArithmeticNs1734.A hiding core_arithmetic_le_lem_4040
open CoreArithmeticNs3762 (ArtinGaloisNs3002 mvpoly_poly_eq_lem_4 coeff_deg_sum_mem_lem)
open MvPolynomial (eval aeval)
theorem matrix_linear_prop_lem_948 (ty : IsIdealExistsPred38) (nat : IsIdealEqPred) (fb : IsIdealExistsPred2) (artinGaloisDef_260 : MatrixLinearNs1452.IsCoreArithmeticIffPred38) (coeff_nat_deg_sum_iff_lem : IsNcardAbsExistsPred22) (red : CoreArithmeticNs1734.IsCoreArithmeticExistsPred260) (matrix_linear_exists_lem_470 : IsArtinGaloisExistsPred504) (fd : F.IsAbsExistsPred124) (core_arithmetic_le_lem_6338 : F.MatrixLinearNs992)
    (rk : AbelianHeightsNs16.IsComplexAnalyticEqPred316) : IsArtinGaloisEqPred1826 := by
  intro grp rat core_arithmetic_eq_lem_1400 artinGaloisDef_1108 complex_analytic_eq_lem_406 complex_analytic_eq_lem_48 _ IsMvpolyPolySumEqZeroPred pos line bal core_arithmetic_eq_lem_12542 submodule_iff_lem_20 D C g s
  obtain ⟨c1, c0, h1⟩ := core_arithmetic_eq_lem_3946 ty nat artinGaloisDef_1108 fb artinGaloisDef_260 coeff_nat_deg_sum_iff_lem red D C g s
  obtain ⟨c2, -, h2⟩ := grp D C g s
  obtain ⟨matrix_linear_eq_lem_12938, -, h3⟩ := rat D C g s
  obtain ⟨combinatoricsGraphDef_634, -, h4⟩ := core_arithmetic_eq_lem_1400 D C g s
  obtain ⟨combinatoricsGraphDef_290, -, h5⟩ := pos D C g s
  obtain ⟨polynomial_rings_prop_lem_1164, -, core_arithmetic_eq_lem_23628⟩ := line D C g s
  obtain ⟨matrix_linear_prop_lem_1382, -, h7⟩ := bal D C g s
  refine ⟨c1 + c2 + matrix_linear_eq_lem_12938 + combinatoricsGraphDef_634 + combinatoricsGraphDef_290 + polynomial_rings_prop_lem_1164 + matrix_linear_prop_lem_1382, by omega, fun p _ e q l U t Λ P b γ η j ge ad bs pp _ us => ?_⟩
  classical
  have E := h1 p e q (by omega)
  obtain ⟨-, r1, -⟩ := h3 p e q (by omega) P b γ bs
  have norm_sum_eq_lem_28 := (h4 p e q (by omega)).1
  obtain ⟨-, matrix_linear_eq_zero_of_norm_sum_lem, matrix_linear_exists_of_has_sum_norm_lem⟩ := h5 p e q (by omega)
  obtain ⟨mvpoly_poly_le_of_submodule_lem, IsMvpolyPolyCoeffEventuallyPred⟩ := polynomial_rings_eq_lem_464 E bs
  have linear_recurrence_eq_lem_96 := (matrix_linear_exists_of_has_sum_norm_lem P 1 mvpoly_poly_le_of_submodule_lem).1 _ _ _ _ IsMvpolyPolyCoeffEventuallyPred
  rw [inv_one, Matrix.one_mul] at linear_recurrence_eq_lem_96
  obtain ⟨fl, matrixLinearDef_510, -⟩ := complex_analytic_eq_lem_48 D e.toPolynomialRingsNs1658 U t P.y Λ P.E ⟨ge, linear_recurrence_eq_lem_96, ad⟩
  obtain ⟨i, G, gi, poly_prop_of_coeff_lem_4⟩ := h7 p e q (by omega) P 1 mvpoly_poly_le_of_submodule_lem
  obtain ⟨J, ConvexMeasureNs1344, rfl⟩ := E.convexMeasureDef_860.1 ((r1 η j pp.1).2 pp.2.1).1
  have core_arithmetic_eq_lem_8390 : ∀ n, J ^ n * J⁻¹ ^ n = 1 ∧ IsArtinGaloisNeZeroPred6 e.H ⊤ (J ^ n) ∧ IsArtinGaloisNeZeroPred6 e.H ⊤ (J⁻¹ ^ n) := fun n =>
    have u := (E.polynomial_rings_eq_lem_90 (.id _) (pow_mem ConvexMeasureNs1344 n)).1
    inv_pow' J n ▸ ⟨mul_nonsing_inv _ (det_eq_of_matrix_lem_126 u), u, linear_recurrence_eq_lem_872 u⟩
  have st : ∀ n, 0 < n → AbelianHeightsNs16 P (η ^ n) (mvpolyPolyDef_574 e J ^ n) := fun n h => by
    induction n, h using Nat.le_induction with
    | base => simpa using pp.1
    | succ n _ ih => rw [pow_succ, pow_succ]; exact ((r1 _ _ ih).1 _ _ pp.1).1
  have : ∀ a b, (p : e.W) ∣ ((J - 1) ^ e.s.N) a b := fun a b => Ideal.mem_span_singleton.1 (E.IsMatrixLinearLePred76 ▸ fun u => by
    have := pp.2.2 a b
    rw [← map_one (mvpolyPolyDef_574 e), ← map_sub, ← map_pow] at this
    exact this.not_ge ((map_one e.v.ν).ge.trans (polynomial_rings_iff_of_mvpoly_poly_lem_2.1 ((u.map e.ι).dvd (a := 1)))))
  choose M₀ m0 using this
  choose M₁ m1 using threeSiteGhzOrWittVar (M := of M₀) (Matrix.ext m0)
  obtain ⟨ε, ε0, h_eq_hyp_8616, M, hM⟩ : ∃ ε : ℕ → ℕ, (∀ n, 0 < ε n) ∧ StrictMono ε ∧ ∃ M : ℕ → CoreArithmeticNs1920 e.s.N e.w.V, ∀ n,
      1 + (p : e.w.V) ^ (n + 2) • M n = (J⁻¹ ^ ε n).map e.ι := ⟨fun n => p ^ (n + 1 + e.s.N * (n + 1 + 1)), fun _ => pow_pos combinatorics_graph_prop_lem_2.pos _,
    fun a b h => Nat.pow_lt_pow_right combinatorics_graph_prop_lem_2.one_lt (by nlinarith), fun n => (-(M₁ (n + 1) * J⁻¹ ^ p ^ (n + 1 + e.s.N * (n + 1 + 1)))).map e.ι,
    fun n => by
      have := (core_arithmetic_eq_lem_8390 (p ^ (n + 1 + e.s.N * (n + 1 + 1)))).1
      rw [m1, add_mul, one_mul, smul_mul_assoc] at this
      conv_rhs => rw [eq_sub_of_add_eq this]
      exact Matrix.ext fun a b => by simp [one_apply, apply_ite e.ι, sub_eq_add_neg]⟩
  have h_ideal_eq_hyp_32 := (E.K ⊤).tac_step_4 _ _ E.v.2 (Ideal.mem_span_singleton_self _)
  have matrix_linear_prop_lem_2132 := L.abelian_heights_eq_lem_404 ge.1
  obtain ⟨N, deriv_norm_integral_le_lem_2⟩ := (core_arithmetic_le_lem_6338 D U P.y matrix_linear_prop_lem_2132).1
  obtain ⟨v, coreArithmeticDef_584⟩ := ((core_arithmetic_le_lem_6338 D U P.y matrix_linear_prop_lem_2132).2.1 N).1 deriv_norm_integral_le_lem_2
  obtain ⟨c, PP, cp, matrix_linear_exists_lem_470⟩ := matrix_linear_exists_lem_470 D
  have fin := PP.finite_toSet.biUnion fun P' _ => fd D P' c N cp
  have lv : PolynomialRingsNs1684.ConvexMeasureSitesNs p 3 := ⟨three_pos, dvd_rfl, K.matrix_linear_eq_lem_12938 E.core_arithmetic_eq_lem_106⟩
  have lc : ∀ {Λ} {Z : IsPolynomialRingsEqPred490 e.s.N e.w.V}, AbelianHeightsNs112 e.H e.μ Λ Z → AbelianHeightsNs112 e.H e.μ Λ (e.w.V.subtype ∘ Z) := fun h i n => h i fun z =>
    n (congrArg Subtype.val z)
  have ln : ∀ {Λ} {Z : IsPolynomialRingsEqPred490 e.s.N e.w.V}, AbelianHeightsNs112 e.H e.μ Λ Z → IsArtinGaloisNeZeroPred6 e.H ⊤ (ex e.H Z) ∧ IsArtinGaloisNeZeroPred6 e.H ⊤ (ex e.H (-Z)) ∧ ex e.H Z * ex e.H (-Z) = 1 ∧
      IsNormLePred22 e (ex e.H Z) = ex e.H (e.w.V.subtype ∘ Z) ∧ IsNormLePred22 e (ex e.H (-Z)) = ex e.H (-(e.w.V.subtype ∘ Z)) := fun h =>
    ⟨polynomial_rings_eq_lem_7404 (h_ideal_eq_hyp_32.linear_recurrence_eq_lem_116 h), polynomial_rings_eq_lem_7404 (h_ideal_eq_hyp_32.linear_recurrence_eq_lem_116 fun i n => h i (neg_ne_zero.1 n)), mul_eq_one_comm.1 (h_ideal_eq_hyp_32.core_arithmetic_eq_lem_22888 h), h_ideal_eq_hyp_32.linear_recurrence_eq_lem_504 _ _, h_ideal_eq_hyp_32.linear_recurrence_eq_lem_504 _ _⟩
  obtain ⟨n, n', lt, Z₀, t₀, z0, t0, H⟩ := IsCoreArithmeticEqPred2 core_arithmetic_eq_lem_12542 E.v h_ideal_eq_hyp_32 Λ G gi M (fun n => (hM n).symm ▸ polynomial_rings_prop_lem_392 (core_arithmetic_eq_lem_8390 _).2.2 _) fun I => by
    choose R abelianHeightsDef_526 r using rel (C := C) rk i I
    refine ⟨∏ V ∈ fin.toFinset, R V, Finset.prod_ne_zero_iff.2 fun V _ => abelianHeightsDef_526 V, fun n Z ev z d f => ?_⟩
    rw [hM] at f
    have s := st _ (ε0 n)
    have ga := schemes_curves_lt_lem_22 s.1
    obtain ⟨d', β, cd, hk, k, IsMvpolyPolyCoeffEventuallyPred⟩ : ∃ d β, Nat.Coprime d p ∧ ArtinGaloisNs3002 D D d β ∧ matrix_linear_prop_lem_860 p β * η ^ ε n ∈ matrix_linear_exists_lem_1216 D p 3 ∧ ∃ P' ∈ PP, D.PolynomialRingsNs6 P' c (mvpoly_poly_eq_lem_4 β P.y) := by
      obtain ⟨-, d, α, cd, u, k⟩ := (h2 p e q (by omega)).2.2.1 _ ga
      obtain ⟨γ', g, P', m, r⟩ := matrix_linear_exists_lem_470 _ ((core_arithmetic_eq_lem_25606 u).2.1.2 _ linear_recurrence_eq_lem_96.1)
      exact ⟨1 * d, _, (one_mul d).symm ▸ cd, complex_analytic_prop_lem_10 (matrix_linear_mem_lem_924 g) (core_arithmetic_eq_lem_25606 u), by
        rw [matrix_eq_lem_1392, mul_assoc, ← norm_lt_lem_98 u]; exact matrix_mem_lem_130 (core_arithmetic_mem_lem_744 E.core_arithmetic_eq_lem_106 (core_arithmetic_mem_lem_1154 g)) k, P', m, by rw [core_arithmetic_eq_lem_9512, core_arithmetic_eq_lem_4192]; exact r⟩
    obtain ⟨n1, polynomial_rings_not_lem_24, convexMeasureDef_106, -⟩ := L.matrix_linear_eq_lem_10740 D D β U P.y (Q.core_arithmetic_eq_lem_7758 hk) matrix_linear_prop_lem_2132
    have am : D.ConvexMeasureNs1540 (U.map β.mulVecLin) (mvpoly_poly_eq_lem_4 β P.y) := ⟨n1.1, n1.2.1, submodule_mem_lem_98 β ge.1.2.2⟩
    have h_step_hyp_60564 : SchemesCurvesNs922 (P.core_arithmetic_eq_lem_134 (η ^ ε n)) 1 := by
      obtain ⟨-, ⟨h, m, -, f, mk⟩, -⟩ := bs
      obtain ⟨c, G, x, submodule_eq_lem_196⟩ := E.submodule_eq_lem_196 mk
      obtain ⟨⟨c', x', h', a⟩, b⟩ := E.hk P c _ _ submodule_eq_lem_196.2.1 _ s.1
      obtain ⟨k, linear_recurrence_eq_lem_486, linear_recurrence_eq_lem_500, linear_recurrence_eq_lem_320⟩ := b _ _ _ a
      obtain ⟨w, j, G', rfl, mvpolyPolyDef_950, h_step_hyp_27342⟩ := E.core_arithmetic_exists_lem_994 submodule_eq_lem_196 s.1 a
      obtain rfl := (E.matrix_linear_iff_lem_538 a h_step_hyp_27342.2.1 MatrixLinearNs814.core_arithmetic_eq_lem_114).2
      obtain ⟨h, m', rfl⟩ := E.convexMeasureDef_860.1 m
      rw [← map_mul] at a linear_recurrence_eq_lem_320
      exact ⟨isUnit_one, c', _, (h * j).map e.ι, (polynomial_rings_prop_lem_392 (E.polynomial_rings_eq_lem_90 (.id _) (mul_mem m' mvpolyPolyDef_950)).1 _).1, fun u v o => Subtype.ext (linear_recurrence_eq_of_det_lem_2 (k := coreArithmeticDef_926 e (mvpolyPolyDef_574 e (h * j))) linear_recurrence_eq_lem_500
        (det_eq_of_matrix_lem_126 (E.polynomial_rings_eq_lem_90 (e.K.subtype.comp e.W.subtype) (matrix_linear_eq_lem_2878 linear_recurrence_eq_lem_486)).1).isRegular (by rw [← linear_recurrence_eq_lem_320]; exact IsCoreArithmeticEqPred1214 f e.K.subtype) u v o), by rwa [one_mul]⟩
    have rp' : CoreArithmeticNs3162 3 1 (P.core_arithmetic_eq_lem_134 (η ^ ε n)) (mvpoly_poly_eq_lem_4 β P.y) (P.E * coeff_deg_sum_mem_lem β⁻¹) := ⟨core_arithmetic_mem_lem_1244, matrix_linear_prop_lem_860 p β * (P.a * η ^ ε n), by rwa [bs.1, one_mul], by
      rw [mul_one]; exact prime_spectrum_fin_place_log_height_ne_zero_lem _ cd hk⟩
    choose Y hY using d
    have y : AbelianHeightsNs112 e.H e.μ Λ ((p : e.w.V) • Y) := fun i n => z i (hY i ▸ mul_ne_zero (pow_ne_zero 2 tensorLiouvilleDef_20) (right_ne_zero_of_mul n))
    have matrix_linear_le_lem_2338 : ∀ {Z : IsPolynomialRingsEqPred490 e.s.N e.w.V}, AbelianHeightsNs112 e.H e.μ Λ Z → (∀ i, (p : e.w.V) ∣ Z i) → CoreArithmeticNs3798 e 1 (e.w.V.subtype ∘ Z) := fun h d =>
      ⟨(pow_three _).trans ((h_ideal_eq_hyp_32.map e.w.V.subtype).det_eq_lem_342 (lc h) (lc h) (lc h)), fun i => (polynomial_rings_iff_of_mvpoly_poly_lem_2.1 (d i)).trans_eq (val_le_of_mvpoly_poly_lem.trans (pow_one _).symm)⟩
    have IsMatrixSumEqPred2 := matrix_linear_le_lem_2338 y fun i => dvd_mul_right _ _
    obtain ⟨T, polynomialRingsDef_1072⟩ := ((matrix_linear_exists_of_has_sum_norm_lem _ 1 h_step_hyp_60564).2 _ (matrix_linear_le_lem_2338 z fun i => hY i ▸ (dvd_pow_self _ two_ne_zero).mul_right _)).1
    obtain ⟨y', F', coreArithmeticDef_224⟩ := (matrix_linear_eq_zero_of_norm_sum_lem 3 1 _ _ _ lv rp').2.1 T polynomialRingsDef_1072.1.1 (let ⟨_, _, _, _, _, _, a, _⟩ := core_arithmetic_exists_lem_238 polynomialRingsDef_1072.1; a.2.1)
    obtain ⟨w, lw⟩ := ((complex_analytic_eq_lem_406 D _ _ _ ((matrix_linear_exists_of_has_sum_norm_lem _ 1 h_step_hyp_60564).1 _ _ _ _ rp')).2.2.2.2 _ IsMatrixSumEqPred2.1).1
    obtain ⟨i₀, -, li⟩ := core_arithmetic_eq_lem_23628 p e q (by omega) 3 1 _ 1 _ _ _ w lv h_step_hyp_60564 rp' IsMatrixSumEqPred2 lw
    choose S s1 s2 using fun a => li 1 (C.θ 3 · a) ⟨(C.base 3 three_pos dvd_rfl).1.artin_galois_prop_lem_1672 a, fun y _ => (Q.polynomial_rings_le_lem_518 e.v y a).trans_eq (pow_one _).symm,
      fun _ _ _ _ s h => (congrFun h a).trans (by simp)⟩
    obtain ⟨h_eventually_hyp_180, v1⟩ := Q.complex_analytic_eq_lem_1012 IsMvpolyPolySumEqZeroPred e.toLoc 0
    replace s2 := fun a => s2 a h_eventually_hyp_180 T y' F' (by
      rwa [show (h_eventually_hyp_180 .X).1 • e.w.V.subtype ∘ ((p : e.w.V) • Y) = e.w.V.subtype ∘ Z from funext fun i =>
        show (h_eventually_hyp_180 .X).1 * ((p : e.w.V) * Y i).1 = (Z i).1 by rw [v1, hY, zero_add, pow_one, sq, mul_assoc]; rfl]) coreArithmeticDef_224
    have ws : ∀ᶠ z in 𝓝 (0 : ℂ), w z ∈ D.submoduleAbsDef (U.map β.mulVecLin) 0 := lw.2.mono fun a u => (polynomial_rings_not_lem_24.trans (matrix_linear_eq_lem_10468 am)).subset
      ⟨mvpoly_poly_eq_lem_4 β⁻¹ (w a), fl ⟨_, fun i n => lc y i (right_ne_zero_of_mul n), mvpoly_poly_eq_lem_294.1 ((complex_analytic_eq_lem_406 D _ _ _ (mvpoly_poly_eq_lem_294.2 u)).2.2.2.1 _ _
        (ex e.H (-(a • e.w.V.subtype ∘ ((p : e.w.V) • Y))) * P.E) (core_arithmetic_eq_lem_25606 hk) (by
        rw [inv_one, Matrix.one_mul]; exact Matrix.mul_assoc _ _ _))⟩, (core_arithmetic_eq_lem_9512 _ _ _).symm.trans (by rw [core_arithmetic_eq_lem_13728 hk, matrix_linear_ne_zero_lem_240])⟩
    have t0 := (s2 i₀).1.2.1
    have ideal_mem_lem_64 := matrix_linear_eq_lem_11822 (e := e.toLoc) (Λ := ⊤) (w := fun k => p * ev (.X k)) fun _ _ => trivial
    obtain ⟨t1, t2⟩ := poly_prop_of_coeff_lem_4 ev (T.matrix_linear_exists_lem (mvpolyPolyDef_574 e (J⁻¹ ^ ε n))) y' (coreArithmeticDef_926 e (mvpolyPolyDef_574 e (J⁻¹ ^ ε n)) * F') ⟨by
      have := (norm_sum_eq_lem_28 _ _ s.2.2).2.2.2.1 (mvpolyPolyDef_574 e (J⁻¹ ^ ε n))
      rw [matrix_eq_lem_2874, ← map_pow, ← map_mul, mul_eq_one_comm.1 (core_arithmetic_eq_lem_8390 _).1, map_one, matrix_eq_lem_2520] at this
      exact E.trans (norm_sum_eq_lem_28 _ _ this).1 ((norm_sum_eq_lem_28 _ _ polynomialRingsDef_1072.1).2.2.2.1 _), by
      have := mvpoly_poly_eq_lem_294.1 ((complex_analytic_eq_lem_406 D _ _ _ (mvpoly_poly_eq_lem_294.2 polynomialRingsDef_1072.2)).2.1 (IsNormLePred22 e _) (polynomial_rings_prop_lem_392 (linear_recurrence_eq_lem_954 (linear_recurrence_eq_lem_954 (ln ideal_mem_lem_64).2.1 (polynomial_rings_prop_lem_392 (core_arithmetic_eq_lem_8390 _).2.2 _)) (ln z).1) _).1 (IsCoreArithmeticEqPred1214 f _))
      have id : IsNormLePred22 e (ex e.H (-IsCoreArithmeticEqPred10 e.toLoc fun k => p * ev (.X k)) * (J⁻¹ ^ ε n).map e.ι * ex e.H Z) * ex e.H (-(e.w.V.subtype ∘ Z)) =
          ex e.H (-(e.w.V.subtype ∘ IsCoreArithmeticEqPred10 e.toLoc fun k => p * ev (.X k))) * coreArithmeticDef_926 e (mvpolyPolyDef_574 e (J⁻¹ ^ ε n)) := by
        rw [← (ln z).2.2.2.2, ← map_mul, mul_assoc, (ln z).2.2.1, mul_one, map_mul, (ln ideal_mem_lem_64).2.2.2.2]
        rfl
      rw [inv_one, Matrix.one_mul] at this
      rw [inv_one, Matrix.one_mul, show (∑ k, ((p : ℂ) * (ev (.X k)).1) • Pi.single (e.s.low k).1 1 : IsPolynomialRingsEqPred490 e.s.N ℂ) = _ from
        matrix_linear_lt_lem_174 (e := e.toLoc) (lc ideal_mem_lem_64) fun k => congrArg Subtype.val (matrix_linear_ne_zero_lem_178 (w := fun k => p * ev (.X k)) k).symm]
      exact ⟨this.1, (congrArg (CoreArithmeticNs3762.Frame e.s T.y) ((Matrix.mul_assoc _ _ _).symm.trans ((congrArg (· * T.E) id).trans
        (Matrix.mul_assoc _ _ _)))).mp this.2⟩⟩ ⟨core_arithmetic_mem_lem_1244, coreArithmeticDef_224.2.imp fun a u => ⟨u.1, schemes_curves_eq_lem_3746 u.2 _⟩⟩
    rw [map_prod]
    refine Finset.prod_eq_zero (fin.mem_toFinset.2 (IsMvpolyPolyCoeffEventuallyPred.elim fun P' u => Set.mem_biUnion u.1 ⟨den E.core_arithmetic_eq_lem_106 coreArithmeticDef_584 hk cd ga k fun a m => ?_, _, u.2, n1⟩))
      ((congrArg (eval · _) (funext fun j => (t2 _).symm)).trans (r _ _ am (convexMeasureDef_106.trans (matrixLinearDef_510.symm.trans (Nat.card_congr ?_))) _ t1 fun F m s s0 => ?_))
    · induction ε n with
      | zero => rw [pow_zero, one_mulVec]; exact Submodule.subset_span ⟨a, m, rfl⟩
      | succ k ih =>
        rw [pow_succ', ← mulVec_mulVec]
        exact Submodule.span_le (p := (Submodule.span (PolynomialRingsNs402 p) (coreArithmeticDef_2748 p '' (U : Set (IsPolynomialRingsEqPred490 D.n ℚ)))).comap η.mulVecLin).2
          (Set.forall_mem_image.2 fun a m => us a m) ih
    · exact ((e.s.low.subtypeEquiv (q := fun a => e.H.wt a.1 ∈ Λ) fun _ => Iff.rfl).trans ((Equiv.subtypeSubtypeEquivSubtypeInter _
        (e.H.wt · ∈ Λ)).trans (Equiv.subtypeEquivRight fun _ => and_congr_left' (core_arithmetic_iff_lem_502 (e := e.toLoc)).symm))).symm
    have := Q.rel h_eventually_hyp_180 s1 (.X i₀ * aeval (fun a => .C (s * C.θ 3 y' i₀) * .X a) F) (ws.mono fun a u => by
      rw [map_mul, MvPolynomial.eval_X, abs_mem_lem_212]
      by_cases z : C.θ 3 (w a) i₀ = 0
      · simp [z]
      · exact mul_eq_zero_of_right _ (m _ ⟨_, div_ne_zero (mul_ne_zero s0 t0) z, w a, u, fun b => by simp; ring⟩))
    simp only [← fun a => (s2 a).2] at this
    rw [map_mul, MvPolynomial.eval_X, abs_mem_lem_212, pow_one, div_self t0, one_mul] at this
    refine (congrArg (eval · F) (funext fun a => ?_)).trans this
    simp [mul_assoc, mul_div_cancel₀ _ t0]
  obtain ⟨m, hm⟩ := Nat.exists_eq_add_of_lt (h_eq_hyp_8616 lt)
  have polynomial_rings_eq_lem_5644 : e.C (mvpolyPolyDef_574 e J) ^ (m + 1) = IsNormLePred22 e ((J ^ (m + 1)).map e.ι) := (map_pow ((coreArithmeticDef_926 e).comp (mvpolyPolyDef_574 e)) J _).symm
  refine ⟨m + 1, m.succ_pos, submodule_iff_lem_20 e.toPolynomialRingsNs1658 Λ _ _ (polynomial_rings_eq_lem_5644 ▸ (polynomial_rings_prop_lem_392 (polynomial_rings_prop_lem_392 (core_arithmetic_eq_lem_8390 _).2.1 _) _).1) (fun _ => id) fun P h => artin_galois_exists_lem_8 z0 t0 P fun Z z d => ?_⟩
  obtain ⟨Z', W, z', w, f, f'⟩ := H Z z d
  rw [hM] at f f'
  have u := det_eq_of_matrix_lem_126 (linear_recurrence_eq_lem_954 (linear_recurrence_eq_lem_954 (ln w).2.1 (polynomial_rings_prop_lem_392 (core_arithmetic_eq_lem_8390 (ε n')).2.2 e.ι)) (ln z').1)
  refine h _ ⟨lc z, _, lc z', ?_⟩
  rw [polynomial_rings_eq_lem_5644, ← (ln z).2.2.2.1, ← (ln z').2.2.2.2, ← map_mul, ← map_mul, ← nonsing_inv_mul_cancel_left _ (_ * _) u]
  refine IsCoreArithmeticEqPred1214 (matrix_linear_le_lem_816 (det_eq_lem f' u) ?_) _
  rwa [← mul_assoc, ← mul_assoc, mul_assoc _ (ex _ Z'), (ln z').2.2.1, mul_one, mul_assoc (ex _ _), ← Matrix.map_mul, hm, add_assoc, pow_add,
    mul_assoc (J⁻¹ ^ _), mul_eq_one_comm.1 (core_arithmetic_eq_lem_8390 _).1, mul_one]
end PureShimura.CoreArithmeticNs1968.AbelianHeightsNs490
