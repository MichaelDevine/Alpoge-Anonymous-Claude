import Proofs.CoreArithmetic.CoreArithmeticNs1426MatrixLinearNs770

set_option autoImplicit false
set_option linter.all false
noncomputable section
namespace PureShimura.ArtinGaloisNs896.CoreArithmeticNs1426
open Matrix PureShimura.L PureShimura.E.MatrixLinearNs1720 Finset
open PolynomialRingsNs1684 (matrixMatrixDef_106 CoreArithmeticNs3878 ConvexMeasureSitesNs)
open E (core_arithmetic_eq_lem_218)
open PolynomialRingsNs606 (ArtinGaloisNs2372 matrixDef_514 matrix_linear_eq_lem_11738 coreArithmeticDef_62)
open CoreArithmeticNs2568 (CoreArithmeticInjNs2 MatrixLinearNs1452 PolynomialRingsNs2040 convexMeasureDef_662 submoduleZmodDef_2)
open CoreArithmeticNs2568.Ab (MatrixLinearNs1216)
open A (norm_iff_lem_82 norm_le_lem_68 norm_le_lem_690 matrix_le_lem_102 core_arithmetic_mem_lem_4 det_norm_iff_lem)
open ArtinGaloisNs678 (sum_eq_lem_1310 norm_le_lem_902 norm_le_lem_736 tensor_liouville_eq_lem_620)

theorem abelian_heights_le_lem_94 (ta : combinatoricsGraphDef_604) (artin_galois_eq_lem_1714 : normSumDef_14) (IsNormAbsLtPred : IsDetNormExistsPred) (abs_exists_lem_148 : IsPrimeExistsPred94) (mvpolyPolySuppDef_90 : PolynomialRingsNs1888) (st : IsAbsMemPred40) (S : WittSubspaceNs1120) : IsConvexMeasureEqPred46 S := fun polynomialRingsDef_692 ty D => by
  classical
  obtain ⟨c₁, ta⟩ := ArtinGaloisNs678.tor ta D
  obtain ⟨c₂, artin_galois_eq_lem_1714⟩ := artin_galois_eq_lem_1714 D
  obtain ⟨c₀, hc⟩ : ∃ c₀, c₀ = (2 * D.n + 3).factorial * (matrix_linear_mem_lem_2370 D.L ℤ).det.natAbs := ⟨_, rfl⟩
  refine ⟨c₁ + (c₁ + 2) * c₂ + 1 + c₀ + 2 * D.n, fun k y R U t B _ G p v σ E x w 𝔱 δ₀ core_arithmetic_eq_lem_9548 h => ?_⟩
  obtain ⟨-, N₀, z, f, d₁, n0, ta⟩ := ta h
  have nm := (ArtinGaloisNs678.witt_subspace_eq_of_fin_place_val_lem st G h).2 _ ((ta.ker _).1.2 (matrix_linear_eq_zero_lem_986 _))
  obtain ⟨core_arithmetic_ne_zero_lem_70, r₀, γ, c, e', δ, mk, h_step_hyp_27198, mvpoly_poly_ideal_mem_lem_34⟩ := h
  rw [core_arithmetic_eq_lem_9548] at mk
  obtain ⟨d₂, d2, d3, artin_galois_eq_lem_1714⟩ := artin_galois_eq_lem_1714 𝔱 x _ z f d₁ h_step_hyp_27198.tor.1 ta
  obtain ⟨N₁, n1, deriv_norm_integral_le_lem_2⟩ := G.IsSumPrimeExistsPred2.2
  obtain ⟨tg, ce, -⟩ := st D U y G.IsSumPrimeExistsPred2.1.1
  have coreArithmeticDef_1960 : ∀ M, ConvexMeasureSitesNs p M → submoduleZmodDef_2 (w M) ∈ MatrixLinearNs1216 D := fun M q => ((card_abs_eq_lem_4 D 3).2 _ (((card_abs_eq_lem_4 D 3).1 _).1 (h_step_hyp_27198.core_arithmetic_ne_zero_lem_468 M q).1).1).2.2
  have h1 : ∀ M, ConvexMeasureSitesNs p M → ∀ a ∈ coreArithmeticDef_62 D U, matrixMatrixDef_106 (w M).1 *ᵥ a ∈ coreArithmeticDef_62 D U := fun M q => by
    rw [← ((mvpolyPolySuppDef_90 D).choose_spec y U t B G (ty D U y G.IsSumPrimeExistsPred2.1).1).2.2.1]
    refine (Submodule.span_le (p := (D.deriv_sum_eq_of_coeff_lem _).comap (matrixMatrixDef_106 (w M).1).mulVecLin)).2 ?_
    rintro _ ⟨a, i, b, j, rfl⟩
    exact Submodule.subset_span ⟨_, (mvpoly_poly_ideal_mem_lem_34.2.2.1 M q).2 a i, _, (mvpoly_poly_ideal_mem_lem_34.2.2.1 M q).2 b j, MatrixLinearNs2814.matrix_linear_le_of_matrix_lem_2 (coreArithmeticDef_1960 M q).1 a b⟩
  obtain ⟨𝒢, hG⟩ : ∃ 𝒢 : Submonoid (MatrixLinearNs1452 D.n), ∀ g, g ∈ 𝒢 ↔ g ∈ MatrixLinearNs1216 D ∧ g.1 *ᵥ submoduleDef_248 t = submoduleDef_248 t :=
    ⟨⟨⟨{g | g ∈ MatrixLinearNs1216 D ∧ g.1 *ᵥ submoduleDef_248 t = submoduleDef_248 t}, fun a b => ⟨mul_mem a.1 b.1, by rw [Units.val_mul, ← mulVec_mulVec, b.2, a.2]⟩⟩,
      one_mem _, one_mulVec _⟩, fun _ => Iff.rfl⟩
  obtain ⟨𝔅, hB⟩ : ∃ 𝔅 : Set CoreArithmeticInjNs2, ∀ l, l ∈ 𝔅 ↔ ¬ l.1 ∣ d₁ * d₂ * N₁ * c₀ * p ∧ ∃ W, PolynomialRingsNs402 p w W ∧
    ¬ PolynomialRingsNs756 (2 * D.n) (sumDef_80 l (coreArithmeticDef_62 D U)) ((sumDef_80 l 𝔱).map W.mulVecLin) (R.ϱ l σ) := ⟨_, fun _ => Iff.rfl⟩
  have matrix_linear_mem_of_mvpoly_poly_lem_134 : ∀ l ∈ 𝔅, 2 * D.n + 3 < l.1 ∧ l.1 ≠ p := fun l m => ⟨not_le.1 fun a => ((hB l).1 m).1
    (((hc ▸ (l.2.dvd_factorial.2 a).mul_right _ : l.1 ∣ c₀).mul_left _).mul_right _), fun a => ((hB l).1 m).1 (a ▸ dvd_mul_left _ _)⟩
  have key : ∀ l ∈ 𝔅, ∀ M : ℕ, 0 < M → M.Coprime l → ∃ u : PolynomialRingsNs2040 D.n l, (MatrixLinearNs1492 u ∧ ∀ M : ℕ, 0 < M → M.Coprime l → ∃ α ∈ 𝒢, u⁻¹ * convexMeasureDef_662 l α ∈ MatrixLinearNs770 D.n l ∧
        ∀ l' : CoreArithmeticInjNs2, l' ≠ l → convexMeasureDef_662 l' α ∈ MatrixLinearNs770 D.n l' ∧ ‖(convexMeasureDef_662 l' α).1 - 1‖ ≤ ‖(M : ℚ_[l'])‖) ∧
      (∃ s ∈ MatrixLinearNs1216 D, ∃ (q : ℕ) (A : _), (∀ b ∈ 𝔱, s.1 *ᵥ b = b) ∧ q.Coprime (l * M) ∧ CoreArithmeticNs3878 q s.1 ∧ (q : ℚ) • (s.1 - 1) = (M : ℚ) • matrixMatrixDef_106 A ∧
        ¬ ‖(u⁻¹ * convexMeasureDef_662 l s * u).1‖ ≤ 1) ∧ ∀ N, ConvexMeasureSitesNs p N → l.1 ^ (2 * D.n) ∣ N →
      ‖u⁻¹.1 * ((convexMeasureDef_662 l (submoduleZmodDef_2 (w N)))⁻¹.1 * core_arithmetic_eq_lem_218 (matrixMatrixDef_106 (γ N)) * (convexMeasureDef_662 l (submoduleZmodDef_2 (w N))).1) * u.1‖ ≤ 1 := fun l m M M0 matrixDef_390 => by
    obtain ⟨nd, W, abelianHeightsDef_260, matrix_linear_iff_lem_120⟩ := (hB l).1 m
    obtain ⟨W', h_step_hyp_36454, complexAnalyticDef_38, -, -, complexAnalyticDef_128⟩ := abs_exists_lem_148 D _ _ y R σ p v r₀ γ c E e' x w 𝔱 δ₀ δ core_arithmetic_ne_zero_lem_70 mk h_step_hyp_27198 l (matrix_linear_mem_of_mvpoly_poly_lem_134 l m).2
    obtain rfl := matrix_linear_eq_of_matrix_lem_356 abelianHeightsDef_260 h_step_hyp_36454 v.hp.1 core_arithmetic_ne_zero_lem_70 (matrix_linear_mem_of_mvpoly_poly_lem_134 l m).2
    have complexAnalyticDef_66 := ArtinGaloisNs678.matrix_linear_mem_lem_1012 abelianHeightsDef_260 v.hp.1 core_arithmetic_ne_zero_lem_70 (matrix_linear_mem_of_mvpoly_poly_lem_134 l m).2 _ fun M q => ArtinGaloisNs678.matrix_linear_mem_lem_340 (h1 M q)
    simp only [hc, l.2.dvd_mul, not_or] at nd
    obtain ⟨s, q, A, s1, s2, witt_subspace_eq_lem_2272, witt_subspace_eq_lem_3180, witt_subspace_le_lem_560, core_arithmetic_eq_lem_5898⟩ := artin_galois_eq_lem_1714 l M nd.1.1.1.2 M0 matrixDef_390
    obtain ⟨s, rfl⟩ := (isUnit_iff_isUnit_det s).2 witt_subspace_eq_lem_3180.2.1.isUnit
    have val_mem_lem_44 := IsCoreArithmeticLePred110.1 (core_arithmetic_mem_lem_640 witt_subspace_eq_lem_3180 (l.2.coprime_iff_not_dvd.1 (witt_subspace_eq_lem_2272.of_dvd_right (dvd_mul_right _ _)).symm))
    obtain ⟨π, pj⟩ := ArtinGaloisNs678.idealSumDef (l := l) tg.1.2.1 deriv_norm_integral_le_lem_2 nd.1.1.2
    obtain ⟨r1, r2⟩ := R.lim σ γ mk l
    obtain ⟨Z, matrix_linear_mem_lem_1776, matrix_linear_ne_zero_lem_38, matrix_linear_mem_lem_616⟩ := IsNormAbsLtPred _ D.L l ⟨_, D.mem⟩ (by have := (matrix_linear_mem_of_mvpoly_poly_lem_134 l m).1; omega) (by
        rw [← ideal_matrix_prime_exists_lem (Int.castRingHom ℚ_[l]), ← RingHom.map_det, eq_intCast]
        exact (Padic.norm_int_le_one _).antisymm (not_lt.1 fun a => nd.1.2.2 (Int.natCast_dvd.1 (Padic.norm_intCast_lt_one_iff.1 a))))
      _ π _ (W⁻¹ * R.ϱ l σ * W) (convexMeasureDef_662 l s).1 (ArtinGaloisNs678.core_arithmetic_eq_lem_19620 ta nd.1.1.1.1) pj (ArtinGaloisNs678.artin_galois_exists_lem_312 nm) (ArtinGaloisNs678.matrix_mem_lem_130 (ArtinGaloisNs678.matrix_mem_lem_130 (ArtinGaloisNs678.coprime_exists_lem_14 complexAnalyticDef_38) r1) complexAnalyticDef_38)
      (det_norm_iff_lem.2 ⟨matrix_eq_lem_1494 (Rat.castHom ℚ_[l]) s1.1, val_mem_lem_44.1, _, (convexMeasureDef_662 l s).mul_inv, val_mem_lem_44.2⟩)
      (ArtinGaloisNs678.matrix_linear_exists_lem_362 (l := l) ta ▸ ArtinGaloisNs678.core_arithmetic_le_lem_6452 (S := LinearMap.eqLocus (mulVecLin _) .id ⊓ LinearMap.eqLocus (mulVecLin _) .id) fun b a =>
        ⟨show (W⁻¹ * R.ϱ l σ * W) *ᵥ matrix_linear_eq_lem_11738 b = matrix_linear_eq_lem_11738 b by rw [← mulVec_mulVec, ← mulVec_mulVec, complexAnalyticDef_128 b a, mulVec_mulVec, (tensor_liouville_eq_lem_620 complexAnalyticDef_38.1.1).2, one_mulVec],
          (ArtinGaloisNs678.matrix_linear_eq_lem_4550 _ b).trans (congrArg matrix_linear_eq_lem_11738 (s2 b a))⟩) (ArtinGaloisNs678.matrix_linear_exists_lem_362 (l := l) ta ▸ core_arithmetic_eq_lem_5898) fun a => matrix_linear_iff_lem_120 fun b q => by
        obtain ⟨⟨b, q'⟩, e⟩ := LinearMap.injective_iff_surjective.1 (show Function.Injective (W.mulVecLin.restrict complexAnalyticDef_66) from fun _ _ e =>
          Subtype.ext (mulVec_injective_iff_isUnit.2 complexAnalyticDef_38.1.1 (congrArg Subtype.val e))) ⟨b, q⟩
        obtain rfl : W *ᵥ b = _ := congrArg Subtype.val e
        obtain ⟨b₀, mvpoly_poly_eq_lem_1986, polynomial_rings_eq_lem_4406⟩ := a b q'
        refine ⟨W *ᵥ b₀, ⟨complexAnalyticDef_66 _ mvpoly_poly_eq_lem_1986.1, _, ArtinGaloisNs678.matrix_linear_exists_lem_362 (l := l) ta ▸ mvpoly_poly_eq_lem_1986.2, rfl⟩, ?_⟩
        rw [← mulVec_sub]
        refine (norm_le_lem_68 (norm_le_lem_736 complexAnalyticDef_38).1 _).trans (polynomial_rings_eq_lem_4406.trans (mul_le_mul_of_nonneg_left (le_trans (le_of_eq ?_) (norm_le_lem_68 (norm_le_lem_736 complexAnalyticDef_38).2 _)) (by positivity)))
        rw [mulVec_sub, mulVec_mulVec, mulVec_mulVec, mulVec_mulVec, (tensor_liouville_eq_lem_620 complexAnalyticDef_38.1.1).2, one_mulVec]
    obtain ⟨u, hu⟩ := matrix_linear_ne_zero_lem_38.isUnit_exp
    simp only [← hu, ← coe_units_inv, norm_iff_lem_82 zero_le_one, norm_iff_lem_82 (pow_nonneg l.1.cast_nonneg D.n)] at matrix_linear_mem_lem_616
    refine ⟨u, ⟨⟨matrix_linear_mem_lem_616.1, matrix_linear_mem_lem_616.2.1⟩, fun M M0 matrixDef_390 => ?_⟩, ⟨s, s1, q, A, s2, witt_subspace_eq_lem_2272, witt_subspace_eq_lem_3180, witt_subspace_le_lem_560, matrix_linear_mem_lem_616.2.2.2⟩, fun N lv val_iff_lem_160 => ?_⟩
    · have convexMeasureDef_642 : (0 : ℝ) < l.1 ^ D.n := pow_pos (Nat.cast_pos.2 l.2.pos) _
      obtain ⟨α, ⟨a1, ⟨j, a2⟩, i, A', a3⟩, polynomial_rings_le_lem_1128, -, polynomial_rings_le_lem_1056⟩ := polynomialRingsDef_692 D _ y l M Z tg M0 matrixDef_390 matrix_linear_mem_lem_1776 matrix_linear_ne_zero_lem_38 _ (inv_pos.2 convexMeasureDef_642)
      obtain ⟨α, rfl⟩ := (isUnit_iff_isUnit_det α).2 a2.2.1.isUnit
      have nd : ∀ l' : CoreArithmeticInjNs2, l' ≠ l → ∀ j, ¬ l'.1 ∣ l.1 ^ j := fun l' a j b =>
        a (Subtype.ext ((Nat.prime_dvd_prime_iff_eq l'.2 l.2).1 (l'.2.dvd_of_dvd_pow b)))
      refine ⟨α, (hG α).2 ⟨a1, polynomial_rings_le_lem_1128 _ (ce ▸ G.core_arithmetic_eq_lem_13896.1.1)⟩, sum_ne_zero_of_abs_lem ?_, fun l' a => ⟨core_arithmetic_mem_lem_640 a2 (nd l' a j), euclid_norm_eq_lem_8 (by rwa [Nat.cast_pow]) (nd l' a i)⟩⟩
      rw [Units.val_mul, ← u.inv_mul, ← mul_sub, hu]
      exact (norm_mul_le_of_le matrix_linear_mem_lem_616.2.1 le_rfl).trans_lt ((lt_inv_mul_iff₀ convexMeasureDef_642).1 (by rw [mul_one]; exact (matrix_norm_iff_lem (inv_pos.2 convexMeasureDef_642)).2 polynomial_rings_le_lem_1056))
    · obtain ⟨ω, o⟩ : ∃ ω, ω = convexMeasureDef_662 l (submoduleZmodDef_2 (w N)) := ⟨_, rfl⟩
      have matrix_linear_le_lem_2040 : ‖ω.1‖ ≤ 1 ∧ ‖ω⁻¹.1‖ ≤ 1 ∧ ‖W - ω.1‖ ≤ ‖(N : ℚ_[l])‖ := o ▸ ⟨sum_eq_lem_1310 _, sum_eq_lem_1310 _, (norm_iff_lem_82 (norm_nonneg _)).1 (abelianHeightsDef_260 N lv)⟩
      rw [← o, show ω⁻¹.1 * core_arithmetic_eq_lem_218 (matrixMatrixDef_106 (γ N)) * ω.1 = W⁻¹ * R.ϱ l σ * W + ω⁻¹.1 * ((W - ω.1) * W⁻¹ * R.ϱ l σ * W - (R.ϱ l σ * (W - ω.1) +
        (R.ϱ l σ - core_arithmetic_eq_lem_218 (matrixMatrixDef_106 (γ N))) * ω.1)) by
          simp only [sub_mul, mul_sub, mul_add, (tensor_liouville_eq_lem_620 complexAnalyticDef_38.1.1).1, ← mul_assoc, Units.inv_mul, one_mul]; abel, mul_add, add_mul]
      exact norm_le_lem_690 matrix_linear_mem_lem_616.2.2.1 (prime_norm_le_lem_22 ⟨matrix_linear_mem_lem_616.1, matrix_linear_mem_lem_616.2.1⟩ (((matrixLinearDef_216 matrix_linear_le_lem_2040.2.1 _).trans (matrix_le_lem_102 ((norm_sum_eq_lem_28 (norm_le_lem_736 complexAnalyticDef_38).1 _).trans ((norm_sum_eq_lem_28 (norm_le_lem_736 r1).1 _).trans
        ((norm_sum_eq_lem_28 (norm_le_lem_736 complexAnalyticDef_38).2 _).trans matrix_linear_le_lem_2040.2.2))) (norm_le_lem_690 ((matrixLinearDef_216 (norm_le_lem_736 r1).1 _).trans matrix_linear_le_lem_2040.2.2) ((norm_sum_eq_lem_28 matrix_linear_le_lem_2040.1 _).trans
          ((norm_iff_lem_82 (norm_nonneg _)).1 (r2 N lv.1)))))).trans ((norm_le_lem_902 val_iff_lem_160).trans_eq (mul_one _).symm)))
  have card_le_of_mvpoly_poly_lem_20 : ∀ T : Finset CoreArithmeticInjNs2, ↑T ⊆ 𝔅 → 2 ^ T.card ≤ E := fun T hT => by
    choose! u u1 core_arithmetic_eq_lem_20322 wittMvpolyPolyDef_84 using fun l (m : l ∈ T) => key l (hT m) (3 * ∏ a ∈ T.erase l, a.1 ^ (2 * D.n + 1))
      (Nat.mul_pos three_pos (prod_pos fun a _ => pow_pos a.2.pos _)) (((Nat.coprime_primes Nat.prime_three l.2).2 (by
        have := (matrix_linear_mem_of_mvpoly_poly_lem_134 l (hT m)).1; omega)).mul_left (core_arithmetic_eq_of_prime_lem_4 (notMem_erase l T) _))
    clear key
    obtain ⟨N, hN⟩ : ∃ N, N = 3 * ∏ a ∈ T, a.1 ^ D.n := ⟨_, rfl⟩
    have lv : ConvexMeasureSitesNs p N := hN ▸ ArtinGaloisNs678.norm_abs_le_lem_8 v.hp.1 core_arithmetic_ne_zero_lem_70 (v.hp.1.coprime_iff_not_dvd.1 (core_arithmetic_eq_of_prime_lem_4 (l := ⟨p, v.hp.1⟩) (fun a => (matrix_linear_mem_of_mvpoly_poly_lem_134 _ (hT a)).2 rfl) _).symm)
    have h_step_hyp_16296 : ConvexMeasureSitesNs p (N ^ 2) := ⟨pow_pos lv.1 _, lv.2.1.pow two_ne_zero, lv.2.2.pow_left _⟩
    have cont_eq_lem_108 : ∀ l ∈ T, l.1 ^ D.n ∣ N := fun l m => hN ▸ (dvd_prod_of_mem (fun a : CoreArithmeticInjNs2 => a.1 ^ D.n) m).mul_left _
    obtain ⟨g, g1, g2⟩ := core_arithmetic_exists_of_log_surj_lem 𝒢 u T u1
    obtain ⟨𝒮, hS⟩ : ∃ 𝒮 : Submonoid (MatrixLinearNs1452 D.n), ∀ s, s ∈ 𝒮 ↔ s ∈ MatrixLinearNs1216 D ∧ (∀ b ∈ 𝔱, s.1 *ᵥ b = b) ∧ ∃ d : ℕ, d.Coprime N ∧ CoreArithmeticNs3878 d s.1 :=
      ⟨⟨⟨{s | s ∈ MatrixLinearNs1216 D ∧ (∀ b ∈ 𝔱, s.1 *ᵥ b = b) ∧ ∃ d : ℕ, d.Coprime N ∧ CoreArithmeticNs3878 d s.1}, fun ⟨a, b, _, c, d⟩ ⟨a', b', _, c', d'⟩ =>
        ⟨mul_mem a a', fun x m => by rw [Units.val_mul, ← mulVec_mulVec, b' x m, b x m], _, c.mul_left c', matrix_linear_eq_lem_7024 d d'⟩⟩,
        one_mem _, fun _ _ => one_mulVec _, 1, N.coprime_one_left, one_pos, by simp, 1, 1, by simp [matrixMatrixDef_106], by simp [matrixMatrixDef_106]⟩, fun _ => Iff.rfl⟩
    have mvpolyPolySumDef_62 := ideal_mem_of_mvpoly_poly_lem 𝒮 u T fun l m => by
      obtain ⟨s, s1, q, A, s2, witt_subspace_eq_lem_2272, witt_subspace_eq_lem_3180, witt_subspace_le_lem_560, core_arithmetic_eq_lem_5898⟩ := core_arithmetic_eq_lem_20322 l m
      have val_iff_lem_160 : ∀ a ∈ T, a ≠ l → a.1 ^ (2 * D.n + 1) ∣ _ := fun a b c =>
        (dvd_prod_of_mem (fun a : CoreArithmeticInjNs2 => a.1 ^ (2 * D.n + 1)) (mem_erase.2 ⟨c, b⟩)).mul_left 3
      have matrix_linear_prop_of_prime_lem_26 : ∀ a ∈ T, q.Coprime a := fun a b => witt_subspace_eq_lem_2272.of_dvd_right ((eq_or_ne a l).elim (fun e => e ▸ dvd_mul_right _ _) fun c =>
        ((dvd_pow_self _ (by omega)).trans (val_iff_lem_160 a b c)).mul_left _)
      exact ⟨s, (hS s).2 ⟨s1, s2, q, hN ▸ (witt_subspace_eq_lem_2272.of_dvd_right ((dvd_mul_right _ _).mul_left _)).mul_right
        (Nat.Coprime.prod_right fun a b => (matrix_linear_prop_of_prime_lem_26 a b).pow_right _), witt_subspace_eq_lem_3180⟩, core_arithmetic_eq_lem_5898, fun a b c =>
          core_arithmetic_mem_of_norm_lem_2 (u1 a b).1 (val_iff_lem_160 a b c) (euclid_norm_eq_lem_8 witt_subspace_le_lem_560 (a.2.coprime_iff_not_dvd.1 (matrix_linear_prop_of_prime_lem_26 a b).symm))⟩
    clear core_arithmetic_eq_lem_20322 hB abs_exists_lem_148 artin_galois_eq_lem_1714 ta mvpolyPolySuppDef_90 st IsNormAbsLtPred
    obtain ⟨ω, o⟩ : ∃ ω, ω = submoduleZmodDef_2 (w (N ^ 2)) := ⟨_, rfl⟩
    have matrix_linear_le_lem_2040 : ∀ l : CoreArithmeticInjNs2, convexMeasureDef_662 l ω ∈ MatrixLinearNs770 D.n l := fun l => o ▸ IsCoreArithmeticLePred110.2 ⟨sum_eq_lem_1310 _, sum_eq_lem_1310 _⟩
    have coreArithmeticDef_2204 := (hG _).1 (mul_mem ((hG ω).2 (o ▸ ⟨coreArithmeticDef_1960 _ h_step_hyp_16296, (funext fun i => ((Int.castRingHom ℚ).map_mulVec _ t i).symm).trans
      (congrArg submoduleDef_248 (mvpoly_poly_ideal_mem_lem_34.2.2.1 _ h_step_hyp_16296).1)⟩)) g1)
    have artin_galois_eq_lem_10278 : ∀ l : CoreArithmeticInjNs2, ‖(N : ℚ_[l])‖ * ‖(convexMeasureDef_662 l (ω * g)).1‖ ≤ 1 ∧ ‖(N : ℚ_[l])‖ * ‖(convexMeasureDef_662 l (ω * g))⁻¹.1‖ ≤ 1 := fun l => by
      rw [map_mul]
      by_cases m : l ∈ T
      · have k : ∀ r : ℝ, 0 ≤ r → r ≤ l.1 ^ D.n → ‖(N : ℚ_[l])‖ * r ≤ 1 := fun r a b => (mul_le_mul (norm_le_lem_902 (cont_eq_lem_108 l m)) b a (by positivity)).trans_eq (by
          rw [Padic.norm_p, ← mul_pow, inv_mul_cancel₀ (Nat.cast_ne_zero.2 l.2.ne_zero), one_pow])
        exact ⟨k _ (norm_nonneg _) (coreArithmeticDef_26 (inv_mem (matrix_linear_le_lem_2040 l)) (norm_le_lem_256 (inv_mem ((g2 l).1 m)) (by simpa using (u1 l m).1.1))),
          k _ (norm_nonneg _) (norm_le_lem_256 (matrix_linear_le_lem_2040 l) (coreArithmeticDef_26 ((g2 l).1 m) (by simpa only [_root_.mul_inv_rev, inv_mul_cancel_right, mul_inv_cancel_right] using (u1 l m).1.2)))⟩
      · exact (IsCoreArithmeticLePred110.1 (mul_mem (matrix_linear_le_lem_2040 l) ((g2 l).2 m))).imp (mul_le_one₀ (CoreArithmeticNs2568.CombinatoricsGraphNs184.witt_subspace_le_of_fin_place_lem_78 N) (norm_nonneg _)) (mul_le_one₀ (CoreArithmeticNs2568.CombinatoricsGraphNs184.witt_subspace_le_of_fin_place_lem_78 N) (norm_nonneg _))
    obtain ⟨A₁, e1⟩ := matrix_exists_of_norm_lem fun l => (norm_eq_lem_214 N (ω * g).1).trans_le (artin_galois_eq_lem_10278 l).1
    obtain ⟨A₂, e2⟩ := matrix_exists_of_norm_lem fun l => (norm_eq_lem_214 N (ω * g)⁻¹.1).trans_le (artin_galois_eq_lem_10278 l).2
    obtain ⟨A₃, matrix_linear_eq_lem_9940⟩ := matrix_exists_of_norm_lem (X := (ω * g)⁻¹.1 * matrixMatrixDef_106 (γ (N ^ 2)) * (ω * g).1) fun l => by
      rw [norm_le_lem_516, map_mul]
      by_cases m : l ∈ T
      · have := (norm_sum_eq_lem_28 (IsCoreArithmeticLePred110.1 ((g2 l).1 m)).1 _).trans ((matrixLinearDef_216 (IsCoreArithmeticLePred110.1 ((g2 l).1 m)).2 _).trans (wittMvpolyPolyDef_84 l m _ h_step_hyp_16296 (pow_mul' l.1 _ _ ▸ pow_dvd_pow_of_dvd (cont_eq_lem_108 l m) 2)))
        simpa only [← o, _root_.mul_inv_rev, inv_inv, Units.val_mul, mul_assoc, Units.mul_inv_cancel_left] using this
      · have := IsCoreArithmeticLePred110.1 (mul_mem (matrix_linear_le_lem_2040 l) ((g2 l).2 m))
        exact (norm_sum_eq_lem_28 this.1 _).trans ((matrixLinearDef_216 this.2 _).trans (sum_eq_lem_1310 _))
    have := mvpoly_poly_ideal_mem_lem_34.2.2.2 N _ lv coreArithmeticDef_2204.1 coreArithmeticDef_2204.2 ⟨lv.1, (ω * g).det_ne_zero, A₁, A₂, e1, coe_units_inv (ω * g) ▸ e2⟩
      ⟨A₃, by rw [matrix_linear_eq_lem_9940, ← mul_assoc, Units.mul_inv_cancel_left]⟩
    rw [← card_powerset, ← Nat.cast_le (α := ℕ∞), ← Set.encard_coe_eq_coe_finsetCard]
    refine le_trans (Set.encard_le_encard fun J m => ?_) ((Set.encard_image_le
      (fun Λ : Set (CoreArithmeticNs1920 D.n ℚ) => T.filter fun l => ¬ ∀ B ∈ Λ, ‖(u l)⁻¹.1 * core_arithmetic_eq_lem_218 B‖ ≤ 1) _).trans this)
    obtain ⟨s, s1, s2⟩ := mvpolyPolySumDef_62 J (mem_powerset.1 m)
    obtain ⟨witt_subspace_eq_lem_2272, witt_subspace_eq_lem_3180, d, witt_subspace_le_lem_560, core_arithmetic_eq_lem_5898⟩ := (hS s).1 s1
    have matrix_linear_eq_lem_662 : s.1 * matrixMatrixDef_106 (w (N ^ 2))⁻¹.1 * (ω * g).1 = (s * g).1 := congrArg Units.val (show s * (submoduleZmodDef_2 (w (N ^ 2)))⁻¹ * (ω * g) = s * g by
      rw [← o, mul_assoc, inv_mul_cancel_left])
    have matrix_linear_eq_lem_8308 : ∀ l, (u l)⁻¹.1 * core_arithmetic_eq_lem_218 (s * g).1 = ((u l)⁻¹ * convexMeasureDef_662 l s * u l * ((u l)⁻¹ * convexMeasureDef_662 l g)).1 := fun l =>
      congrArg Units.val (show (u l)⁻¹ * convexMeasureDef_662 l (s * g) = _ by simp [mul_assoc])
    refine ⟨_, ⟨s.1, d, witt_subspace_eq_lem_2272, witt_subspace_eq_lem_3180, witt_subspace_le_lem_560, core_arithmetic_eq_lem_5898, rfl⟩, Finset.ext fun l => mem_filter.trans ⟨fun a => by_contra fun b => a.2 ?_, fun a =>
      ⟨mem_powerset.1 m a, fun b => (s2 l (mem_powerset.1 m a)).2 a (norm_le_lem_256 ((g2 l).1 (mem_powerset.1 m a)) (matrix_linear_eq_lem_8308 l ▸ b _
        ⟨1, 1, N.coprime_one_left, by rw [matrix_linear_eq_lem_662]; simp [matrixMatrixDef_106]⟩))⟩⟩⟩
    rintro X ⟨d', A, c, e⟩
    obtain n0 | n0 := D.n.eq_zero_or_pos
    · exact (norm_le_lem_1184 zero_le_one).2 fun i => (n0 ▸ i).elim0
    have := (norm_sum_eq_lem_28 (sum_eq_lem_1310 A) _).trans (IsCoreArithmeticLePred110.1 (mul_mem ((s2 l a.1).1 b) ((g2 l).1 a.1))).1
    rwa [← matrix_linear_eq_lem_8308, mul_assoc, show core_arithmetic_eq_lem_218 _ * core_arithmetic_eq_lem_218 _ = _ from (map_mul (coeff_deg_sum_mem_lem ℚ_[l]) _ _).symm, ← matrix_linear_eq_lem_662, ← e, Nat.cast_smul_eq_nsmul, map_nsmul, mul_smul_comm,
      ← Nat.cast_smul_eq_nsmul ℚ_[l], norm_smul, ArtinGaloisNs678.fin_place_ideal_val_le_lem_4 (l.2.coprime_iff_not_dvd.1
        (c.of_dvd_right ((dvd_pow_self _ n0.ne').trans (cont_eq_lem_108 l a.1))).symm), one_mul] at this
  have fin : 𝔅.Finite := by_contra fun i => let ⟨T, a, b⟩ := Set.Infinite.exists_subset_card_eq i E
    (card_le_of_mvpoly_poly_lem_20 T a).not_gt (b ▸ Nat.lt_two_pow_self)
  obtain ⟨Y, hY⟩ : ∃ Y, Y = B + E + 2 := ⟨_, rfl⟩
  have core_arithmetic_le_lem_1694 : N₀ ≤ Y ^ c₁ := n0.trans (Nat.pow_le_pow_left (by omega) _)
  have y2 : N₀ + 2 ≤ Y ^ (c₁ + 2) := by
    have := Nat.mul_le_mul_left (Y ^ c₁) (Nat.pow_le_pow_left (show 2 ≤ Y by omega) 2)
    have := Nat.pow_pos (n := c₁) (show 0 < Y by omega)
    rw [pow_add]; omega
  refine ⟨d₁ * d₂ * N₁ * c₀, fin.toFinset.image (·.1), Nat.mul_pos (Nat.mul_pos (Nat.mul_pos ta.artin_galois_exists_lem_598.1 d2) deriv_norm_integral_le_lem_2.1) (hc ▸ Nat.mul_pos
    (Nat.factorial_pos _) (Int.natAbs_pos.2 fun z => det_ne_zero_lem_14 (R := ℚ) D.mem ((Int.cast_det (matrix_linear_mem_lem_2370 D.L ℤ)).symm.trans (by rw [z, Int.cast_zero])))), ?_,
    (Nat.pow_le_pow_right two_pos card_image_le).trans (card_le_of_mvpoly_poly_lem_20 _ fin.coe_toFinset.le), fun l _ W a b c x m => ?_⟩
  · rw [← hY, pow_add, pow_add, pow_add, pow_add, pow_mul, pow_one]
    exact (Nat.mul_le_mul (Nat.mul_le_mul (Nat.mul_le_mul (ta.artin_galois_exists_lem_598.2.1.trans core_arithmetic_le_lem_1694) (d3.trans (Nat.pow_le_pow_left y2 _))) (by omega))
      (Nat.lt_pow_self (by omega)).le).trans (Nat.le_mul_of_pos_right _ (Nat.pow_pos (by omega)))
  · obtain ⟨x₀, p, q⟩ := not_not.1 (fun k => b (mem_image.2 ⟨⟨l, Fact.out⟩, fin.mem_toFinset.2 ((hB _).2 ⟨a, W, c, k⟩), rfl⟩)) x m
    exact ⟨x₀, p, q.trans (mul_le_mul_of_nonneg_right (pow_le_pow_right₀ (Nat.one_le_cast.2 (Fact.out : l.Prime).pos) (by omega)) (norm_nonneg _))⟩
end PureShimura.ArtinGaloisNs896.CoreArithmeticNs1426
