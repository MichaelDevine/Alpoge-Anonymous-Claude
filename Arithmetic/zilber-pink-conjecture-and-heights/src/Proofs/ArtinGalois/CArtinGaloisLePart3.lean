import Proofs.CoreArithmetic.RCoreArithmetic2060
import Proofs.ArtinGalois.CCombinatoricsGraphLe
import Proofs.ArtinGalois.UArtinGalois474

set_option autoImplicit false
set_option linter.all false
noncomputable section
namespace MixedShimura.R.C
open Matrix Complex PureShimura PureShimura.H PureShimura.H.U MatrixLinearNs2372.CurveReduction MatrixLinearNs2372.ComplexAnalyticNs108.ArtinGaloisNs1548
open MvPolynomial (aeval eval monomial)
open MatrixLinearNs2372.F (linear_recurrence_le_lem)
open MatrixLinearNs2372.ComplexAnalyticNs108 (IsArtinGaloisPropPred116 mvpoly_poly_coeff_ne_zero_lem)
open OptimalSubvarieties.MatrixLinearNs1842 (IsMvpolyPolyCoeffNeZeroPred ht ConvexMeasureNs1494 IsAbelianHeightsExistsPred94 CoreArithmeticNs3752 IsValNormNeZeroPred)
open scoped IntermediateField
attribute [local irreducible] PureShimuraBounds.A CoreArithmeticNs1418.E
variable {D : PolynomialRingsNs280} (C : D.LinearRecurrenceNs6) {ζ : ℂ}
theorem artin_galois_le_lem_46 {submoduleAbsDef_18 : ℕ} (abs_lt_lem_418 : PureShimuraBounds.ContainsSpecialLinear submoduleAbsDef_18) (h_log_hyp_334 : IsMvpolyPolyFinrankExistsPred52) (hST : PolynomialRingsStruct424) (h_step_hyp_12670 : MatrixLinearNs2372.ComplexAnalyticNs108.IsValExistsPred78) (h_step_hyp_4426 : MatrixLinearNs2372.ComplexAnalyticNs108.IsFinrankLogAbsExistsPred) (hW : CoreArithmeticNs3752) (h_step_hyp_20466 : IsValNormNeZeroPred) (val_lt_lem_128 : ArtinGaloisStruct128) (artin_galois_eq_lem_6502 : IsPolynomialRingsExistsPred170)
    (aut : MatrixLinearNs2372.F.IsArtinGaloisExistsPred448) (artinGaloisDef_132 : IsWittSubspaceEqPred1356) (matrix_linear_le_lem_378 : IsPolynomialRingsLtPred34 C) (z : IsArtinGaloisMemPred14 C ζ) (m₀ m c₁ n : ℕ) (matrix_linear_eq_lem_4104 : m₀ ≤ submoduleAbsDef_18) (mvpoly_poly_eq_lem_1986 : m ≤ submoduleAbsDef_18) (polynomial_rings_eq_lem_4406 : c₁ ≤ submoduleAbsDef_18) (polynomial_rings_eq_lem_3516 : n ≤ submoduleAbsDef_18)
    (h_step_hyp_53104 : ∃ c ≤ PureShimuraBounds.A 260 submoduleAbsDef_18, MixedShimuraBounds.R.coreArithmeticDef_754 C ζ m n c) (matrix_linear_le_lem_2338 : ∃ c ≤ submoduleAbsDef_18, PureShimuraBounds.H.coreArithmeticDef_2344 C ζ m₀ c) : ∃ c ≤ PureShimuraBounds.A 261 submoduleAbsDef_18,
    ∀ (L : Type) [Field L] [CharZero L] [IsAlgClosed L]
    (I : CoreArithmeticNs30 C m) x (k : AlgClosureLoc10) [NumberField k] (y : Fin m → k) (P X Z : ℕ) (T : Fin (n + 1) → L) (ξ : Fin m → L) (ev : mvpolyPolyDef_588 T →+* ℂ)
    (N : ℕ) U (N₀ : ℕ) v (𝒬 : CoreArithmeticNs226), ArtinGaloisNs2300 I ζ x (fun i => y i) X Z T ξ ev N → X ^ c ≤ Z →
    IsComplexAnalyticMemPred8 D U (x false) → D.MatrixLinearNs80 U N₀ v → P ≤ X →
    (∀ f : MvPolynomial (Fin m) ℤ, MatrixLinearNs1270 f X (2 ^ X) → aeval (fun i => (y i : ℂ)) f = 0 → aeval ξ f = 0) →
    IsArtinGaloisPropPred134 I ζ m₀ c₁ P x y 𝒬 → ConvexMeasurePermNs D (x false) (X ^ c) ∨ ConvexMeasureNs1494 k 𝒬 (ht y / X + X ^ c) := by
  classical
  obtain ⟨c2, core_arithmetic_exists_lem_182, h_step_hyp_53104⟩ := h_step_hyp_53104
  obtain ⟨matrix_linear_eq_lem_12938, matrix_linear_ne_zero_lem_334, hH⟩ := artin_galois_exists_lem_880 artin_galois_eq_lem_6502 aut D C ζ z m n
  obtain ⟨combinatoricsGraphDef_290, polynomial_rings_eq_lem_2634, h_log_hyp_334⟩ := PureShimuraBounds.H.abelianHeightsDef_230 (h_log_hyp_334 n submoduleAbsDef_18 abs_lt_lem_418 polynomial_rings_eq_lem_3516)
  obtain ⟨polynomial_rings_prop_lem_1164, core_arithmetic_eq_lem_8902, matrix_linear_le_lem_2338⟩ := matrix_linear_le_lem_2338
  obtain ⟨matrix_linear_prop_lem_1382, h_le_hyp_9824, h7⟩ := CoreArithmeticNs1418.ArtinGaloisNs394.ex <| (((CoreArithmeticNs1418.ArtinGaloisNs394.polynomial_rings_eq_lem_6.add (CoreArithmeticNs1418.ArtinGaloisNs394.polynomial_rings_eq_lem_6.pow polynomial_rings_prop_lem_1164)).pow c₁).add (CoreArithmeticNs1418.ArtinGaloisNs394.polynomial_rings_eq_lem_6.pow polynomial_rings_prop_lem_1164)).add
    ((CoreArithmeticNs1418.ArtinGaloisNs394.const m).add ((CoreArithmeticNs1418.ArtinGaloisNs394.const 2).mul ((CoreArithmeticNs1418.ArtinGaloisNs394.const m₀).mul (CoreArithmeticNs1418.ArtinGaloisNs394.polynomial_rings_eq_lem_6.pow polynomial_rings_prop_lem_1164))))
  obtain ⟨c, q, hc⟩ := PureShimuraBounds.ArtinGaloisNs2270.IsMatrixLinearLePred (i := 261) (PureShimuraBounds.H.abelianHeightsDef_230 (artin_galois_le_lem_2284 n c2 (matrix_linear_eq_lem_12938 + 1) 3 combinatoricsGraphDef_290 matrix_linear_prop_lem_1382 (PureShimuraBounds.A 260 submoduleAbsDef_18) (PureShimuraBounds.ArtinGaloisNs2270.matrix_linear_mem_of_mvpoly_poly_lem_134 abs_lt_lem_418) (PureShimuraBounds.ArtinGaloisNs2270.IsIdealAbsExistsPred polynomial_rings_eq_lem_3516) core_arithmetic_exists_lem_182 (PureShimuraBounds.ArtinGaloisNs2270.IsAbelianHeightsLePred24 abs_lt_lem_418 (by omega))
    (PureShimuraBounds.ArtinGaloisNs2270.IsAbelianHeightsLePred24 abs_lt_lem_418 (by decide)) (PureShimuraBounds.ArtinGaloisNs2270.up polynomial_rings_eq_lem_2634) (by
      subst h_le_hyp_9824
      exact by repeat' first | exact PureShimuraBounds.ArtinGaloisNs2270.IsIdealAbsExistsPred ‹_› | exact PureShimuraBounds.ArtinGaloisNs2270.up ‹_› | exact PureShimuraBounds.ArtinGaloisNs2270.IsAbelianHeightsLePred24 abs_lt_lem_418 (by decide) | with_reducible first | apply PureShimuraBounds.ArtinGaloisNs2270.ad abs_lt_lem_418 | apply PureShimuraBounds.ArtinGaloisNs2270.core_arithmetic_le_lem_90 abs_lt_lem_418 | apply PureShimuraBounds.ArtinGaloisNs2270.tensorPower abs_lt_lem_418 | apply max_le)))
  refine ⟨c, q, fun L _ _ _ I x k _ y P X Z T ξ ev N U N₀ v 𝒬 hd IsConvexMeasureExistsPred82 matrix_det_le_of_cont_lem hpr complexAnalyticDef_64 rel hQ => ?_⟩
  clear q core_arithmetic_exists_lem_182 matrix_linear_ne_zero_lem_334 polynomial_rings_eq_lem_2634 core_arithmetic_eq_lem_8902 h_le_hyp_9824 matrix_linear_eq_lem_4104 mvpoly_poly_eq_lem_1986 polynomial_rings_eq_lem_4406 polynomial_rings_eq_lem_3516
  have PolynomialRingsNs1210 := hd.two
  have norm_le_lem_26 : X ^ c2 ≤ X ^ c := le_trans (Nat.le_add_left _ _) (hc X PolynomialRingsNs1210 0 0 (Nat.zero_le _) (Nat.zero_le _))
  rcases h_step_hyp_53104 L I x _ X Z T ξ ev N U N₀ v (artinGaloisDef_710 n c2 X) hd (norm_le_lem_26.trans IsConvexMeasureExistsPred82) matrix_det_le_of_cont_lem hpr with h | ⟨J, CoreArithmeticNs1070, matrix_eq_zero_lem_168, h_disjoint_hyp_26, h_step_hyp_13798, h_le_hyp_4398, hl⟩
  · exact .inl (polynomial_rings_eq_lem_1980 h (by exact_mod_cast norm_le_lem_26))
  right
  have SchemesCurvesNs536 : X ≤ artinGaloisDef_670 n c2 X := Nat.le_add_left _ _
  obtain ⟨l, lp, abelianHeightsDef_498, val_fld_2586, idealNormIdealDiscrDef_2, ⟨Λ⟩⟩ := matrix_linear_le_lem_2338 (artinGaloisDef_670 n c2 X) CoreArithmeticNs1070 (PolynomialRingsNs1210.trans SchemesCurvesNs536) h_step_hyp_13798
    (h_le_hyp_4398.trans (Nat.pow_le_pow_right two_pos ((Nat.le_add_right _ _).trans (Nat.le_add_right _ _))))
  replace h7 := h7 _ (PolynomialRingsNs1210.trans SchemesCurvesNs536)
  replace hc := fun N => hc X PolynomialRingsNs1210 _ N le_rfl
  beta_reduce at h7
  generalize artinGaloisDef_670 n c2 X ^ polynomial_rings_prop_lem_1164 = Y at val_fld_2586 Λ h7
  generalize artinGaloisDef_670 n c2 X ^ matrix_linear_prop_lem_1382 = b at h7 hc
  obtain ⟨w, hw, G, matrix_linear_ne_zero_of_mvpoly_poly_lem_16, O, hd', ok, hto, sep, matrix_linear_eventually_lem_124, hex, hB⟩ := hl m₀ l Y Λ lp idealNormIdealDiscrDef_2 (by omega)
  obtain ⟨M, M0, hM1, hM⟩ := hQ.2 l Y Λ lp (by omega) (by omega)
  obtain ⟨v', hM⟩ := hM w (submodule_matrix_abs_eq_lem C artinGaloisDef_132 (fun σ u m => matrix_linear_le_lem_378 σ _ u U N₀ v m matrix_det_le_of_cont_lem hpr) hw)
  replace hM1 : M ≤ 2 ^ b := hM1.trans (Nat.pow_le_pow_right two_pos
    ((Nat.pow_le_pow_left (show P + Y ≤ artinGaloisDef_670 n c2 X + Y by omega) c₁).trans (by omega)))
  obtain ⟨B, hBc, sat, hB⟩ := hB v'
  obtain ⟨hx, fd, hN⟩ := hH L I T ξ _ X Z matrix_linear_ne_zero_of_mvpoly_poly_lem_16 N m₀ l Y Λ G hd'.mod PolynomialRingsNs1210 ok
  have hF := hc _ (hN.trans ((Nat.mul_le_mul (Nat.le_add_right X b) (Nat.pow_le_pow_left (show Y ≤ X + b by omega) 2)).trans_eq
    (pow_succ' _ 2).symm))
  have MatrixLinearNs996 : 0 < Module.finrank (CoreArithmeticNs98 T) (G.K T ξ) := Module.finrank_pos
  have CoreArithmeticNs2152 : 0 < (X + b) ^ (matrix_linear_eq_lem_12938 + 1) := pow_pos (by omega) _
  have CoreArithmeticNs1616 : X + b ≤ (X + b) ^ (matrix_linear_eq_lem_12938 + 1) := Nat.le_self_pow (by omega) _
  have CoreArithmeticNs3740 : (X + Y) ^ matrix_linear_eq_lem_12938 ≤ (X + b) ^ (matrix_linear_eq_lem_12938 + 1) :=
    (Nat.pow_le_pow_left (by omega) _).trans (Nat.pow_le_pow_right (by omega) (Nat.le_succ _))
  have un : ∀ (E : IntermediateField (CoreArithmeticNs98 T) L) (j : ℕ) a, (N : L) ^ j * a ∈ E ↔ a ∈ E := fun E j a => ⟨fun h => by
    have := mul_mem (inv_mem (pow_mem (natCast_mem E N) j)) h
    rwa [inv_mul_cancel_left₀ (pow_ne_zero j (Nat.cast_ne_zero.2 hd'.mod.pos.ne'))] at this, mul_mem (pow_mem (natCast_mem E N) j)⟩
  have artin_galois_le_lem_2234 := IntermediateField.subset_adjoin (CoreArithmeticNs98 T) (E := L)
  obtain ⟨ψ, polynomial_rings_eq_lem_1186, hψ, h_step_hyp_15252⟩ := h_log_hyp_334 L T hd'.mod.basis (Fin m ⊕ Bool × Λ.A)
    (Sum.elim (fun i => N ^ 1 * ξ i) fun p => N ^ Y * G.U p.1 p.2) ((X + b) ^ (matrix_linear_eq_lem_12938 + 1)) (X ^ c2) _ _ _ J O (G.K T ξ) B
    (le_antisymm (IntermediateField.adjoin_le_iff.2 (by
        rintro _ ((⟨i, rfl⟩ | ⟨a, rfl⟩) | ⟨a, rfl⟩)
        exacts [(un _ 1 _).1 (artin_galois_le_lem_2234 _ ⟨.inl i, rfl⟩), (un _ Y _).1 (artin_galois_le_lem_2234 _ ⟨.inr (false, a), rfl⟩), (un _ Y _).1 (artin_galois_le_lem_2234 _ ⟨.inr (true, a), rfl⟩)]))
      (IntermediateField.adjoin_le_iff.2 (by
        rintro _ ⟨i | ⟨_ | _, a⟩, rfl⟩
        exacts [(un _ 1 _).2 (artin_galois_le_lem_2234 _ (.inl (.inl ⟨i, rfl⟩))), (un _ Y _).2 (artin_galois_le_lem_2234 _ (.inl (.inr ⟨a, rfl⟩))), (un _ Y _).2 (artin_galois_le_lem_2234 _ (.inr ⟨a, rfl⟩))])))
    rfl (le_trans (by
      have := Nat.mul_le_mul_left m₀ Λ.card.1
      simp only [Fintype.card_sum, Fintype.card_prod, Fintype.card_fin, Fintype.card_bool]; omega) Nat.lt_two_pow_self.le)
    (by
      rintro (i | p)
      · rw [Sum.elim_inl, pow_one]
        exact (hd'.mod.hs i).mono (by omega) (pow_le_pow_right₀ one_le_two (by omega))
      · exact (hx p.1 p.2).mono CoreArithmeticNs3740 (pow_le_pow_right₀ one_le_two CoreArithmeticNs3740)) matrix_eq_zero_lem_168 h_disjoint_hyp_26 sep matrix_linear_eventually_lem_124 sat (artin_galois_lt_lem_474 MatrixLinearNs996 CoreArithmeticNs2152 hBc)
  clear hc CoreArithmeticNs1616 CoreArithmeticNs3740
  have IsPolyCoeffNatDegLePred6 : deg_ne_lem T (ψ : L) ≤ Module.finrank (CoreArithmeticNs98 T) (G.K T ξ) := convex_measure_le_lem_1108 _ ψ
  generalize Module.finrank (CoreArithmeticNs98 T) (G.K T ξ) = N₁ at hF MatrixLinearNs996 hψ h_step_hyp_15252 IsPolyCoeffNatDegLePred6
  generalize (X + b) ^ (matrix_linear_eq_lem_12938 + 1) = W at hF CoreArithmeticNs2152 hψ h_step_hyp_15252
  have coreArithmeticDef_430 : (n + 1) * (N₁ * W) + 2 * N₁ * W = (n + 3) * (N₁ * W) := by ring
  have core_arithmetic_le_lem_5014 : N₁ * W * artinGaloisDef_1580 n X = X * ((n + 3) * (N₁ * W)) * X := by unfold artinGaloisDef_1580; ring
  rw [coreArithmeticDef_430] at hψ
  change CoreArithmeticNs1650 T (ψ : L) _ (2 ^ artinGaloisDef_1418 n combinatoricsGraphDef_290 X W N₁) at hψ
  rw [core_arithmetic_le_lem_5014] at h_step_hyp_15252
  unfold IsArtinGaloisExistsPred252 at hF
  have CoreArithmeticNs646 : 0 < (n + 3) * (N₁ * W) := by positivity
  generalize (n + 3) * (N₁ * W) = D at hF hψ h_step_hyp_15252 CoreArithmeticNs646
  generalize artinGaloisDef_1418 n combinatoricsGraphDef_290 X W N₁ = E at hF hψ
  have x0 : val matrix_linear_ne_zero_of_mvpoly_poly_lem_16 (ψ : L) ≠ 0 := fun e => polynomial_rings_eq_lem_1186 (Subtype.ext
    (hST _ L T hd'.mod.basis ℂ matrix_linear_ne_zero_of_mvpoly_poly_lem_16 ψ D E N₁ Z hd'.mod.indep hψ IsPolyCoeffNatDegLePred6 (by omega) (by omega) e))
  have WittSubspaceNs1172 : (1 : ℝ) ≤ 2 ^ E := one_le_pow₀ one_le_two
  obtain ⟨v1, v2, v3⟩ := h_step_hyp_4426 m _ L _ X Z T ξ matrix_linear_ne_zero_of_mvpoly_poly_lem_16 N ψ D _ hd'.mod WittSubspaceNs1172 hψ
  obtain ⟨Q, -, hT⟩ := hd'.div
  have h_lt_hyp_310 : 0 < X * D := Nat.mul_pos (by omega) CoreArithmeticNs646
  have p0 : 0 < N * M := Nat.mul_pos hd'.mod.pos M0
  refine combinatorics_graph_le_lem_994 (artin_galois_prop_of_prime_val_lem_2 hW ((hW k).2.1 _ p0) (h_step_hyp_20466 k (Fin m) y (y I.z) (val matrix_linear_ne_zero_of_mvpoly_poly_lem_16 ψ) (X * D) (X * D * X)
    (2 ^ E * 2 ^ (X * D)) x0 (v1 fun i => (Algebra.IsAlgebraic.isAlgebraic (R := ℚ) (y i)).algebraMap (A := ℂ))
    (one_le_mul_of_one_le_of_one_le WittSubspaceNs1172 (one_le_pow₀ one_le_two)) (Nat.mul_pos h_lt_hyp_310 (by omega)) v2 v3) ?_)
    (fun _ h => h) ?_
  · intro h_step_hyp_54108 hp q hn
    obtain ⟨wittSubspaceDef_1018, wz⟩ := hQ.1 h_step_hyp_54108 q
    have u : ∀ O' : ValuationSubring ℂ, O'.comap (algebraMap k ℂ) = h_step_hyp_54108.comap (algebraMap k ℂ) →
        ∀ a : ℕ, a ∣ N * M → O'.valuation (a : ℂ) = 1 := by
      rintro O' e a ⟨b, hb⟩
      refine ((O'.valuation_le_one_iff _).2 (natCast_mem O' a)).eq_or_lt.resolve_right fun lt => hn ?_
      have : O'.valuation (algebraMap k ℂ (N * M : ℕ)) < 1 := by
        rw [map_natCast, hb, Nat.cast_mul, map_mul]
        exact lt_of_le_of_lt (mul_le_of_le_one_right' ((O'.valuation_le_one_iff _).2 (natCast_mem O' b))) lt
      rwa [← val_iff_lem_312, e, val_iff_lem_312, map_natCast] at this
    refine ⟨wz, fun O' e => ?_⟩
    have h_step_hyp_40882 : ∀ i, (y i : ℂ) ∈ O' := fun i => (show y i ∈ O'.comap (algebraMap k ℂ) from e ▸ wittSubspaceDef_1018 i)
    have finrank_log_ne_zero_of_inf_place_lem := u O' e N (Dvd.intro _ rfl)
    obtain ⟨F, _, le, hE⟩ := artin_galois_lt_lem_884 val_lt_lem_128 hd'.mod ok hto finrank_log_ne_zero_of_inf_place_lem (fun f a => rel f (a.mono complexAnalyticDef_64 (pow_le_pow_right₀ one_le_two complexAnalyticDef_64))) _
      (hM h_step_hyp_54108 O' q hp (u h_step_hyp_54108 rfl M (Dvd.intro_left _ rfl)) e)
    refine h_step_hyp_12670 m n L _ X Z T ξ matrix_linear_ne_zero_of_mvpoly_poly_lem_16 N I.z Q F O O' ψ _ hd'.mod hT (le (artin_galois_le_lem_2234 _ (.inl (.inl ⟨_, rfl⟩)))) (le ψ.2) hψ.1 matrix_linear_eventually_lem_124 finrank_log_ne_zero_of_inf_place_lem h_step_hyp_40882
      fun σ h1 h2 => h_step_hyp_15252 _ (hB σ h1 (hE _ (fun i => ?_) h2 fun ht => hex ht σ h1))
    simpa [mvpolyPolyDef_146] using (polynomial_rings_prop_lem_1022 matrix_linear_eventually_lem_124 σ (MvPolynomial.X i)).1
  have sqrtNormIntegralDef : Real.log 2 ≤ 1 := by have := Real.log_two_lt_d9; linarith
  have diff_on_diff_exists_lem_8 : Real.log (2 ^ E * 2 ^ (X * D)) ≤ (E + X * D : ℕ) := by
    rw [← pow_add, Real.log_pow]
    exact mul_le_of_le_one_right (Nat.cast_nonneg _) sqrtNormIntegralDef
  have a1 : (1 : ℝ) ≤ (X * D : ℕ) := Nat.one_le_cast.2 h_lt_hyp_310
  have a2 : (1 : ℝ) ≤ X := Nat.one_le_cast.2 (by omega)
  have s1 := artin_galois_le_lem_3794 (s := (Real.log (2 ^ E * 2 ^ (X * D)) + (X * D : ℕ) * ht y) / (X * D * X : ℕ)) (h := ht y)
    (b := (E + X * D : ℕ)) a1 a2 (Nat.cast_nonneg _) (by
      rw [Nat.cast_mul (X * D) X, mul_div_cancel₀ _ (by positivity)]; linarith)
  have witt_subspace_eq_lem_2272 := log_le_lem_1356 (a := X + b) p0 (by rw [pow_add]; exact Nat.mul_le_mul hd'.mod.le hM1)
  have witt_subspace_eq_lem_3180 : ((E + X * D : ℕ) : ℝ) + (X + b : ℕ) ≤ (X : ℝ) ^ c := by
    have := Nat.le_mul_of_pos_left (E + X * D) (show 0 < X by omega)
    have : E + X * D + (X + b) ≤ X ^ c := by omega
    exact_mod_cast this
  linarith
theorem artin_galois_eq_lem_6644 (h2 : IsMvpolyPolyAbsExistsPred50) (h_log_hyp_334 : IsMvpolyPolyFinrankExistsPred52) (hST : PolynomialRingsStruct424) (h_step_hyp_28308 : MatrixLinearNs2372.ComplexAnalyticNs108.IsMvpolyPolyExistsPred238) (h_step_hyp_12670 : MatrixLinearNs2372.ComplexAnalyticNs108.IsValExistsPred78) (h_step_hyp_4426 : MatrixLinearNs2372.ComplexAnalyticNs108.IsFinrankLogAbsExistsPred) (val_lt_lem_128 : ArtinGaloisStruct128) (artin_galois_eq_lem_6502 : IsPolynomialRingsExistsPred170)
    (aut : MatrixLinearNs2372.F.IsArtinGaloisExistsPred448) (core_arithmetic_le_lem_6338 : F.MatrixLinearNs992) (hW : CoreArithmeticNs3752) (h_step_hyp_20466 : IsValNormNeZeroPred) (artinGaloisDef_132 : IsWittSubspaceEqPred1356) (h_step_hyp_53104 : MixedShimuraBounds.R.IsMvpolyPolyTotDegExistsPred44) : MixedShimuraBounds.R.IsFinrankPrimeValExistsPred6 := by
  intro D K ζ submoduleAbsDef_18 m₀ m c₁ submoduleDef_248 matrix_linear_le_lem_378 matrix_linear_eq_lem_4104 mvpoly_poly_eq_lem_1986 polynomial_rings_eq_lem_4406 matrix_linear_le_lem_2338
  have abs_lt_lem_418 := submoduleDef_248.mvpoly_poly_tot_deg_le_lem_236.matrix_linear_mem_of_mvpoly_poly_lem_134
  choose! cn hC core_arithmetic_mem_lem_832 using fun n (h : n < m) => artin_galois_le_lem_46 K abs_lt_lem_418 h_log_hyp_334 hST h_step_hyp_12670 h_step_hyp_4426 hW h_step_hyp_20466 val_lt_lem_128 artin_galois_eq_lem_6502 aut artinGaloisDef_132 matrix_linear_le_lem_378 submoduleDef_248.hasDerivDef_8 m₀ m c₁ n matrix_linear_eq_lem_4104 mvpoly_poly_eq_lem_1986 polynomial_rings_eq_lem_4406 (h.le.trans mvpoly_poly_eq_lem_1986)
    (h_step_hyp_53104 D K ζ submoduleAbsDef_18 m n submoduleDef_248 mvpoly_poly_eq_lem_1986 (h.le.trans mvpoly_poly_eq_lem_1986)) matrix_linear_le_lem_2338
  obtain ⟨c1, witt_subspace_eq_lem_336, hR⟩ := combinatorics_graph_eq_lem_6300 K abs_lt_lem_418 h_step_hyp_28308 m mvpoly_poly_eq_lem_1986 (le_self_add.trans submoduleDef_248.submoduleDef_248.2.1)
  obtain ⟨C, q, val_fld_5610, hC⟩ : ∃ C ≤ PureShimuraBounds.A 261 submoduleAbsDef_18, c1 ≤ C ∧ ∀ n < m, cn n ≤ C := ⟨_, le_rfl, PureShimuraBounds.ArtinGaloisNs2270.up witt_subspace_eq_lem_336, hC⟩
  obtain ⟨C', q', h2⟩ := PureShimuraBounds.ArtinGaloisNs2270.IsMatrixLinearLePred (i := 266) (PureShimuraBounds.H.abelianHeightsDef_230 (h2 m C _ (PureShimuraBounds.ArtinGaloisNs2270.matrix_linear_mem_of_mvpoly_poly_lem_134 abs_lt_lem_418) (PureShimuraBounds.ArtinGaloisNs2270.IsIdealAbsExistsPred mvpoly_poly_eq_lem_1986) q))
  refine ⟨C' * (C + 1), by repeat' first | exact PureShimuraBounds.ArtinGaloisNs2270.IsIdealAbsExistsPred ‹_› | exact PureShimuraBounds.ArtinGaloisNs2270.up ‹_› | exact PureShimuraBounds.ArtinGaloisNs2270.IsAbelianHeightsLePred24 abs_lt_lem_418 (by decide) | with_reducible first | apply PureShimuraBounds.ArtinGaloisNs2270.ad abs_lt_lem_418 | apply PureShimuraBounds.ArtinGaloisNs2270.core_arithmetic_le_lem_90 abs_lt_lem_418 | apply PureShimuraBounds.ArtinGaloisNs2270.tensorPower abs_lt_lem_418 | apply PureShimuraBounds.ArtinGaloisNs2270.linear_recurrence_eq_zero_of_submodule_matrix_lem_4 abs_lt_lem_418,
    fun I x k _ y P 𝒬 hat his hz BinaryPolynomial hQ => ?_⟩
  obtain ⟨U, N, v, matrix_det_le_of_cont_lem, hpr⟩ := artin_galois_exists_lem_122 core_arithmetic_le_lem_6338 (hat.2 false).1
  have h0 := log_height_le_lem_88 y
  have P0 : (0 : ℝ) < P := Nat.cast_pos.2 (by omega)
  rcases h2 ℂ (fun i => y i) I.z P (fun e => hz (Subtype.ext e)) BinaryPolynomial with ⟨G, Q, MatrixLinearNs1222, hG, e⟩ |
    ⟨n, X, L, _, _, _, T, ξ, ev, N', nm, complexAnalyticDef_64, MatrixLinearNs2232, mod, log_height_le_lem_26⟩
  · right
    have CoreArithmeticNs3954 : 0 < G.natAbs := Int.natAbs_pos.2 MatrixLinearNs1222
    refine combinatorics_graph_le_lem_994 ((hW k).2.1 _ CoreArithmeticNs3954) (fun O q => ?_) ?_
    · obtain ⟨wittSubspaceDef_1018, wz⟩ := hQ.1 O q
      have a2 : O.valuation (G : ℂ) < 1 := by
        rw [e, map_mul]
        exact lt_of_le_of_lt (mul_le_of_le_one_right' ((O.valuation_le_one_iff _).2 (artin_galois_mem_of_mvpoly_poly_lem_90 O wittSubspaceDef_1018 Q))) wz
      rcases Int.natAbs_eq G with h | h <;> rw [h] at a2 <;>
        simpa only [Int.cast_neg, Int.cast_natCast, Valuation.map_neg] using a2
    have s2 := log_le_lem_1356 (a := P ^ C') CoreArithmeticNs3954 (by rw [Int.abs_eq_natAbs] at hG; exact_mod_cast hG)
    have witt_subspace_eq_lem_2272 : ((P ^ C' : ℕ) : ℝ) ≤ (P : ℝ) ^ (C' * (C + 1)) := by
      exact_mod_cast Nat.pow_le_pow_right (by omega) (Nat.le_mul_of_pos_right _ (by omega))
    have := div_nonneg h0 P0.le
    linarith
  have PolynomialRingsNs1210 : 2 ≤ X := BinaryPolynomial.trans complexAnalyticDef_64
  have up : ∀ a ≤ C, X ^ a ≤ X ^ C := fun a ha => Nat.pow_le_pow_right (by omega) ha
  have top : (X : ℝ) ^ cn n ≤ (P : ℝ) ^ (C' * (C + 1)) := by
    have : X ^ cn n ≤ P ^ (C' * (C + 1)) := by
      rw [pow_mul]
      exact (Nat.pow_le_pow_right (by omega) ((hC n nm).trans (Nat.le_succ C))).trans (Nat.pow_le_pow_left MatrixLinearNs2232 _)
    exact_mod_cast this
  obtain ⟨r1, r2⟩ := hR _ L _ X _ T ξ ev N' I mod PolynomialRingsNs1210 (up _ val_fld_5610)
  rcases core_arithmetic_mem_lem_832 n nm L I x k y P X (X ^ C) T ξ ev N' U N v 𝒬 ⟨PolynomialRingsNs1210, mod, log_height_le_lem_26, hat, r2 (polynomial_rings_eq_lem_5760 (algebraMap k ℂ) his complexAnalyticDef_64)⟩
    (up _ (hC n nm)) matrix_det_le_of_cont_lem hpr complexAnalyticDef_64 r1 hQ with h | h
  · exact .inl (polynomial_rings_eq_lem_1980 h top)
  · exact .inr (combinatorics_graph_le_lem_994 h (fun _ h => h) (add_le_add (div_le_div_of_nonneg_left h0 P0 (Nat.cast_le.2 complexAnalyticDef_64)) top))
theorem artin_galois_eq_lem_8760 (hW : CoreArithmeticNs3752) (cls : MixedShimuraBounds.R.IsFinrankPrimeValExistsPred6) (s1 : MixedShimuraBounds.R.IsCoreArithmeticExistsPred242 true) (s2 : MixedShimuraBounds.R.IsCoreArithmeticExistsPred242 false) : MixedShimuraBounds.R.IsCoreArithmeticExistsPred168 := by
  intro S D ζ submoduleAbsDef_18 m₀ submoduleDef_248 matrix_linear_le_lem_378 matrix_linear_eq_lem_4104 matrix_linear_le_lem_2338
  have abs_lt_lem_418 := submoduleDef_248.mvpoly_poly_tot_deg_le_lem_236.matrix_linear_mem_of_mvpoly_poly_lem_134
  choose m c injDef_100 qc sp using fun t => (show MixedShimuraBounds.R.IsCoreArithmeticExistsPred242 t by cases t; exacts [s2, s1]) D _ ζ submoduleDef_248.hasDerivDef_8 m₀ submoduleAbsDef_18 submoduleDef_248.submoduleDef_248 matrix_linear_eq_lem_4104
  choose e polynomial_rings_eq_lem_5644 he using fun t => PureShimuraBounds.ArtinGaloisNs2270.IsMatrixLinearLePred (i := 329) (cls D _ ζ _ m₀ (m t) (c t) (submoduleDef_248.up (PureShimuraBounds.ArtinGaloisNs2270.IsIdealAbsExistsPred le_rfl)) matrix_linear_le_lem_378 (PureShimuraBounds.ArtinGaloisNs2270.IsIdealAbsExistsPred matrix_linear_eq_lem_4104) (injDef_100 t) (qc t) (PureShimuraBounds.ArtinGaloisNs2270.convexMeasureDef_642 matrix_linear_le_lem_2338))
  choose d core_arithmetic_eq_lem_23704 hd using fun t => CoreArithmeticNs1418.ArtinGaloisNs394.ex <| ((CoreArithmeticNs1418.ArtinGaloisNs394.polynomial_rings_eq_lem_6.pow (c t)).add (CoreArithmeticNs1418.ArtinGaloisNs394.const 1)).add
    (((CoreArithmeticNs1418.ArtinGaloisNs394.polynomial_rings_eq_lem_6.pow (c t)).pow 2).mul ((((CoreArithmeticNs1418.ArtinGaloisNs394.polynomial_rings_eq_lem_6.pow (c t)).pow 3).mul CoreArithmeticNs1418.ArtinGaloisNs394.polynomial_rings_eq_lem_6).pow (e t)))
  replace core_arithmetic_eq_lem_23704 : ∀ t, d t ≤ PureShimuraBounds.A 340 submoduleAbsDef_18 := fun t => by
    rw [core_arithmetic_eq_lem_23704]
    have := qc t
    have := polynomial_rings_eq_lem_5644 t
    exact by repeat' first | exact PureShimuraBounds.ArtinGaloisNs2270.IsIdealAbsExistsPred ‹_› | exact PureShimuraBounds.ArtinGaloisNs2270.up ‹_› | exact PureShimuraBounds.ArtinGaloisNs2270.IsAbelianHeightsLePred24 abs_lt_lem_418 (by decide) | with_reducible first | apply PureShimuraBounds.ArtinGaloisNs2270.ad abs_lt_lem_418 | apply PureShimuraBounds.ArtinGaloisNs2270.core_arithmetic_le_lem_90 abs_lt_lem_418 | apply PureShimuraBounds.ArtinGaloisNs2270.tensorPower abs_lt_lem_418 | apply max_le
  refine ⟨4 * (d false + d true) + 1, by
    have := core_arithmetic_eq_lem_23704 true
    have := core_arithmetic_eq_lem_23704 false
    exact by repeat' first | exact PureShimuraBounds.ArtinGaloisNs2270.IsIdealAbsExistsPred ‹_› | exact PureShimuraBounds.ArtinGaloisNs2270.up ‹_› | exact PureShimuraBounds.ArtinGaloisNs2270.IsAbelianHeightsLePred24 abs_lt_lem_418 (by decide) | with_reducible first | apply PureShimuraBounds.ArtinGaloisNs2270.ad abs_lt_lem_418 | apply PureShimuraBounds.ArtinGaloisNs2270.core_arithmetic_le_lem_90 abs_lt_lem_418 | apply PureShimuraBounds.ArtinGaloisNs2270.tensorPower abs_lt_lem_418 | apply PureShimuraBounds.ArtinGaloisNs2270.linear_recurrence_eq_zero_of_submodule_matrix_lem_4 abs_lt_lem_418,
    fun A hA y y' k _ ξ pt hy' => or_iff_not_imp_left.2 fun deriv_norm_integral_le_lem => ?_⟩
  have val_fld_3528 := log_height_le_lem_88 ξ
  obtain ⟨P, p1, p2⟩ : ∃ P : ℕ, 4 * A ≤ P ∧ (P : ℝ) ≤ A ^ 4 := ⟨⌈4 * A⌉₊, Nat.le_ceil _, by
    have := Nat.ceil_lt_add_one (show 0 ≤ 4 * A by linarith)
    have := pow_le_pow_left₀ zero_le_two hA 3
    nlinarith⟩
  have BinaryPolynomial : 2 ≤ P := by exact_mod_cast (show (2 : ℝ) ≤ P by linarith)
  have P0 : (0 : ℝ) < P := by linarith
  have top : ∀ t, (P : ℝ) ^ d t ≤ A ^ (4 * (d false + d true)) := fun t => (pow_le_pow_left₀ P0.le p2 _).trans (by
    rw [← pow_mul]; exact pow_le_pow_right₀ (by linarith) (by cases t <;> omega))
  have t0 := pow_nonneg (show 0 ≤ A by linarith) (4 * (d false + d true))
  have key : ∀ t : Bool, ConvexMeasureNs1494 k (fun O => (ArtinGaloisNs2700 (S.C D) y O ↔ ¬ t) ∧ (t → IsAbelianHeightsExistsPred94 (IsMvpolyPolyCoeffNeZeroPred ((S.C D).θ 3 y)) (IsMvpolyPolyCoeffNeZeroPred ((S.C D).θ 3 y')) O ∧
      y' ∉ abelian_heights_le_lem_94 (D.core_arithmetic_eq_of_matrix_lem_476 3) {y})) (2 * (ht ξ / P) + A ^ (4 * (d false + d true))) := fun t => by
    obtain ⟨ℱ, f1, f2, linear_recurrence_eq_lem_228⟩ := sp t y y' k ξ P pt hy' BinaryPolynomial
    have hd := hd t P BinaryPolynomial
    have CoreArithmeticNs1878 : 1 ≤ P ^ c t := Nat.one_le_pow _ _ (by omega)
    rw [← Nat.cast_pow] at f2 linear_recurrence_eq_lem_228
    beta_reduce at hd
    generalize P ^ c t = Q at f1 f2 linear_recurrence_eq_lem_228 hd CoreArithmeticNs1878
    have u1 : P ≤ Q ^ 3 * P := Nat.le_mul_of_pos_left P (pow_pos CoreArithmeticNs1878 3)
    have core_arithmetic_eq_lem_20322 : Q ≤ Q ^ 3 * P := (Nat.le_self_pow (by omega) Q).trans (Nat.le_mul_of_pos_right _ (by omega))
    have hd' : (Q : ℝ) + 1 + Q ^ 2 * ((Q ^ 3 * P : ℕ) : ℝ) ^ e t ≤ P ^ d t := by exact_mod_cast hd
    have IsValProdExistsPred : (1 : ℝ) ≤ Q := Nat.one_le_cast.2 CoreArithmeticNs1878
    have CoreArithmeticNs3668 : (1 : ℝ) ≤ Q ^ 2 := one_le_pow₀ IsValProdExistsPred
    have polynomial_rings_lt_lem_158 : (0 : ℝ) ≤ ((Q ^ 3 * P : ℕ) : ℝ) ^ e t := by positivity
    have o := (hW k).1 CoreArithmeticNs226 ℱ (fun q => q) (fun _ => Q * (Q * (ht ξ + 1) / (Q ^ 3 * P : ℕ) + ((Q ^ 3 * P : ℕ) : ℝ) ^ e t))
      (fun O => ∃ q ∈ ℱ, q O) (fun q hq => by
        obtain ⟨I, x, k', _, η, le, rfl, mvpoly_poly_eq_lem_1986, polynomial_rings_eq_lem_4406, polynomial_rings_eq_lem_3516, polynomial_rings_exists_lem_690, core_arithmetic_le_lem_4402⟩ := linear_recurrence_eq_lem_228 q hq
        refine ((hW k).2.2.2 k' q _ Q le).2 polynomial_rings_eq_lem_3516 (combinatorics_graph_le_lem_994 ((he t I x k' η _ q mvpoly_poly_eq_lem_1986 (core_arithmetic_le_lem_4402 _ core_arithmetic_eq_lem_20322).1 polynomial_rings_eq_lem_4406 (BinaryPolynomial.trans u1)
          (core_arithmetic_le_lem_4402 _ core_arithmetic_eq_lem_20322).2).resolve_left fun h => deriv_norm_integral_le_lem (polynomial_rings_eq_lem_1980 h ?_)) (fun _ h => h) (by gcongr))
        rw [pow_succ A]; nlinarith [top t, mul_le_mul_of_nonneg_right CoreArithmeticNs3668 polynomial_rings_lt_lem_158]) fun _ _ h => h
    refine combinatorics_graph_le_lem_994 (artin_galois_prop_of_prime_val_lem_2 hW o f2 fun O _ a b => ⟨a.1, a.2, fun q hq h => b ⟨q, hq, h⟩⟩) (fun _ h => h) ?_
    rw [Finset.sum_const, nsmul_eq_mul]
    have e0 := mul_le_mul_of_nonneg_right (Nat.cast_le (α := ℝ).2 f1)
      (show 0 ≤ (Q : ℝ) * (Q * (ht ξ + 1) / (Q ^ 3 * P : ℕ) + ((Q ^ 3 * P : ℕ) : ℝ) ^ e t) by positivity)
    have e1 : (Q : ℝ) * (Q * (Q * (ht ξ + 1) / (Q ^ 3 * P : ℕ) + ((Q ^ 3 * P : ℕ) : ℝ) ^ e t)) =
        ht ξ / P + 1 / P + Q ^ 2 * ((Q ^ 3 * P : ℕ) : ℝ) ^ e t := by
      generalize ((Q ^ 3 * P : ℕ) : ℝ) ^ e t = w
      push_cast; field_simp
    have e2 : (1 : ℝ) / P ≤ 1 := (div_le_one P0).2 (by linarith)
    linarith [top t]
  have matrix_linear_eq_lem_9940 : 4 * (ht ξ / P) ≤ ht ξ / A := by
    rw [← mul_div_assoc, div_le_div_iff₀ P0 (by linarith)]; nlinarith
  refine combinatorics_graph_le_lem_994 (artin_galois_prop_of_prime_val_lem_2 hW (key false) (key true) fun O _ a b => ?_) (fun _ h => h) (by rw [pow_succ A]; nlinarith)
  have nb : ¬ ArtinGaloisNs2700 (S.C D) y O := fun h => b ⟨by simpa using h, by simp⟩
  exact ⟨by simpa using nb, fun _ => Or.resolve_left a nb⟩
end MixedShimura.R.C
