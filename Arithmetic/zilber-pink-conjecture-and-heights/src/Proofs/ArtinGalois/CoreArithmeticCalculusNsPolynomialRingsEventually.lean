import Proofs.ArtinGalois.CoreArithmeticCalculusNsExistsPred80
import Proofs.ArtinGalois.CoreArithmeticCalculusNsLow
import Proofs.CoreArithmetic.MixedShimuraCoreArithmeticStruct268

set_option autoImplicit false
noncomputable section
namespace MixedShimura.CoreArithmeticCalculusNs
open Matrix Module PureShimura PureShimura.L PureShimura.PolynomialRingsNs280 PureShimura.MatrixLinearNs806
open OptimalSubvarieties.MatrixLinearNs1842 (AlgClosureLoc10 IsMvpolyPolyCoeffNeZeroPred ht discrFinrankLogDef_6 ConvexMeasureNs1494 IsAbelianHeightsExistsPred94 CoreArithmeticNs3752 CardStruct)
open ArtinGaloisNs1886 (matrix_linear_le_lem_944 matrix_linear_le_lem_414)

open IntermediateField in
theorem polynomial_rings_eventually_lem_36 : IsValExistsPred80 := fun ζ hζ => by
  have := adjoin.finiteDimensional hζ.isIntegral
  have : NumberField ℚ⟮ζ⟯ := NumberField.of_module_finite ℚ _
  obtain ⟨N, MatrixLinearNs996, h⟩ := OptimalSubvarieties.MatrixLinearNs1842.ArtinGaloisNs88.polynomial_rings_eventually_lem_36 ℚ⟮ζ⟯
  exact ⟨N, MatrixLinearNs996, fun O σ a => (((O.valuation_le_one_iff _).2 (natCast_mem O N)).lt_or_eq).imp_right fun e =>
    h O σ e a _ (mem_adjoin_simple_self _ _)⟩

theorem artin_galois_eq_lem_4798 (wt : CoreArithmeticNs3752) (h0 : CardStruct) (f1 : MatrixLinearNs790.PolynomialRingsNs1186) (lv : F.CanonicalHeights) (core_arithmetic_le_lem_6338 : F.MatrixLinearNs992) (val_fld_3346 : F.PolynomialRingsNs1912) (complex_analytic_eq_lem_634 : F.PolynomialRingsNs2336) (prod_mem_of_submodule_lem_12 : IsMvpolyPolyExistsPred266) : IsArtinGaloisEqPred2168 := by
  intro re artin_galois_le_lem_820 val_lt_lem_128 m0 hK pt t1 t2 matrix_linear_le_lem_2088 matrix_linear_lt_lem_352 _ _ mkPlacedTensor matrixDetMatrixDef_20 S sum_mem_of_ideal_lem_10 sz D
  obtain ⟨κ, R, hR, suppCoeffSumDef_2⟩ := core_arithmetic_eq_lem_13896 re artin_galois_le_lem_820 m0 pt t1 t2 matrix_linear_le_lem_2088 (S.C D)
  obtain ⟨c₁, sum_mem_of_ideal_lem_10⟩ := sum_mem_of_ideal_lem_10 D
  obtain ⟨W, la⟩ := matrix_linear_prop_of_mvpoly_poly_lem_14 wt h0 f1 polynomial_rings_eventually_lem_36 val_lt_lem_128 m0 hK mkPlacedTensor matrixDetMatrixDef_20 sz D
  have key : ∀ j a : ℕ, ∃ c : ℕ, ∀ A : ℝ, 2 ≤ A → ∀ y ∈ R, ∀ y' (k₀ k : AlgClosureLoc10) [NumberField k₀] [NumberField k],
      (S.C D).ArtinGaloisNs846 k₀ y → k₀ ≤ k → (S.C D).ArtinGaloisNs846 k y' → ∀ b (N : ℕ), D.CoreArithmeticNs236 b y → b ≤ D.submoduleDef_14 y → D.SchemesCurvesNs30 b N → (N : ℝ) ≤ A ^ a →
      finrank ℚ (IsPolynomialRingsEqPred490 D.n ℚ) < finrank ℚ b + j → CoreArithmeticNs1070 D (A ^ c) y y' ∨
        ConvexMeasureNs1494 k (IsAbelianHeightsExistsPred94 (IsMvpolyPolyCoeffNeZeroPred ((S.C D).θ 3 y)) (IsMvpolyPolyCoeffNeZeroPred ((S.C D).θ 3 y'))) (discrFinrankLogDef_6 k₀ / A + (A + finrank ℚ k) ^ c) := by
    intro j
    induction j with
    | zero => exact fun _ => ⟨0, fun _ _ _ _ _ _ _ _ _ _ _ _ b _ _ _ _ _ h => absurd h (not_lt.2 (Submodule.finrank_le b))⟩
    | succ j ih =>
      intro a
      obtain ⟨q, hq⟩ : ∃ q, q = (a + 1 + 1) * κ + 0 + 1 := ⟨_, rfl⟩
      obtain ⟨e, he⟩ : ∃ e, e = W + q * 3 + 1 := ⟨_, rfl⟩
      obtain ⟨c, ih⟩ := ih (a + e * c₁)
      refine ⟨c + a + (W + q * 3 + (2 + e * c₁ + 1)), fun A A2 y hy y' k₀ k _ _ i₀ IsCoreArithmeticLePred110 i' b N tb lb cont_sum_eq_lem_2 hN hj => ?_⟩
      obtain ⟨x, w, t, p, Q, IsZmodLePred10, hQ⟩ := suppCoeffSumDef_2 y hy b N tb cont_sum_eq_lem_2
      have d0 : (0 : ℝ) ≤ finrank ℚ k := Nat.cast_nonneg _
      have A1 : 1 ≤ A := by linarith
      have p2 : 2 ≤ A + finrank ℚ k := by linarith
      by_cases matrix_linear_le_lem_2338 : H.ConvexMeasurePermNs D x ((A ^ e) ^ c₁)
      · obtain ⟨U, N', ne, h_mem_hyp_1832, h_eq_hyp_106, matrix_linear_eq_lem_1834, hN'⟩ := matrix_linear_le_lem_2338
        obtain ⟨s1, s2, witt_subspace_eq_lem_2272, witt_subspace_eq_lem_3180⟩ := matrix_linear_eq_lem_192 core_arithmetic_le_lem_6338 val_fld_3346 prod_mem_of_submodule_lem_12 tb lb w p h_mem_hyp_1832 h_eq_hyp_106 ne cont_sum_eq_lem_2 matrix_linear_eq_lem_1834
        refine (ih A A2 y hy y' k₀ k i₀ IsCoreArithmeticLePred110 i' _ _ s1 s2 witt_subspace_eq_lem_3180 ?_ (by have := Submodule.finrank_lt_finrank_of_lt witt_subspace_eq_lem_2272; omega)).imp
          (fun ⟨V, M, a1, a2, a3, polynomial_rings_le_lem_1128, polynomial_rings_le_lem_1056⟩ => ⟨V, M, a1, a2, a3, polynomial_rings_le_lem_1128.trans (pow_le_pow_right₀ A1 (by omega)), polynomial_rings_le_lem_1056⟩)
          fun h => combinatorics_graph_le_lem_994 h (fun _ => id) (add_le_add le_rfl (pow_le_pow_right₀ (by linarith) (by omega)))
        rw [Nat.cast_mul, pow_add, pow_mul]
        exact mul_le_mul hN hN' (Nat.cast_nonneg _) (by positivity)
      have h_step_hyp_23128 : ∀ z : ℝ, 2 ≤ z → (W : ℝ) ≤ z ^ W := fun z h =>
        le_trans (by exact_mod_cast Nat.lt_two_pow_self.le) (pow_le_pow_left₀ zero_le_two h W)
      refine (la y y' x k₀ k b Q A (A ^ e) ((A ^ e) ^ c₁) (A ^ q) i₀ IsCoreArithmeticLePred110 i' (((val_fld_3346 D b y).2 tb).1 x w)
        (WittSubspaceNs26.closed_eq_lem_28 w.2 ▸ WittSubspaceNs26.matrix_linear_mem_lem_1500 tb.1.1) hQ (fun x' E _ ξ h h' => (sum_mem_of_ideal_lem_10 _ (A2.trans (le_self_pow₀ A1 (by omega))) x x' E ξ h h').resolve_left matrix_linear_le_lem_2338)
        A1 (by positivity) (by positivity) ?_ ?_).imp
          (fun h => ⟨b, N, tb, lb, cont_sum_eq_lem_2, hN.trans (pow_le_pow_right₀ A1 (by omega)), WittSubspaceNs26.closed_eq_lem_28 w.2 ▸ h⟩)
          fun h => combinatorics_graph_le_lem_994 h (fun _ => id) (add_le_add le_rfl (le_trans ?_ (pow_le_pow_right₀ (by linarith) (Nat.le_add_left _ _))))
      · exact hq ▸ matrix_linear_le_lem_944 A2 (le_trans (by exact_mod_cast IsZmodLePred10) (matrix_linear_le_lem_414 (by positivity)
          (matrix_linear_le_lem_944 A2 hN (A2.trans_eq (pow_one A).symm)) κ)) (pow_zero A).ge
      · rw [he, pow_succ A, pow_add, pow_mul]
        have := h_step_hyp_23128 A A2
        gcongr
      · have l : A ≤ A + finrank ℚ k := by linarith
        rw [pow_add, pow_add, pow_mul]
        exact mul_le_mul (mul_le_mul (h_step_hyp_23128 _ p2) (by gcongr) (by positivity) (by positivity)) (matrix_linear_le_lem_944 p2
          (pow_le_pow_left₀ d0 (by linarith) 2) (matrix_linear_le_lem_414 (by positivity) (pow_le_pow_left₀ (by linarith) l e) c₁))
          (by positivity) (by positivity)
  obtain ⟨c, key⟩ := key (finrank ℚ (IsPolynomialRingsEqPred490 D.n ℚ) + 1) 0
  refine ⟨c, fun A A2 y y' k₀ k _ _ i₀ IsCoreArithmeticLePred110 i' => ?_⟩
  obtain ⟨γ, hγ, r⟩ := hR y i₀.1
  have i₁ := (matrix_linear_lt_lem_352 D _ k₀ y i₀).1 γ hγ
  have := key A A2 _ r y' k₀ k i₁ IsCoreArithmeticLePred110 i' ⊥ 1 ⟨WittSubspaceNs26.submodule_eq_zero_lem_40 i₁.1, fun _ _ _ => bot_le⟩ bot_le
    ⟨one_pos, fun a => ⟨0, funext fun _ => Int.cast_zero, fun x (h : x = 0) => by rw [h, mulVec_zero, dotProduct_zero]⟩⟩
    (by simp) (by omega)
  rw [(artin_galois_iff_lem_52 i₀.1 i₁.1).2 ⟨γ, hγ, _, rfl, rfl⟩] at this
  refine this.imp_left fun h => ?_
  have := combinatorics_graph_le_lem_1486 lv complex_analytic_eq_lem_634 (inv_mem hγ) h
  rwa [← WittSubspaceNs26.core_arithmetic_eq_lem_24950, inv_mul_cancel, WittSubspaceNs26.core_arithmetic_eq_lem_248] at this

theorem artin_galois_eq_lem (a : CoreArithmeticStruct268) : IsFinrankSumExistsPred14 := log_eq_lem_108 a.G.f.val_fld_3218
theorem artin_galois_eq_lem_2710 (a : CoreArithmeticStruct268) (x : CoreArithmeticStruct38) (y : CoreArithmeticStruct132) (f1 : MatrixLinearNs790.PolynomialRingsNs1186) : IsArtinGaloisEqPred2168 := artin_galois_eq_lem_4798 a.wt a.h0 f1 x.lv x.core_arithmetic_le_lem_6338 x.val_fld_3346 x.complex_analytic_eq_lem_634 y.prod_mem_of_submodule_lem_12
end MixedShimura.CoreArithmeticCalculusNs
