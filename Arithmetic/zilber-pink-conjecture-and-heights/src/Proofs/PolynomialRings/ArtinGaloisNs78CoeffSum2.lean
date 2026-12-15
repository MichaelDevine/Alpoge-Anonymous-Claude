import Proofs.PolynomialRings.ArtinGaloisNs78CoreArithmeticEq

set_option autoImplicit false
noncomputable section
namespace MixedShimuraBounds.ArtinGaloisNs78
open Matrix Complex PureShimura PureShimura.L MixedShimura.S MvPolynomial
open MixedShimura hiding MatrixLinearNs1568
open MatrixLinearNs2372 (ArtinGaloisNs1088 MatrixLinearNs1568 artinGaloisDef_1040 absDef_314 matrix_linear_eq_zero_of_mvpoly_poly_lem_124 ConvexMeasureCellNs8 IsCoreArithmeticIffPred24)
open OptimalSubvarieties (co absDef_574 matrixLinearDef_1370 tau_2 tensorLiouvilleDef_74 complexAnalyticDef_96)
open CoreArithmeticNs1418 (E Le ContainsSpecialLinear matrix_linear_eq_lem_192 matrix_linear_prop_of_surj_lem_4 core_arithmetic_le_lem_5026)
open PureShimuraBounds.B
variable {g M R : ℕ} {𝒯 : Finset (Finset (MatrixLinearNs1568 g M))}

theorem coeffSumDef_2 (lv : F.CanonicalHeights) (go : ArtinGaloisNs298.IsWittSubspaceEqPred1046) (IsNormLePred22 : IsMatrixLinearExistsPred622) (sp : IsAbsMemPred40) (matrix_linear_eq_lem_534 : IsMatrixLinearExistsPred318) (mu : IsCardMemPred4) : IsMatrixEventuallyPred2 := by
  intro n D μ₀ h₀ g r B 𝔲 e g' m c τ q M R polynomial_rings_eq_lem_2330 cs mvpoly_poly_le_of_submodule_lem q0 matrixDef_730 bal MvpolyPolyCardStruct14
  have G := (go g' M (MvpolyPolyCardStruct14.mono (by norm_num) le_add_self)).good
  have l := G.polynomial_rings_prop_lem_952
  obtain ⟨h_le_hyp_9428, matrix_linear_le_lem_2338, -⟩ : PureShimuraBounds.ArtinGaloisNs818 B.D R := polynomial_rings_eq_lem_2330.2.2.1.1
  replace h_le_hyp_9428 : ContainsSpecialLinear R := h_le_hyp_9428
  obtain ⟨R', h⟩ := exists_nat_ge ‖B.D.y₀‖
  have norm_sum_eq_lem_28 : MatrixLinearExpansionNs B.D (R + R') := ⟨h_le_hyp_9428.mono le_self_add, ⟨matrix_linear_le_lem_2338.1.trans le_self_add, fun i j k => (matrix_linear_le_lem_2338.2 i j k).trans (Int.ofNat_le.2 le_self_add)⟩,
    _, mem_connectedComponentIn B.D.mem, fun i => (norm_le_pi_norm _ i).trans (h.trans (Nat.cast_le.2 le_add_self))⟩
  obtain ⟨_, -, hc⟩ := IsNormLePred22 B.D g' m c _ norm_sum_eq_lem_28 ⟨cs.1.trans le_self_add, cs.2.1.trans le_self_add,
    fun _ _ _ => artin_galois_le_lem_3564 (cs.2.2.1 _ _ _) le_self_add, fun _ _ _ => artin_galois_le_lem_3564 (cs.2.2.2 _ _ _) le_self_add⟩ q τ q0 bal mvpoly_poly_le_of_submodule_lem
  obtain ⟨y, u, tr, -⟩ := sp _ _ norm_sum_eq_lem_28
  obtain ⟨𝒥, mvpolyPolyDef_720⟩ := matrix_linear_eq_lem_534 _ _ _ _ _ _ y u hc tr
  have ms := fun y u => (mvpoly_poly_le_of_submodule_lem y u).1.1
  obtain ⟨C, C0, hC⟩ := det_norm_exists_lem_2 mvpolyPolyDef_720 ms
  have mvpoly_poly_eq_lem_1986 := card_ne_zero_lem_14 (cs.1.trans (le_self_add : R ≤ R + M)) le_add_self
  have coreArithmeticDef_2492 := (mu g' M _ l).1
  have M0 := MvpolyPolyCardStruct14.1
  have matrix_linear_eq_lem_4104 : 0 < 8 * M ^ 2 * (Fintype.card (MatrixLinearNs1568 g' M)).factorial := by positivity
  have artin_galois_le_lem_2990 : Even (8 * M ^ 2 * (Fintype.card (MatrixLinearNs1568 g' M)).factorial) := ((show Even 8 from ⟨4, rfl⟩).mul_right _).mul_right _
  generalize 8 * M ^ 2 * (Fintype.card (MatrixLinearNs1568 g' M)).factorial = b at mvpoly_poly_eq_lem_1986 coreArithmeticDef_2492 matrix_linear_eq_lem_4104 artin_galois_le_lem_2990
  replace h_le_hyp_9428 := h_le_hyp_9428.mono (le_self_add : R ≤ R + M)
  have k : ∀ y ∈ B.D.X, ‖𝒥 y ^ b‖ ^ 2 * CombinatoricsGraphNs1064.matrixMatrixDef_4 B.D y ^ (2 * q * b) = (C * ((τ y).map im).det) ^ b := fun y u => by
    rw [norm_pow, pow_right_comm, pow_mul, ← mul_pow, (hC y u).2]
  refine ⟨2 * b, matrix_linear_prop_of_surj_lem_4 h_le_hyp_9428 (.mul .abelian_heights_le_lem_14 mvpoly_poly_eq_lem_1986.mono), 2 * q * b, matrix_linear_prop_of_surj_lem_4 h_le_hyp_9428 (.mul (.mul .abelian_heights_le_lem_14 (.coreArithmeticDef_56 (matrixDef_730.trans le_self_add))) mvpoly_poly_eq_lem_1986.mono),
    fun y => 𝒥 y ^ b, ⟨⟨by positivity, by positivity, (AbelianHeightsNs16.artin_galois_prop_lem_1672 _).pow_mem mvpolyPolyDef_720.artin_galois_prop_lem_1672.1 b, fun i => polynomial_rings_mem_lem_284 mvpolyPolyDef_720 ms (u := (matrix_linear_eq_zero_of_mvpoly_poly_lem_124 M · i)) (G.base.artin_galois_prop_lem_1672 i)⟩,
      ?_, ?_, fun y₁ u₁ => ?_⟩, ms⟩
  · rintro δ ⟨δ', v, t⟩
    refine ⟨AbelianHeightsNs16.polynomial_rings_eq_lem_90 lv t.1, fun y u => ?_⟩
    obtain ⟨s, -, hs⟩ := ((MatrixLinearNs2372.core_arithmetic_le_lem_1154 _ M _ l).1 δ').1 v _ (ms y u)
    exact ⟨s, (congrArg (matrix_linear_eq_zero_of_mvpoly_poly_lem_124 M) (t.2 y u)).trans hs, polynomial_rings_eq_lem_3784 mvpolyPolyDef_720 ms l (MvpolyPolyCardStruct14.core_arithmetic_le_lem_20 (by norm_num) (core_arithmetic_le_lem_5026 9 (by omega))) artin_galois_le_lem_2990 coreArithmeticDef_2492 v t u hs⟩
  · obtain ⟨C₁, _, _, _, -, -, -, -, s⟩ := core_arithmetic_le_lem_104 l
    refine ⟨(C₁ / C) ^ b, fun y u => (one_le_pow₀ (n := b) (s _ (ms y u)).1).trans_eq ?_⟩
    rw [k y u, show 2 * (2 * b) = 4 * b by ring, pow_mul, ← mul_pow, ← mul_pow, mul_left_comm _ C, ← mul_assoc (C₁ / C),
      div_mul_cancel₀ _ C0.ne']
  · obtain ⟨U, hU, u⟩ := G.base.polynomial_rings_prop_of_mvpoly_poly_lem_412 _ (ms _ u₁)
    refine ⟨_, matrix_linear_prop_of_surj_lem_4 h_le_hyp_9428 (.pow .abelian_heights_le_lem_14 (.coreArithmeticDef_56 (cs.1.trans le_self_add))), _, CoreArithmeticNs192.MatrixLinearNs698.mvpoly_poly_prod_mem_lem_6 l hU, by simpa only [map_prod, eval_X] using u,
      fun j => (core_arithmetic_eq_zero_lem_48 l hU j).elim fun K hK => ⟨(C ^ (4 ^ g' + j) * K) ^ b, fun y u => ?_⟩⟩
    have := (ms y u).2.det_pos
    rw [k y u, ← mul_assoc 2, pow_mul, pow_right_comm (C * _), ← mul_pow, mul_pow C, mul_left_comm]
    simp only [map_prod, eval_X]
    exact pow_le_pow_left₀ (by positivity) (mul_le_mul_of_nonneg_left (hK _ (ms y u)) (by positivity)) b

end MixedShimuraBounds.ArtinGaloisNs78
