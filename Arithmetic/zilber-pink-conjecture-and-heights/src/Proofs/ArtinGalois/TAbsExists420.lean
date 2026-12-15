import Proofs.ArtinGalois.MatrixLinearNs1876CoeffDegSum
import Proofs.ArtinGalois.MatrixLinearNs1876Sum210
import Proofs.ArtinGalois.TMatrixLinearNs1132
import Proofs.PolynomialRings.UPolynomialRingsExists
import Proofs.MatrixLinear.MatrixLinearNs1854MatrixLinearExists
import Proofs.CombinatoricsGraph.TMatrixAbsLe

set_option autoImplicit false
set_option linter.all false
noncomputable section
namespace PureShimura.CoreArithmeticNs3740.T
open Matrix Complex MatrixLinearNs2372 MatrixLinearNs2372.MatrixLinearNs1854 MatrixLinearNs2372.MatrixLinearNs1854.T IntermediateField
open W (CombinatoricsGraphNs186 CoreArithmeticNs86)
attribute [local instance] LieRing.ofAssociativeRing LieAlgebra.ofAssociativeAlgebra
attribute [local irreducible] PureShimuraBounds.A CoreArithmeticNs1418.E
variable {g m N : ℕ} {τ τ' : ArtinGaloisNs1088 g} {V : Fin m → AbelianHeightsNs14 g ℤ}
theorem abs_exists_lem_420 {submoduleAbsDef_18 : ℕ} (abs_lt_lem_418 : PureShimuraBounds.ContainsSpecialLinear submoduleAbsDef_18) {c : ℝ} (hc : 0 < c) (matrixDef_32 : g ≤ submoduleAbsDef_18) (matrixDef_284 : c⁻¹ ≤ submoduleAbsDef_18) : ∃ C ≤ PureShimuraBounds.A 3 submoduleAbsDef_18, ∀ (τ : ArtinGaloisNs1088 g) (A : AbelianHeightsNs14 g ℤ) (N : ℕ), CombinatoricsGraphNs10 c τ → combinatoricsGraphDef_32 A ∈ matrixDef_710 τ → matrixDef_582 A ≤ N →
    ∀ i j, |(A i j : ℝ)| ≤ (C * (N + 1) : ℕ) := by
  obtain ⟨c', β, hc', witt_subspace_eq_lem_3180⟩ := combinatorics_graph_eq_lem_3918 g c hc submoduleAbsDef_18 abs_lt_lem_418 matrixDef_32 matrixDef_284
  obtain ⟨C, β', witt_subspace_le_lem_560⟩ := matrix_linear_eq_lem_5724 (artinGaloisDef_1040 g) c' hc' _ (CoreArithmeticNs1418.ContainsSpecialLinear.E abs_lt_lem_418 2) (CoreArithmeticNs1418.up (CoreArithmeticNs1418.card_abs_le_lem_14 abs_lt_lem_418 matrixDef_32)) β
  refine ⟨⌈C⌉₊, PureShimuraBounds.MatrixLinearNs1876.convexMeasureDef_40 abs_lt_lem_418 ((Nat.ceil_le.2 β').trans_eq (CoreArithmeticNs1418.abs_le_lem_1444 5 2 submoduleAbsDef_18)), fun τ A N r a1 a2 i j => ?_⟩
  obtain ⟨-, mvpolyPolyDef_950, core_arithmetic_eq_lem_9840, -⟩ := (matrix_linear_eq_lem_7998 g).1 τ r.1
  replace mvpolyPolyDef_950 : _ = _ := mvpolyPolyDef_950
  have IsCardProdExistsPred12 : matrixMatrixDef_80 (J (Fin g) ℤ) = J (Fin g) ℝ := Matrix.map_J _ (Int.castRingHom ℝ)
  have combinatoricsGraphDef_306 := J_squared (Fin g) ℝ
  have ad : ∀ A : AbelianHeightsNs14 g ℤ, matrixMatrixDef_80 (-(J _ ℤ * Aᵀ * J _ ℤ)) = -(J _ ℝ * (matrixMatrixDef_80 A)ᵀ * J _ ℝ) := fun A => by
    rw [← IsCardProdExistsPred12, show (matrixMatrixDef_80 A)ᵀ = matrixMatrixDef_80 Aᵀ from rfl, ← matrix_eq_lem_2440, ← matrix_eq_lem_2440]
    exact Matrix.map_neg _ (by simp) _
  have linear_recurrence_eq_lem_486 : ∀ A : AbelianHeightsNs14 g ℤ, combinatoricsGraphDef_32 A ∈ matrixDef_710 τ → combinatoricsGraphDef_32 (-(J _ ℤ * Aᵀ * J _ ℤ)) ∈ matrixDef_710 τ := fun A (h : _ = _) => by
    have := congrArg transpose h
    rw [core_arithmetic_eq_lem_9436, transpose_mul, transpose_mul] at this
    change _ = _
    rw [core_arithmetic_eq_lem_9436, ad]
    have h_eq_hyp_8928 : J (Fin g) ℝ * (artinGaloisDef_132 τ)ᵀ + artinGaloisDef_132 τ * J (Fin g) ℝ = 0 := by
      linear_combination (norm := noncomm_ring) J (Fin g) ℝ * (artinGaloisDef_132 τ)ᵀ * combinatoricsGraphDef_306 + combinatoricsGraphDef_306 * artinGaloisDef_132 τ * J (Fin g) ℝ -
        J (Fin g) ℝ * mvpolyPolyDef_950 * J (Fin g) ℝ
    linear_combination (norm := noncomm_ring) J (Fin g) ℝ * (matrixMatrixDef_80 A)ᵀ * mvpolyPolyDef_950 - h_eq_hyp_8928 * (matrixMatrixDef_80 A)ᵀ * J (Fin g) ℝ -
      J (Fin g) ℝ * this * J (Fin g) ℝ
  have linear_recurrence_eq_lem_500 : ∀ A : AbelianHeightsNs14 g ℤ, combinatoricsGraphDef_32 A ∈ matrixDef_710 τ → (matrixMatrixDef_250 τ)⁻¹ * (matrixMatrixDef_80 A)ᵀ * matrixMatrixDef_250 τ = matrixMatrixDef_80 (-(J _ ℤ * Aᵀ * J _ ℤ)) := fun A h => by
    have : _ = _ := linear_recurrence_eq_lem_486 A h
    rw [core_arithmetic_eq_lem_9436] at this
    rw [mul_assoc, ← nonsing_inv_mul_cancel_left _ (matrixMatrixDef_80 (-_)) core_arithmetic_eq_lem_9840.det_pos.ne'.isUnit, matrixMatrixDef_250, neg_mul, mul_assoc (J _ _), this, ad]
    congr 1
    linear_combination (norm := noncomm_ring) -combinatoricsGraphDef_306 * (matrixMatrixDef_80 A)ᵀ * J (Fin g) ℝ * artinGaloisDef_132 τ
  refine (witt_subspace_le_lem_560 _ _ (N + 1) {A | combinatoricsGraphDef_32 A ∈ matrixDef_710 τ ∧ matrixDef_582 A ≤ N} (witt_subspace_eq_lem_3180 τ r).1 (by positivity) (fun A hA => ?_) A ⟨a1, a2⟩
    (Submodule.subset_span ⟨_, ⟨linear_recurrence_eq_lem_486 A a1, le_of_eq_of_le ?_ a2⟩, (linear_recurrence_eq_lem_500 A a1).symm⟩) i j).trans ?_
  · rw [trace_mul_comm, ← mul_assoc, ← mul_assoc, linear_recurrence_eq_lem_500 A hA.1, ← matrix_eq_lem_2440, ← core_arithmetic_eq_lem_9436, T.matrix_linear_mem_lem_1104, matrix_linear_eq_lem_4956, neg_mul, trace_neg]
    exact_mod_cast Int.le_add_one hA.2
  · rw [matrixDef_582, matrixDef_582, trace_mul_comm]
    simp only [transpose_neg, transpose_mul, J_transpose, transpose_transpose, mul_neg, neg_mul, neg_neg, mul_assoc, J_squared,
      ← mul_assoc (J (Fin g) ℤ) (J _ _), one_mul, mul_one]
  · push_cast
    exact mul_le_mul_of_nonneg_right (Nat.le_ceil C) (by positivity)
theorem submodule_exists_lem_100 {submoduleAbsDef_18 : ℕ} (abs_lt_lem_418 : PureShimuraBounds.ContainsSpecialLinear submoduleAbsDef_18) (base : MatrixLinearNs2372.IsConvexMeasureEqPred2) (artin_galois_eq_lem_4184 : IsCoreArithmeticExistsPred248) {c : ℝ} (hc : 0 < c) (matrixDef_32 : g ≤ submoduleAbsDef_18) (matrixDef_284 : c⁻¹ ≤ submoduleAbsDef_18) : ∃ κ ≤ PureShimuraBounds.A 12 submoduleAbsDef_18, ∀ (τ : ArtinGaloisNs1088 g) m (V : Fin m → AbelianHeightsNs14 g ℤ) (N : ℕ), CombinatoricsGraphNs10 c τ →
    (∀ k, combinatoricsGraphDef_32 (V k) ∈ matrixDef_710 τ ∧ matrixDef_582 (V k) ≤ N) → (∀ k l, V k * V l = V l * V k) →
    artinGaloisDef_132 τ ∈ Submodule.span ℝ (Set.range fun k => matrixMatrixDef_80 (V k)) → ∃ N', CoreArithmeticNs2664 τ N' ∧ (N' : ℝ) ≤ (N + 2) ^ κ := by
  obtain ⟨C, h_le_hyp_11092, en⟩ := abs_exists_lem_420 abs_lt_lem_418 hc matrixDef_32 matrixDef_284
  obtain ⟨b, h_le_hyp_1686, Z⟩ := MatrixLinearNs790.Z.matrix_linear_eq_lem_838 MatrixLinearNs790.matrixDef_4 (artinGaloisDef_1040 g) _ (CoreArithmeticNs1418.ContainsSpecialLinear.E abs_lt_lem_418 1) (CoreArithmeticNs1418.card_abs_le_lem_14 abs_lt_lem_418 matrixDef_32)
  replace h_le_hyp_1686 := PureShimuraBounds.MatrixLinearNs1876.convexMeasureDef_40 abs_lt_lem_418 (h_le_hyp_1686.trans_eq (CoreArithmeticNs1418.abs_le_lem_1444 2 1 submoduleAbsDef_18))
  obtain ⟨κ, h_card_le_hyp_254, H⟩ := artin_galois_eq_lem_4184 g c hc submoduleAbsDef_18 abs_lt_lem_418 matrixDef_32 matrixDef_284
  replace h_card_le_hyp_254 := PureShimuraBounds.MatrixLinearNs1876.convexMeasureDef_40 abs_lt_lem_418 h_card_le_hyp_254
  refine ⟨((C + 1 + b + 2) * b + 2) * κ, by repeat' first | exact PureShimuraBounds.ArtinGaloisNs2270.IsIdealAbsExistsPred ‹_› | exact PureShimuraBounds.ArtinGaloisNs2270.up ‹_› | exact PureShimuraBounds.ArtinGaloisNs2270.IsAbelianHeightsLePred24 abs_lt_lem_418 (by decide) | with_reducible first | apply PureShimuraBounds.ArtinGaloisNs2270.ad abs_lt_lem_418 | apply PureShimuraBounds.ArtinGaloisNs2270.core_arithmetic_le_lem_90 abs_lt_lem_418 | apply PureShimuraBounds.ArtinGaloisNs2270.tensorPower abs_lt_lem_418 | apply PureShimuraBounds.ArtinGaloisNs2270.linear_recurrence_eq_zero_of_submodule_matrix_lem_4 abs_lt_lem_418, fun τ m V N r h1 h2 h3 => ?_⟩
  clear h_le_hyp_11092 h_le_hyp_1686 h_card_le_hyp_254
  obtain ⟨𝔞, a1, a2, a3⟩ := abel h2 h3
  obtain ⟨𝔰, s1, s2⟩ := (abs_mem_lem_390 g).2.1
  have ad : ConvexMeasureNs1540 (𝔞 ⊓ 𝔰) τ := ⟨r.1, fun A hA => (s1 A).1 hA.2, (submodule_eq_lem_226 abs_mem_lem_390 _ _).ge ⟨a2, (s2 _).2 ((matrix_linear_eq_lem_7998 g).1 τ r.1).2.1⟩⟩
  have MatrixLinearNs996 : (0 : ℝ) ≤ N := N.cast_nonneg
  have core_arithmetic_le_lem_5742 : (2 : ℝ) ≤ N + 2 := by linarith
  have x1 := one_le_two.trans core_arithmetic_le_lem_5742
  have t2 : MatrixLinearNs790.ConvexMeasurePermNs (matrix_linear_le_lem_32 𝔰) ((N + 2) ^ b) := by
    convert (Z N MatrixLinearNs996).2.1 _ (abs_lt_lem_182 matrix_linear_eq_lem_7998 base (convexMeasureDef_34 matrix_linear_eq_lem_7998) g).1 using 1
    refine Set.ext fun A => (s1 A).trans ?_
    change _ ↔ Aᵀ * combinatoricsGraphDef_32 _ + combinatoricsGraphDef_32 _ * A = 0
    rw [← zero_sub, matrix_linear_eq_lem_9496, T.abs_lt_lem_476, show combinatoricsGraphDef_32 (0 : AbelianHeightsNs14 g ℤ) = 0 from Matrix.map_zero _ Int.cast_zero,
      zero_sub, mul_neg, neg_mul, ← neg_add, neg_eq_zero, PolynomialRingsNs660]
  obtain ⟨N', mvpoly_poly_eq_lem_1986, polynomial_rings_eq_lem_4406⟩ := (H _ τ ((matrix_linear_eq_lem_10910 g τ).2.1 _ ad).1).2 _ (by positivity) ((Z ((N + 2) ^ (C + 1 + b)) (by positivity)).2.2
    𝔞.toSubmodule 𝔰.toSubmodule (fun A hA => Submodule.span_mono (by
      rintro _ ⟨k, rfl⟩
      refine ⟨a1.ge (Submodule.subset_span ⟨k, rfl⟩), V k, rfl, fun i j => (en τ _ N r (h1 k).1 (h1 k).2 i j).trans
        (le_trans ?_ ((witt_subspace_eq_of_mvpoly_poly_lem C 1 core_arithmetic_le_lem_5742).trans (pow_le_pow_right₀ x1 (Nat.le_add_right _ _))))⟩
      push_cast
      exact mul_le_mul_of_nonneg_left (by linarith) C.cast_nonneg) (a1.le hA))
    ((Z _ (by positivity)).1 _ _ (pow_le_pow_right₀ x1 (Nat.le_add_left _ _)) t2)).2.1
  exact ⟨N', ⟨_, ⟨ad, fun A hA B hB => (a3 A hA.1 B hB.1).symm ▸ zero_mem _⟩, mvpoly_poly_eq_lem_1986⟩,
    polynomial_rings_eq_lem_4406.trans (T.up core_arithmetic_le_lem_5742 (by positivity) (T.up core_arithmetic_le_lem_5742 (by positivity) le_rfl b) κ)⟩
theorem artin_galois_eq_lem_5750 (base : MatrixLinearNs2372.IsConvexMeasureEqPred2) (g1 : IsArtinGaloisExistsPred268) (artin_galois_eq_lem_4184 : IsCoreArithmeticExistsPred248) : PureShimuraBounds.MatrixLinearNs1876.IsFinrankExistsPred96 := fun g M c₁ tac_step_4 ht => by
  have abs_lt_lem_418 : PureShimuraBounds.ContainsSpecialLinear c₁ := tac_step_4.matrix_linear_mem_of_mvpoly_poly_lem_134
  have hM := tac_step_4.nat_deg_exists_lem_2
  have matrixDef_32 := tac_step_4.core_arithmetic_le_lem_1050
  have hc : (0 : ℝ) < 1 / MatrixLinearNs2372.N.zmodZmodDef g := one_div_pos.2 (by exact_mod_cast MatrixLinearNs2372.N.abelian_heights_lt_lem_88 g)
  have matrixDef_284 : (1 / MatrixLinearNs2372.N.zmodZmodDef g : ℝ)⁻¹ ≤ c₁ := by rw [one_div, inv_inv]; exact_mod_cast tac_step_4.red.2.2
  have matrix_linear_exists_lem_470 : ∀ σ ∈ absDef_314 g, ∃ γ : MatrixLinearNs2372.IsMultiplicativeSpectrumPoint g, CombinatoricsGraphNs10 (1 / MatrixLinearNs2372.N.zmodZmodDef g) (MatrixLinearNs2372.arithmeticAction γ.1 σ) := fun σ h => (tac_step_4.red.1 σ h).imp fun _ => tac_step_4.red.2.1 _
  have b := tac_step_4.base
  generalize (1 / MatrixLinearNs2372.N.zmodZmodDef g : ℝ) = c at hc matrixDef_284 matrix_linear_exists_lem_470 b
  obtain ⟨M₂, log_sum_prod_exists_lem, g1⟩ := g1 g
  obtain ⟨C, h_le_hyp_11092, en⟩ := abs_exists_lem_420 abs_lt_lem_418 hc matrixDef_32 matrixDef_284
  obtain ⟨κ, h_le_hyp_1686, cs⟩ := submodule_exists_lem_100 abs_lt_lem_418 base artin_galois_eq_lem_4184 hc matrixDef_32 matrixDef_284
  obtain ⟨C', h_card_le_hyp_254, matrix_linear_lt_lem_352⟩ := combinatorics_graph_lt_lem_716 abelian_heights_eq_lem_1568 (abs_lt_lem_182 matrix_linear_eq_lem_7998 base (convexMeasureDef_34 matrix_linear_eq_lem_7998)) (MatrixLinearNs790.linear_recurrence_eq_lem_6 MatrixLinearNs790.polynomial_rings_eq_lem_3572) g M c _ b hM c₁ abs_lt_lem_418 tac_step_4.le.1 tac_step_4.le.2
  replace h_card_le_hyp_254 := PureShimuraBounds.MatrixLinearNs1876.convexMeasureDef_40 abs_lt_lem_418 h_card_le_hyp_254
  have core_arithmetic_eq_of_matrix_lem_184 : IsIntegral ℚ _ := ((artin_galois_eq_lem_1596 hM).isIntegral (by positivity)).tower_top
  have h_finrank_hyp_72 : Module.finrank ℚ ℚ⟮ex (1 / (8 * M ^ 2))⟯ ≤ PureShimuraBounds.A 3 c₁ := by
    have := tac_step_4.le.1
    rw [adjoin.finrank core_arithmetic_eq_of_matrix_lem_184, ← Polynomial.cyclotomic_eq_minpoly_rat (artin_galois_eq_lem_1596 hM) (by positivity), Polynomial.natDegree_cyclotomic]
    exact (Nat.totient_le _).trans (by repeat' first | exact PureShimuraBounds.ArtinGaloisNs2270.IsIdealAbsExistsPred ‹_› | exact PureShimuraBounds.ArtinGaloisNs2270.up ‹_› | exact PureShimuraBounds.ArtinGaloisNs2270.IsAbelianHeightsLePred24 abs_lt_lem_418 (by decide) | with_reducible first | apply PureShimuraBounds.ArtinGaloisNs2270.ad abs_lt_lem_418 | apply PureShimuraBounds.ArtinGaloisNs2270.core_arithmetic_le_lem_90 abs_lt_lem_418 | apply PureShimuraBounds.ArtinGaloisNs2270.tensorPower abs_lt_lem_418 | apply PureShimuraBounds.ArtinGaloisNs2270.linear_recurrence_eq_zero_of_submodule_matrix_lem_4 abs_lt_lem_418)
  have h_le_hyp_7128 : c₁ ≤ c₁ := le_rfl
  have h_finrank_hyp_12 : (Module.finrank ℚ ℚ⟮ex (1 / (8 * M ^ 2))⟯ * C' * 3 + ((2 * C + 1 + 1) * (g + g) ^ 4 + κ) + 2) * c₁ ≤ PureShimuraBounds.A 30 c₁ := by repeat' first | exact PureShimuraBounds.ArtinGaloisNs2270.IsIdealAbsExistsPred ‹_› | exact PureShimuraBounds.ArtinGaloisNs2270.up ‹_› | exact PureShimuraBounds.ArtinGaloisNs2270.IsAbelianHeightsLePred24 abs_lt_lem_418 (by decide) | with_reducible first | apply PureShimuraBounds.ArtinGaloisNs2270.ad abs_lt_lem_418 | apply PureShimuraBounds.ArtinGaloisNs2270.core_arithmetic_le_lem_90 abs_lt_lem_418 | apply PureShimuraBounds.ArtinGaloisNs2270.tensorPower abs_lt_lem_418 | apply PureShimuraBounds.ArtinGaloisNs2270.linear_recurrence_eq_zero_of_submodule_matrix_lem_4 abs_lt_lem_418
  have h_finrank_hyp_64 : ∀ N, Module.finrank ℚ ℚ⟮ex (1 / (8 * M ^ 2))⟯ * (C' * ((2 * C + 1) * (N + 2) ^ 1) ^ (g + g) ^ 4) ≤ (N + 2) ^ PureShimuraBounds.A 30 c₁ :=
    fun N => by repeat' first | exact PureShimuraBounds.MatrixLinearNs1876.artin_galois_le_lem_18 abs_lt_lem_418 | exact PureShimuraBounds.MatrixLinearNs1876.coeff_deg_sum_mem_lem (PureShimuraBounds.ArtinGaloisNs2270.IsIdealAbsExistsPred ‹_›) | exact PureShimuraBounds.MatrixLinearNs1876.coeff_deg_sum_mem_lem (PureShimuraBounds.ArtinGaloisNs2270.up ‹_›) | exact PureShimuraBounds.MatrixLinearNs1876.coeff_deg_sum_mem_lem (PureShimuraBounds.ArtinGaloisNs2270.IsAbelianHeightsLePred24 abs_lt_lem_418 (by decide)) | exact PureShimuraBounds.ArtinGaloisNs2270.IsIdealAbsExistsPred ‹_› | exact PureShimuraBounds.ArtinGaloisNs2270.up ‹_› | exact PureShimuraBounds.ArtinGaloisNs2270.IsAbelianHeightsLePred24 abs_lt_lem_418 (by decide) | with_reducible first | apply PureShimuraBounds.MatrixLinearNs1876.matrix_linear_prop_lem_860 abs_lt_lem_418 | apply PureShimuraBounds.MatrixLinearNs1876.injDef_100 abs_lt_lem_418 | apply PureShimuraBounds.MatrixLinearNs1876.matrix_linear_prop_lem_28 abs_lt_lem_418 | apply PureShimuraBounds.ArtinGaloisNs2270.ad abs_lt_lem_418 | apply PureShimuraBounds.ArtinGaloisNs2270.core_arithmetic_le_lem_90 abs_lt_lem_418 | apply PureShimuraBounds.ArtinGaloisNs2270.tensorPower abs_lt_lem_418
  clear h_le_hyp_11092 h_le_hyp_1686 h_card_le_hyp_254 h_finrank_hyp_72 h_le_hyp_7128 matrixDef_32 matrixDef_284
  have := adjoin.finiteDimensional core_arithmetic_eq_of_matrix_lem_184
  refine ⟨_, le_rfl, fun τ N ⟨hτ, U, hU, hs⟩ => ?_⟩
  generalize PureShimuraBounds.A 30 c₁ = ω at h_finrank_hyp_12 h_finrank_hyp_64
  obtain ⟨f, f1, f2, -⟩ := Submodule.exists_fun_fin_finrank_span_eq ℝ ((fun A : AbelianHeightsNs14 g ℤ => A.map (Int.cast : ℤ → ℝ)) '' U)
  choose V v1 v2 using f1
  have hm := (Submodule.span ℝ ((fun A : AbelianHeightsNs14 g ℤ => A.map (Int.cast : ℤ → ℝ)) '' U)).finrank_le
  rw [← f2, ← funext v2] at hs
  clear v2 f2 f
  generalize Module.finrank ℝ (Submodule.span ℝ ((fun A : AbelianHeightsNs14 g ℤ => A.map (Int.cast : ℤ → ℝ)) '' U)) = m at hm V v1 hs
  have p : MatrixLinearNs1132 N τ V := ⟨hτ, fun k => ⟨show _ = _ from core_arithmetic_eq_lem_9436 (V k) ▸ (hU _ (v1 k)).2.1, (hU _ (v1 k)).2.2⟩, fun A hA =>
    (Commute.span_left (by
      rintro _ ⟨k, rfl⟩
      rw [core_arithmetic_eq_lem_9436]
      exact (matrix_eq_lem_2440 _ _).symm.trans ((congrArg matrixMatrixDef_80 (hA k).symm).trans (matrix_eq_lem_2440 _ _))) _ hs).eq⟩
  have polynomialRingsDef_562 : ∀ k l, V k * V l = V l * V k := fun k l => (hU _ (v1 k)).1 _ (v1 l)
  obtain ⟨S, s1, s2⟩ := T.count_2 (ι := Fin m × artinGaloisDef_1040 g × artinGaloisDef_1040 g) (C * (N + 1))
    (fun d (σ : ArtinGaloisNs1088 g) => MatrixLinearNs1132 N σ fun k => Matrix.of fun i j => d (k, i, j)) fun d p q hp hq => hq.cont_eq_zero_lem hp
  obtain ⟨k₁, linear_recurrence_eq_lem_486, linear_recurrence_eq_lem_500⟩ := matrix_linear_lt_lem_352 τ _ S this (mem_adjoin_simple_self _ _) fun σ _ => by
    obtain ⟨τ', u, mk, -⟩ := g1 M₂ log_sum_prod_exists_lem dvd_rfl σ τ hτ
    obtain ⟨γ, r⟩ := matrix_linear_exists_lem_470 τ' mk.tgt
    obtain ⟨u', -, core_arithmetic_iff_lem_206⟩ := (CoreArithmeticNs4000.core_arithmetic_eq_lem_11216 matrix_linear_eq_lem_7998 g σ τ τ' u mk).1
    obtain ⟨V', p'⟩ := p.mvpoly_poly_eq_lem_4 mk.tgt core_arithmetic_iff_lem_206 (fun n hn => (mk.mul n hn).imp fun _ h => h.2) fun φ => T.core_arithmetic_eq_of_matrix_zmod_lem (CoreArithmeticNs4000.core_arithmetic_eq_lem_11216 matrix_linear_eq_lem_7998) mk
    obtain ⟨V'', p''⟩ := p'.mvpoly_poly_eq_lem_4 r.1 (fun n _ => (artin_galois_prop_lem_84 γ n).1) (fun n _ => ⟨1, (artin_galois_prop_lem_84 γ n).2.1⟩) fun φ h =>
      ⟨_, val_lt_lem_128 γ mk.tgt h, fun n _ => (artin_galois_prop_lem_84 γ n).2.2 φ⟩
    exact ⟨τ', u, γ, mk, s2 (fun q => V'' q.1 q.2.1 q.2.2) _ (fun q => en _ _ N r (p''.en _).1 (p''.en _).2 _ _) p''⟩
  obtain ⟨γ, r⟩ := matrix_linear_exists_lem_470 τ hτ
  obtain ⟨N', n1, polynomial_rings_not_lem_24⟩ := cs _ m (fun k => γ.1 * V k * γ⁻¹.1) N r (fun k => ⟨val_lt_lem_128 γ hτ (p.en k).1, le_of_eq_of_le (by
      rw [matrix_linear_eq_lem_9482, matrix_linear_eq_lem_9482, zmod_eq_lem_1162 fun n _ => zmod_eq_lem_180 (artin_galois_prop_lem_84 γ n).2.1 (artin_galois_prop_lem_84 γ n).1 ((artin_galois_prop_lem_84 γ n).2.2 _) ((artin_galois_prop_lem_84 γ n).2.2 _)]) (p.en k).2⟩)
    (fun k l => by
      linear_combination (norm := noncomm_ring) γ.1 * (V k * T.core_arithmetic_eq_lem_44 γ * V l - V l * T.core_arithmetic_eq_lem_44 γ * V k + polynomialRingsDef_562 k l) * γ⁻¹.1) (by
      rw [T.matrix_linear_eq_lem_13876 abelian_heights_eq_lem_1568 γ hτ]
      refine Submodule.mem_comap (f := LinearMap.mulRight ℝ (matrixMatrixDef_80 γ⁻¹.1) ∘ₗ LinearMap.mulLeft ℝ (matrixMatrixDef_80 γ.1)).1
        (Submodule.span_le.2 ?_ hs)
      rintro _ ⟨k, rfl⟩
      exact Submodule.subset_span ⟨k, (matrix_eq_lem_2440 _ _).trans (congrArg (· * _) (matrix_eq_lem_2440 _ _))⟩)
  replace n1 := (artin_galois_eq_lem_10278 abelian_heights_eq_lem_1568 det_eq_lem_296 g γ⁻¹ _).1 _ n1
  obtain ⟨l1, sqrtNormIntegralDef, core_arithmetic_le_lem_1308, core_arithmetic_le_lem_2090⟩ := abelian_heights_eq_lem_1568 g
  rw [l1, l1, ← ((core_arithmetic_le_lem_2090 _ (sqrtNormIntegralDef γ).1).2 τ hτ).2.2 _ (sqrtNormIntegralDef γ⁻¹).1, ← T.matrix_eq_lem_772, T.core_arithmetic_eq_lem_44, matrix_eq_lem_1702, (core_arithmetic_le_lem_1308 τ).1] at n1
  obtain ⟨-, s, s0, hs⟩ | ⟨𝔫, X, x0, x1, core_arithmetic_le_lem_5742, -⟩ := ht τ k₁ N' linear_recurrence_eq_lem_486 n1
  · have sc : S.card ≤ ((2 * C + 1) * (N + 2) ^ 1) ^ (g + g) ^ 4 := s1.trans ((Nat.pow_le_pow_left (by nlinarith) _).trans
        (Nat.pow_le_pow_right (by positivity) (by
          simp only [Module.finrank_matrix, Module.finrank_self, Fintype.card_prod, Fintype.card_sum, Fintype.card_fin] at hm ⊢
          nlinarith [Nat.mul_le_mul_right ((g + g) * (g + g)) hm])))
    refine ⟨k₁, linear_recurrence_eq_lem_486, linear_recurrence_eq_lem_500.trans ((Nat.mul_le_mul_left _ (Nat.mul_le_mul_left _ sc)).trans (h_finrank_hyp_64 N)), by positivity, s, s0,
      fun i => ⟨(hs i).1, W.MatrixLinearNs852.mono (hs i).2 ?_⟩⟩
    have MatrixLinearNs996 : (0 : ℝ) ≤ N := N.cast_nonneg
    have core_arithmetic_le_lem_5742 : (2 : ℝ) ≤ N + 2 := by linarith
    have matrixLinearDef_900 : 0 ≤ Real.log (3 * N') := by exact_mod_cast Real.log_natCast_nonneg (3 * N')
    refine (T.up core_arithmetic_le_lem_5742 (by positivity) (le_trans ?_ (witt_subspace_eq_of_mvpoly_poly_lem _ _ core_arithmetic_le_lem_5742)) _).trans (pow_le_pow_right₀ (by linarith) h_finrank_hyp_12)
    have core_arithmetic_le_lem_1694 : (S.card : ℝ) ≤ (N + 2) ^ ((2 * C + 1 + 1) * (g + g) ^ 4) := by
      rw [pow_mul]
      exact le_trans (by exact_mod_cast sc) (pow_le_pow_left₀ (by positivity) (witt_subspace_eq_of_mvpoly_poly_lem (2 * C + 1) 1 core_arithmetic_le_lem_5742) _)
    have y2 : Real.log (3 * N') ≤ 3 * (N + 2) ^ κ := (Real.log_le_self (by positivity)).trans (by linarith)
    refine (mul_le_mul (Nat.cast_le.2 linear_recurrence_eq_lem_500) y2 matrixLinearDef_900 (by positivity)).trans ?_
    rw [pow_add]
    push_cast
    refine le_of_le_of_eq (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left core_arithmetic_le_lem_1694 C'.cast_nonneg)
      (Nat.cast_nonneg _)) (by positivity)) (by ring)
  · obtain ⟨𝔞, -, a2, a3⟩ := abel polynomialRingsDef_562 hs
    have le := core_arithmetic_le_lem_5742.trans (((abs_mem_lem_390 g).2.2.2.2 τ hτ).2 𝔞 a2)
    refine absurd (eq_bot_iff.2 fun A hA => Submodule.span_le (p := ⊥).2 ?_ (x1 hA)) x0
    rintro _ ⟨x, hx, y, hy, rfl⟩
    exact a3 x (le hx) y (le hy)
theorem core_arithmetic_eq_lem_3266 (hq : ∀ g M, 0 < M → ∀ T, T ∈ IsCoreArithmeticIffPred24 g M ↔ MatrixLinearNs2372.ComplexAnalyticNs108.IsCardExistsPred94 T) (good : CoreArithmeticNs1418.IsAbelianHeightsLtPred4) (norm_le_lem_740 : CoreArithmeticNs1418.IsAbelianHeightsEqPred1150) (eqn : CoreArithmeticNs1418.IsAbelianHeightsEqPred796) (ht : CoreArithmeticNs1418.IsAbelianHeightsEqPred770) :
    PureShimuraBounds.MatrixLinearNs1876.IsArtinGaloisLtPred24 := fun g M hM hd => by
  have tac_step_4 := good g M hM hd
  obtain ⟨e1, -⟩ := norm_le_lem_740 g M _ tac_step_4
  have lv : MatrixLinearNs2372.ComplexAnalyticNs108.ConvexMeasureSitesNs g M := ⟨dvd_trans ⟨4, rfl⟩ tac_step_4.dvd, ⟨_, tac_step_4.polynomial_rings_prop_lem_952, hq g M hM⟩, tac_step_4.galois_mem_lem_4, _, e1⟩
  have h := ht g M _ lv ⟨tac_step_4.mono (CoreArithmeticNs1418.core_arithmetic_le_lem_4468 30 _), e1, (eqn g M _ tac_step_4 lv).mono (CoreArithmeticNs1418.up le_rfl)⟩
  rw [CoreArithmeticNs1418.abs_le_lem_1444, CoreArithmeticNs1418.abs_le_lem_1444] at h
  exact ⟨tac_step_4.mono (CoreArithmeticNs1418.up le_rfl), h⟩
end PureShimura.CoreArithmeticNs3740.T
namespace PureShimura.CoreArithmeticNs3740.U
open Matrix Complex
open MatrixLinearNs2372 (ArtinGaloisNs1088 AbelianHeightsNs14 artinGaloisDef_1040 absDef_314 artinGaloisDef_132 matrixDef_792 toR PolynomialRingsNs660 matrix_linear_eq_lem_7998 abelian_heights_eq_lem_1568 matrixMatrixDef_250 matrix_linear_eq_zero_of_mvpoly_poly_lem_124)
open W (artin_galois_iff_lem_86 coreArithmeticDef_224 SchemesCurvesNs450 norm_integral_eq_of_measurable_lem IsPolynomialRingsNeZeroPred)
open CombinatoricsGraphNs1064 (matrixMatrixDef_4 IsAbsPropPred2)
open CombinatoricsGraphNs1064.Y (grw coreArithmeticDef_292 card_exists_lem_116 core_arithmetic_eq_lem_9512 artinGaloisDef_1432)
open CombinatoricsGraphNs1064.P (core_arithmetic_mem_lem_812)
open R (contDef_18 complex_analytic_eq_lem_734)
open H (artinGaloisDef_260 IsArtinGaloisLtPred22 G IsCoreArithmeticExistsPred90 prod_eq_lem_152 combinatorics_graph_le_lem_2564 combinatorics_graph_ne_zero_lem_238)
open N (IsTensorLiouvilleMemPred2)
open MatrixLinearNs1676.MatrixLinearNs2118 (core_arithmetic_iff_lem_556 polynomial_rings_eq_lem_90)
open scoped N.CoreArithmeticNs3758
theorem artin_galois_eq_lem_812 (red : IsArtinGaloisExistsPred504) (sg : IsMvpolyPolyDerivExistsPred10) (up : IsMatrixLinearExistsPred414) : PureShimuraBounds.MatrixLinearNs1876.IsNormExistsPred76 := fun g M 𝒯 L₀ D r τ B q p b 𝒥 s h mvpolyPolyDef_720 Γ Y k f L hf => by
  have M0 := L₀.1
  obtain ⟨Γ₁, Y₁, L₁, u⟩ := core_arithmetic_mem_lem_1116 up s h one_pos
  obtain ⟨R, -, hR⟩ := card_exists_lem (core_arithmetic_eq_lem_19992 L L₁)
  obtain ⟨c, PP, c0, r1⟩ := red D
  choose 𝒞 f1 f2 using fun P => sg D P c c0
  choose S C s1 s2 using artin_galois_eq_lem_7100 h mvpolyPolyDef_720 L hf
  obtain ⟨C', hC⟩ := (((R.finite_toSet.preimage (f := ((↑) : D.core_arithmetic_eq_of_matrix_lem_476 3 → _)) Subtype.val_injective.injOn).prod
    (PP.finite_toSet.biUnion fun P _ => f1 P)).image fun z => C (coreArithmeticDef_292 artinGaloisDef_260 (polynomial_rings_eq_lem_90 z.1.2) z.2)).bddAbove
  obtain ⟨ε, e0, _, -, linear_recurrence_eq_lem_476⟩ := derivDef_82 L₀
  obtain ⟨C₀, c1, e⟩ := mvpolyPolyDef_720.norm_integral_eq_of_measurable_lem
  refine ⟨√(|C'| / (ε ^ (b * k) * C₀ ^ k)), fun y m => ?_⟩
  obtain ⟨γ, g1, P, g2, coreArithmeticDef_2204⟩ := r1 y m
  obtain ⟨a, a1, t, t0, x, a2, a3⟩ := f2 P _ coreArithmeticDef_2204
  obtain ⟨δ, d1, d2, d3⟩ := hR γ g1
  obtain ⟨ε', -, core_arithmetic_le_lem_3474⟩ := u _ d3.2
  have linear_recurrence_eq_lem_486 := (s2 (coreArithmeticDef_292 artinGaloisDef_260 (polynomial_rings_eq_lem_90 d2) a) (arithmeticAction δ (arithmeticAction γ y)) ⟨t, t0, arithmeticAction δ x, Set.mem_image_of_mem _ a2, (CombinatoricsGraphNs1064.Y.core_arithmetic_eq_lem_2210 artinGaloisDef_260 (polynomial_rings_eq_lem_90 d2) a _).symm.subst
    (motive := fun Z => D.SchemesCurvesNs116 Z _ _) (CombinatoricsGraphNs1064.Y.core_arithmetic_prop_lem_3974 artinGaloisDef_260 (polynomial_rings_eq_lem_90 d2) a _ (a.matrix_linear_exists_lem_198.2 a2) a3).2⟩).trans
    ((hC ⟨(⟨δ, d2⟩, a), ⟨d1, Set.mem_biUnion g2 a1⟩, rfl⟩).trans (le_abs_self _))
  have linear_recurrence_eq_lem_500 := (linear_recurrence_eq_lem_476 _ (matrix_linear_mem_lem_2426 ε' (core_arithmetic_eq_lem_3370 h m))).1 _ (s1 (coreArithmeticDef_292 artinGaloisDef_260 (polynomial_rings_eq_lem_90 d2) a))
  rw [← CombinatoricsGraphNs1064.P.core_arithmetic_eq_lem_24950, MatrixLinearNs1676.MatrixLinearNs2118.core_arithmetic_eq_lem_5260 H.combinatoricsGraphDef_36 (L.1 d3.1) m ((core_arithmetic_iff_lem_556.1 hf).2 _ d3.1 _ m), core_arithmetic_le_lem_3474 y m, H.finrank_abs_zmod_eq_lem] at linear_recurrence_eq_lem_486
  rw [norm_eq_lem_282 L₀ _ (core_arithmetic_eq_lem_3370 h m)] at linear_recurrence_eq_lem_500
  generalize SchemesCurvesNs400 (MatrixLinearNs2372.arithmeticAction ε'.1 (τ y)) (S (coreArithmeticDef_292 artinGaloisDef_260 (polynomial_rings_eq_lem_90 d2) a)) = w at linear_recurrence_eq_lem_486 linear_recurrence_eq_lem_500
  haveI : Nonempty (MatrixLinearNs2372.MatrixLinearNs1568 g M) := ⟨fun _ => ⟨0, M0⟩⟩
  have matrixLinearDef_936 := combinatorics_graph_le_lem_2564 m
  have n0 := (core_arithmetic_eq_lem_3370 h m).2.det_pos
  refine (abs_le_of_sq_le_sq' ?_ (by positivity)).2.trans (mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (by positivity)
    (core_arithmetic_eq_lem_310 (matrix_linear_eq_zero_of_mvpoly_poly_lem_124 M (τ y)) (𝒥 y) (2 * b)) k) (Real.sqrt_nonneg _))
  rw [mul_pow, Real.sq_sqrt (by positivity), div_mul_eq_mul_div, le_div_iff₀ (by positivity)]
  refine le_of_mul_le_mul_right ?_ (pow_pos matrixLinearDef_936 (p * k))
  calc _ = ‖f y‖ ^ 2 * matrixMatrixDef_4 D y ^ (p * k) * ε ^ (b * k) * C₀ ^ k := by ring
    _ ≤ ‖f y‖ ^ 2 * matrixMatrixDef_4 D y ^ (p * k) * (nu_2 M (τ y) * w) ^ (b * k) * C₀ ^ k := by gcongr
    _ = ‖f y‖ ^ 2 * matrixMatrixDef_4 D y ^ (p * k) * w ^ (b * k) * (nu_2 M (τ y) ^ (b * k) * C₀ ^ k) := by ring
    _ ≤ |C'| * (nu_2 M (τ y) ^ (b * k) * C₀ ^ k) := mul_le_mul_of_nonneg_right linear_recurrence_eq_lem_486 (by rw [nu_2]; positivity)
    _ = |C'| * ‖matrix_linear_eq_zero_of_mvpoly_poly_lem_124 M (τ y)‖ ^ (4 * b * k) * (C₀ * ((τ y).map im).det ^ b) ^ k := by rw [nu_2]; ring
    _ = _ := by rw [← e y (val_lt_lem_18 m)]; ring
end PureShimura.CoreArithmeticNs3740.U
