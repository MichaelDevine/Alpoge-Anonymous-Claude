import Proofs.MatrixLinear.BMatrixLinearExpansion
import Proofs.MatrixLinear.RLinearRecurrenceEq
import Proofs.CombinatoricsGraph.MatrixLinearNs434AbsSumLe

set_option autoImplicit false
noncomputable section
namespace PureShimuraBounds.B.MatrixLinearNs434
open Matrix PureShimura PureShimura.L PureShimura.CoreArithmeticNs3740 PureShimura.CoreArithmeticNs3740.R
open MatrixLinearNs2372 (ArtinGaloisNs1088 AbelianHeightsNs14 artinGaloisDef_1040 absDef_314 artinGaloisDef_132 matrixMatrixDef_250 matrixMatrixDef_80 PolynomialRingsNs660 matrix_linear_eq_lem_7998 abelian_heights_eq_lem_1568)
open CoreArithmeticNs1418 (E Le)
open W (SchemesCurvesNs450 artin_galois_iff_lem_86)
open MatrixLinearNs2372.MatrixLinearNs1854.T (matrix_eq_lem_2440 matrix_mem_lem_2 matrix_eq_lem_1104)
variable {g R : ℕ}

theorem matrix_linear_eventually_lem_2 {σ : ArtinGaloisNs1088 g} (h : σ ∈ absDef_314 g) (IsMatrixSumEqPred2 : (matrixMatrixDef_250 σ)ᵀ = matrixMatrixDef_250 σ) {W : AbelianHeightsNs14 g ℝ} (s : PolynomialRingsNs660 W) :
    (matrixMatrixDef_250 σ)⁻¹ * Wᵀ * matrixMatrixDef_250 σ = artinGaloisDef_132 σ * W * artinGaloisDef_132 σ := ext_iff_trace_mul_right.2 fun Y => by
  rw [← MatrixLinearNs2372.MatrixLinearNs1854.T.matrix_linear_eventually_lem_2 matrix_linear_eq_lem_7998 h s, ← trace_transpose (Yᵀ * _)]
  simp only [transpose_mul, transpose_transpose, IsMatrixSumEqPred2, mul_assoc]
theorem core_arithmetic_lt_lem_330 (witt_subspace_eq_lem_3180 : MatrixLinearNs2372.IsAbsExistsPred98) (witt_subspace_le_lem_560 : MatrixLinearNs2372.SubmoduleMatrixCardStruct8) (b : CoreArithmeticNs1418.ContainsSpecialLinear R) (matrix_linear_exists_lem_470 : IsMatrixLinearExistsPred262 g R) (matrixDef_32 : g ≤ R) : ∀ σ ∈ absDef_314 g, ∃ δ : MatrixLinearNs2372.IsMultiplicativeSpectrumPoint g,
    ∀ (ι : Type) (A : ι → AbelianHeightsNs14 g ℤ) (ν : ℝ), 0 < ν → (∀ u, PolynomialRingsNs660 (matrixMatrixDef_80 (A u)) ∧ val_iff_lem_8 (artinGaloisDef_132 σ) (matrixMatrixDef_80 (A u)) ≤ ν ∧
      artinGaloisDef_132 σ * matrixMatrixDef_80 (A u) * artinGaloisDef_132 σ ∈ Submodule.span ℝ (Set.range fun u => matrixMatrixDef_80 (A u))) →
        ∀ u i j, |((δ.1 * A u * δ⁻¹.1) i j : ℝ)| ≤ E 7 R * ν := fun σ hσ => by
  obtain ⟨c, c0, c1, matrix_linear_exists_lem_470⟩ := matrix_linear_exists_lem_470
  obtain ⟨a, a1, a0, witt_subspace_eq_lem_3180⟩ := witt_subspace_eq_lem_3180 g c c0 R b matrixDef_32 c1
  obtain ⟨C, C1, witt_subspace_le_lem_560⟩ := witt_subspace_le_lem_560 (artinGaloisDef_1040 g) a a0 (E 2 R) (b.E 2) (by
    rw [Fintype.card_sum, Fintype.card_fin]
    exact CoreArithmeticNs1418.matrix_linear_eq_lem_192 b (Le.add (.coreArithmeticDef_56 (CoreArithmeticNs1418.core_arithmetic_le_lem_5026 1 matrixDef_32)) (.coreArithmeticDef_56 (CoreArithmeticNs1418.core_arithmetic_le_lem_5026 1 matrixDef_32)))) a1
  rw [CoreArithmeticNs1418.abs_le_lem_1444] at C1
  obtain ⟨δ, r⟩ := matrix_linear_exists_lem_470 σ hσ
  refine ⟨δ, fun ι A ν h_lt_hyp_206 h u i j => le_trans ?_ (mul_le_mul_of_nonneg_right C1 h_lt_hyp_206.le)⟩
  have w := (witt_subspace_eq_lem_3180 _ r).1
  have t : ∀ u, matrixMatrixDef_80 (δ.1 * A u * δ⁻¹.1) = matrixMatrixDef_80 δ.1 * matrixMatrixDef_80 (A u) * matrixMatrixDef_80 δ⁻¹.1 := fun u => by rw [matrix_eq_lem_2440, matrix_eq_lem_2440]
  have k : ∀ u, (matrixMatrixDef_250 (MatrixLinearNs2372.arithmeticAction δ.1 σ))⁻¹ * (matrixMatrixDef_80 (δ.1 * A u * δ⁻¹.1))ᵀ * matrixMatrixDef_250 (MatrixLinearNs2372.arithmeticAction δ.1 σ) =
      matrixMatrixDef_80 δ.1 * (artinGaloisDef_132 σ * matrixMatrixDef_80 (A u) * artinGaloisDef_132 σ) * matrixMatrixDef_80 δ⁻¹.1 := fun u => by
    rw [t, matrix_linear_eventually_lem_2 r.1 w.1 (MatrixLinearNs2372.MatrixLinearNs1854.T.matrix_linear_eq_lem_10682 δ (h u).1), MatrixLinearNs2372.MatrixLinearNs1854.T.matrix_linear_eq_lem_13876 abelian_heights_eq_lem_1568 δ hσ]
    simp only [mul_assoc, ← mul_assoc (matrixMatrixDef_80 δ⁻¹.1) (matrixMatrixDef_80 δ.1), matrix_mem_lem_2, one_mul]
  refine witt_subspace_le_lem_560 _ _ ν (Set.range fun u => δ.1 * A u * δ⁻¹.1) w h_lt_hyp_206 ?_ _ ⟨u, rfl⟩ ?_ i j
  · rintro _ ⟨u, rfl⟩
    refine le_trans (le_of_eq ?_) (h u).2.1
    show ((matrixMatrixDef_80 (δ.1 * A u * δ⁻¹.1))ᵀ * _ * matrixMatrixDef_80 (δ.1 * A u * δ⁻¹.1) * _).trace = _
    rw [trace_mul_comm, ← mul_assoc, ← mul_assoc, k, t, ← mul_assoc, trace_mul_comm _ (matrixMatrixDef_80 δ⁻¹.1), val_iff_lem_8]
    simp only [mul_assoc, ← mul_assoc (matrixMatrixDef_80 δ⁻¹.1) (matrixMatrixDef_80 δ.1), matrix_mem_lem_2, one_mul]
  · show _ * (matrixMatrixDef_80 (δ.1 * A u * δ⁻¹.1))ᵀ * _ ∈ _
    rw [k]
    exact Submodule.mem_comap.1 ((Submodule.span_le (p := Submodule.comap
      (LinearMap.mulRight ℝ (matrixMatrixDef_80 δ⁻¹.1) ∘ₗ LinearMap.mulLeft ℝ (matrixMatrixDef_80 δ.1)) _)).2 (by
        rintro _ ⟨v, rfl⟩
        exact Submodule.subset_span ⟨_, ⟨v, rfl⟩, t v⟩) (h u).2.2)
theorem card_exists_lem {G ι : Type} [Group G] [Fintype ι] (H K : Subgroup G) (P : ℕ) (d : K → ι → ℤ) (b : ∀ a i, |(d a i : ℝ)| ≤ P)
    (k : ∀ a b, d a = d b → a.1 * b.1⁻¹ ∈ H) :
    ∃ T : Finset G, T.card ≤ (2 * P + 1) ^ Fintype.card ι ∧ ∀ γ ∈ K, ∃ t ∈ T, t⁻¹ * γ ∈ H := by
  classical
  obtain ⟨core_arithmetic_le_lem_4728, core_arithmetic_le_lem_2850⟩ := IsArtinGaloisLtPred2 H K P d b k
  have : Finite (K ⧸ H.subgroupOf K) := Nat.finite_of_card_ne_zero core_arithmetic_le_lem_4728.ne'
  have := Fintype.ofFinite (K ⧸ H.subgroupOf K)
  refine ⟨Finset.univ.image fun p : K ⧸ H.subgroupOf K => (p.out : K).1,
    Finset.card_image_le.trans (Nat.card_eq_fintype_card.symm.trans_le core_arithmetic_le_lem_2850), fun γ m => ⟨_, Finset.mem_image_of_mem _
      (Finset.mem_univ (QuotientGroup.mk ⟨γ, m⟩)), ?_⟩⟩
  exact (QuotientGroup.eq (s := H.subgroupOf K)).1 (QuotientGroup.out_eq' (QuotientGroup.mk (⟨γ, m⟩ : K)))
theorem matrix_linear_le_lem_378 {D : PolynomialRingsNs280} {B : ℕ} {q : ℚ} {l : CoreArithmeticNs1920 D.n ℚ} {r : Fin D.n → AbelianHeightsNs14 g ℚ} {τ : IsPolynomialRingsEqPred490 D.n ℝ → ArtinGaloisNs1088 g} {y : IsPolynomialRingsEqPred490 D.n ℝ}
    (h : ConvexMeasureNs1758 D l r τ B q) (fx : ∀ v, artin_galois_iff_lem_86 l *ᵥ v = v) (hy : y ∈ SchemesCurvesNs450 D (artin_galois_iff_lem_86 l)) (v : IsPolynomialRingsEqPred490 D.n ℝ) :
    artinGaloisDef_132 (τ y) * contDef_18 r v * artinGaloisDef_132 (τ y) = contDef_18 r (-(v + (2 : ℝ) • ad D.L ℝ y *ᵥ ad D.L ℝ y *ᵥ v)) := by
  rw [map_neg, map_add, map_smul, ← matrix_linear_eq_lem_2952 h hy (fx (ad D.L ℝ y *ᵥ v))]
  exact matrix_linear_prop_lem_218 ((matrix_linear_eq_lem_7998 g).1 _ (sumDef_8 h hy)).1 (matrix_linear_eq_lem_2952 h hy (fx v))

end PureShimuraBounds.B.MatrixLinearNs434
