import Proofs.ArtinGalois.MatrixLinearNs1270PolynomialRings2
import Proofs.MatrixLinear.TStatementTypeBridge
import Proofs.MatrixLinear.MatrixLinearNs1854MatrixLinearExistsPart2

set_option autoImplicit false
noncomputable section
namespace PureShimura.MatrixLinearNs1270
open Matrix Complex MatrixLinearNs2372 MatrixLinearNs2372.MatrixLinearNs1854 IntermediateField
variable {g : ℕ}

open MatrixLinearNs2372.MatrixLinearNs1854.T in
theorem finrank_card_exists_lem (h2 : ArtinGaloisNs94) (d1 : IsArtinGaloisMemPred32) (f1 : MatrixLinearNs790.PolynomialRingsNs1186) {M : ℕ} {c : ℝ} {𝒯 : _} (b : Base g M c 𝒯) (hM : 0 < M) :
    ∃ C : ℕ, ∀ (τ : ArtinGaloisNs1088 g) (k : AlgClosureLoc10) (S : Finset (ArtinGaloisNs1088 g)), FiniteDimensional ℚ k → ex (1 / (8 * M ^ 2)) ∈ k →
      (∀ σ, ConvexMeasureConeNs2 k σ → ∃ (τ' : ArtinGaloisNs1088 g) (u : _) (γ : IsMultiplicativeSpectrumPoint g), SchemesCurvesNs244 σ τ τ' u ∧ arithmeticAction γ.1 τ' ∈ S) →
        ∃ k₁, k ≤ k₁ ∧ ArtinGaloisNs846 M k₁ τ ∧ Module.finrank ℚ k₁ ≤ Module.finrank ℚ k * (C * S.card) := by
  classical
  have SchemesCurvesNs582 : 0 < 8 * M ^ 2 := by positivity
  let F := (Finset.univ : Finset (MatrixLinearNs1568 g M → MatrixLinearNs1568 g M)) ×ˢ
    Fintype.piFinset fun _ : MatrixLinearNs1568 g M => Polynomial.nthRootsFinset (8 * M ^ 2) (1 : ℂ)
  refine ⟨F.card, fun τ k S hk hζ H => ?_⟩
  obtain ⟨_, _, -, m, -⟩ := H (RingEquiv.refl ℂ) fun _ _ => rfl
  obtain ⟨k₁, a1, a2, a3, polynomial_rings_le_lem_1128⟩ := f1 k (MatrixLinearNs1568 g M × MatrixLinearNs1568 g M) (fun p => artin_galois_eq_lem_56 M p.1 τ p.2) ((F ×ˢ S).image
    fun w p => w.1.2 p.2 * matrix_linear_eq_zero_of_mvpoly_poly_lem_124 M w.2 (w.1.1 p.2) / (w.1.2 p.1 * matrix_linear_eq_zero_of_mvpoly_poly_lem_124 M w.2 (w.1.1 p.1))) fun σ hσ => by
      obtain ⟨τ', u, γ, m, hS⟩ := H σ hσ
      obtain ⟨κ, h_ne_zero_hyp_520, v⟩ := m.val
      obtain ⟨π, ζ, matrix_linear_mem_lem_1776, -, matrix_linear_ne_zero_lem_38⟩ := b.mono γ
      obtain ⟨s, s1, s2⟩ := matrix_linear_ne_zero_lem_38 τ' m.tgt
      have s0 : s ≠ 0 := fun h => (((h2 g).2.1 γ).2 τ' m.tgt).1 (pow_eq_zero_iff SchemesCurvesNs582.ne' |>.1 (by
        rw [← s1, h, zero_pow (by positivity)]))
      choose f ξ x1 core_arithmetic_le_lem_5742 using fun c : MatrixLinearNs1568 g M => shift d1 hM m.tgt (u (2 * M ^ 2) *ᵥ fun i => (c i : ℕ))
      have k : ∀ c, σ (matrix_linear_eq_zero_of_mvpoly_poly_lem_124 M τ c) = κ / s * (ξ c / ζ (f c) * matrix_linear_eq_zero_of_mvpoly_poly_lem_124 M (arithmeticAction γ.1 τ') (π (f c))) := fun c => by
        have := v M _ (by positivity) dvd_rfl fun i => (c i : ℕ)
        have z0 : ζ (f c) ≠ 0 := fun h => by simpa [h, hM.ne'] using matrix_linear_mem_lem_1776 (f c)
        rw [core_arithmetic_le_lem_5742] at this
        rw [s2, show σ (matrix_linear_eq_zero_of_mvpoly_poly_lem_124 M τ c) = _ from this]
        field_simp
      refine Finset.mem_image.2 ⟨((fun c => π (f c), fun c => ξ c / ζ (f c)), arithmeticAction γ.1 τ'),
        Finset.mem_product.2 ⟨Finset.mem_product.2 ⟨Finset.mem_univ _, Fintype.mem_piFinset.2 fun c =>
          (Polynomial.mem_nthRootsFinset SchemesCurvesNs582 _).2 (by rw [div_pow, x1, matrix_linear_mem_lem_1776, div_one])⟩, hS⟩,
        funext fun p => ?_⟩
      rw [artin_galois_eq_lem_56, map_div₀, k, k, mul_div_mul_left _ _ (div_ne_zero h_ne_zero_hyp_520 s0)]
  exact ⟨k₁, a2, ⟨m.src, a1, a2 hζ, fun c₀ c => polynomial_rings_le_lem_1128 (c₀, c)⟩, a3.trans (Nat.mul_le_mul_left _
    (Finset.card_image_le.trans (Finset.card_product _ _).le))⟩

open MatrixLinearNs790 in
theorem artin_galois_exists_lem_954 (sqrtNormIntegralDef : ArtinGaloisNs94) (base : MatrixLinearNs2372.IsConvexMeasureEqPred2) (a1 : IsArtinGaloisExistsPred268) (polynomial_rings_le_lem_1128 : IsArtinGaloisMemPred24) (d : IsArtinGaloisMemPred32) (c2 : MatrixStruct112) (g : ℕ) :
    ConvexMeasureNs412 fun M => ∀ (τ : ArtinGaloisNs1088 g) k σ, ArtinGaloisNs846 M k τ → ConvexMeasureConeNs2 k σ → ∃ u, SchemesCurvesNs244 σ τ τ u ∧ MatrixLinearNs2372.TensorLiouvilleNs68 M (u M) 1 := by
  refine matrix_linear_le_lem_522 (matrix_linear_eq_lem_3854 (base g 1 one_pos) (a1 g)) ?_
  rintro M hM ⟨⟨val_fld_1812, 𝒯, B⟩, a1⟩ τ k σ hk hσ
  obtain ⟨τ', u, mk, l, hu, hl⟩ := a1 σ τ hk.1
  have z : IsPrimitiveRoot (ex (1 / (2 * M ^ 2))) (2 * M ^ 2) := by
    exact_mod_cast artin_galois_eq_lem_9808 (n := 2 * M ^ 2) (by positivity)
  rw [hσ _ (linear_recurrence_mem_of_coeff_val_lem hM hk.2.2.1 ((z.pow_eq_one_iff_dvd _).2 ⟨4, by ring⟩)), matrix_linear_eq_lem_6084] at hl
  have dl := (z.zpow_eq_one_iff_dvd (l - 1)).1 (by
    rw [zpow_sub_one₀ (z.ne_zero (by positivity)), ← hl, mul_inv_cancel₀ (z.ne_zero (by positivity))])
  have u1 : MatrixLinearNs2372.TensorLiouvilleNs68 (2 * M ^ 2) (u (2 * M ^ 2)) 1 := by
    rw [hu, ← fromBlocks_one]
    rintro (i | i) (j | j)
    · exact (dl.mul_right ((1 : Matrix _ _ ℤ) i j)).trans (dvd_of_eq (sub_one_mul _ _))
    all_goals simp [-fromBlocks_one]
  obtain ⟨κ, h_ne_zero_hyp_520, h⟩ := mk.val
  replace h : ∀ c, σ (matrix_linear_eq_zero_of_mvpoly_poly_lem_124 M τ c) = κ * matrix_linear_eq_zero_of_mvpoly_poly_lem_124 M τ' c := fun c => by
    have p := (c2 _ _ _ _ ((d g).2 τ' mk.tgt).1).1 M hM 0
    rw [matrix_linear_eq_zero_lem_934] at p
    rw [matrix_linear_eq_lem_14048 d hk.1, matrix_linear_eq_lem_14048 d mk.tgt, ← matrix_linear_eq_lem_10000 d hk.1, h M _ (by positivity) dvd_rfl, matrix_linear_eq_lem_10000 d mk.tgt, ← p, ← p]
    obtain ⟨m, hm⟩ := MatrixLinearNs790.matrix_eq_lem_1104.1 u1
    congr 2
    ext i
    rw [hm, add_mulVec, smul_mulVec, one_mulVec, zmodZmodDef, zmodZmodDef, Pi.add_apply, Pi.smul_apply, smul_eq_mul, Int.cast_add,
      Int.cast_mul, Int.cast_natCast (2 * M ^ 2), ZMod.natCast_self, zero_mul, add_zero]
  obtain ⟨T, hT, MatrixLinearNs2180⟩ := B.polynomial_rings_prop_of_mvpoly_poly_lem_412 τ hk.1
  obtain ⟨c₀, hc⟩ := Finset.card_pos.1 (B.card T hT ▸ (by positivity) : 0 < T.card)
  have n0 := Finset.prod_ne_zero_iff.1 MatrixLinearNs2180 c₀ hc
  have n1 := (map_ne_zero σ).2 n0
  obtain ⟨γ, hγ, rfl⟩ := B.sep τ' mk.tgt τ hk.1 ⟨κ * matrix_linear_eq_zero_of_mvpoly_poly_lem_124 M τ c₀ / σ (matrix_linear_eq_zero_of_mvpoly_poly_lem_124 M τ c₀), div_ne_zero (mul_ne_zero h_ne_zero_hyp_520 n0) n1, funext fun c => by
    have := hσ _ (hk.2.2.2 c₀ c)
    rw [artin_galois_eq_lem_56, map_div₀, h c, div_eq_div_iff n1 n0] at this
    rw [Pi.smul_apply, smul_eq_mul]
    field_simp
    linear_combination -this⟩
  have h_eq_hyp_5336 := (B.polynomial_rings_prop_of_mvpoly_poly_lem_702 γ hγ).imp (matrix_linear_eq_lem_9064 (val_fld_1812.mul_left 2)) (matrix_linear_eq_lem_9064 (val_fld_1812.mul_left 2))
  have core_arithmetic_le_lem_3474 : M ∣ 2 * M ^ 2 := (dvd_pow_self M two_ne_zero).mul_left 2
  have u4 := (matrix_zmod_iff_lem_8.1 (mk.core_arithmetic_ne_zero_lem_468 M _ (by positivity) core_arithmetic_le_lem_3474)).trans (matrix_zmod_iff_lem_8.1 (matrix_linear_eq_lem_9064 core_arithmetic_le_lem_3474 u1))
  have m1 := (polynomial_rings_le_lem_1128 g).1 σ _ _ _ _ _ _ mk ((polynomial_rings_le_lem_1128 g).2 γ τ' mk.tgt h_eq_hyp_5336)
  obtain e | e := (B.polynomial_rings_prop_of_mvpoly_poly_lem_702 γ hγ).imp (matrix_linear_eq_lem_9064 (Dvd.intro_left 2 rfl)) (matrix_linear_eq_lem_9064 (Dvd.intro_left 2 rfl))
  · exact ⟨_, m1, by simpa only [matrix_zmod_iff_lem_8, map_mul, u4, map_one, mul_one] using e⟩
  · have log_sum_prod_exists_lem := (polynomial_rings_le_lem_1128 g).2 ⟨-1, SymplecticGroup.neg_mem (one_mem _)⟩ _ hk.1 (.inr (matrix_zmod_iff_lem_8.2 rfl))
    rw [(sqrtNormIntegralDef g).1 (Subtype.val (⟨-1, _⟩ : IsMultiplicativeSpectrumPoint g)), show combinatoricsGraphDef_32 (-1 : AbelianHeightsNs14 g ℤ) = -1 from (matrix_eq_lem_1848 _).trans (congrArg _ matrix_eq_lem_88),
      ((sqrtNormIntegralDef g).2.2.1 _).2] at log_sum_prod_exists_lem
    exact ⟨_, (polynomial_rings_le_lem_1128 g).1 σ _ _ _ _ _ _ m1 log_sum_prod_exists_lem, by
      simp only [matrix_zmod_iff_lem_8, map_mul, u4, matrix_zmod_iff_lem_8.1 e, map_one, map_neg, mul_one, neg_mul_neg]⟩

theorem artin_galois_exists_of_finrank_card_lem (l1 : coefficientNorm) (sqrtNormIntegralDef : ArtinGaloisNs94) (base : MatrixLinearNs2372.IsConvexMeasureEqPred2) (a1 : IsArtinGaloisExistsPred268) (cont_sum_eq_lem_2 : IsArtinGaloisMemPred32) (c2 : MatrixLinearNs790.MatrixStruct112) (f1 : MatrixLinearNs790.PolynomialRingsNs1186) (g : ℕ) :
    ∃ C : ℕ, ∀ (k : AlgClosureLoc10) (τ : ArtinGaloisNs1088 g) (S : Finset (ArtinGaloisNs1088 g)), FiniteDimensional ℚ k →
      (∀ σ : ℂ ≃+* ℂ, (∀ a ∈ k, σ a = a) → ∃ (τ' : ArtinGaloisNs1088 g) (u : _) (γ : IsMultiplicativeSpectrumPoint g), SchemesCurvesNs244 σ τ τ' u ∧ arithmeticAction γ.1 τ' ∈ S) →
        ∃ k' : AlgClosureLoc10, k ≤ k' ∧ FiniteDimensional ℚ k' ∧ Module.finrank ℚ k' ≤ C * Module.finrank ℚ k * S.card ∧
          ∀ σ : ℂ ≃+* ℂ, (∀ a ∈ k', σ a = a) → ∃ v, SchemesCurvesNs244 σ τ τ v ∧ MatrixLinearNs2372.TensorLiouvilleNs68 3 (v 3) 1 := by
  obtain ⟨M₀, h0, H⟩ := matrix_linear_eq_lem_3854 (base g 1 one_pos) (artin_galois_exists_lem_954 sqrtNormIntegralDef base a1 (CoreArithmeticNs4000.core_arithmetic_eq_lem_4188 l1 sqrtNormIntegralDef) cont_sum_eq_lem_2 c2 g)
  have hM : 0 < 3 * M₀ := by omega
  obtain ⟨⟨-, 𝒯, b⟩, coreArithmeticDef_2204⟩ := H _ hM (Dvd.intro_left 3 rfl)
  have d3 : 3 ∣ 3 * M₀ := Dvd.intro _ rfl
  generalize 3 * M₀ = M at *
  obtain ⟨C, matrix_linear_lt_lem_352⟩ := finrank_card_exists_lem sqrtNormIntegralDef cont_sum_eq_lem_2 f1 b hM
  have core_arithmetic_eq_of_matrix_lem_184 : IsIntegral ℚ _ := ((artin_galois_eq_lem_1596 hM).isIntegral (by positivity)).tower_top
  have := adjoin.finiteDimensional core_arithmetic_eq_of_matrix_lem_184
  refine ⟨Module.finrank ℚ ℚ⟮ex (1 / (8 * M ^ 2))⟯ * C, fun k τ S f h => ?_⟩
  obtain ⟨k₁, a, b, c⟩ := matrix_linear_lt_lem_352 τ (ℚ⟮ex (1 / (8 * M ^ 2))⟯ ⊔ k) S inferInstance (le_sup_left (b := k) (mem_adjoin_simple_self _ _))
    fun σ s => h σ fun a m => s a (le_sup_right (b := k) m)
  refine ⟨k₁, le_sup_right.trans a, b.2.1, c.trans ?_, fun σ s => ?_⟩
  · exact (Nat.mul_le_mul_right _ (finrank_sup_le _ k)).trans (le_of_eq (by ring))
  · obtain ⟨v, x, y⟩ := coreArithmeticDef_2204 τ k₁ σ b s
    exact ⟨v, x, matrix_zmod_iff_lem_8.2 ((matrix_zmod_iff_lem_8.1 (x.core_arithmetic_ne_zero_lem_468 3 M hM d3)).trans (matrix_zmod_iff_lem_8.1 (matrix_linear_eq_lem_9064 d3 y)))⟩

end PureShimura.MatrixLinearNs1270
