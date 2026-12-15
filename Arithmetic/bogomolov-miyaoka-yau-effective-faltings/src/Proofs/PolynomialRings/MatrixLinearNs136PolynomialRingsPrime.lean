import Proofs.PolynomialRings.MatrixLinearNs136ArtinGalois50
import Proofs.AbelianHeights.CoreArithmeticNs1714LogHeightLe

noncomputable section

namespace Arithmetic2.MatrixLinearNs136

open AbcStatement NumberField Height MvPolynomial Module Matrix Arithmetic2.V Arithmetic2.V.EffectiveForm Arithmetic2.V.EffectiveForm.Field Arithmetic2.V.MatrixLinearNs1664
open Arithmetic2.V.MatrixLinearNs1664.TensorLiouvilleTellNs Arithmetic2.V.MatrixLinearNs768
open Fintype (card)

namespace PolynomialRingsNs2180

theorem polynomial_rings_prop_of_prime_lem_52 {Φ τ : Type} {E : Finset Nat.Primes} {Λ Λ' : ℝ} {f : Φ → ℚ} {m : Φ → τ → ℚ}
    (h : IsPadicNormPadicValExpExistsPred E Λ f m) (hΛ : Λ ≤ Λ') : IsPadicNormPadicValExpExistsPred E Λ' f m :=
  ⟨fun φ a => (h.1 φ a).trans (Real.exp_le_exp.2 hΛ), h.2⟩

theorem polynomial_rings_eq_of_prime_lem_42 {Φ τ τ' : Type} {E : Finset Nat.Primes} {Λ : ℝ} {f : Φ → ℚ} {m : Φ → τ → ℚ}
    (h : IsPadicNormPadicValExpExistsPred E Λ f m) (σ : τ' → τ) : IsPadicNormPadicValExpExistsPred E Λ f fun φ => m φ ∘ σ := by
  refine ⟨fun φ a => h.1 φ (σ a), fun q => ?_⟩
  obtain ⟨ρ, h0, h1, h2⟩ := h.2 q
  exact ⟨ρ ∘ σ, fun hq => by rw [h0 hq]; rfl, fun a => h1 (σ a), fun φ a => h2 φ (σ a)⟩

theorem fin_place_log_le_lem (E : Finset Nat.Primes) : 0 ≤ mass_2 E :=
  Finset.sum_nonneg fun q _ => Real.log_nonneg (by exact_mod_cast q.prop.one_lt.le)

theorem polynomial_rings_le_lem_1758 {g s : ℕ} {J : ℝ} (hs : s ≤ g) (matrix_eq_zero_lem_168 : 2 * ((g : ℝ) + 1) * (g + 1) ≤ J) :
    J / (((4 * g + 2 : ℕ) : ℝ) + 1) + s ≤ J / (g + 1) := by
  have hs' : (s : ℝ) ≤ g := by exact_mod_cast hs
  have hg : (0 : ℝ) ≤ g := Nat.cast_nonneg g
  have h1 : (0 : ℝ) < ((4 * g + 2 : ℕ) : ℝ) + 1 := by positivity
  have h2 : (0 : ℝ) < g + 1 := by positivity
  rw [div_add' _ _ _ h1.ne', div_le_div_iff₀ h1 h2]
  push_cast
  have h3 : (s : ℝ) * (4 * g + 3) * (g + 1) ≤ g * (4 * g + 3) * (g + 1) := by
    have : (0 : ℝ) ≤ (4 * g + 3) * (g + 1) := by positivity
    nlinarith
  have h4 : (g : ℝ) * (4 * g + 3) * (g + 1) ≤ 2 * (g + 1) * (g + 1) * (3 * g + 2) := by
    have e : 2 * ((g : ℝ) + 1) * (g + 1) * (3 * g + 2) - g * (4 * g + 3) * (g + 1) =
        (g + 1) * (2 * g ^ 2 + 7 * g + 4) := by ring
    have : (0 : ℝ) ≤ (g + 1) * (2 * g ^ 2 + 7 * g + 4) := by positivity
    linarith
  have h5 : 2 * ((g : ℝ) + 1) * (g + 1) * (3 * g + 2) ≤ J * (3 * g + 2) :=
    mul_le_mul_of_nonneg_right matrix_eq_zero_lem_168 (by positivity)
  nlinarith

theorem discr_log_abs_le_lem_54 {G : ℕ → ℕ} (hG : CoreArithmeticNs3170 G) (g : ℕ) : 4 * g + 2 ≤ G^[1] g := by
  have h2 : (g + 2) ^ 2 ≤ (g + 2) ^ (g + 2) := Nat.pow_le_pow_right (by omega) (by omega)
  have h3 := hG.2 g
  simp only [Function.iterate_one]
  nlinarith

theorem polynomial_rings_le_lem_394 {G G' : ℕ → ℕ} (hL : Lift G G') {X : ComplexAnalyticNs64} {g : ℕ} {J : ℝ} (hd : X.IsMatrixLinearPropPred40 G' g J) :
    2 * ((g : ℝ) + 1) * (g + 1) ≤ J := by
  have hG := hL.1
  obtain ⟨g', hg', h_step_hyp_30148, -⟩ := hd.2.2
  have hk := discr_log_abs_le_lem_54 hG g
  have h1 : 2 * (g + 1) * (g + 1) ≤ G^[1 + 1] g := hG.tensor_liouville_le_lem_8 (by omega) (by omega)
  have h2 : G^[1 + 1] g ≤ G' g' := (hG.core_arithmetic_le_lem_2330 (by norm_num : 1 + 1 ≤ 99) hg').trans (hL.2 g')
  have h3 : (((2 * (g + 1) * (g + 1) : ℕ)) : ℝ) ≤ J := le_trans (by exact_mod_cast h1.trans h2) h_step_hyp_30148.1
  push_cast at h3
  linarith

theorem matrix_sum_eq_lem_36 {m s : ℕ} (t : Fin m → ℚ) (c : Fin m → Fin s → ℚ) (e : Matrix (Fin s) (Fin s) ℚ)
    (r : Fin (m + s) → ℚ) :
    reindex finSumFinEquiv finSumFinEquiv (fromBlocks (diagonal t) (Matrix.of c * e) 0 e) *ᵥ r =
      Sum.elim (fun k => t k * r (Fin.castAdd s k) + ∑ a, c k a * (e *ᵥ fun b => r (Fin.natAdd m b)) a)
        (e *ᵥ fun b => r (Fin.natAdd m b)) ∘ finSumFinEquiv.symm := by
  rw [reindex_apply, submatrix_mulVec_equiv, Equiv.symm_symm, fromBlocks_mulVec]
  congr 1
  have hl : r ∘ finSumFinEquiv ∘ Sum.inl = fun k => r (Fin.castAdd s k) := by
    funext k; simp
  have hr : r ∘ finSumFinEquiv ∘ Sum.inr = fun b => r (Fin.natAdd m b) := by
    funext b; simp
  rw [Function.comp_assoc, Function.comp_assoc, hl, hr]
  congr 1
  · funext k
    simp [← mulVec_mulVec, mulVec, dotProduct, diagonal_apply, ite_mul]
  · simp

theorem matrix_det_ne_zero_lem_60 {m s : ℕ} {t : Fin m → ℚ} (ht : ∀ k, t k ≠ 0) (c : Fin m → Fin s → ℚ)
    {e : Matrix (Fin s) (Fin s) ℚ} (he : e.det ≠ 0) :
    (reindex finSumFinEquiv finSumFinEquiv (fromBlocks (diagonal t) (Matrix.of c * e) 0 e)).det ≠ 0 := by
  rw [det_reindex_self, det_fromBlocks_zero₂₁, det_diagonal]
  exact mul_ne_zero (Finset.prod_ne_zero_iff.2 fun k _ => ht k) he

theorem sum_eq_of_matrix_det_lem_10 {s : ℕ} {e : Matrix (Fin s) (Fin s) ℚ} (he : e.det ≠ 0) (c : Fin s → ℚ) (r : Fin s → ℚ) :
    ∑ a, (c ᵥ* e⁻¹) a * (e *ᵥ r) a = ∑ a, c a * r a := by
  have hu : IsUnit e.det := isUnit_iff_ne_zero.2 he
  change dotProduct (c ᵥ* e⁻¹) (e *ᵥ r) = dotProduct c r
  rw [Matrix.dotProduct_mulVec, Matrix.vecMul_vecMul, Matrix.nonsing_inv_mul e hu, Matrix.vecMul_one]

end PolynomialRingsNs2180

open PolynomialRingsNs2180 in
theorem polynomial_rings_eq_lem_1474 : IsPolynomialRingsEqPred628 := by
  intro mono level approx G G' hL values lifts free X A E Φ g J hd hf coeff_ne_zero_of_val_lem
  have hG := hL.1
  have hg₁ : g ≤ 4 * g + 2 := by omega
  have hk := discr_log_abs_le_lem_54 hG g
  have hlift : ∀ n ≤ 99, ∀ b, G^[n] b ≤ G' b := fun n hn b => (hG.core_arithmetic_le_lem_2330 hn le_rfl).trans (hL.2 b)
  have hr : X.SchemesCurvesNs180 (4 * g + 2) (G (4 * g + 2)) J :=
    Arithmetic2.Variants.PolynomialRingsNs966.CoreArithmeticNs1714.ComplexAnalyticNs64.abelian_heights_prop_lem_410 X mono values hG hg₁ hk
      (fun b _ => hlift _ (by norm_num) b) hd
  have hd₁ : X.IsMatrixLinearPropPred40 G (4 * g + 2) J := mono G G' X g _ 1 J hG hg₁ hk (fun b _ => hlift _ (by norm_num) b) hd
  obtain ⟨Φ', h_step_hyp_48670, hsub⟩ := level X g Φ hd.1 hf
  have hmem : ∀ f ∈ Φ, f ∈ Φ' := fun f h_mem_hyp_4212 => hsub f h_mem_hyp_4212 (coeff_ne_zero_of_val_lem f h_mem_hyp_4212)
  choose t ht hc using lifts X A Φ' _ J hr h_step_hyp_48670
  obtain ⟨e, he, hp⟩ := free X E Φ _ J hd₁ (Arithmetic2.Variants.PolynomialRingsNs966.CoreArithmeticNs1714.artin_galois_prop_of_mvpoly_poly_lem_104 hf hg₁) coeff_ne_zero_of_val_lem
  have h_le_hyp_6862 := fin_place_log_le_lem E
  have happ : ∀ (k : Fin X.m) (w : Option Nat.Primes), ∃ c : Fin X.s → ℚ, ∀ φ : Φ,
      padicNormAbsPrimeDef w (t k * X.row A.deriv_sum_eq_of_coeff_lem φ (Fin.castAdd X.s k) + ∑ a, c a * (e *ᵥ X.row X.D φ) a) ≤
        bound (mass_2 E + J / (((4 * g + 2 : ℕ) : ℝ) + 1)) w := by
    intro k w
    obtain ⟨c', hc'⟩ := hc k w
    refine ⟨c' ᵥ* e⁻¹, fun φ => ?_⟩
    rw [sum_eq_of_matrix_det_lem_10 he]
    exact (hc' φ (hmem φ φ.2)).trans
      (Arithmetic2.Variants.PolynomialRingsNs966.CoreArithmeticNs1714.ComplexAnalyticNs64.core_arithmetic_le_lem_1612 (le_add_of_nonneg_left h_le_hyp_6862) w)
  obtain ⟨c, hcp⟩ := approx Φ (Fin X.m) (Fin X.s) E _ (fun f : Φ => X.z.val f)
    (fun f => e *ᵥ X.row X.D f) (fun f k => t k * X.row A.deriv_sum_eq_of_coeff_lem f (Fin.castAdd X.s k)) hp happ
  have core_arithmetic_eq_lem_15176 : ∀ f : Φ, (fun b => X.row A.deriv_sum_eq_of_coeff_lem f (Fin.natAdd X.m b)) = X.row X.D f := by
    intro f; funext b; simp [ComplexAnalyticNs64.row, A.vertical]
  refine ⟨_, matrix_det_ne_zero_lem_60 ht c he, ?_⟩
  have key : (fun f : Φ => reindex finSumFinEquiv finSumFinEquiv
      (fromBlocks (diagonal t) (Matrix.of c * e) 0 e) *ᵥ X.row A.deriv_sum_eq_of_coeff_lem f) =
      fun f : Φ => (Sum.elim (fun k => t k * X.row A.deriv_sum_eq_of_coeff_lem f (Fin.castAdd X.s k) +
        ∑ a, c k a * (e *ᵥ X.row X.D f) a) (e *ᵥ X.row X.D f)) ∘ finSumFinEquiv.symm := by
    funext f
    rw [matrix_sum_eq_lem_36, core_arithmetic_eq_lem_15176]
  have hs : X.s ≤ g := by have := hd.1.card_le; omega
  rw [key]
  refine polynomial_rings_prop_of_prime_lem_52 (polynomial_rings_eq_of_prime_lem_42 hcp finSumFinEquiv.symm) ?_
  have := polynomial_rings_le_lem_1758 hs (polynomial_rings_le_lem_394 hL hd)
  simp only [Fintype.card_fin]
  linarith

end Arithmetic2.MatrixLinearNs136
