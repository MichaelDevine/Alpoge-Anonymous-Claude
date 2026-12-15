module
public import Proofs.ArtinGalois.PolynomialRingsNs14Subst
public import Proofs.CoreArithmetic.EffectiveFormWittSubspaceLe

@[expose] public section

noncomputable section
namespace Arithmetic2.V.MatrixLinearNs768.PolynomialRingsNs14
open AbcStatement NumberField MvPolynomial Arithmetic2.V.EffectiveForm Arithmetic2.V.EffectiveForm.Field Arithmetic2.V.MatrixLinearNs768
open Fintype (card)

private theorem witt_subspace_prop_of_mvpoly_poly_lem_190 {σ : Type} {e e' : ℕ} {P : MvPolynomial σ ℤ} (h : e ≤ e') (hP : Bounded2 e P) :
    Bounded2 e' P :=
  ⟨hP.1.trans h, hP.2.trans (Nat.pow_le_pow_right (by norm_num) h)⟩

private theorem abelian_heights_prop_lem_178 {σ F : Type} [CommRing F] {e e' : ℕ} {t : σ → F} (h : e ≤ e')
    (ht : Exceptional e t) : Exceptional e' t := by
  obtain ⟨P, hP, hb, hz⟩ := ht
  exact ⟨P, hP, witt_subspace_prop_of_mvpoly_poly_lem_190 h hb, hz⟩

private theorem sum_le_lem_770 (x : ℚ) : 0 ≤ ht x :=
  div_nonneg (Height.zero_le_logHeight₁ x) (Nat.cast_nonneg _)

private theorem polynomial_rings_le_lem_1326 {X : ComplexAnalyticNs64} {g g' : ℕ} (h : g ≤ g') (hX : X.PolynomialRingsNs10 g) : X.PolynomialRingsNs10 g' := by
  have hX' : Sized2 g X.toPolynomialRingsNs44 X.y X.c X.w := hX
  exact ⟨hX'.indep, hX'.base, hX'.top, hX'.card_le.trans h, fun j => abelian_heights_prop_lem_178 h (hX'.size.1 j),
    fun l => abelian_heights_prop_lem_178 h (hX'.size.2.1 l), fun i => abelian_heights_prop_lem_178 h (hX'.size.2.2 i)⟩

private theorem abelian_heights_prop_lem_436 {X : ComplexAnalyticNs64} {g g' : ℕ} {J : ℝ} (h : g ≤ g') (matrix_eq_zero_lem_168 : 0 ≤ J) (hX : X.IsWittSubspaceLePred144 g J) :
    X.IsWittSubspaceLePred144 g' J := by
  have h_step_hyp_36114 : (g : ℝ) * J ≤ g' * J := mul_le_mul_of_nonneg_right (by exact_mod_cast h) matrix_eq_zero_lem_168
  exact ⟨fun l => (hX.1 l).trans h_step_hyp_36114, fun i => (hX.2 i).trans h_step_hyp_36114⟩

private theorem polynomial_rings_prop_of_mvpoly_poly_lem_168 {X : ComplexAnalyticNs64} {N N' : ℕ} {J : ℝ} (h : N ≤ N') (hX : X.ArtinGaloisNs60 N' J) : X.ArtinGaloisNs60 N J :=
  ⟨le_trans (by exact_mod_cast h) hX.1, fun k =>
    le_trans (mul_le_mul_of_nonneg_right (by exact_mod_cast h) (sum_le_lem_770 _)) (hX.2 k)⟩

private theorem abelian_heights_prop_lem_332 {X : ComplexAnalyticNs64} {e e' : ℕ} {r r' : ℝ} (he : e ≤ e') (hr : r ≤ r') (h : X.ArtinGaloisNs346 e r) :
    X.ArtinGaloisNs346 e' r' := by
  rcases h with h | ⟨P, hP, IsPolyCoeffNatDegLePred6, hc, hz⟩
  · exact Or.inl (abelian_heights_prop_lem_178 he h)
  · exact Or.inr ⟨P, hP, IsPolyCoeffNatDegLePred6.trans he, fun α => (hc α).trans hr, hz⟩

private theorem abelian_heights_prop_lem_52 {G : ℕ → ℕ} {X : ComplexAnalyticNs64} {τ : Type} {ω : τ → ℚ} {g g₀ e e₀ : ℕ} {J : ℝ}
    (hg : g ≤ g₀) (he : e₀ ≤ e) (h : X.IsWittSubspaceExistsPred204 G ω g₀ e₀ J) : X.IsWittSubspaceExistsPred204 G ω g e J := by
  obtain ⟨X', ε, g₁, hA, h₁, h₂, hD⟩ := h
  exact ⟨X', ε, g₁, hA, hg.trans h₁, h₂.trans he, hD⟩

private theorem log_abs_le_lem_174 {H : ℕ → ℕ} (hH : CoreArithmeticNs3170 H) (b : ℕ) : 4 * b + 4 ≤ H^[99] b := by
  have h₁ : (b + 2) ^ 2 ≤ H b := (Nat.pow_le_pow_right (by omega) (by omega)).trans (hH.2 b)
  have h₂ : H b ≤ H^[99] b := by simpa using hH.core_arithmetic_le_lem_2330 (i := 1) (j := 99) (by norm_num) (le_refl b)
  nlinarith

private def abelianHeightsDef_366 (X : ComplexAnalyticNs64) (τ : Type) [Fintype τ] : MatrixLinearStateNs (Fin X.s ⊕ τ) where
  γ := Fin X.m
  U := Finset.univ
  H := fun _ => 0
  T := Finset.univ
  R := fun _ => 0

private theorem abelian_heights_prop_lem_542 (X : ComplexAnalyticNs64) (τ : Type) [Fintype τ] {g : ℕ} (h : X.m ≤ g) :
    (abelianHeightsDef_366 X τ).PolynomialRingsNs10 g :=
  ⟨by rw [Fintype.card_eq_nat_card]; simpa [abelianHeightsDef_366] using h, fun _ => ⟨by simp [abelianHeightsDef_366], by simp [abelianHeightsDef_366]⟩,
    fun _ => ⟨by simp [abelianHeightsDef_366], by simp [abelianHeightsDef_366]⟩⟩

private theorem abelian_heights_eq_lem_1662 (X : ComplexAnalyticNs64) {τ : Type} [Fintype τ] (ω : τ → ℚ) :
    WittSubspaceWeightNs2 X ω (abelianHeightsDef_366 X τ) fun k => X.z.val (X.c (X.j k)) :=
  ⟨⟨⟨fun i hi => absurd (Finset.mem_univ i) hi, fun _ core_arithmetic_eq_lem_15176 _ => funext fun l => core_arithmetic_eq_lem_15176 l (Finset.mem_univ l)⟩,
      ⟨fun i hi => absurd (Finset.mem_univ i) hi, fun _ core_arithmetic_eq_lem_15176 _ => funext fun l => core_arithmetic_eq_lem_15176 l (Finset.mem_univ l)⟩⟩,
    fun _ => Finset.mem_univ _, ⟨Function.Embedding.refl _, fun _ => ⟨Finset.mem_univ _, rfl⟩⟩⟩

theorem core_arithmetic_eq_lem_20432 : IsArtinGaloisEqPred382 := by
  intro G H G' matrix_eq_zero_lem_168 level X g J τ _ ω hτ hω hD
  have hH := matrix_eq_zero_lem_168.1
  have h_le_hyp_10990 : ∀ b, jump H b ≤ G' b := fun b => by simpa using matrix_eq_zero_lem_168.2 b
  obtain ⟨hX, hT, g', hg', hS, hE⟩ := hD
  have h_lt_hyp_1466 : 0 ≤ J := le_trans (Nat.cast_nonneg _) hS.1
  have hcard : X.m + X.s ≤ g := by
    have hc := (show Sized2 g X.toPolynomialRingsNs44 X.y X.c X.w from hX).card_le
    simp only [Fintype.card_sum, Fintype.card_fin] at hc
    omega
  obtain ⟨E, h_step_hyp_46612⟩ : ∃ E, E = g' + H^[2 * g + 1] g := ⟨_, rfl⟩
  have h_le_hyp_1368 : ∀ d ≤ 2 * g, ∀ k, H^[d] g ≤ H^[k] E := fun d hd k =>
    ((hH.core_arithmetic_le_lem_2330 (by omega) le_rfl : H^[d] g ≤ H^[2 * g + 1] g).trans (by omega)).trans (hH.core_arithmetic_le_lem_262 k E)
  have h_le_hyp_11050 : ∀ k, g' ≤ H^[k] E := fun k => (show g' ≤ E by omega).trans (hH.core_arithmetic_le_lem_262 k E)
  have hsize : ∀ d ≤ 2 * g, H (H^[d] g) ≤ G' g := fun d hd => by
    rw [← Function.iterate_succ_apply' H d g]
    exact (hH.core_arithmetic_le_lem_3712 (by have := log_abs_le_lem_174 hH g; omega)).trans (h_le_hyp_10990 g)
  have h_eq_hyp_4880 : ∀ k ≤ 2 * g, H (H^[k] E) ≤ G' g' := fun k hk => by
    have h₁ : E ≤ H^[2 * g + 1 + 1] g' :=
      h_step_hyp_46612 ▸ hH.log_le_lem_14 (hH.core_arithmetic_le_lem_262 _ _) (hH.core_arithmetic_le_lem_2330 le_rfl hg')
    rw [← Function.iterate_succ_apply' H k E]
    refine (hH.core_arithmetic_le_lem_6198 (k + 1) h₁).trans ((hH.core_arithmetic_le_lem_3712 ?_).trans (h_le_hyp_10990 g'))
    have := log_abs_le_lem_174 hH g'
    omega
  have key : ∀ (k d : ℕ) (S : MatrixLinearStateNs (Fin X.s ⊕ τ)) (c : S.γ → ℚ), S.T.card ≤ k → d + k ≤ 2 * g →
      S.PolynomialRingsNs10 (H^[d] g) → WittSubspaceWeightNs2 X ω S c → (∀ j, (H (H^[k] E) : ℝ) * ht (c j) ≤ J) →
      X.IsWittSubspaceExistsPred204 G ω g (G' g) J := by
    intro k
    induction k with
    | zero =>
      intro d S c hk hd hSd hA hc
      have hgd := hH.core_arithmetic_le_lem_262 d g
      rcases level X (H^[d] g) (H^[0] E) J τ ω S c (polynomial_rings_le_lem_1326 hgd hX) (abelian_heights_prop_lem_436 hgd h_lt_hyp_1466 hT)
          (hτ.trans hgd) (fun t => (hω t).trans (mul_le_mul_of_nonneg_right (by exact_mod_cast hgd) h_lt_hyp_1466)) hSd hA
          (h_le_hyp_1368 d (by omega) 0) (polynomial_rings_prop_of_mvpoly_poly_lem_168 (h_eq_hyp_4880 0 (by omega)) hS) hc with
        hX' | hA' | ⟨S', c', -, -, -, hlt⟩
      · refine absurd (abelian_heights_prop_lem_332 (hsize d (by omega)) ?_ hX') hE
        exact div_le_div_of_nonneg_left h_lt_hyp_1466 (by positivity) (by exact_mod_cast Nat.add_le_add_right (h_le_hyp_11050 0) 1)
      · exact abelian_heights_prop_lem_52 hgd (hsize d (by omega)) hA'
      · omega
    | succ k ih =>
      intro d S c hk hd hSd hA hc
      have hgd := hH.core_arithmetic_le_lem_262 d g
      rcases level X (H^[d] g) (H^[k + 1] E) J τ ω S c (polynomial_rings_le_lem_1326 hgd hX) (abelian_heights_prop_lem_436 hgd h_lt_hyp_1466 hT)
          (hτ.trans hgd) (fun t => (hω t).trans (mul_le_mul_of_nonneg_right (by exact_mod_cast hgd) h_lt_hyp_1466)) hSd hA
          (h_le_hyp_1368 d (by omega) (k + 1)) (polynomial_rings_prop_of_mvpoly_poly_lem_168 (h_eq_hyp_4880 (k + 1) (by omega)) hS) hc with
        hX' | hA' | ⟨S', c', hS', hA', hc', hlt⟩
      · refine absurd (abelian_heights_prop_lem_332 (hsize d (by omega)) ?_ hX') hE
        exact div_le_div_of_nonneg_left h_lt_hyp_1466 (by positivity)
          (by exact_mod_cast Nat.add_le_add_right (h_le_hyp_11050 (k + 1)) 1)
      · exact abelian_heights_prop_lem_52 hgd (hsize d (by omega)) hA'
      · refine ih (d + 1) S' c' (by omega) (by omega) (by rw [Function.iterate_succ_apply']; exact hS') hA' ?_
        intro j
        rw [← Function.iterate_succ_apply' H k E]
        refine le_trans (mul_le_mul_of_nonneg_right ?_ (sum_le_lem_770 _)) (hc' j)
        linarith
  refine key (X.s + card τ) 0 (abelianHeightsDef_366 X τ) (fun k => X.z.val (X.c (X.j k)))
    (by simp [abelianHeightsDef_366]) (by omega) (abelian_heights_prop_lem_542 X τ (by simpa using (show X.m ≤ g by omega)))
    (abelian_heights_eq_lem_1662 X ω) fun j => ?_
  refine le_trans (mul_le_mul_of_nonneg_right ?_ (sum_le_lem_770 _)) (hS.2 (X.j j))
  exact_mod_cast h_eq_hyp_4880 _ (by omega)

end Arithmetic2.V.MatrixLinearNs768.PolynomialRingsNs14
