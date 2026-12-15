module
public import Proofs.ArtinGalois.PolynomialRingsNs14Subst
public import Proofs.CoreArithmetic.EffectiveFormWittSubspaceLe

@[expose] public section

noncomputable section
namespace Arithmetic2.V.MatrixLinearNs768.PolynomialRingsNs14
open AbcStatement NumberField MvPolynomial Arithmetic2.V.EffectiveForm Arithmetic2.V.EffectiveForm.Field
open Fintype (card)

private theorem witt_subspace_prop_of_mvpoly_poly_lem_190 {g g' : ℕ} {σ : Type} {P : MvPolynomial σ ℤ} (h : g ≤ g') (hP : Bounded2 g P) :
    Bounded2 g' P :=
  ⟨hP.1.trans h, hP.2.trans (Nat.pow_le_pow_right (by norm_num) h)⟩

private theorem abelian_heights_prop_lem_178 {e e' : ℕ} {σ F : Type} [CommRing F] {t : σ → F} (h : e ≤ e')
    (ht : Exceptional e t) : Exceptional e' t :=
  let ⟨H, h0, hb, hz⟩ := ht
  ⟨H, h0, witt_subspace_prop_of_mvpoly_poly_lem_190 h hb, hz⟩

private theorem polynomial_rings_le_lem_1770 {σ : Type} {S : MatrixLinearStateNs σ} {g g' : ℕ} (h : g ≤ g') (hS : S.PolynomialRingsNs10 g) : S.PolynomialRingsNs10 g' :=
  ⟨hS.1.trans h, fun j => witt_subspace_prop_of_mvpoly_poly_lem_190 h (hS.2.1 j), fun i => witt_subspace_prop_of_mvpoly_poly_lem_190 h (hS.2.2 i)⟩

private theorem matrix_linear_eq_lem_11470 {X : ComplexAnalyticNs64} {g g' : ℕ} (h : g ≤ g') (hX : X.PolynomialRingsNs10 g) : X.PolynomialRingsNs10 g' where
  indep := hX.indep
  base := hX.base
  top := hX.top
  card_le := hX.card_le.trans h
  size := ⟨fun j => abelian_heights_prop_lem_178 h (hX.size.1 j), fun l => abelian_heights_prop_lem_178 h (hX.size.2.1 l),
    fun i => abelian_heights_prop_lem_178 h (hX.size.2.2 i)⟩

private theorem abelian_heights_prop_lem_436 {X : ComplexAnalyticNs64} {g g₁ : ℕ} {J : ℝ} (h : g ≤ g₁) (matrix_eq_zero_lem_168 : 0 ≤ J) (hX : X.IsWittSubspaceLePred144 g J) :
    X.IsWittSubspaceLePred144 g₁ J := by
  have hg : (g : ℝ) * J ≤ g₁ * J := mul_le_mul_of_nonneg_right (by exact_mod_cast h) matrix_eq_zero_lem_168
  exact ⟨fun l => (hX.1 l).trans hg, fun i => (hX.2 i).trans hg⟩

private theorem abelian_heights_prop_lem_332 {X : ComplexAnalyticNs64} {e e' : ℕ} {r r' : ℝ} (he : e ≤ e') (hr : r ≤ r') (h : X.ArtinGaloisNs346 e r) :
    X.ArtinGaloisNs346 e' r' := by
  unfold ComplexAnalyticNs64.ArtinGaloisNs346 at h ⊢
  rcases h with h | ⟨H, h0, hd, hc, hz⟩
  · exact Or.inl (abelian_heights_prop_lem_178 he h)
  · exact Or.inr ⟨H, h0, hd.trans he, fun α => (hc α).trans hr, hz⟩

private theorem sum_le_lem_770 (x : ℚ) : 0 ≤ ht x := by unfold ht; positivity

private theorem polynomial_rings_le_lem_1548 {q e m N J s : ℝ} (hN : 0 < N) (h_le_hyp_5224 : N ≤ J) (hs : s * N ≤ m * J)
    (hq : 0 < q) (he : 0 ≤ e) (hA : q * e * (m + 1) ≤ N) : e * (1 + s) ≤ J / q := by
  rw [le_div_iff₀ hq]
  have matrix_eq_zero_lem_168 : 0 ≤ J := hN.le.trans h_le_hyp_5224
  have h1 : e * (1 + s) * q * N ≤ J * N :=
    calc e * (1 + s) * q * N = q * e * (N + s * N) := by ring
      _ ≤ q * e * (J + m * J) := mul_le_mul_of_nonneg_left (add_le_add h_le_hyp_5224 hs) (by positivity)
      _ = q * e * (m + 1) * J := by ring
      _ ≤ N * J := mul_le_mul_of_nonneg_right hA matrix_eq_zero_lem_168
      _ = J * N := mul_comm _ _
  exact le_of_mul_le_mul_right h1 hN

private def core_arithmetic_le_lem_104 (G : ℕ → ℕ) (g i : ℕ) : ℕ := (G^[3])^[i] g

private theorem mono_le_lem_12 {G : ℕ → ℕ} (hG : CoreArithmeticNs3170 G) (g : ℕ) : Monotone (core_arithmetic_le_lem_104 G g) :=
  monotone_nat_of_le_succ fun n => by
    simp only [core_arithmetic_le_lem_104, Function.iterate_succ_apply']
    exact hG.core_arithmetic_le_lem_262 3 _

private theorem polynomial_rings_le_lem_386 {G : ℕ → ℕ} (hG : CoreArithmeticNs3170 G) {g i : ℕ} (d : ℕ) (hi : i ≤ g) :
    G^[99] (core_arithmetic_le_lem_104 G g i + d) ≤ jump G (g + d) := by
  refine hG.core_arithmetic_le_lem_1724 (x := fun j => core_arithmetic_le_lem_104 G g j + d) ?_ (hG.core_arithmetic_le_lem_262 99 (g + d)) fun j _ => ?_
  · have := hG.artin_galois_le_lem_3310 97 (g + d)
    omega
  · simp only [core_arithmetic_le_lem_104, Function.iterate_succ_apply']
    have h₁ : G^[3] ((G^[3])^[j] g) ≤ G^[3] ((G^[3])^[j] g + d) :=
      hG.core_arithmetic_le_lem_2330 le_rfl (Nat.le_add_right _ _)
    have h₂ : d ≤ G^[3] ((G^[3])^[j] g + d) :=
      (Nat.le_add_left _ _).trans (hG.core_arithmetic_le_lem_262 3 _)
    exact hG.up (j := 99) (hG.log_le_lem_14 h₁ h₂) (by norm_num)

theorem polynomial_rings_eq_lem_980 : IsArtinGaloisEqPred98 := by
  intro G G' matrix_eq_zero_lem_168 h_step_hyp_11906 h_eq_hyp_2990 X g g' J τ _ ω S c hX hT hτ hω hS hA hgg' h_le_hyp_3290 hc
  have hG := matrix_eq_zero_lem_168.1
  have hJ' : ∀ b, jump G b ≤ G' b := fun b => by simpa using matrix_eq_zero_lem_168.2 b
  obtain ⟨d, rfl⟩ : ∃ d, g' = g + d := ⟨g' - g, by omega⟩
  have h_lt_hyp_1466 : (0 : ℝ) ≤ J := (Nat.cast_nonneg _).trans h_le_hyp_3290.1
  have hq : ((g + d : ℕ) : ℝ) + 1 ≤ G' (g + d) := by
    have := (hG.core_arithmetic_le_lem_36 (g + d)).trans_le ((hG.core_arithmetic_le_lem_3312 _).trans (hJ' _))
    exact_mod_cast this
  have hN : (0 : ℝ) < G' (g + d) := lt_of_lt_of_le (by positivity) hq
  have h_step_hyp_47216 : ∀ k, ((g + d : ℕ) + 1 : ℝ) * ht (c k) ≤ J := fun k =>
    (mul_le_mul_of_nonneg_right hq (sum_le_lem_770 _)).trans (hc k)
  suffices key : ∀ m i (S₁ : MatrixLinearStateNs (Fin X.s ⊕ τ)) (c₁ : S₁.γ → ℚ), S₁.U.card = m → S₁.U.card + i ≤ g →
      S₁.PolynomialRingsNs10 (core_arithmetic_le_lem_104 G g i) → WittSubspaceWeightNs2 X ω S₁ c₁ → S₁.T = S.T → (∀ k', ∃ k, c₁ k' = c k) →
      X.ArtinGaloisNs346 (G' g) (J / ((g + d : ℕ) + 1)) ∨ X.IsWittSubspaceExistsPred204 G ω g (G' g) J ∨
        ∃ (S' : MatrixLinearStateNs (Fin X.s ⊕ τ)) (c' : S'.γ → ℚ), S'.PolynomialRingsNs10 (G' g) ∧ WittSubspaceWeightNs2 X ω S' c' ∧
          (∀ k, ((g + d : ℕ) + 1 : ℝ) * ht (c' k) ≤ J) ∧ S'.T.card < S.T.card from
    key _ 0 S c rfl (by simpa using (Finset.card_le_univ S.U).trans hS.1) hS hA rfl fun k => ⟨k, rfl⟩
  intro m
  induction m using Nat.strong_induction_on with
  | _ m ih =>
  intro i S₁ c₁ hm hi hS₁ hA₁ hT₁ hc₁
  set s := core_arithmetic_le_lem_104 G g i with h_step_hyp_21154
  have hgs : g ≤ s := mono_le_lem_12 hG g (Nat.zero_le i)
  have hsg : G^[99] s ≤ G' g := by
    have := polynomial_rings_le_lem_386 hG (g := g) (i := i) 0 (by omega)
    simpa using this.trans (hJ' g)
  set b := s + d with h_step_hyp_47810
  have hbg : G^[99] b ≤ G' (g + d) := (polynomial_rings_le_lem_386 hG d (by omega)).trans (hJ' _)
  have finrank_le_lem_260 : s ≤ b := Nat.le_add_right _ _
  have hgb : g + d ≤ b := by omega
  have hnext : core_arithmetic_le_lem_104 G g (i + 1) = G (G (G s)) := by
    simp only [core_arithmetic_le_lem_104, h_step_hyp_21154, Function.iterate_succ_apply']
    rfl
  have h3 : G (G (G s)) ≤ G^[3] b := hG.core_arithmetic_le_lem_2330 (i := 3) le_rfl finrank_le_lem_260
  have val_fld_2938 : G s ≤ G' g := (hG.core_arithmetic_le_lem_2330 (i := 1) (j := 99) (by norm_num) le_rfl).trans hsg
  have val_fld_4718 : G (G s) ≤ G' g := (hG.core_arithmetic_le_lem_2330 (i := 2) (j := 99) (by norm_num) le_rfl).trans hsg
  have val_fld_4290 : G (G (G s)) ≤ G' g := (hG.core_arithmetic_le_lem_2330 (i := 3) (j := 99) (by norm_num) le_rfl).trans hsg
  have h_le_hyp_13138 : g ≤ G s := hgs.trans (hG.core_arithmetic_le_lem_36 s).le
  have h_eq_hyp_4880 : G (G s + (g + d)) ≤ G' (g + d) := by
    have h₁ : G s ≤ G^[1] b := hG.core_arithmetic_le_lem_2330 (i := 1) (j := 1) le_rfl finrank_le_lem_260
    have h₂ : g + d ≤ G^[1] b := hgb.trans (hG.core_arithmetic_le_lem_262 1 b)
    exact (hG.up (hG.abelian_heights_le_lem_2 (hG.log_le_lem_14 h₁ h₂)) (by norm_num : 3 ≤ 99)).trans hbg
  have h_card_hyp_108 : card S₁.γ ≤ s := hS₁.1
  have mvpoly_poly_tot_deg_le_lem_206 : ((g + d : ℕ) + 1) * G (G (G s)) * (card S₁.γ + 1) ≤ G' (g + d) := by
    have hb1 : b + 1 ≤ G^[1] b := hG.core_arithmetic_le_lem_36 b
    have h₁ : (g + d) + 1 ≤ G^[3] b := hG.up (le_trans (by omega) hb1) (by norm_num)
    have h₂ : card S₁.γ + 1 ≤ G^[3] b := hG.up (le_trans (by omega) hb1) (by norm_num)
    have h₄ : ((g + d) + 1) * G (G (G s)) ≤ G^[4] b := hG.tensor_liouville_le_lem_8 h₁ h3
    have h₅ : card S₁.γ + 1 ≤ G^[4] b := hG.up h₂ (by norm_num)
    exact (hG.up (hG.tensor_liouville_le_lem_8 h₄ h₅) (by norm_num : 5 ≤ 99)).trans hbg
  have hXs : X.s + card τ ≤ G (G s) := by
    have h₁ : X.s ≤ s := (le_trans (by omega) hX.card_le).trans hgs
    have h₂ : X.s + card τ ≤ G^[1] s := hG.log_le_lem_14 (i := 0) h₁ (hτ.trans hgs)
    exact h₂.trans (hG.core_arithmetic_le_lem_36 _).le
  obtain ⟨X', ε, hadj, hX', h_step_hyp_30842, h_log_le_hyp_74, h_eq_hyp_3552⟩ :=
    h_step_hyp_11906 X s τ ω S₁ c₁ (matrix_linear_eq_lem_11470 hgs hX) (hτ.trans hgs) hS₁ hA₁
  by_cases h_le_hyp_13234 : X'.ArtinGaloisNs346 (G (G s)) (J / ((G s + (g + d) : ℕ) + 1))
  swap
  ·
    refine Or.inr (Or.inl ⟨X', ε, G s, hadj, h_le_hyp_13138, val_fld_2938, hX', abelian_heights_prop_lem_436 h_le_hyp_13138 h_lt_hyp_1466 (h_log_le_hyp_74 g J hT hω),
      G s + (g + d), by omega, ⟨?_, fun k' => ?_⟩, h_le_hyp_13234⟩)
    · exact (Nat.cast_le.mpr (h_eq_hyp_4880.trans le_rfl)).trans h_le_hyp_3290.1
    · have hr : ((G (G s + (g + d)) : ℕ) : ℝ) ≤ G' (g + d) := by exact_mod_cast h_eq_hyp_4880
      rcases h_step_hyp_30842 k' with ⟨k, hk⟩ | ⟨k, hk⟩
      · rw [hk]
        exact (mul_le_mul_of_nonneg_right hr (sum_le_lem_770 _)).trans   (h_le_hyp_3290.2 k)
      · obtain ⟨k₀, hk₀⟩ := hc₁ k
        rw [hk, hk₀]
        exact (mul_le_mul_of_nonneg_right hr (sum_le_lem_770 _)).trans   (hc k₀)
  have hnx := h_eq_hyp_2990 X (G (G s)) τ ω S₁ c₁ hXs (polynomial_rings_le_lem_1770 (hG.core_arithmetic_le_lem_262 2 s) hS₁) hA₁
  have hsize' : ∀ S' : MatrixLinearStateNs (Fin X.s ⊕ τ), S'.PolynomialRingsNs10 (G (G (G s))) → S'.PolynomialRingsNs10 (G' g) := fun S' h =>
    polynomial_rings_le_lem_1770 val_fld_4290 h
  rcases h_eq_hyp_3552 _ _ h_le_hyp_13234 with hE | hR
  · rcases hnx.1 hE with hX₁ | ⟨S', c', hS', hA', hc', hT'⟩
    ·
      refine Or.inl (abelian_heights_prop_lem_332 val_fld_4718 ?_ hX₁)
      refine polynomial_rings_le_lem_1548 hN h_le_hyp_3290.1 (m := card S₁.γ) ?_ (by positivity) (by positivity) ?_
      · rw [Finset.sum_mul]
        calc ∑ k, ht (c₁ k) * G' (g + d) ≤ ∑ _k : S₁.γ, J := Finset.sum_le_sum fun k _ => by
              obtain ⟨k₀, hk₀⟩ := hc₁ k
              rw [hk₀, mul_comm]
              exact hc k₀
          _ = card S₁.γ * J := by simp
      · exact_mod_cast mvpoly_poly_tot_deg_le_lem_206
    rcases hT' with hlt | ⟨h_step_hyp_61742, h_lt_hyp_1092⟩
    · refine Or.inr (Or.inr ⟨S', c', hsize' S' hS', hA', fun k => ?_, hT₁ ▸ hlt⟩)
      obtain ⟨k₁, hk₁⟩ := hc' k
      obtain ⟨k₀, hk₀⟩ := hc₁ k₁
      rw [hk₁, hk₀]
      exact h_step_hyp_47216 k₀
    · refine ih S'.U.card (hm ▸ h_lt_hyp_1092) (i + 1) S' c' rfl (by omega) (hnext ▸ hS') hA' (h_step_hyp_61742.trans hT₁) ?_
      intro k'
      obtain ⟨k₁, hk₁⟩ := hc' k'
      obtain ⟨k₀, hk₀⟩ := hc₁ k₁
      exact ⟨k₀, hk₁.trans hk₀⟩
  · have log_height_le_lem_26 : J / ((G s + (g + d) : ℕ) + 1) ≤ J / ((g + d : ℕ) + 1) :=
      div_le_div_of_nonneg_left h_lt_hyp_1466 (by positivity) (by push_cast; linarith [(Nat.cast_nonneg (G s) : (0:ℝ) ≤ _)])
    rcases hnx.2 _ hR with hX₁ | ⟨S', c', hS', hA', hc', hlt⟩
    · exact Or.inl (abelian_heights_prop_lem_332 val_fld_4718 log_height_le_lem_26 hX₁)
    · refine Or.inr (Or.inr ⟨S', c', hsize' S' hS', hA', fun k => ?_, hT₁ ▸ hlt⟩)
      rcases hc' k with ⟨k₁, hk₁⟩ | hk
      · obtain ⟨k₀, hk₀⟩ := hc₁ k₁
        rw [hk₁, hk₀]
        exact h_step_hyp_47216 k₀
      · have polynomial_rings_eq_lem_1442 : (0 : ℝ) < ((g + d : ℕ) : ℝ) + 1 := by positivity
        calc ((g + d : ℕ) + 1 : ℝ) * ht (c' k) ≤ ((g + d :    ℕ) + 1 : ℝ) * (J / ((g + d : ℕ) + 1)) :=
              mul_le_mul_of_nonneg_left (hk.trans log_height_le_lem_26) polynomial_rings_eq_lem_1442.le
          _ = J := by field_simp

end Arithmetic2.V.MatrixLinearNs768.PolynomialRingsNs14
