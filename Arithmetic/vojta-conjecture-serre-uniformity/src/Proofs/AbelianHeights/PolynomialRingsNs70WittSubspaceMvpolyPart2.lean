module
public import Proofs.PolynomialRings.PolynomialRingsNs70CutOutIn
public import Proofs.CoreArithmetic.EffectiveFormWittSubspaceLe

@[expose] public section

noncomputable section
namespace Arithmetic2.V.EffectiveForm.PolynomialRingsNs70
open AbcStatement NumberField MvPolynomial Module

private theorem witt_subspace_prop_of_mvpoly_poly_lem_190 {σ : Type} {e e' : ℕ} {P : MvPolynomial σ ℤ} (h : e ≤ e') (hP : Bounded2 e P) :
    Bounded2 e' P :=
  ⟨hP.1.trans h, hP.2.trans (Nat.pow_le_pow_right (by norm_num) h)⟩

private theorem abelian_heights_prop_lem_178 {σ F : Type} [CommRing F] {e e' : ℕ} {t : σ → F} (h : e ≤ e')
    (ht : Exceptional e t) : Exceptional e' t := by
  obtain ⟨H, hH, hb, hz⟩ := ht
  exact ⟨H, hH, witt_subspace_prop_of_mvpoly_poly_lem_190 h hb, hz⟩

private theorem artin_galois_prop_lem_690 {g g' : ℕ} {σ ι F : Type} [Fintype σ] [DecidableEq σ] [Fintype ι] [Field F]
    [NumberField F] {x : ι → F} {v : σ → ι → F} (h : g ≤ g') (hV : IsMvpolyPolyLogHeightExistsPred58 g x v) : IsMvpolyPolyLogHeightExistsPred58 g' x v := by
  obtain ⟨a, b, ha, hb, hlt⟩ := hV
  refine ⟨a, b, ha, hb, lt_of_le_of_lt ?_ hlt⟩
  apply mul_le_mul_of_nonneg_right _ (Finset.sum_nonneg fun l _ => Height.zero_le_logHeight₁ (x l))
  gcongr

private def abelianHeightsDef_366 (σ : Type) [Fintype σ] : MatrixLinearStateNs σ where
  γ := Empty
  U := ∅
  H := fun _ => 0
  T := Finset.univ
  R := fun _ => 0

private theorem abelian_heights_prop_lem_542 (σ : Type) [Fintype σ] (g : ℕ) : (abelianHeightsDef_366 σ).PolynomialRingsNs10 g :=
  ⟨by show Fintype.card Empty ≤ g; rw [Fintype.card_eq_zero]; exact Nat.zero_le g, fun j => j.elim, fun _ => ⟨by simp [abelianHeightsDef_366], by simp [abelianHeightsDef_366]⟩⟩

private theorem abelian_heights_eq_lem_2528 {σ F : Type} [Fintype σ] [Field F] (t : σ → F) :
    (abelianHeightsDef_366 σ).ArtinGaloisNs1958 (fun j => j.elim) t :=
  ⟨⟨fun i => i.elim, fun _ _ _ => funext fun i => i.elim⟩,
    ⟨fun i hi => absurd (Finset.mem_univ i) hi, fun _ core_arithmetic_eq_lem_15176 _ => funext fun l => core_arithmetic_eq_lem_15176 l (Finset.mem_univ l)⟩⟩

private theorem abelian_heights_le_lem_312 {G : ℕ → ℕ} (hG : CoreArithmeticNs3170 G) {g d k : ℕ} (hk : k ≤ g) :
    G^[k + 1] (G^[g] g + d) ≤ jump G (g + d) := by
  have h1 : G^[g] g + d ≤ G^[g + 1] (g + d) :=
    hG.log_le_lem_14 (hG.core_arithmetic_le_lem_2330 le_rfl (Nat.le_add_right g d)) ((Nat.le_add_left d g).trans (hG.core_arithmetic_le_lem_262 g _))
  refine (hG.core_arithmetic_le_lem_6198 (k + 1) h1).trans (hG.core_arithmetic_le_lem_3712 ?_)
  have h2 : (g + d + 1) + (g + d + 1) ≤ G^[2] (g + d) :=
    hG.log_le_lem_14 (by rw [Function.iterate_one]; exact hG.core_arithmetic_le_lem_36 (g + d))
      (by rw [Function.iterate_one]; exact hG.core_arithmetic_le_lem_36 (g + d))
  have h3 : G^[2] (g + d) ≤ G^[99] (g + d) := hG.core_arithmetic_le_lem_2330 (by norm_num) le_rfl
  omega

private theorem abelian_heights_le_lem_794 {G : ℕ → ℕ} (hG : CoreArithmeticNs3170 G) {g i : ℕ} (hi : i ≤ g) :
    G^[i + 1] g ≤ jump G g :=
  hG.core_arithmetic_le_lem_3712 (by have := hG.artin_galois_le_lem_3310 99 g; omega)

theorem abelian_heights_eq_lem_2358 : IsWittSubspaceEqPred384 := by
  intro G G' matrix_eq_zero_lem_168 level g σ ν _ _ _ _ ρ hcard hρ F _ _ x v hT hV hH
  have hG := matrix_eq_zero_lem_168.1
  have h_le_hyp_9440 : ∀ b, jump G b ≤ G' b := fun b => by simpa using matrix_eq_zero_lem_168.2 b
  have hD : 0 ≤ 1 + Real.log |(discr F : ℝ)| := by
    have h1 : (1 : ℝ) ≤ |(discr F : ℝ)| := by
      rw [← Int.cast_abs]; exact_mod_cast Int.one_le_abs (discr_ne_zero F)
    have := Real.log_nonneg h1
    linarith
  have hσ : Fintype.card σ ≤ g := by rw [Fintype.card_sum] at hcard; omega
  have hd : 0 < finrank ℚ F := Module.finrank_pos
  obtain ⟨E, hE⟩ : ∃ E, E = G^[g] g + finrank ℚ F := ⟨_, rfl⟩
  have hm : ∀ k ≤ g, (G (G^[k] E) : ℝ) * (1 + Real.log |(discr F : ℝ)|) ≤ ∑ l, ht (x l) := fun k hk => by
    refine le_trans (mul_le_mul_of_nonneg_right ?_ hD) hH
    have : G (G^[k] E) ≤ G' (g + finrank ℚ F) := by
      rw [← Function.iterate_succ_apply' G k E, hE]; exact (abelian_heights_le_lem_312 hG hk).trans (h_le_hyp_9440 _)
    exact_mod_cast this
  have hpos : ∀ k, (0 : ℝ) < G^[k] E := fun k => by
    have := hG.core_arithmetic_le_lem_262 k E
    exact_mod_cast (show 0 < G^[k] E by omega)
  have step : ∀ (k i : ℕ) (S : MatrixLinearStateNs σ) (c : S.γ → F), k ≤ g → i + S.T.card ≤ g → S.PolynomialRingsNs10 (G^[i] g) →
      S.ArtinGaloisNs1958 c (x ∘ .inl) → (∀ j, G (G^[k] E) * ht (c j) ≤ ∑ l, ht (x l)) →
      Exceptional (G^[i + 1] g) (x ∘ .inl) ∨ ∃ (S' : MatrixLinearStateNs σ) (c' : S'.γ → F), S'.PolynomialRingsNs10 (G^[i + 1] g) ∧
        S'.ArtinGaloisNs1958 c' (x ∘ .inl) ∧ (∀ j, ht (c' j) ≤ 1 / (G^[k] E : ℝ) * ∑ l, ht (x l)) ∧ S'.T.card < S.T.card := by
    intro k i S c hk hi hS hc hcj
    have hgi : g ≤ G^[i] g := hG.core_arithmetic_le_lem_262 i g
    have hd' : G^[i] g + finrank ℚ F ≤ G^[k] E :=
      hE ▸ (Nat.add_le_add_right (hG.core_arithmetic_le_lem_2330 (by omega) le_rfl) _).trans (hG.core_arithmetic_le_lem_262 k _)
    have hr : (1 : ℝ) ≤ (G^[k] E : ℕ) * (1 / (G^[k] E : ℝ)) := by rw [mul_one_div_cancel (hpos k).ne']
    rw [Function.iterate_succ_apply']
    exact level (G^[i] g) σ ν ρ S (hcard.trans hgi) (fun l => witt_subspace_prop_of_mvpoly_poly_lem_190 hgi (hρ l)) hS F (G^[k] E) _ hd' hr
      x v c hT hc (artin_galois_prop_lem_690 hgi hV) (hm k hk) hcj
  have key : ∀ (k i : ℕ) (S : MatrixLinearStateNs σ) (c : S.γ → F), k ≤ g → S.T.card ≤ k → i + S.T.card ≤ g →
      S.PolynomialRingsNs10 (G^[i] g) → S.ArtinGaloisNs1958 c (x ∘ .inl) → (∀ j, G (G^[k] E) * ht (c j) ≤ ∑ l, ht (x l)) →
      Exceptional (G^[g + 1] g) (x ∘ .inl) := by
    intro k
    induction k with
    | zero =>
      intro i S c hk val_fld_2864 hi hS hc hcj
      rcases step 0 i S c hk hi hS hc hcj with h | ⟨S', c', -, -, -, hlt⟩
      · exact abelian_heights_prop_lem_178 (hG.core_arithmetic_le_lem_2330 (by omega) le_rfl) h
      · omega
    | succ k ih =>
      intro i S c hk h_mem_hyp_2734 hi hS hc hcj
      rcases step (k + 1) i S c hk hi hS hc hcj with h | ⟨S', c', hS', hc', h_norm_lt_hyp_90, hlt⟩
      · exact abelian_heights_prop_lem_178 (hG.core_arithmetic_le_lem_2330 (by omega) le_rfl) h
      refine ih (i + 1) S' c' (by omega) (by omega) (by omega) hS' hc' fun j => ?_
      have coeff_ne_zero_of_val_lem := (hpos (k + 1)).ne'
      rw [← Function.iterate_succ_apply' G k E]
      calc (G^[k + 1] E : ℝ) * ht (c' j) ≤ (G^[k + 1] E : ℝ) * (1 / (G^[k + 1] E : ℝ) * ∑ l, ht (x l)) :=
            mul_le_mul_of_nonneg_left (h_norm_lt_hyp_90 j) (hpos _).le
        _ = ∑ l, ht (x l) := by field_simp
  have h0 := key (Fintype.card σ) 0 (abelianHeightsDef_366 σ) (fun j => j.elim) hσ (by simp [abelianHeightsDef_366])
    (by simpa [abelianHeightsDef_366] using hσ) (abelian_heights_prop_lem_542 σ _) (abelian_heights_eq_lem_2528 _) (fun j => j.elim)
  exact abelian_heights_prop_lem_178 ((abelian_heights_le_lem_794 hG le_rfl).trans (h_le_hyp_9440 g)) h0

end Arithmetic2.V.EffectiveForm.PolynomialRingsNs70
