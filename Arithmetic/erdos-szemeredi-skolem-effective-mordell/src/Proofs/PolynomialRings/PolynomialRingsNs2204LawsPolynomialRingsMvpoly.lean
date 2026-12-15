module
public import Proofs.PolynomialRings.PolynomialRingsNs2204Base
public import Proofs.CombinatoricsGraph.EffectiveFormMvpolyPolySuppPart2
public import Proofs.CoreArithmetic.EffectiveFormWittSubspaceLe

@[expose] public section

noncomputable section

namespace Arithmetic2.AbelianHeights.MatrixLinearNs2836.PolynomialRingsNs2204

open MvPolynomial Matrix Arithmetic2.V.EffectiveForm Fintype

section Laws
variable {σ : Type} {g g' : ℕ} {P Q : MvPolynomial σ ℤ}

theorem polynomial_rings_prop_of_mvpoly_poly_lem_300 (hP : Bounded2 g P) (hQ : Bounded2 g' Q) : Bounded2 (g + g') (P * Q) :=
  (combinatorics_graph_eq_lem_6106 σ σ g g' P Q).2.2.2.2.2.2.1 hP hQ

theorem polynomial_rings_prop_of_mvpoly_poly_lem_318 (hP : Bounded2 g P) (n : ℕ) : Bounded2 (n * g) (P ^ n) :=
  (combinatorics_graph_eq_lem_6106 σ σ g g P P).2.2.2.2.2.2.2.1 hP n

theorem deriv_prop_of_mvpoly_poly_lem_30 [DecidableEq σ] (hP : Bounded2 g P) (i : σ) : Bounded2 (2 * g) (pderiv i P) :=
  (combinatorics_graph_eq_lem_6106 σ σ g g P P).2.2.2.2.2.2.2.2.1 hP i

theorem polynomial_rings_prop_of_mvpoly_poly_lem_1020 {τ : Type} (hP : Bounded2 g P) (f : σ → τ) : Bounded2 g (rename f P) :=
  (combinatorics_graph_eq_lem_6106 σ τ g g P P).2.2.2.2.2.2.2.2.2.1 hP f

theorem mvpoly_poly_tot_deg_eq_lem_20 (hP : Bounded2 g P) : Bounded2 g (-P) :=
  (combinatorics_graph_eq_lem_6106 σ σ g g P P).2.2.2.2.1 hP

theorem mvpoly_poly_eq_lem_34 : Bounded2 g (1 : MvPolynomial σ ℤ) := by
  simpa using (combinatorics_graph_eq_lem_6106 σ σ g g 0 0).2.2.2.1 1 (Nat.one_le_two_pow)

theorem mvpoly_poly_le_lem_90 : Bounded2 g (0 : MvPolynomial σ ℤ) := (combinatorics_graph_eq_lem_6106 σ σ g g 0 0).2.1

theorem mvpoly_poly_inj_le_lem_8 (i : σ) : Bounded2 1 (X i : MvPolynomial σ ℤ) := (combinatorics_graph_eq_lem_6106 σ σ 1 1 0 0).2.2.1 i

theorem card_sum_mem_of_mvpoly_poly_lem_10 {τ : Type} (s : Finset τ) (f : τ → MvPolynomial σ ℤ) (h : ∀ i ∈ s, Bounded2 g (f i)) :
    Bounded2 (g + s.card) (∑ i ∈ s, f i) :=
  ((combinatorics_graph_eq_lem_6106 σ τ g g 0 0).2.2.2.2.2.2.2.2.2.2.2.2.1 s f h).1

theorem prod_mem_of_mvpoly_poly_lem_12 {τ : Type} (s : Finset τ) (f : τ → MvPolynomial σ ℤ) (h : ∀ i ∈ s, Bounded2 g (f i)) :
    Bounded2 (s.card * g) (∏ i ∈ s, f i) :=
  ((combinatorics_graph_eq_lem_6106 σ τ g g 0 0).2.2.2.2.2.2.2.2.2.2.2.2.1 s f h).2

theorem det_card_prop_of_mvpoly_poly_lem_8 {τ : Type} [Fintype τ] [DecidableEq τ] (M : Matrix τ τ (MvPolynomial σ ℤ))
    (h : ∀ i j, Bounded2 g (M i j)) : Bounded2 (card τ * (g + card τ)) M.det :=
  (combinatorics_graph_eq_lem_6106 σ τ g g 0 0).2.2.2.2.2.2.2.2.2.2.2.2.2.1 M h

end Laws

variable {G : ℕ → ℕ} (hG : CoreArithmeticNs3170 G) {𝒞 : Cone} {g s : ℕ} {𝓗 : WittSubspaceLawsNs2 𝒞 g} (hS : 𝓗.Sized2 s) {τ : Type}
  [DecidableEq τ] (a₀ : 𝒞.θ) (E₀ : Fin g → 𝓗.E) {k : ℕ} (col : Fin k → τ × 𝓗.E) (σ : Fin (g - k) ⊕ Fin k ≃ Fin g)
  (T : τ → 𝒞.θ) (CoreArithmeticNs3006 : 𝒞.θ → MvPolynomial (Option τ) ℤ) (α : 𝒞.A) (f : 𝒞.Φ)

omit [DecidableEq τ] in
theorem card_le_of_matrix_lem_2 (hS : 𝓗.Sized2 s) : card 𝒞.θ ≤ s ∧ card 𝒞.η ≤ s ∧ card 𝒞.Φ ≤ s ∧ card 𝓗.E ≤ s ∧ g ≤ s ∧ 𝒞.k₁ ≤ s := by
  have h := hS.matrix_linear_le_lem_2140
  rw [Fintype.card_sum] at h
  omega

include hG hS

theorem mvpoly_poly_mem_lem_152 (j : Fin g) (q : τ × 𝓗.E) : Bounded2 (G^[2] s) (polynomialRingsDef_1046 𝓗 a₀ E₀ j q) := by
  have h_abs_hyp_36 : ∀ c ∈ (Finset.univ : Finset 𝒞.θ),
      Bounded2 (s + 1) (rename Sum.inl (𝓗.R a₀ (E₀ j) q.2 c) * (X (.inr (q.1, .inl c)) : MvPolynomial (Base 𝒞 τ) ℤ)) :=
    fun c _ => polynomial_rings_prop_of_mvpoly_poly_lem_300 (polynomial_rings_prop_of_mvpoly_poly_lem_1020 (hS.forms.2.2.1 _ _ _ _) _) (mvpoly_poly_inj_le_lem_8 _)
  refine witt_subspace_prop_of_mvpoly_poly_lem_190 (card_sum_mem_of_mvpoly_poly_lem_10 _ _ h_abs_hyp_36) ?_
  rw [Finset.card_univ]
  exact hG.log_le_lem_14 (i := 1) (by simpa using hG.core_arithmetic_le_lem_36 s) ((card_le_of_matrix_lem_2 hS).1.trans (hG.core_arithmetic_le_lem_262 1 s))


theorem polynomial_rings_le_lem_1394 (hk : k ≤ g) : Bounded2 (G^[4] s) (mvpolyPolyDetDef_10 𝓗 a₀ E₀ col σ) := by
  have matrix_linear_exists_of_surj_lem : k ≤ G^[2] s := hk.trans ((card_le_of_matrix_lem_2 hS).2.2.2.2.1.trans (hG.core_arithmetic_le_lem_262 2 s))
  refine witt_subspace_prop_of_mvpoly_poly_lem_190 (det_card_prop_of_mvpoly_poly_lem_8 _ fun i j => mvpoly_poly_mem_lem_152 hG hS a₀ E₀ _ _) ?_
  rw [Fintype.card_fin]
  exact hG.tensor_liouville_le_lem_8 (i := 3) (hG.up matrix_linear_exists_of_surj_lem (by norm_num)) (hG.log_le_lem_14 le_rfl matrix_linear_exists_of_surj_lem)

theorem card_prop_of_mvpoly_poly_lem_14 (hk : k ≤ g) (i j : Fin k) :
    Bounded2 (G^[4] s) ((matrixDef_244 (polynomialRingsDef_1046 𝓗 a₀ E₀) col σ).adjugate i j) := by
  have matrix_linear_exists_of_surj_lem : k ≤ G^[2] s := hk.trans ((card_le_of_matrix_lem_2 hS).2.2.2.2.1.trans (hG.core_arithmetic_le_lem_262 2 s))
  rw [adjugate_apply]
  refine witt_subspace_prop_of_mvpoly_poly_lem_190 (det_card_prop_of_mvpoly_poly_lem_8 (g := G^[2] s) _ fun a b => ?_) ?_
  · rw [updateRow_apply]
    split_ifs
    · rw [Pi.single_apply]
      split_ifs
      · exact mvpoly_poly_eq_lem_34
      · exact mvpoly_poly_le_lem_90
    · exact mvpoly_poly_mem_lem_152 hG hS a₀ E₀ _ _
  · rw [Fintype.card_fin]
    exact hG.tensor_liouville_le_lem_8 (i := 3) (hG.up matrix_linear_exists_of_surj_lem (by norm_num)) (hG.log_le_lem_14 le_rfl matrix_linear_exists_of_surj_lem)

theorem polynomial_rings_prop_lem_148 (hk : k ≤ g) (i : Fin (g - k)) (j : Fin g) :
    Bounded2 (G^[6] s) (polynomialRingsDef_566 (polynomialRingsDef_1046 𝓗 a₀ E₀) col σ i j) := by
  have matrix_linear_exists_of_surj_lem : k ≤ G^[4] s := hk.trans ((card_le_of_matrix_lem_2 hS).2.2.2.2.1.trans (hG.core_arithmetic_le_lem_262 4 s))
  unfold polynomialRingsDef_566
  rcases σ.symm j with i' | t
  · simp only [Sum.elim_inl]
    split_ifs
    · exact witt_subspace_prop_of_mvpoly_poly_lem_190 (polynomial_rings_le_lem_1394 hG hS a₀ E₀ col σ hk) (hG.core_arithmetic_le_lem_2330 (by norm_num) le_rfl)
    · exact mvpoly_poly_le_lem_90
  · simp only [Sum.elim_inr, vecMul, dotProduct]
    refine mvpoly_poly_tot_deg_eq_lem_20 (witt_subspace_prop_of_mvpoly_poly_lem_190 (card_sum_mem_of_mvpoly_poly_lem_10 _ _ fun c _ => polynomial_rings_prop_of_mvpoly_poly_lem_300
      (mvpoly_poly_mem_lem_152 hG hS a₀ E₀ _ _) (card_prop_of_mvpoly_poly_lem_14 hG hS a₀ E₀ col σ hk c t)) ?_)
    rw [Finset.card_univ, Fintype.card_fin]
    exact hG.log_le_lem_14 (i := 5) (hG.log_le_lem_14 (hG.up le_rfl (by norm_num)) le_rfl) (hG.up matrix_linear_exists_of_surj_lem (by norm_num))

theorem polynomial_rings_le_lem_300 (hk : k ≤ g) (I : Fin k → 𝓗.E) : Bounded2 (G^[8] s) (mvpolyPolyCardDef_6 𝓗 a₀ E₀ col σ I) := by
  have hgs : g ≤ G^[6] s := (card_le_of_matrix_lem_2 hS).2.2.2.2.1.trans (hG.core_arithmetic_le_lem_262 6 s)
  refine witt_subspace_prop_of_mvpoly_poly_lem_190 (det_card_prop_of_mvpoly_poly_lem_8 (g := G^[6] s) _ fun a b => ?_) ?_
  · rcases a with i | i
    · exact polynomial_rings_prop_lem_148 hG hS a₀ E₀ col σ hk i _
    · exact witt_subspace_prop_of_mvpoly_poly_lem_190 (polynomial_rings_prop_of_mvpoly_poly_lem_1020 (hS.forms.2.1 _) _) (hG.core_arithmetic_le_lem_262 6 s)
  · rw [Fintype.card_sum, Fintype.card_fin, Fintype.card_fin, Nat.sub_add_cancel hk]
    exact hG.tensor_liouville_le_lem_8 (i := 7) (hG.up hgs (by norm_num)) (hG.log_le_lem_14 le_rfl hgs)

theorem polynomial_rings_le_lem_338 (hk : k ≤ g) (j : Variants 𝓗 k) : Bounded2 (G^[9] s) (mvpolyPolyAbsDef_28 𝓗 a₀ E₀ col σ j) := by
  have h_le_hyp_11532 : s ≤ G^[8] s := hG.core_arithmetic_le_lem_262 8 s
  rcases j with ⟨i, j⟩ | I | q | c
  · exact witt_subspace_prop_of_mvpoly_poly_lem_190 (polynomial_rings_prop_lem_148 hG hS a₀ E₀ col σ hk i j) (hG.core_arithmetic_le_lem_2330 (by norm_num) le_rfl)
  · exact witt_subspace_prop_of_mvpoly_poly_lem_190 (polynomial_rings_prop_of_mvpoly_poly_lem_300 (polynomial_rings_prop_of_mvpoly_poly_lem_1020 (hS.forms.2.1 _) _) (polynomial_rings_le_lem_300 hG hS a₀ E₀ col σ hk I))
      (hG.log_le_lem_14 h_le_hyp_11532 le_rfl)
  · have hr : g - k ≤ s := (Nat.sub_le g k).trans (card_le_of_matrix_lem_2 hS).2.2.2.2.1
    refine witt_subspace_prop_of_mvpoly_poly_lem_190 (polynomial_rings_prop_of_mvpoly_poly_lem_1020 (polynomial_rings_prop_of_mvpoly_poly_lem_300 (hS.forms.2.1 _) (polynomial_rings_prop_of_mvpoly_poly_lem_318 (hS.forms.1 _) _)) _) ?_
    have h1 : (g - k) * s ≤ G^[1] s := hG.tensor_liouville_le_lem_8 (i := 0) hr le_rfl
    exact hG.up (hG.log_le_lem_14 (i := 1) (hG.core_arithmetic_le_lem_262 1 s) h1) (by norm_num)
  · exact mvpoly_poly_eq_lem_34

theorem polynomial_rings_prop_lem_632 (hk : k ≤ g) (hPc : ∀ c, Bounded2 (G s) (CoreArithmeticNs3006 c)) (j : Variants 𝓗 k) :
    Bounded2 (G^[9] s) (mvpolyPolyDef_1118 𝓗 a₀ E₀ col σ T CoreArithmeticNs3006 α f j) := by
  have hr : g - k ≤ s := (Nat.sub_le g k).trans (card_le_of_matrix_lem_2 hS).2.2.2.2.1
  have matrix_linear_exists_of_surj_lem : k ≤ s := hk.trans (card_le_of_matrix_lem_2 hS).2.2.2.2.1
  rcases j with ⟨i, j⟩ | I | q | c | u
  · exact witt_subspace_prop_of_mvpoly_poly_lem_190 (polynomial_rings_le_lem_1394 hG hS a₀ E₀ col σ hk) (hG.core_arithmetic_le_lem_2330 (by norm_num) le_rfl)
  · refine witt_subspace_prop_of_mvpoly_poly_lem_190 (polynomial_rings_prop_of_mvpoly_poly_lem_300 (polynomial_rings_prop_of_mvpoly_poly_lem_318 (polynomial_rings_le_lem_1394 hG hS a₀ E₀ col σ hk) _)
      (polynomial_rings_prop_of_mvpoly_poly_lem_318 (polynomial_rings_prop_of_mvpoly_poly_lem_1020 (hS.forms.2.1 _) _) _)) ?_
    have h1 : (g - k) * G^[4] s ≤ G^[5] s := hG.tensor_liouville_le_lem_8 (hr.trans (hG.core_arithmetic_le_lem_262 4 s)) le_rfl
    have h2 : k * s ≤ G^[5] s := hG.up (hG.tensor_liouville_le_lem_8 (i := 0) matrix_linear_exists_of_surj_lem le_rfl) (by norm_num)
    exact hG.up (hG.log_le_lem_14 h1 h2) (by norm_num)
  · exact mvpoly_poly_eq_lem_34
  · refine witt_subspace_prop_of_mvpoly_poly_lem_190 (polynomial_rings_prop_of_mvpoly_poly_lem_1020 (deriv_prop_of_mvpoly_poly_lem_30 (hPc c) _) _) ?_
    have h2 : 2 ≤ G^[1] s := by have := hG.witt_subspace_le_lem_236 s; simp only [Function.iterate_one]; omega
    exact hG.up (hG.tensor_liouville_le_lem_8 (i := 1) h2 le_rfl) (by norm_num)
  · refine witt_subspace_prop_of_mvpoly_poly_lem_190 (polynomial_rings_prop_of_mvpoly_poly_lem_1020 (polynomial_rings_prop_of_mvpoly_poly_lem_300 (polynomial_rings_prop_of_mvpoly_poly_lem_300 (hS.forms.2.2.2 _) (hS.forms.1 _))
      (hS.forms.2.1 _)) _) ?_
    have h1 : s + s ≤ G^[1] s := hG.log_le_lem_14 (i := 0) le_rfl le_rfl
    exact hG.up (hG.log_le_lem_14 (i := 1) h1 (hG.core_arithmetic_le_lem_262 1 s)) (by norm_num)

end Arithmetic2.AbelianHeights.MatrixLinearNs2836.PolynomialRingsNs2204
