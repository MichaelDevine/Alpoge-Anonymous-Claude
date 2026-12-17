module
public import Proofs.Derivation.DerivationMvpolyMatrix31
public import Proofs.MvPolynomial.MvpolyPolyMatrix83
public import Proofs.General.AuxLeLemmas21

@[expose] public section

noncomputable section

namespace aux_sym_5167.aux_sym_6953.AuxNs6656.AuxNs6531

open MvPolynomial Matrix aux_sym_5167.V.aux_sym_7037 Fintype

section Laws
variable {σ : Type} {g g' : ℕ} {P Q : MvPolynomial σ ℤ}

theorem aux_lem_8754 (hP : aux_sym_388 g P) (hQ : aux_sym_388 g' Q) : aux_sym_388 (g + g') (P * Q) :=
  (aux_lem_31905 σ σ g g' P Q).2.2.2.2.2.2.1 hP hQ

theorem aux_lem_9332 (hP : aux_sym_388 g P) (n : ℕ) : aux_sym_388 (n * g) (P ^ n) :=
  (aux_lem_31905 σ σ g g P P).2.2.2.2.2.2.2.1 hP n

theorem mvpoly_lem_307 [DecidableEq σ] (hP : aux_sym_388 g P) (i : σ) : aux_sym_388 (2 * g) (pderiv i P) :=
  (aux_lem_31905 σ σ g g P P).2.2.2.2.2.2.2.2.1 hP i

theorem aux_sym_10023 {τ : Type} (hP : aux_sym_388 g P) (f : σ → τ) : aux_sym_388 g (rename f P) :=
  (aux_lem_31905 σ τ g g P P).2.2.2.2.2.2.2.2.2.1 hP f

theorem aux_lem_16499 (hP : aux_sym_388 g P) : aux_sym_388 g (-P) :=
  (aux_lem_31905 σ σ g g P P).2.2.2.2.1 hP

theorem aux_sym_413 : aux_sym_388 g (1 : MvPolynomial σ ℤ) := by
  simpa using (aux_lem_31905 σ σ g g 0 0).2.2.2.1 1 (Nat.one_le_two_pow)

theorem mvpoly_lem_83 : aux_sym_388 g (0 : MvPolynomial σ ℤ) := (aux_lem_31905 σ σ g g 0 0).2.1

theorem mvpoly_lem_226 (i : σ) : aux_sym_388 1 (X i : MvPolynomial σ ℤ) := (aux_lem_31905 σ σ 1 1 0 0).2.2.1 i

theorem sum_of_mvpoly_lem_2 {τ : Type} (s : Finset τ) (f : τ → MvPolynomial σ ℤ) (h : ∀ i ∈ s, aux_sym_388 g (f i)) :
    aux_sym_388 (g + s.card) (∑ i ∈ s, f i) :=
  ((aux_lem_31905 σ τ g g 0 0).2.2.2.2.2.2.2.2.2.2.2.2.1 s f h).1

theorem prod_of_mvpoly_lem_2 {τ : Type} (s : Finset τ) (f : τ → MvPolynomial σ ℤ) (h : ∀ i ∈ s, aux_sym_388 g (f i)) :
    aux_sym_388 (s.card * g) (∏ i ∈ s, f i) :=
  ((aux_lem_31905 σ τ g g 0 0).2.2.2.2.2.2.2.2.2.2.2.2.1 s f h).2

theorem det_of_mvpoly_matrix_lem_9 {τ : Type} [Fintype τ] [DecidableEq τ] (M : Matrix τ τ (MvPolynomial σ ℤ))
    (h : ∀ i j, aux_sym_388 g (M i j)) : aux_sym_388 (card τ * (g + card τ)) M.det :=
  (aux_lem_31905 σ τ g g 0 0).2.2.2.2.2.2.2.2.2.2.2.2.2.1 M h

end Laws

variable {G : ℕ → ℕ} (hG : aux_sym_8606 G) {𝒞 : Cone} {g s : ℕ} {𝓗 : aux_sym_3661 𝒞 g} (hS : 𝓗.AuxNs302 s) {τ : Type}
  [DecidableEq τ] (a₀ : 𝒞.θ) (E₀ : Fin g → 𝓗.E) {k : ℕ} (col : Fin k → τ × 𝓗.E) (σ : Fin (g - k) ⊕ Fin k ≃ Fin g)
  (T : τ → 𝒞.θ) (aux_sym_8100 : 𝒞.θ → MvPolynomial (Option τ) ℤ) (α : 𝒞.A) (f : 𝒞.Φ)

omit [DecidableEq τ] in
theorem aux_lem_451 (hS : 𝓗.AuxNs302 s) : card 𝒞.θ ≤ s ∧ card 𝒞.η ≤ s ∧ card 𝒞.Φ ≤ s ∧ card 𝓗.E ≤ s ∧ g ≤ s ∧ 𝒞.k₁ ≤ s := by
  have h := hS.aux_sym_9480
  rw [Fintype.card_sum] at h
  omega

include hG hS

theorem aux_lem_16137 (j : Fin g) (q : τ × 𝓗.E) : aux_sym_388 (G^[2] s) (auxDef_11667 𝓗 a₀ E₀ j q) := by
  have h_step_12338 : ∀ c ∈ (Finset.univ : Finset 𝒞.θ),
      aux_sym_388 (s + 1) (rename Sum.inl (𝓗.R a₀ (E₀ j) q.2 c) * (X (.inr (q.1, .inl c)) : MvPolynomial (Base 𝒞 τ) ℤ)) :=
    fun c _ => aux_lem_8754 (aux_sym_10023 (hS.aux_sym_4531.2.2.1 _ _ _ _) _) (mvpoly_lem_226 _)
  refine aux_sym_6714 (sum_of_mvpoly_lem_2 _ _ h_step_12338) ?_
  rw [Finset.card_univ]
  exact hG.aux_sym_266 (i := 1) (by simpa using hG.aux_sym_117 s) ((aux_lem_451 hS).1.trans (hG.aux_sym_582 1 s))


theorem aux_lem_23892 (hk : k ≤ g) : aux_sym_388 (G^[4] s) (mvpolyDetDef_2 𝓗 a₀ E₀ col σ) := by
  have aux_sym_1427 : k ≤ G^[2] s := hk.trans ((aux_lem_451 hS).2.2.2.2.1.trans (hG.aux_sym_582 2 s))
  refine aux_sym_6714 (det_of_mvpoly_matrix_lem_9 _ fun i j => aux_lem_16137 hG hS a₀ E₀ _ _) ?_
  rw [Fintype.card_fin]
  exact hG.aux_sym_351 (i := 3) (hG.up aux_sym_1427 (by norm_num)) (hG.aux_sym_266 le_rfl aux_sym_1427)

theorem matrix_lem_93 (hk : k ≤ g) (i j : Fin k) :
    aux_sym_388 (G^[4] s) ((matrixDef_87 (auxDef_11667 𝓗 a₀ E₀) col σ).adjugate i j) := by
  have aux_sym_1427 : k ≤ G^[2] s := hk.trans ((aux_lem_451 hS).2.2.2.2.1.trans (hG.aux_sym_582 2 s))
  rw [adjugate_apply]
  refine aux_sym_6714 (det_of_mvpoly_matrix_lem_9 (g := G^[2] s) _ fun a b => ?_) ?_
  · rw [updateRow_apply]
    split_ifs
    · rw [Pi.single_apply]
      split_ifs
      · exact aux_sym_413
      · exact mvpoly_lem_83
    · exact aux_lem_16137 hG hS a₀ E₀ _ _
  · rw [Fintype.card_fin]
    exact hG.aux_sym_351 (i := 3) (hG.up aux_sym_1427 (by norm_num)) (hG.aux_sym_266 le_rfl aux_sym_1427)

theorem aux_lem_2404 (hk : k ≤ g) (i : Fin (g - k)) (j : Fin g) :
    aux_sym_388 (G^[6] s) (matrixDetDef_16 (auxDef_11667 𝓗 a₀ E₀) col σ i j) := by
  have aux_sym_1427 : k ≤ G^[4] s := hk.trans ((aux_lem_451 hS).2.2.2.2.1.trans (hG.aux_sym_582 4 s))
  unfold matrixDetDef_16
  rcases σ.symm j with i' | t
  · simp only [Sum.elim_inl]
    split_ifs
    · exact aux_sym_6714 (aux_lem_23892 hG hS a₀ E₀ col σ hk) (hG.aux_sym_3857 (by norm_num) le_rfl)
    · exact mvpoly_lem_83
  · simp only [Sum.elim_inr, vecMul, dotProduct]
    refine aux_lem_16499 (aux_sym_6714 (sum_of_mvpoly_lem_2 _ _ fun c _ => aux_lem_8754
      (aux_lem_16137 hG hS a₀ E₀ _ _) (matrix_lem_93 hG hS a₀ E₀ col σ hk c t)) ?_)
    rw [Finset.card_univ, Fintype.card_fin]
    exact hG.aux_sym_266 (i := 5) (hG.aux_sym_266 (hG.up le_rfl (by norm_num)) le_rfl) (hG.up aux_sym_1427 (by norm_num))

theorem aux_lem_4878 (hk : k ≤ g) (I : Fin k → 𝓗.E) : aux_sym_388 (G^[8] s) (mvpolyMatrixDetDef_3 𝓗 a₀ E₀ col σ I) := by
  have hgs : g ≤ G^[6] s := (aux_lem_451 hS).2.2.2.2.1.trans (hG.aux_sym_582 6 s)
  refine aux_sym_6714 (det_of_mvpoly_matrix_lem_9 (g := G^[6] s) _ fun a b => ?_) ?_
  · rcases a with i | i
    · exact aux_lem_2404 hG hS a₀ E₀ col σ hk i _
    · exact aux_sym_6714 (aux_sym_10023 (hS.aux_sym_4531.2.1 _) _) (hG.aux_sym_582 6 s)
  · rw [Fintype.card_sum, Fintype.card_fin, Fintype.card_fin, Nat.sub_add_cancel hk]
    exact hG.aux_sym_351 (i := 7) (hG.up hgs (by norm_num)) (hG.aux_sym_266 le_rfl hgs)

theorem aux_lem_5768 (hk : k ≤ g) (j : AuxNs105 𝓗 k) : aux_sym_388 (G^[9] s) (mvpolyDef_139 𝓗 a₀ E₀ col σ j) := by
  have h_step_41461 : s ≤ G^[8] s := hG.aux_sym_582 8 s
  rcases j with ⟨i, j⟩ | I | q | c
  · exact aux_sym_6714 (aux_lem_2404 hG hS a₀ E₀ col σ hk i j) (hG.aux_sym_3857 (by norm_num) le_rfl)
  · exact aux_sym_6714 (aux_lem_8754 (aux_sym_10023 (hS.aux_sym_4531.2.1 _) _) (aux_lem_4878 hG hS a₀ E₀ col σ hk I))
      (hG.aux_sym_266 h_step_41461 le_rfl)
  · have hr : g - k ≤ s := (Nat.sub_le g k).trans (aux_lem_451 hS).2.2.2.2.1
    refine aux_sym_6714 (aux_sym_10023 (aux_lem_8754 (hS.aux_sym_4531.2.1 _) (aux_lem_9332 (hS.aux_sym_4531.1 _) _)) _) ?_
    have h1 : (g - k) * s ≤ G^[1] s := hG.aux_sym_351 (i := 0) hr le_rfl
    exact hG.up (hG.aux_sym_266 (i := 1) (hG.aux_sym_582 1 s) h1) (by norm_num)
  · exact aux_sym_413

theorem aux_lem_10308 (hk : k ≤ g) (hPc : ∀ c, aux_sym_388 (G s) (aux_sym_8100 c)) (j : AuxNs105 𝓗 k) :
    aux_sym_388 (G^[9] s) (mvpolyOptionDef_23 𝓗 a₀ E₀ col σ T aux_sym_8100 α f j) := by
  have hr : g - k ≤ s := (Nat.sub_le g k).trans (aux_lem_451 hS).2.2.2.2.1
  have aux_sym_1427 : k ≤ s := hk.trans (aux_lem_451 hS).2.2.2.2.1
  rcases j with ⟨i, j⟩ | I | q | c | u
  · exact aux_sym_6714 (aux_lem_23892 hG hS a₀ E₀ col σ hk) (hG.aux_sym_3857 (by norm_num) le_rfl)
  · refine aux_sym_6714 (aux_lem_8754 (aux_lem_9332 (aux_lem_23892 hG hS a₀ E₀ col σ hk) _)
      (aux_lem_9332 (aux_sym_10023 (hS.aux_sym_4531.2.1 _) _) _)) ?_
    have h1 : (g - k) * G^[4] s ≤ G^[5] s := hG.aux_sym_351 (hr.trans (hG.aux_sym_582 4 s)) le_rfl
    have h2 : k * s ≤ G^[5] s := hG.up (hG.aux_sym_351 (i := 0) aux_sym_1427 le_rfl) (by norm_num)
    exact hG.up (hG.aux_sym_266 h1 h2) (by norm_num)
  · exact aux_sym_413
  · refine aux_sym_6714 (aux_sym_10023 (mvpoly_lem_307 (hPc c) _) _) ?_
    have h2 : 2 ≤ G^[1] s := by have := hG.aux_le_lem_2123 s; simp only [Function.iterate_one]; omega
    exact hG.up (hG.aux_sym_351 (i := 1) h2 le_rfl) (by norm_num)
  · refine aux_sym_6714 (aux_sym_10023 (aux_lem_8754 (aux_lem_8754 (hS.aux_sym_4531.2.2.2 _) (hS.aux_sym_4531.1 _))
      (hS.aux_sym_4531.2.1 _)) _) ?_
    have h1 : s + s ≤ G^[1] s := hG.aux_sym_266 (i := 0) le_rfl le_rfl
    exact hG.up (hG.aux_sym_266 (i := 1) h1 (hG.aux_sym_582 1 s)) (by norm_num)

end aux_sym_5167.aux_sym_6953.AuxNs6656.AuxNs6531
