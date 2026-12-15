import Proofs.PolynomialRings.FixedDegreePolynomialRingsPred28
import Proofs.CombinatoricsGraph.EffectiveFormMvpolyPolySupp

noncomputable section
namespace Arithmetic2.FixedDegree
open MvPolynomial Arithmetic2.V Arithmetic2.V.WittSubspaceNs66 Arithmetic2.V.EffectiveForm PolynomialRingsValuesNs4
open Arithmetic2.V.MatrixLinearNs768.PolynomialRingsNs14 (subst)

namespace PolynomialRingsNs724

variable {s r : ℕ} {φ : Type} (P : WittSubspaceNs422 s r φ) (𝓛 : PolynomialRingsNs116 (Fin s) r)

private theorem witt_subspace_prop_of_mvpoly_poly_lem_190 {σ : Type} {a b : ℕ} {p : MvPolynomial σ ℤ} (h : a ≤ b)
    (hp : Bounded2 a p) : Bounded2 b p :=
  (combinatorics_graph_eq_lem_6106 σ σ a b p 0).1 h hp

private theorem mvpoly_poly_inj_le_lem_8 {σ : Type} (v : σ) : Bounded2 1 (X v : MvPolynomial σ ℤ) :=
  (combinatorics_graph_eq_lem_6106 σ σ 1 1 0 0).2.2.1 v

private theorem mvpoly_poly_eq_lem_34 {σ : Type} : Bounded2 1 (1 : MvPolynomial σ ℤ) := by
  have h := (combinatorics_graph_eq_lem_6106 σ σ 1 1 0 0).2.2.2.1 1 (by norm_num)
  simpa using h

private theorem mvpoly_poly_le_lem_90 {σ : Type} : Bounded2 1 (0 : MvPolynomial σ ℤ) :=
  (combinatorics_graph_eq_lem_6106 σ σ 1 1 0 0).2.1

private theorem polynomial_rings_prop_lem_190 (j : ℕ) (l : Fin s ⊕ Fin r) (k : Fin (s + r)) :
    Bounded2 1 (P.matrixDef_10 (polynomialRingsDef_908 (γ := 𝓛.γ)) j l k) := by
  unfold WittSubspaceNs422.matrixDef_10
  split_ifs
  · exact mvpoly_poly_inj_le_lem_8 _
  · exact mvpoly_poly_eq_lem_34
  · exact mvpoly_poly_le_lem_90

private theorem polynomial_rings_prop_lem_480 (j : ℕ) :
    Bounded2 ((s + r) * (1 + (s + r))) (polynomialRingsDef_1222 (γ := 𝓛.γ) P j) := by
  have h := (combinatorics_graph_eq_lem_6106 (𝓛.γ ⊕ WittSubspaceNs120 s r φ) (Fin (s + r)) 1 1 0 0).2.2.2.2.2.2.2.2.2.2.2.2.2.1
    ((P.matrixDef_10 (polynomialRingsDef_908 (γ := 𝓛.γ)) j).submatrix finSumFinEquiv.symm id)
    (fun i k => polynomial_rings_prop_lem_190 P 𝓛 j _ _)
  simpa [polynomialRingsDef_1222, Fintype.card_fin] using h

private theorem polynomial_rings_prop_lem_840 {g : ℕ} (h_step_hyp_59840 : 𝓛.PolynomialRingsNs10 g) :
    Bounded2 (r * (2 * g + r)) (polynomialRingsDef_294 (φ := φ) 𝓛) := by
  have hρ : ∀ i, Bounded2 g (rename (Equiv.sumAssoc 𝓛.γ (Fin s) (Fin r)).symm (𝓛.ρ i)) := fun i =>
    (combinatorics_graph_eq_lem_6106 (𝓛.γ ⊕ (Fin s ⊕ Fin r)) ((𝓛.γ ⊕ Fin s) ⊕ Fin r) g g (𝓛.ρ i) 0).2.2.2.2.2.2.2.2.2.1 (h_step_hyp_59840.2.2 i) _
  have hd : ∀ i (k : Fin r), Bounded2 (2 * g)
      (pderiv (.inr k) (rename (Equiv.sumAssoc 𝓛.γ (Fin s) (Fin r)).symm (𝓛.ρ i))) := fun i k =>
    (combinatorics_graph_eq_lem_6106 ((𝓛.γ ⊕ Fin s) ⊕ Fin r) Unit g g _ 0).2.2.2.2.2.2.2.2.1 (hρ i) _
  have diff_det_eq_of_matrix_lem_6 := (combinatorics_graph_eq_lem_6106 ((𝓛.γ ⊕ Fin s) ⊕ Fin r) (Fin r) (2 * g) 1 0 0).2.2.2.2.2.2.2.2.2.2.2.2.2.1
    (Matrix.of fun i k => pderiv (.inr k) (rename (Equiv.sumAssoc 𝓛.γ (Fin s) (Fin r)).symm (𝓛.ρ i)))
    (fun i k => hd i k)
  rw [Fintype.card_fin] at diff_det_eq_of_matrix_lem_6
  exact (combinatorics_graph_eq_lem_6106 ((𝓛.γ ⊕ Fin s) ⊕ Fin r) (𝓛.γ ⊕ WittSubspaceNs120 s r φ) _ 1 _ 0).2.2.2.2.2.2.2.2.2.1 diff_det_eq_of_matrix_lem_6 _

private theorem polynomial_rings_prop_lem_2020 [Fintype φ] {D W T θ e t g : ℕ} (h_closed_hyp_32 : IsPolynomialRingsPropPred28 D W T θ e t g P 𝓛)
    (i : PolynomialRingsStruct460 s r φ) : Bounded2 ((g + 2) ^ 4) (IsAbsLtPred12 P 𝓛 i) := by
  have hsr : s + r ≤ g := by have := h_closed_hyp_32.2.2; omega
  have h4 : (g + 2) * (g + 2) ≤ (g + 2) ^ 4 := by
    rw [← pow_two]; exact Nat.pow_le_pow_right (by omega) (by omega)
  have h1 : 1 ≤ (g + 2) ^ 4 := Nat.one_le_pow _ _ (by omega)
  rcases i with l | a | u | j | ⟨j, f, k⟩ | u
  · exact witt_subspace_prop_of_mvpoly_poly_lem_190 h1 (mvpoly_poly_inj_le_lem_8 _)
  · exact witt_subspace_prop_of_mvpoly_poly_lem_190 h1 (mvpoly_poly_inj_le_lem_8 _)
  · exact witt_subspace_prop_of_mvpoly_poly_lem_190 h1 (mvpoly_poly_inj_le_lem_8 _)
  · refine witt_subspace_prop_of_mvpoly_poly_lem_190 ?_ (polynomial_rings_prop_lem_480 P 𝓛 j)
    exact le_trans (Nat.mul_le_mul (by omega) (by omega)) h4
  · show Bounded2 _ (IsPolynomialRingsLePred192 j f (k, k))
    simp only [IsPolynomialRingsLePred192, le_refl, ↓reduceIte]
    exact witt_subspace_prop_of_mvpoly_poly_lem_190 h1 (mvpoly_poly_inj_le_lem_8 _)
  · refine witt_subspace_prop_of_mvpoly_poly_lem_190 ?_ (polynomial_rings_prop_lem_840 𝓛 h_closed_hyp_32.2.1)
    have hr : r ≤ g := by omega
    have : r * (2 * g + r) ≤ (g + 2) * (3 * g + 2) := Nat.mul_le_mul (by omega) (by omega)
    have : (g + 2) * (3 * g + 2) ≤ (g + 2) * ((g + 2) * (g + 2)) := Nat.mul_le_mul le_rfl (by nlinarith)
    have : (g + 2) * ((g + 2) * (g + 2)) ≤ (g + 2) ^ 4 := by
      have : (g + 2) ^ 3 ≤ (g + 2) ^ 4 := Nat.pow_le_pow_right (by omega) (by omega)
      calc (g + 2) * ((g + 2) * (g + 2)) = (g + 2) ^ 3 := by ring
        _ ≤ _ := this
    omega

variable [Fintype φ] {R : Type} [CommRing R] (c : 𝓛.γ → R) (x : WittSubspaceNs120 s r φ → R)

private theorem prod_eq_lem_192 (g : ℕ) :
    abelianHeightsDef_36 c x (mvpolyPolyDerivDef_4 P 𝓛 g) = ∏ i, abelianHeightsDef_36 c x (IsAbsLtPred12 P 𝓛 i) ^ combinatoricsGraphDef_18 g := by
  simp [mvpolyPolyDerivDef_4, map_prod, map_pow]

private theorem prod_eq_lem_32 (g : ℕ) (k : PolynomialRingsStruct460 s r φ → ℕ) (a : Poly 𝓛.γ s r φ) :
    abelianHeightsDef_36 c x (polynomialRingsDef P 𝓛 g k a) =
      abelianHeightsDef_36 c x a * ∏ i, abelianHeightsDef_36 c x (IsAbsLtPred12 P 𝓛 i) ^ (combinatoricsGraphDef_18 g - k i) := by
  simp [polynomialRingsDef, map_mul, map_prod, map_pow]

private theorem polynomial_rings_prop_of_mvpoly_poly_lem_112 (hFE : ProdStruct16) {g : ℕ}
    (h_eq_hyp_7502 : ∀ k a, Bounded2 ((g + 2) ^ 4) a → Bounded2 ((g + 2) ^ 20) (polynomialRingsDef P 𝓛 g k a))
    (E : R) (hE : abelianHeightsDef_36 c x (mvpolyPolyDerivDef_4 P 𝓛 g) * E = 1) (a : Poly 𝓛.γ s r φ)
    (ha : Bounded2 ((g + 2) ^ 4) a) :
    ∃ A : MvPolynomial (𝓛.γ ⊕ WittSubspaceNs120 s r φ) ℤ, A.totalDegree ≤ (g + 2) ^ 20 ∧
      abelianHeightsDef_36 c x a = E * abelianHeightsDef_36 c x A := by
  have h_exp_le_hyp_114 : E * ∏ i, abelianHeightsDef_36 c x (IsAbsLtPred12 P 𝓛 i) ^ combinatoricsGraphDef_18 g = 1 := by
    rw [← prod_eq_lem_192, mul_comm]; exact hE
  have h := hFE R (PolynomialRingsStruct460 s r φ) (fun i => abelianHeightsDef_36 c x (IsAbsLtPred12 P 𝓛 i)) (combinatoricsGraphDef_18 g) 0 E
    (abelianHeightsDef_36 c x a) (fun _ => Nat.zero_le _) h_exp_le_hyp_114
  simp only [Pi.zero_apply, Nat.sub_zero, pow_zero, Finset.prod_const_one, mul_one] at h
  refine ⟨polynomialRingsDef P 𝓛 g 0 a, (h_eq_hyp_7502 0 a ha).1, ?_⟩
  rw [prod_eq_lem_32]
  simp only [Pi.zero_apply, Nat.sub_zero]
  exact h.symm

private theorem mvpoly_poly_tot_deg_le_lem_24 [DecidableEq φ] (hFE : ProdStruct16) {g : ℕ}
    (h_eq_hyp_7502 : ∀ k a, Bounded2 ((g + 2) ^ 4) a → Bounded2 ((g + 2) ^ 20) (polynomialRingsDef P 𝓛 g k a))
    (E : R) (hE : abelianHeightsDef_36 c x (mvpolyPolyDerivDef_4 P 𝓛 g) * E = 1) (i : PolynomialRingsStruct460 s r φ) :
    ∃ a', abelianHeightsDef_36 c x (IsAbsLtPred12 P 𝓛 i) * a' = 1 ∧
      ∃ A : MvPolynomial (𝓛.γ ⊕ WittSubspaceNs120 s r φ) ℤ, A.totalDegree ≤ (g + 2) ^ 20 ∧
        a' = E * abelianHeightsDef_36 c x A := by
  have h_exp_le_hyp_114 : E * ∏ i, abelianHeightsDef_36 c x (IsAbsLtPred12 P 𝓛 i) ^ combinatoricsGraphDef_18 g = 1 := by
    rw [← prod_eq_lem_192, mul_comm]; exact hE
  have hk : ∀ i', matrix_linear_eq_lem_138 i 1 i' ≤ combinatoricsGraphDef_18 g := by
    intro i'
    have : 1 ≤ (g + 2) ^ 2 := Nat.one_le_pow _ _ (by omega)
    unfold matrix_linear_eq_lem_138 combinatoricsGraphDef_18
    split_ifs <;> omega
  have h := hFE R (PolynomialRingsStruct460 s r φ) (fun i => abelianHeightsDef_36 c x (IsAbsLtPred12 P 𝓛 i)) (combinatoricsGraphDef_18 g)
    (matrix_linear_eq_lem_138 i 1) E 1 hk h_exp_le_hyp_114
  have mvpoly_poly_tot_deg_le_lem_206 : ∏ i', abelianHeightsDef_36 c x (IsAbsLtPred12 P 𝓛 i') ^ matrix_linear_eq_lem_138 i 1 i' = abelianHeightsDef_36 c x (IsAbsLtPred12 P 𝓛 i) := by
    rw [Finset.prod_eq_single i]
    · simp [matrix_linear_eq_lem_138]
    · intro b _ hb; simp [matrix_linear_eq_lem_138, hb]
    · simp
  rw [mvpoly_poly_tot_deg_le_lem_206] at h
  refine ⟨E * abelianHeightsDef_36 c x (polynomialRingsDef P 𝓛 g (matrix_linear_eq_lem_138 i 1) 1), ?_,
    polynomialRingsDef P 𝓛 g (matrix_linear_eq_lem_138 i 1) 1, (h_eq_hyp_7502 _ 1 (witt_subspace_prop_of_mvpoly_poly_lem_190 (Nat.one_le_pow _ _ (by omega)) mvpoly_poly_eq_lem_34)).1, rfl⟩
  rw [prod_eq_lem_32, map_one]
  linear_combination h

end PolynomialRingsNs724

open PolynomialRingsNs724 in
theorem polynomial_rings_eq_lem_3694 : PolynomialRingsNs724 := by
  intro hFE h_step_hyp_39358 matrix_eq_zero_lem_168 s r D W T θ e t g φ _ _ P 𝓛 h_closed_hyp_32 h_eq_hyp_7502 R _ c x E hE q q' z
  have key : ∀ i, q' (abelianHeightsDef_36 c x (IsAbsLtPred12 P 𝓛 i)) := fun i =>
    ⟨polynomial_rings_prop_of_mvpoly_poly_lem_112 P 𝓛 c x hFE h_eq_hyp_7502 E hE _ (polynomial_rings_prop_lem_2020 P 𝓛 h_closed_hyp_32 i),
      mvpoly_poly_tot_deg_le_lem_24 P 𝓛 c x hFE h_eq_hyp_7502 E hE i⟩
  have matrix_linear_le_lem_796 : q' 1 := by
    have h1 : Bounded2 ((g + 2) ^ 4) (1 : Poly 𝓛.γ s r φ) :=
      witt_subspace_prop_of_mvpoly_poly_lem_190 (Nat.one_le_pow _ _ (by omega)) mvpoly_poly_eq_lem_34
    obtain ⟨A, hA, hA'⟩ := polynomial_rings_prop_of_mvpoly_poly_lem_112 P 𝓛 c x hFE h_eq_hyp_7502 E hE 1 h1
    rw [map_one] at hA'
    exact ⟨⟨A, hA, hA'⟩, 1, mul_one 1, A, hA, hA'⟩
  refine ⟨⟨fun l => key (.inl l), fun a => ⟨key (.inr (.inl a)), ?_⟩, fun j =>
    ⟨?_, fun f i => key (.inr (.inr (.inr (.inr (.inl (j, f, i))))))⟩⟩, ?_⟩
  · cases a
    · show q' (abelianHeightsDef_36 c x (size false))
      simp only [size, Bool.false_eq_true, ↓reduceIte, map_one]
      exact matrix_linear_le_lem_796
    · exact key (.inr (.inr (.inl ())))
  · rw [← (h_step_hyp_39358 s r φ 𝓛.γ R P c x z (fun _ _ => rfl)).2 j]
    exact key (.inr (.inr (.inr (.inl j))))
  · show q' (eval (fun l => abelianHeightsDef_36 c x (artinGaloisDef_50 l)) _)
    rw [matrix_eq_zero_lem_168 s r φ R 𝓛 c x]
    exact key (.inr (.inr (.inr (.inr (.inr ())))))

end Arithmetic2.FixedDegree
