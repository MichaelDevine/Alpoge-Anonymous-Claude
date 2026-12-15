import Proofs.PolynomialRings.PolynomialRingsValuesNs4ValuesWittSubspaceNs120Part2
import Proofs.CombinatoricsGraph.EffectiveFormMvpolyPolySuppPart7

noncomputable section
namespace Arithmetic2.FixedDegree
open MvPolynomial Arithmetic2.V Arithmetic2.V.WittSubspaceNs66 PolynomialRingsValuesNs4

namespace PolynomialRingsNs1622

variable {s r : ℕ} {φ : Type}

theorem prod_eq_lem_286 [Fintype φ] [DecidableEq φ] {R : Type} [CommMonoid R]
    (F : PolynomialRingsStruct460 s r φ → R) (i₀ : PolynomialRingsStruct460 s r φ) (n : ℕ) :
    ∏ i, F i ^ PolynomialRingsValuesNs4.matrix_linear_eq_lem_138 i₀ n i = F i₀ ^ n := by
  simp [PolynomialRingsValuesNs4.matrix_linear_eq_lem_138, pow_ite]

theorem sum_le_lem_1416 {ι : Type} [Fintype ι] (κ : WittSubspaceNs8 ι) (D W : ℕ) :
    κ.artin_galois_exists_lem_16 D W ≤ D + W + 2 * ∑ l, (κ.e l).natAbs + 1 := by
  unfold WittSubspaceNs8.artin_galois_exists_lem_16
  generalize κ.kind = k
  fin_cases k <;> simp
  omega

theorem sum_le_lem_1376 {κ : WittSubspaceNs8 (Fin s ⊕ Fin r)} {W : ℕ} (h : κ.IsLinearRecurrenceEqZeroPred W) :
    ∑ l, (κ.e l).natAbs ≤ (s + r) * W := by
  calc ∑ l, (κ.e l).natAbs ≤ ∑ _l : Fin s ⊕ Fin r, W := Finset.sum_le_sum fun l _ => h.1 l
    _ = (s + r) * W := by simp

theorem polynomial_rings_le_lem_1208 [Fintype φ] [DecidableEq φ] {P : WittSubspaceNs422 s r φ} {D W T θ g : ℕ}
    (hP : P.CoreArithmeticNs2644 W T θ g) (hg : s + r + D + W ≤ g) (j : Fin (s + 1)) (f : φ)
    (i : PolynomialRingsStruct460 s r φ) : polynomialRingsDef_108 P D W j f i ≤ combinatoricsGraphDef_18 g := by
  obtain ⟨-, -, -, h_step_hyp_4362, hG, -⟩ := hP
  have h1 := sum_le_lem_1416 (P.shape f) D W
  have h2 := sum_le_lem_1376 (h_step_hyp_4362 f)
  have h3 := (hG (j : ℕ)).1
  have h4 : (s + r) * W ≤ g * g := Nat.mul_le_mul (by omega) (by omega)
  have hs : ∀ (i₀ : PolynomialRingsStruct460 s r φ) n, PolynomialRingsValuesNs4.matrix_linear_eq_lem_138 i₀ n i ≤ n := fun i₀ n => by
    unfold PolynomialRingsValuesNs4.matrix_linear_eq_lem_138
    split_ifs <;> omega
  have hk : polynomialRingsDef_108 P D W j f i ≤ (P.shape f).artin_galois_exists_lem_16 D W + P.G j := by
    have h5 := hs (polynomialRingsDef_966 (P.shape f).real) ((P.shape f).artin_galois_exists_lem_16 D W)
    have core_arithmetic_eq_lem_23628 := hs polynomialRingsDef_1112 (P.G j)
    simp only [polynomialRingsDef_108, Pi.add_apply]
    split_ifs
    · omega
    · simp only [Pi.zero_apply]
      omega
  unfold combinatoricsGraphDef_18
  nlinarith

theorem prod_eq_lem_470 [Fintype φ] [DecidableEq φ] (P : WittSubspaceNs422 s r φ) (𝓛 : PolynomialRingsNs116 (Fin s) r)
    (D W : ℕ) {R : Type} [CommRing R] (c : 𝓛.γ → R) (x : WittSubspaceNs120 s r φ → R) (j : Fin (s + 1))
    (f : φ) : ∏ i, abelianHeightsDef_36 c x (IsAbsLtPred12 P 𝓛 i) ^ polynomialRingsDef_108 P D W j f i =
      abelianHeightsDef_36 c x (deriv_norm_eventually_lem (P.shape f).real) ^ (P.shape f).artin_galois_exists_lem_16 D W *
        abelianHeightsDef_36 c x (size (P.shape f).real) ^ P.G j := by
  simp only [polynomialRingsDef_108, Pi.add_apply, pow_add, Finset.prod_mul_distrib, prod_eq_lem_286]
  cases (P.shape f).real
  · simp [IsAbsLtPred12, polynomialRingsDef_966, size]
  · simp only [↓reduceIte, prod_eq_lem_286]
    simp [IsAbsLtPred12, polynomialRingsDef_966, polynomialRingsDef_1112, size]

end PolynomialRingsNs1622

open PolynomialRingsNs1622 in
theorem polynomial_rings_eq_lem_4562 : PolynomialRingsNs1622 := by
  intro hFE s r D W T θ e t g φ _ _ P 𝓛 h_closed_hyp_32 R _ c x E hE z f j κ u v
  obtain ⟨hP, -, hg⟩ := h_closed_hyp_32
  have hden : E * ∏ i, abelianHeightsDef_36 c x (IsAbsLtPred12 P 𝓛 i) ^ combinatoricsGraphDef_18 g = 1 := by
    rw [mul_comm, ← hE]
    simp [mvpolyPolyDerivDef_4, map_prod, map_pow]
  have key := hFE R (PolynomialRingsStruct460 s r φ) (fun i => abelianHeightsDef_36 c x (IsAbsLtPred12 P 𝓛 i)) (combinatoricsGraphDef_18 g)
    (polynomialRingsDef_108 P D W j f) E (abelianHeightsDef_36 c x (IsProdLePred16 P 𝓛 D T j f))
    (fun i => polynomial_rings_le_lem_1208 hP (by omega) j f i) hden
  rw [prod_eq_lem_470] at key
  calc z.β (some j) f * u ^ κ.artin_galois_exists_lem_16 D W * v ^ P.G j
      = E * (abelianHeightsDef_36 c x (IsProdLePred16 P 𝓛 D T j f) * ∏ i, abelianHeightsDef_36 c x (IsAbsLtPred12 P 𝓛 i) ^
          (combinatoricsGraphDef_18 g - polynomialRingsDef_108 P D W j f i)) * (abelianHeightsDef_36 c x (deriv_norm_eventually_lem (P.shape f).real) ^
          (P.shape f).artin_galois_exists_lem_16 D W * abelianHeightsDef_36 c x (size (P.shape f).real) ^ P.G j) := by
        simp only [z, κ, u, v, polynomialRingsDef_670, polynomialRingsDef_578, polynomialRingsDef, Option.elim, map_mul,
          map_prod, map_pow]
        ring
    _ = abelianHeightsDef_36 c x (IsProdLePred16 P 𝓛 D T j f) := key
    _ = _ := by simp [z, polynomialRingsDef_670, IsProdLePred16, map_prod, map_pow]

end Arithmetic2.FixedDegree

end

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
    (combinatorics_graph_eq_lem_6106 (𝓛.γ ⊕ (Fin s ⊕ Fin r)) ((𝓛.γ ⊕ Fin s) ⊕ Fin r) g g (𝓛.ρ i) 0).2.2.2.2.2.2.2.2.2.1
        (h_step_hyp_59840.2.2 i) _
  have hd : ∀ i (k : Fin r), Bounded2 (2 * g)
      (pderiv (.inr k) (rename (Equiv.sumAssoc 𝓛.γ (Fin s) (Fin r)).symm (𝓛.ρ i))) := fun i k =>
    (combinatorics_graph_eq_lem_6106 ((𝓛.γ ⊕ Fin s) ⊕ Fin r) Unit g g _ 0).2.2.2.2.2.2.2.2.1 (hρ i) _
  have diff_det_eq_of_matrix_lem_6 := (combinatorics_graph_eq_lem_6106 ((𝓛.γ ⊕ Fin s) ⊕ Fin r) (Fin r)
      (2 * g) 1 0 0).2.2.2.2.2.2.2.2.2.2.2.2.2.1
    (Matrix.of fun i k => pderiv (.inr k)
        (rename (Equiv.sumAssoc 𝓛.γ (Fin s) (Fin r)).symm (𝓛.ρ i)))
    (fun i k => hd i k)
  rw [Fintype.card_fin] at diff_det_eq_of_matrix_lem_6
  exact (combinatorics_graph_eq_lem_6106 ((𝓛.γ ⊕ Fin s) ⊕ Fin r)
      (𝓛.γ ⊕ WittSubspaceNs120 s r φ) _ 1 _ 0).2.2.2.2.2.2.2.2.2.1 diff_det_eq_of_matrix_lem_6 _

private theorem polynomial_rings_prop_lem_2020 [Fintype φ] {D W T θ e t g : ℕ}
    (h_closed_hyp_32 : IsPolynomialRingsPropPred28 D W T θ e t g P 𝓛)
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
    have : (g + 2) * (3 * g + 2) ≤ (g + 2) * ((g + 2) * (g + 2)) :=
        Nat.mul_le_mul le_rfl (by nlinarith)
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
  have mvpoly_poly_tot_deg_le_lem_206 : ∏ i', abelianHeightsDef_36 c x (IsAbsLtPred12 P 𝓛 i') ^ matrix_linear_eq_lem_138 i 1 i' =
      abelianHeightsDef_36 c x (IsAbsLtPred12 P 𝓛 i) := by
    rw [Finset.prod_eq_single i]
    · simp [matrix_linear_eq_lem_138]
    · intro b _ hb; simp [matrix_linear_eq_lem_138, hb]
    · simp
  rw [mvpoly_poly_tot_deg_le_lem_206] at h
  refine ⟨E * abelianHeightsDef_36 c x (polynomialRingsDef P 𝓛 g (matrix_linear_eq_lem_138 i 1) 1), ?_,
    polynomialRingsDef P 𝓛 g (matrix_linear_eq_lem_138 i 1) 1, (h_eq_hyp_7502 _ 1
        (witt_subspace_prop_of_mvpoly_poly_lem_190 (Nat.one_le_pow _ _ (by omega)) mvpoly_poly_eq_lem_34)).1, rfl⟩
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

end

noncomputable section
namespace Arithmetic2.FixedDegree
open MvPolynomial Arithmetic2.V Arithmetic2.V.WittSubspaceNs66 Arithmetic2.V.EffectiveForm PolynomialRingsValuesNs4

private lemma mvpoly_poly_supp_eq_lem_18 {σ : Type} {n : ℕ} (hn : 1 ≤ n) (v : σ) :
    Bounded2 n (X v : MvPolynomial σ ℤ) := by
  refine ⟨by rw [totalDegree_X]; exact hn, ?_⟩
  rw [support_X]
  simpa using Nat.one_le_two_pow

private lemma mvpoly_poly_supp_le_lem_146 {σ : Type} (n : ℕ) : Bounded2 n (1 : MvPolynomial σ ℤ) := by
  refine ⟨by simp, ?_⟩
  rw [support_one]
  simpa using Nat.one_le_two_pow

private lemma polynomial_rings_prop_lem_1642 {γ : Type} {s r : ℕ} {φ : Type} {n : ℕ} (hn : 1 ≤ n) (a : Bool) :
    Bounded2 n (size (γ := γ) (s := s) (r := r) (φ := φ) a) := by
  cases a
  · exact mvpoly_poly_supp_le_lem_146 n
  · exact mvpoly_poly_supp_eq_lem_18 hn _

private lemma polynomial_rings_eq_lem_2654 (hF : ProdStruct16) {s r : ℕ} {φ : Type} [Fintype φ]
    (P : WittSubspaceNs422 s r φ) (𝓛 : PolynomialRingsNs116 (Fin s) r) (g : ℕ) {R : Type} [CommRing R] (c : 𝓛.γ → R)
    (x : WittSubspaceNs120 s r φ → R) (E : R) (hE : abelianHeightsDef_36 c x (mvpolyPolyDerivDef_4 P 𝓛 g) * E = 1)
    (a : Poly 𝓛.γ s r φ) : abelianHeightsDef_36 c x a = E * abelianHeightsDef_36 c x (polynomialRingsDef P 𝓛 g 0 a) := by
  have h_exp_le_hyp_114 : E * ∏ i, abelianHeightsDef_36 c x (IsAbsLtPred12 P 𝓛 i) ^ combinatoricsGraphDef_18 g = 1 := by
    rw [mul_comm]
    simpa [mvpolyPolyDerivDef_4, map_prod, map_pow] using hE
  have h := hF R (PolynomialRingsStruct460 s r φ) (fun i => abelianHeightsDef_36 c x (IsAbsLtPred12 P 𝓛 i)) (combinatoricsGraphDef_18 g) 0 E
    (abelianHeightsDef_36 c x a) (fun _ => Nat.zero_le _) h_exp_le_hyp_114
  simp only [Pi.zero_apply, pow_zero, Finset.prod_const_one, mul_one, Nat.sub_zero] at h
  simp only [polynomialRingsDef, map_mul, map_prod, map_pow, Pi.zero_apply, Nat.sub_zero]
  exact h.symm

theorem polynomial_rings_le_lem_528 : IsPolynomialRingsEqPred1056 := by
  intro hF s r D W T θ e t g φ _ _ P 𝓛 _ hfr h_step_hyp_1538 R _ c x E hE q
  have hpos : 1 ≤ (g + 2) ^ 4 := Nat.one_le_pow _ _ (by omega)
  have free : ∀ a, Bounded2 ((g + 2) ^ 4) a → q (abelianHeightsDef_36 c x a) := fun a ha =>
    ⟨_, (hfr 0 a ha).1, polynomial_rings_eq_lem_2654 hF P 𝓛 g c x E hE a⟩
  have artinGaloisDef_934 : ∀ j f i, q (E * abelianHeightsDef_36 c x (polynomialRingsDef_1046 P 𝓛 g j f i)) := fun j f i =>
    ⟨_, (h_step_hyp_1538 j f i).1, rfl⟩
  have mvpoly_poly_exists_lem_126 : ∀ j f i a, polynomialRingsDef_1046 P 𝓛 g j f i = polynomialRingsDef P 𝓛 g 0 a → q (abelianHeightsDef_36 c x a) :=
    fun j f i a h => ⟨_, (h_step_hyp_1538 j f i).1, by rw [h]; exact polynomial_rings_eq_lem_2654 hF P 𝓛 g c x E hE a⟩
  refine ⟨fun l => ⟨free _ (mvpoly_poly_supp_eq_lem_18 hpos _), fun k => free _ (mvpoly_poly_supp_eq_lem_18 hpos _)⟩,
    fun a => ⟨free _ (mvpoly_poly_supp_eq_lem_18 hpos _), free _ (polynomial_rings_prop_lem_1642 hpos a)⟩, fun j f i => ?_⟩
  rcases i with (((_ | l) | l) | q') | (_ | q')
  · exact mvpoly_poly_exists_lem_126 0 f (.inl (.inl (.inl none))) _ rfl
  · exact artinGaloisDef_934 0 f _
  · exact artinGaloisDef_934 0 f _
  · exact artinGaloisDef_934 _ f _
  · exact mvpoly_poly_exists_lem_126 0 f (.inr none) _ rfl
  · exact mvpoly_poly_exists_lem_126 (j.getD 0) f (.inr (some q')) _ rfl

end Arithmetic2.FixedDegree

end

noncomputable section
namespace Arithmetic2.FixedDegree
open MvPolynomial Arithmetic2.V Arithmetic2.V.WittSubspaceNs66 Arithmetic2.V.EffectiveForm PolynomialRingsValuesNs4

namespace PolynomialRingsNs1932

variable {s r g : ℕ} {φ : Type} [Fintype φ] {R : Type} [CommRing R]

theorem polynomial_rings_eq_lem_4858 (hF : ProdStruct16) (P : WittSubspaceNs422 s r φ) (𝓛 : PolynomialRingsNs116 (Fin s) r)
    (c : 𝓛.γ → R) (x : WittSubspaceNs120 s r φ → R) (E : R)
    (hden : abelianHeightsDef_36 c x (mvpolyPolyDerivDef_4 P 𝓛 g) * E = 1) (a : Poly 𝓛.γ s r φ) :
    E * abelianHeightsDef_36 c x (polynomialRingsDef P 𝓛 g 0 a) = abelianHeightsDef_36 c x a := by
  have hE : E * ∏ i, abelianHeightsDef_36 c x (IsAbsLtPred12 P 𝓛 i) ^ combinatoricsGraphDef_18 g = 1 := by
    rw [mvpolyPolyDerivDef_4, map_prod] at hden
    simp only [map_pow] at hden
    rw [mul_comm]
    exact hden
  have h := hF R (PolynomialRingsStruct460 s r φ) (fun i => abelianHeightsDef_36 c x (IsAbsLtPred12 P 𝓛 i)) (combinatoricsGraphDef_18 g) 0 E
    (abelianHeightsDef_36 c x a) (fun _ => Nat.zero_le _) hE
  simp only [Pi.zero_apply, Nat.sub_zero, pow_zero, Finset.prod_const_one, mul_one] at h
  rw [polynomialRingsDef, map_mul, map_prod]
  simp only [Pi.zero_apply, Nat.sub_zero, map_pow]
  exact h

end PolynomialRingsNs1932

open PolynomialRingsNs1932 in
theorem abs_lt_lem_150 : PolynomialRingsNs1932 := by
  intro hF s r D W T θ e t g φ _ _ P 𝓛 _ R _ c x E hden z j f
  refine ⟨rfl, ?_⟩
  rintro ((((_ | l) | l) | q) | _ | q) <;>
    simp only [z, WittSubspaceNs422.wittSubspaceDef_20, polynomialRingsDef_670, polynomialRingsDef_1046, Sum.elim_inl, Sum.elim_inr,
      Option.elim_none, Option.elim_some]
  all_goals exact (polynomial_rings_eq_lem_4858 hF P 𝓛 c x E hden _).symm

end Arithmetic2.FixedDegree

end

namespace Arithmetic2.FixedDegree
open PolynomialRingsValuesNs4

theorem abs_eq_lem_280 : IsPolynomialRingsEqPred1106 := by
  intro s r φ F _ P z q ⟨hx, hu, he⟩ l
  rcases l with l | ⟨l, k⟩ | a | _ | ⟨j, f, i, k⟩ | ⟨j, f, i⟩
  · exact (hx l).1
  · exact (hx l).2 k
  · exact (hu a).1
  · exact (hu true).2
  · exact he (some j) f (Sum.inr (some (i, k)))
  · exact he (some j) f (Sum.inl (Sum.inr (none, i)))

end Arithmetic2.FixedDegree

noncomputable section
namespace Arithmetic2.FixedDegree
open MvPolynomial Arithmetic2.V Arithmetic2.V.WittSubspaceNs66 Arithmetic2.V.EffectiveForm PolynomialRingsValuesNs4
open Arithmetic2.V.MatrixLinearNs768.PolynomialRingsNs14 (subst)

namespace PolynomialRingsNs672

variable {s r : ℕ} {φ γ F : Type} [Field F]

theorem polynomial_rings_prop_lem_2054 (c : γ → F) (z : CoreArithmeticNs64 s r φ F) (l : Fin s ⊕ Fin r) :
    abelianHeightsDef_36 c (wittCoeffDef_12 z) (artinGaloisDef_50 (γ := γ) (φ := φ) l) = z.x l := by
  simp [abelianHeightsDef_36, artinGaloisDef_50, wittCoeffDef_12]

theorem polynomial_rings_prop_lem_470 (c : γ → F) (z : CoreArithmeticNs64 s r φ F) (l : Fin s ⊕ Fin r) (k : Fin s) :
    abelianHeightsDef_36 c (wittCoeffDef_12 z) (coreArithmeticDef_2130 (γ := γ) (φ := φ) l k) = z.ν l k := by
  simp [abelianHeightsDef_36, coreArithmeticDef_2130, wittCoeffDef_12]

theorem polynomial_rings_prop_lem_1694 (c : γ → F) (z : CoreArithmeticNs64 s r φ F) (a : Bool) :
    abelianHeightsDef_36 c (wittCoeffDef_12 z) (deriv_norm_eventually_lem (γ := γ) (s := s) (r := r) (φ := φ) a) = z.u a := by
  simp [abelianHeightsDef_36, deriv_norm_eventually_lem, wittCoeffDef_12]

theorem polynomial_rings_prop_lem_932 (c : γ → F) (z : CoreArithmeticNs64 s r φ F) :
    abelianHeightsDef_36 c (wittCoeffDef_12 z) (size (γ := γ) (s := s) (r := r) (φ := φ) true) = z.v true := by
  simp [abelianHeightsDef_36, size, wittCoeffDef_12]

theorem polynomial_rings_prop_lem_64 (c : γ → F) (z : CoreArithmeticNs64 s r φ F) (j : Fin (s + 1)) (f : φ) (i : Fin (s + r)) :
    abelianHeightsDef_36 c (wittCoeffDef_12 z) (IsPolynomialRingsLePred192 (γ := γ) j f (i, i)) = z.b j f (i, i) := by
  simp [abelianHeightsDef_36, IsPolynomialRingsLePred192, wittCoeffDef_12]

end PolynomialRingsNs672

open PolynomialRingsNs672 in
theorem abs_eq_lem_1026 : PolynomialRingsNs672 := by
  intro hF matrix_eq_zero_lem_168 s r D W T θ e t g φ _ _ P 𝓛 _ F _ c z hU h_step_hyp_5298
  rw [mvpolyPolyDerivDef_4, map_prod, Finset.prod_ne_zero_iff]
  intro i _
  rw [map_pow]
  apply pow_ne_zero
  rcases i with l | a | u | j | ⟨j, f, i⟩ | u
  · rw [show IsAbsLtPred12 P 𝓛 (.inl l) = artinGaloisDef_50 l from rfl, polynomial_rings_prop_lem_2054]
    exact hU.1 l
  · rw [show IsAbsLtPred12 P 𝓛 (.inr (.inl a)) = deriv_norm_eventually_lem a from rfl, polynomial_rings_prop_lem_1694]
    exact (hU.2.1 a).1
  · rw [show IsAbsLtPred12 P 𝓛 (.inr (.inr (.inl u))) = size true from rfl, polynomial_rings_prop_lem_932]
    exact (hU.2.1 true).2
  · rw [show IsAbsLtPred12 P 𝓛 (.inr (.inr (.inr (.inl j)))) = polynomialRingsDef_1222 P j from rfl,
      (hF s r φ 𝓛.γ F P c (wittCoeffDef_12 z) z fun l k => (polynomial_rings_prop_lem_470 c z l k).symm).2]
    exact (hU.2.2 j).1
  · rw [show IsAbsLtPred12 P 𝓛 (.inr (.inr (.inr (.inr (.inl (j, f, i)))))) =
      IsPolynomialRingsLePred192 j f (i, i) from rfl, polynomial_rings_prop_lem_64]
    exact (hU.2.2 j).2 f i
  · rw [show IsAbsLtPred12 P 𝓛 (.inr (.inr (.inr (.inr (.inr u))))) = polynomialRingsDef_294 𝓛 from rfl,
      ← matrix_eq_zero_lem_168 s r φ F 𝓛 c (wittCoeffDef_12 z)]
    simpa only [polynomial_rings_prop_lem_2054] using h_step_hyp_5298

end Arithmetic2.FixedDegree

end
