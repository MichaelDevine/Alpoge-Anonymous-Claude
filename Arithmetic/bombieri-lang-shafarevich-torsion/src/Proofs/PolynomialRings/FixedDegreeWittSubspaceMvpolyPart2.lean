import Proofs.PolynomialRings.FixedDegreePolynomialRingsPred28

noncomputable section
namespace Arithmetic2.FixedDegree
open MvPolynomial Arithmetic2.V.WittSubspaceNs66 Arithmetic2.V.EffectiveForm PolynomialRingsValuesNs4

private theorem witt_subspace_prop_of_mvpoly_poly_lem_190 (hL : CombinatoricsGraphNs518) {σ : Type} {g g' : ℕ} {P : MvPolynomial σ ℤ}
    (h : g ≤ g') (hP : Bounded2 g P) : Bounded2 g' P :=
  (hL σ σ g g' P P).1 h hP

private theorem mvpoly_poly_eq_lem_34 (hL : CombinatoricsGraphNs518) {σ : Type} {P : MvPolynomial σ ℤ}
    (h : (∃ i, P = X i) ∨ P = 1 ∨ P = 0) : Bounded2 1 P := by
  obtain ⟨-, hz, hX, hC, -⟩ := hL σ σ 1 1 P P
  rcases h with ⟨i, rfl⟩ | rfl | rfl
  · exact hX i
  · simpa using hC 1 (by norm_num)
  · exact hz

private theorem mvpoly_poly_prop_lem_78 (hL : CombinatoricsGraphNs518) {σ : Type} {g : ℕ} (m : ℤ)
    (hm : m.natAbs ≤ 2 ^ g) : Bounded2 g (m : MvPolynomial σ ℤ) := by
  have h := (hL σ σ g g 0 0).2.2.2.1 m hm
  rwa [← map_intCast (C : ℤ →+* MvPolynomial σ ℤ), Int.cast_id]

private theorem mvpoly_poly_tot_deg_eq_lem_20 (hL : CombinatoricsGraphNs518) {σ : Type} {g : ℕ} {P : MvPolynomial σ ℤ}
    (hP : Bounded2 g P) : Bounded2 g (-P) :=
  (hL σ σ g g P P).2.2.2.2.1 hP

private theorem polynomial_rings_prop_of_mvpoly_poly_lem_1126 (hL : CombinatoricsGraphNs518) {σ : Type} {g : ℕ} {P Q : MvPolynomial σ ℤ}
    (hP : Bounded2 g P) (hQ : Bounded2 g Q) : Bounded2 (g + 1) (P + Q) :=
  (hL σ σ g g P Q).2.2.2.2.2.1 hP hQ

private theorem polynomial_rings_prop_of_mvpoly_poly_lem_300 (hL : CombinatoricsGraphNs518) {σ : Type} {g g' : ℕ} {P Q : MvPolynomial σ ℤ}
    (hP : Bounded2 g P) (hQ : Bounded2 g' Q) : Bounded2 (g + g') (P * Q) :=
  (hL σ σ g g' P Q).2.2.2.2.2.2.1 hP hQ

private theorem polynomial_rings_prop_of_mvpoly_poly_lem_318 (hL : CombinatoricsGraphNs518) {σ : Type} {g : ℕ} {P : MvPolynomial σ ℤ}
    (hP : Bounded2 g P) (k : ℕ) : Bounded2 (k * g) (P ^ k) :=
  (hL σ σ g g P P).2.2.2.2.2.2.2.1 hP k

private theorem sum_prod_mem_of_mvpoly_poly_lem_16 (hL : CombinatoricsGraphNs518) {σ τ : Type} {g : ℕ} (s : Finset τ)
    (f : τ → MvPolynomial σ ℤ) (hf : ∀ i ∈ s, Bounded2 g (f i)) :
    Bounded2 (g + s.card) (∑ i ∈ s, f i) ∧ Bounded2 (s.card * g) (∏ i ∈ s, f i) := by
  obtain ⟨-, -, -, -, -, -, -, -, -, -, -, -, h, -⟩ := hL σ τ g g 0 0
  exact h s f hf

private theorem det_card_prop_of_mvpoly_poly_lem_8 (hL : CombinatoricsGraphNs518) {σ τ : Type} [Fintype τ] [DecidableEq τ] {g : ℕ}
    (M : Matrix τ τ (MvPolynomial σ ℤ)) (hM : ∀ i j, Bounded2 g (M i j)) :
    Bounded2 (Fintype.card τ * (g + Fintype.card τ)) M.det := by
  obtain ⟨-, -, -, -, -, -, -, -, -, -, -, -, -, h, -⟩ := hL σ τ g g 0 0
  exact h M hM

variable {s r : ℕ} {φ : Type}

private theorem polynomial_rings_prop_lem_1688 (hL : CombinatoricsGraphNs518) {γ : Type} (j : Fin (s + 1)) (f : φ)
    (q : Fin (s + r) × Fin (s + r)) : Bounded2 1 (IsPolynomialRingsLePred192 (γ := γ) j f q) := by
  apply mvpoly_poly_eq_lem_34 hL
  unfold IsPolynomialRingsLePred192
  split_ifs
  · exact Or.inl ⟨_, rfl⟩
  · exact Or.inr (Or.inr rfl)

private theorem card_prop_of_mvpoly_poly_lem_14 (hL : CombinatoricsGraphNs518) (𝓛 : PolynomialRingsNs116 (Fin s) r) (j : Fin (s + 1))
    (f : φ) (k i : Fin (s + r)) :
    Bounded2 ((s + r) * (1 + (s + r))) ((matrixDef_558 (φ := φ) 𝓛 j f).adjugate k i) := by
  rw [Matrix.adjugate_apply]
  have h := det_card_prop_of_mvpoly_poly_lem_8 hL (g := 1) ((matrixDef_558 (φ := φ) 𝓛 j f).updateRow i (Pi.single k 1))
    (fun a b => by
      rw [Matrix.updateRow_apply]
      split_ifs
      · apply mvpoly_poly_eq_lem_34 hL
        rw [Pi.single_apply]
        split_ifs
        · exact Or.inr (Or.inl rfl)
        · exact Or.inr (Or.inr rfl)
      · exact polynomial_rings_prop_lem_1688 hL j f (a, b))
  simpa using h

private theorem polynomial_rings_prop_lem_870 (hL : CombinatoricsGraphNs518) {g : ℕ} (P : WittSubspaceNs422 s r φ)
    (𝓛 : PolynomialRingsNs116 (Fin s) r) (hσ : ∀ (j : ℕ) k, P.σ j k ≤ g) (j : Fin (s + 1)) (f : φ)
    (l : Fin s ⊕ Fin r) (k : Fin (s + r)) : Bounded2 (g + 2) (matrixDef_350 P 𝓛 j f l k) := by
  have hu : Bounded2 1 (deriv_norm_eventually_lem (γ := 𝓛.γ) (s := s) (r := r) (φ := φ) (P.shape f).real) :=
    mvpoly_poly_eq_lem_34 hL (Or.inl ⟨_, rfl⟩)
  have core_arithmetic_eq_lem_15176 : Bounded2 1 (size (γ := 𝓛.γ) (s := s) (r := r) (φ := φ) (P.shape f).real) := by
    apply mvpoly_poly_eq_lem_34 hL
    unfold size
    split_ifs
    · exact Or.inl ⟨_, rfl⟩
    · exact Or.inr (Or.inl rfl)
  have hF : Bounded2 1 (P.matrixDef_10 (polynomialRingsDef_908 (γ := 𝓛.γ)) j l k) := by
    apply mvpoly_poly_eq_lem_34 hL
    unfold WittSubspaceNs422.matrixDef_10
    split_ifs
    · exact Or.inl ⟨_, rfl⟩
    · exact Or.inr (Or.inl rfl)
    · exact Or.inr (Or.inr rfl)
  have h := polynomial_rings_prop_of_mvpoly_poly_lem_300 hL (polynomial_rings_prop_of_mvpoly_poly_lem_300 hL hu (polynomial_rings_prop_of_mvpoly_poly_lem_318 hL core_arithmetic_eq_lem_15176 (P.σ j k))) hF
  refine witt_subspace_prop_of_mvpoly_poly_lem_190 hL ?_ h
  have := hσ j k
  omega

theorem polynomial_rings_eq_lem_3120 : IsPolynomialRingsEqPred256 := by
  intro hL s r D W T θ e t g φ _ _ P 𝓛 hS j f l i
  obtain ⟨hN, -, hg⟩ := hS
  obtain ⟨-, -, -, h_eq_hyp_6774, h_step_hyp_51644, -⟩ := hN
  have hσ : ∀ (j : ℕ) k, P.σ j k ≤ g := fun j k => (h_step_hyp_51644 j).2 k
  have hng : s + r ≤ g := by omega
  have hA : Bounded2 (g + 2 + (s + r) * (1 + (s + r)) + (s + r))
      ((matrixDef_350 P 𝓛 j f * (matrixDef_558 𝓛 j f).adjugate) l i) := by
    rw [Matrix.mul_apply]
    have h := (sum_prod_mem_of_mvpoly_poly_lem_16 hL Finset.univ _ (fun k _ =>
      polynomial_rings_prop_of_mvpoly_poly_lem_300 hL (polynomial_rings_prop_lem_870 hL P 𝓛 hσ j f l k) (card_prop_of_mvpoly_poly_lem_14 hL 𝓛 j f k i))).1
    simpa [Finset.card_univ, Fintype.card_fin] using h
  have he : Bounded2 g (((P.shape f).e l : ℤ) : Poly 𝓛.γ s r φ) := by
    apply mvpoly_poly_prop_lem_78 hL
    have h1 := (h_eq_hyp_6774 f).1 l
    have h2 : W < 2 ^ g := lt_of_le_of_lt (by omega) (Nat.lt_two_pow_self)
    omega
  have hy : Bounded2 1 (polynomialRingsDef_106 (γ := 𝓛.γ) P j f i) := by
    apply mvpoly_poly_eq_lem_34 hL
    unfold polynomialRingsDef_106
    split_ifs
    · exact Or.inl ⟨_, rfl⟩
    · exact Or.inr (Or.inr rfl)
  have hd : Bounded2 ((s + r) * 1) (∏ i' : Fin (s + r), IsPolynomialRingsLePred192 (γ := 𝓛.γ) j f (i', i')) := by
    have h := (sum_prod_mem_of_mvpoly_poly_lem_16 hL Finset.univ _ (fun i' _ =>
      polynomial_rings_prop_lem_1688 (γ := 𝓛.γ) (r := r) (φ := φ) hL j f (i', i'))).2
    simpa [Finset.card_univ, Fintype.card_fin] using h
  have hB := polynomial_rings_prop_of_mvpoly_poly_lem_300 hL (polynomial_rings_prop_of_mvpoly_poly_lem_300 hL he hy) hd
  have hB' : Bounded2 (g + 2 + (s + r) * (1 + (s + r)) + (s + r)) _ := witt_subspace_prop_of_mvpoly_poly_lem_190 hL (by omega) hB
  have hsub := polynomial_rings_prop_of_mvpoly_poly_lem_1126 hL hA (mvpoly_poly_tot_deg_eq_lem_20 hL hB')
  rw [← sub_eq_add_neg] at hsub
  refine witt_subspace_prop_of_mvpoly_poly_lem_190 hL ?_ hsub
  have h1 : (s + r) * (1 + (s + r)) ≤ g * (1 + g) := Nat.mul_le_mul hng (by omega)
  have h2 : (g + 2) ^ 2 ≤ (g + 2) ^ 4 := Nat.pow_le_pow_right (by omega) (by norm_num)
  nlinarith

end Arithmetic2.FixedDegree
