import Proofs.MvPolynomial.MvpolyDetCard

noncomputable section
namespace aux_sym_5167.AuxNs1036
open MvPolynomial aux_sym_5167.V.AuxNs391 aux_sym_5167.V.aux_sym_7037 AuxNs3991

private theorem aux_sym_6714 (hL : AuxNs3435) {σ : Type} {g g' : ℕ} {P : MvPolynomial σ ℤ}
    (h : g ≤ g') (hP : aux_sym_388 g P) : aux_sym_388 g' P :=
  (hL σ σ g g' P P).1 h hP

private theorem aux_sym_413 (hL : AuxNs3435) {σ : Type} {P : MvPolynomial σ ℤ}
    (h : (∃ i, P = X i) ∨ P = 1 ∨ P = 0) : aux_sym_388 1 P := by
  obtain ⟨-, hz, hX, hC, -⟩ := hL σ σ 1 1 P P
  rcases h with ⟨i, rfl⟩ | rfl | rfl
  · exact hX i
  · simpa using hC 1 (by norm_num)
  · exact hz

private theorem mvpoly_lem_56 (hL : AuxNs3435) {σ : Type} {g : ℕ} (m : ℤ)
    (hm : m.natAbs ≤ 2 ^ g) : aux_sym_388 g (m : MvPolynomial σ ℤ) := by
  have h := (hL σ σ g g 0 0).2.2.2.1 m hm
  rwa [← map_intCast (C : ℤ →+* MvPolynomial σ ℤ), Int.cast_id]

private theorem aux_lem_16499 (hL : AuxNs3435) {σ : Type} {g : ℕ} {P : MvPolynomial σ ℤ}
    (hP : aux_sym_388 g P) : aux_sym_388 g (-P) :=
  (hL σ σ g g P P).2.2.2.2.1 hP

private theorem aux_lem_33424 (hL : AuxNs3435) {σ : Type} {g : ℕ} {P Q : MvPolynomial σ ℤ}
    (hP : aux_sym_388 g P) (hQ : aux_sym_388 g Q) : aux_sym_388 (g + 1) (P + Q) :=
  (hL σ σ g g P Q).2.2.2.2.2.1 hP hQ

private theorem aux_lem_8754 (hL : AuxNs3435) {σ : Type} {g g' : ℕ} {P Q : MvPolynomial σ ℤ}
    (hP : aux_sym_388 g P) (hQ : aux_sym_388 g' Q) : aux_sym_388 (g + g') (P * Q) :=
  (hL σ σ g g' P Q).2.2.2.2.2.2.1 hP hQ

private theorem aux_lem_9332 (hL : AuxNs3435) {σ : Type} {g : ℕ} {P : MvPolynomial σ ℤ}
    (hP : aux_sym_388 g P) (k : ℕ) : aux_sym_388 (k * g) (P ^ k) :=
  (hL σ σ g g P P).2.2.2.2.2.2.2.1 hP k

private theorem sum_prod_mem_of_mvpoly_lem_6 (hL : AuxNs3435) {σ τ : Type} {g : ℕ} (s : Finset τ)
    (f : τ → MvPolynomial σ ℤ) (hf : ∀ i ∈ s, aux_sym_388 g (f i)) :
    aux_sym_388 (g + s.card) (∑ i ∈ s, f i) ∧ aux_sym_388 (s.card * g) (∏ i ∈ s, f i) := by
  obtain ⟨-, -, -, -, -, -, -, -, -, -, -, -, h, -⟩ := hL σ τ g g 0 0
  exact h s f hf

private theorem det_of_mvpoly_matrix_lem_9 (hL : AuxNs3435) {σ τ : Type} [Fintype τ] [DecidableEq τ] {g : ℕ}
    (M : Matrix τ τ (MvPolynomial σ ℤ)) (hM : ∀ i j, aux_sym_388 g (M i j)) :
    aux_sym_388 (Fintype.card τ * (g + Fintype.card τ)) M.det := by
  obtain ⟨-, -, -, -, -, -, -, -, -, -, -, -, -, h, -⟩ := hL σ τ g g 0 0
  exact h M hM

variable {s r : ℕ} {φ : Type}

private theorem aux_lem_27841 (hL : AuxNs3435) {γ : Type} (j : Fin (s + 1)) (f : φ)
    (q : Fin (s + r) × Fin (s + r)) : aux_sym_388 1 (aux_sym_10066 (γ := γ) j f q) := by
  apply aux_sym_413 hL
  unfold aux_sym_10066
  split_ifs
  · exact Or.inl ⟨_, rfl⟩
  · exact Or.inr (Or.inr rfl)

private theorem matrix_lem_93 (hL : AuxNs3435) (𝓛 : AuxNs455 (Fin s) r) (j : Fin (s + 1))
    (f : φ) (k i : Fin (s + r)) :
    aux_sym_388 ((s + r) * (1 + (s + r))) ((matrixDef_215 (φ := φ) 𝓛 j f).adjugate k i) := by
  rw [Matrix.adjugate_apply]
  have h := det_of_mvpoly_matrix_lem_9 hL (g := 1) ((matrixDef_215 (φ := φ) 𝓛 j f).updateRow i (Pi.single k 1))
    (fun a b => by
      rw [Matrix.updateRow_apply]
      split_ifs
      · apply aux_sym_413 hL
        rw [Pi.single_apply]
        split_ifs
        · exact Or.inr (Or.inl rfl)
        · exact Or.inr (Or.inr rfl)
      · exact aux_lem_27841 hL j f (a, b))
  simpa using h

private theorem aux_lem_13754 (hL : AuxNs3435) {g : ℕ} (P : aux_sym_3711 s r φ)
    (𝓛 : AuxNs455 (Fin s) r) (hσ : ∀ (j : ℕ) k, P.σ j k ≤ g) (j : Fin (s + 1)) (f : φ)
    (l : Fin s ⊕ Fin r) (k : Fin (s + r)) : aux_sym_388 (g + 2) (matrixDef_128 P 𝓛 j f l k) := by
  have hu : aux_sym_388 1 (aux_sym_4795 (γ := 𝓛.γ) (s := s) (r := r) (φ := φ) (P.shape f).real) :=
    aux_sym_413 hL (Or.inl ⟨_, rfl⟩)
  have aux_sym_6589 : aux_sym_388 1 (size (γ := 𝓛.γ) (s := s) (r := r) (φ := φ) (P.shape f).real) := by
    apply aux_sym_413 hL
    unfold size
    split_ifs
    · exact Or.inl ⟨_, rfl⟩
    · exact Or.inr (Or.inl rfl)
  have hF : aux_sym_388 1 (P.aux_sym_288 (auxDef_10086 (γ := 𝓛.γ)) j l k) := by
    apply aux_sym_413 hL
    unfold aux_sym_3711.aux_sym_288
    split_ifs
    · exact Or.inl ⟨_, rfl⟩
    · exact Or.inr (Or.inl rfl)
    · exact Or.inr (Or.inr rfl)
  have h := aux_lem_8754 hL (aux_lem_8754 hL hu (aux_lem_9332 hL aux_sym_6589 (P.σ j k))) hF
  refine aux_sym_6714 hL ?_ h
  have := hσ j k
  omega

theorem aux_lem_14082 : auxDef_2732 := by
  intro hL s r D W T θ e t g φ _ _ P 𝓛 hS j f l i
  obtain ⟨hN, -, hg⟩ := hS
  obtain ⟨-, -, -, h_step_38855, h_step_45734, -⟩ := hN
  have hσ : ∀ (j : ℕ) k, P.σ j k ≤ g := fun j k => (h_step_45734 j).2 k
  have hng : s + r ≤ g := by omega
  have hA : aux_sym_388 (g + 2 + (s + r) * (1 + (s + r)) + (s + r))
      ((matrixDef_128 P 𝓛 j f * (matrixDef_215 𝓛 j f).adjugate) l i) := by
    rw [Matrix.mul_apply]
    have h := (sum_prod_mem_of_mvpoly_lem_6 hL Finset.univ _ (fun k _ =>
      aux_lem_8754 hL (aux_lem_13754 hL P 𝓛 hσ j f l k) (matrix_lem_93 hL 𝓛 j f k i))).1
    simpa [Finset.card_univ, Fintype.card_fin] using h
  have he : aux_sym_388 g (((P.shape f).e l : ℤ) : Poly 𝓛.γ s r φ) := by
    apply mvpoly_lem_56 hL
    have h1 := (h_step_38855 f).1 l
    have h2 : W < 2 ^ g := lt_of_le_of_lt (by omega) (Nat.lt_two_pow_self)
    omega
  have hy : aux_sym_388 1 (aux_sym_931 (γ := 𝓛.γ) P j f i) := by
    apply aux_sym_413 hL
    unfold aux_sym_931
    split_ifs
    · exact Or.inl ⟨_, rfl⟩
    · exact Or.inr (Or.inr rfl)
  have hd : aux_sym_388 ((s + r) * 1) (∏ i' : Fin (s + r), aux_sym_10066 (γ := 𝓛.γ) j f (i', i')) := by
    have h := (sum_prod_mem_of_mvpoly_lem_6 hL Finset.univ _ (fun i' _ =>
      aux_lem_27841 (γ := 𝓛.γ) (r := r) (φ := φ) hL j f (i', i'))).2
    simpa [Finset.card_univ, Fintype.card_fin] using h
  have hB := aux_lem_8754 hL (aux_lem_8754 hL he hy) hd
  have hB' : aux_sym_388 (g + 2 + (s + r) * (1 + (s + r)) + (s + r)) _ := aux_sym_6714 hL (by omega) hB
  have hsub := aux_lem_33424 hL hA (aux_lem_16499 hL hB')
  rw [← sub_eq_add_neg] at hsub
  refine aux_sym_6714 hL ?_ hsub
  have h1 : (s + r) * (1 + (s + r)) ≤ g * (1 + g) := Nat.mul_le_mul hng (by omega)
  have h2 : (g + 2) ^ 2 ≤ (g + 2) ^ 4 := Nat.pow_le_pow_right (by omega) (by norm_num)
  nlinarith

end aux_sym_5167.AuxNs1036
