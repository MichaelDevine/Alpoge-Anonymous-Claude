module
public import Proofs.Polynomial.PolyFinsetCoeff5
public import Proofs.IntermediateField.IntermediateFieldMvpolyPoly89

@[expose] public section

noncomputable section

namespace aux_sym_5167.aux_sym_3096
open aux_sym_5167.V.aux_sym_7037 Polynomial
open scoped Polynomial.Bivariate

namespace AuxStruct2

section Level
variable {R : Type} [CommRing R] (ν : AuxStruct2 R) {G : ℕ → ℕ} (hG : aux_sym_8606 G) {i b n m : ℕ} {p q : R[X]}
include hG

private theorem aux_le_lem_8117 (hp : ν.aux_decl_80.size p ≤ G^[i] b) (hq : ν.aux_decl_80.size q ≤ G^[i] b)
    (k l : Fin (m + n)) : ν.size (sylvester p q m n k l) ≤ G^[i + 1] b := by
  induction l using Fin.addCases with
  | left j =>
    simp only [sylvester, Matrix.of_apply, Fin.addCases_left]
    exact ν.aux_le_lem_6902 hG (ν.aux_le_lem_10105 hG hq _) (ν.aux_le_lem_111 hG)
  | right j =>
    simp only [sylvester, Matrix.of_apply, Fin.addCases_right]
    exact ν.aux_le_lem_6902 hG (ν.aux_le_lem_10105 hG hp _) (ν.aux_le_lem_111 hG)

private theorem poly_le_lem_139 {N j : ℕ} (f : R[X]_N) (hN : N ≤ G^[j] b)
    (hf : ∀ k, ν.size ((degreeLT.basis R N).repr f k) ≤ G^[j] b) : ν.aux_decl_80.size (f : R[X]) ≤ G^[j + 1] b := by
  have aux_sym_8921 : (f : R[X]).degree < N := mem_degreeLT.1 f.2
  refine ν.le_of_poly_coeff_lem_19 hG ?_ fun k => ?_
  · exact (natDegree_le_of_degree_le aux_sym_8921.le).trans hN
  · by_cases hk : k < N
    · simpa using hf ⟨k, hk⟩
    · rw [coeff_eq_zero_of_degree_lt (aux_sym_8921.trans_le (by exact_mod_cast not_lt.1 hk))]
      exact ν.aux_le_lem_111 hG

theorem poly_le_lem_9 (hp : ν.aux_decl_80.size p ≤ G^[i] b) (hq : ν.aux_decl_80.size q ≤ G^[i] b) (hm : m ≤ G^[i] b)
    (hn : n ≤ G^[i] b) : ν.size (resultant p q m n) ≤ G^[i + 5] b := by
  have h := ν.aux_le_lem_104 hG (hG.card_le_lem_283 (hG.aux_sym_266 hm hn)) (ν.aux_le_lem_8117 hG hp hq)
  exact hG.up h (by omega)

theorem poly_le_lem_131 (hp : ν.aux_decl_80.size p ≤ G^[i] b) (hq : ν.aux_decl_80.size q ≤ G^[i] b) (hm : m ≤ G^[i] b)
    (hn : n ≤ G^[i] b) (aux_sym_6094 : p.natDegree ≤ m) (aux_sym_5980 : q.natDegree ≤ n) (h : m ≠ 0 ∨ n ≠ 0) :
    ∃ u v : R[X], u.degree < n ∧ v.degree < m ∧ p * u + q * v = C (resultant p q m n) ∧
      ν.aux_decl_80.size u ≤ G^[i + 9] b ∧ ν.aux_decl_80.size v ≤ G^[i + 9] b := by
  have h1 : (1 : R[X]) ∈ degreeLT R (m + n) := by
    rw [mem_degreeLT]
    refine degree_one_le.trans_lt ?_
    exact_mod_cast Nat.pos_of_ne_zero (by omega)
  set w := adjSylvester (m := m) (n := n) p q ⟨1, h1⟩ with hw
  have heq : ((sylvesterMap p q aux_sym_6094 aux_sym_5980 w)).1 = _ :=
    congr(($(sylveserMap_comp_adjSylvester p q aux_sym_6094 aux_sym_5980) ⟨1, h1⟩).1)
  have hsum : p * (w.2 : R[X]) + q * (w.1 : R[X]) = C (resultant p q m n) := by
    simpa [Algebra.smul_def] using heq
  have hcard : Nat.card (Fin (m + n)) ≤ G^[i + 4] b :=
    hG.card_le_lem_283 (hG.up (hG.aux_sym_266 hm hn) (by omega))
  have hrep : ∀ j, ν.size ((((degreeLT.basis R m).prod (degreeLT.basis R n)).reindex finSumFinEquiv).repr w j)
      ≤ G^[i + 6] b := by
    intro j
    rw [hw, adjSylvester, Matrix.repr_toLin]
    refine ν.matrix_le_of_card_lem_2 hG hcard (fun k l => ?_) (fun l => ?_) j
    · exact ν.matrix_le_of_card_lem_3 hG (hG.card_le_lem_283 (hG.aux_sym_266 hm hn)) (ν.aux_le_lem_8117 hG hp hq) k l
    · rw [degreeLT.basis_repr, coeff_one]
      exact ν.aux_le_lem_6902 hG (ν.aux_sym_95 hG) (ν.aux_le_lem_111 hG)
  refine ⟨w.2, w.1, mem_degreeLT.1 w.2.2, mem_degreeLT.1 w.1.2, hsum, ?_, ?_⟩
  · refine hG.up (ν.poly_le_lem_139 hG w.2 (hG.up (j := i + 6) hn (by omega)) fun k => ?_) (by omega)
    have := hrep (finSumFinEquiv (Sum.inr k))
    rwa [Module.Basis.repr_reindex_apply, Equiv.symm_apply_apply, Module.Basis.prod_repr_inr] at this
  · refine hG.up (ν.poly_le_lem_139 hG w.1 (hG.up (j := i + 6) hm (by omega)) fun k => ?_) (by omega)
    have := hrep (finSumFinEquiv (Sum.inl k))
    rwa [Module.Basis.repr_reindex_apply, Equiv.symm_apply_apply, Module.Basis.prod_repr_inl] at this

theorem le_of_matrix_card_lem_7 {α : Type*} [Fintype α] [DecidableEq α] {M : Matrix α α R} (hα : Nat.card α ≤ G^[i] b)
    (hM : ∀ k l, ν.size (M k l) ≤ G^[i] b) : ν.aux_decl_80.size M.charpoly ≤ G^[i + 6] b := by
  have h_step_1308 : ∀ k l, ν.aux_decl_80.size (M.charmatrix k l) ≤ G^[i + 2] b := by
    intro k l
    rw [Matrix.charmatrix_apply]
    refine ν.aux_decl_80.aux_lem_490 hG ?_ (hG.up (ν.aux_sym_7420 hG (hM k l)) (by omega))
    rw [Matrix.diagonal_apply]
    exact ν.aux_decl_80.aux_le_lem_6902 hG (ν.aux_le_lem_6656 hG) (ν.aux_decl_80.aux_le_lem_111 hG)
  exact hG.up (ν.aux_decl_80.aux_le_lem_104 hG (hG.up hα (by omega)) h_step_1308) (by omega)

theorem le_of_poly_lem_47 {E : R[X][Y]} (hn : n ≤ G^[i] b) (hE : ν.aux_sym_3472.size E ≤ G^[i] b) :
    ν.aux_decl_80.size (polyDef_142 n E) ≤ G^[i + 9] b := by
  have hd : ν.aux_decl_80.aux_decl_80.size (derivative E) ≤ G^[i + 4] b := ν.aux_decl_80.aux_sym_3250 hG hE
  have h := ν.aux_decl_80.poly_le_lem_9 hG (hG.up hE (by omega)) hd (hG.up hn (by omega))
    (hG.aux_lem_490 (y := 1) (hG.up hn (by omega)))
  simpa [polyDef_142] using h

theorem le_of_alg_hom_lem_76 [Algebra ℚ R] (hν : ∀ j : ℕ, ν.size (algebraMap ℚ R (j : ℚ)⁻¹) ≤ j) (hn : n ≤ G^[i] b)
    (hp : ν.aux_decl_80.size p ≤ G^[i] b) : ν.aux_decl_80.size (polyMatrixAlgHomDef n p) ≤ G^[i + 22] b := by
  have hc : ν.size (algebraMap ℚ R ((n + 1 : ℚ)⁻¹)) ≤ G^[i + 1] b := by
    have := hν (n + 1)
    push_cast at this
    exact this.trans (hG.aux_le_lem_105 hn)
  have aux_sym_2075 : ν.aux_decl_80.size (C (algebraMap ℚ R ((n + 1 : ℚ)⁻¹)) * derivative p) ≤ G^[i + 5] b :=
    ν.aux_decl_80.aux_sym_351 hG (hG.up (ν.aux_sym_7420 hG hc) (by omega)) (ν.aux_sym_3250 hG hp)
  have h_step_1308 : ∀ k l : Fin n, ν.size (((p * X ^ (l : ℕ)) %ₘ
      (C (algebraMap ℚ R ((n + 1 : ℚ)⁻¹)) * derivative p)).coeff k) ≤ G^[i + 14] b := by
    intro k l
    have hX : ν.aux_decl_80.size ((X : R[X]) ^ (l : ℕ)) ≤ G^[i + 2] b :=
      ν.aux_decl_80.aux_sym_32 hG (ν.aux_le_lem_6656 hG) (hG.up (l.2.le.trans hn) (by omega))
    have hmul : ν.aux_decl_80.size (p * X ^ (l : ℕ)) ≤ G^[i + 3] b :=
      ν.aux_decl_80.aux_sym_351 hG (hG.up hp (by omega)) hX
    exact ν.aux_le_lem_10105 hG (ν.aux_le_lem_7101 hG (hG.up hmul (by omega)) aux_sym_2075) k
  have h := ν.le_of_matrix_card_lem_7 hG (hG.card_le_lem_283 (hG.up hn (by omega))) h_step_1308
  exact hG.up h (by omega)

end Level

private theorem poly_le_of_alg_hom_lem {R : Type} [CommRing R] [Algebra ℚ R] (ν : AuxStruct2 R) {G : ℕ → ℕ} (hG : aux_sym_8606 G)
    (hν : ∀ j : ℕ, ν.size (algebraMap ℚ R (j : ℚ)⁻¹) ≤ j) (r : ℕ) :
    ∀ (i b : ℕ) (p : R[X]), r ≤ G^[i] b → ν.aux_decl_80.size p ≤ G^[i] b →
      ν.aux_decl_80.size (polyDef_189 r p) ≤ G^[26 * r + i + 1] b ∧
        ∀ a, ν.size (polyEvalDef_6 r p a) ≤ G^[26 * r + i + 1] b := by
  induction r with
  | zero =>
    intro i b p _ _
    refine ⟨?_, fun a => a.elim0⟩
    simpa [polyDef_189] using ν.aux_le_lem_6656 hG (i := i) (b := b)
  | succ r ih =>
    intro i b p hr hp
    have hs := ν.le_of_alg_hom_lem_76 hG hν ((Nat.le_succ r).trans hr) hp
    obtain ⟨h₁, h₂⟩ := ih (i + 22) b (polyMatrixAlgHomDef r p) (hG.up ((Nat.le_succ r).trans hr) (by omega)) hs
    have h_step_21305 : 26 * r + (i + 22) + 1 ≤ 26 * (r + 1) + i + 1 - 4 := by omega
    have hp' : ν.aux_decl_80.size p ≤ G^[26 * (r + 1) + i + 1 - 4] b := hG.up hp (by omega)
    have h₁' := hG.up h₁ h_step_21305
    refine ⟨?_, fun a => ?_⟩
    · have := ν.aux_lem_23831 hG h₁' hp'
      simp only [polyDef_189]
      exact hG.up this (by omega)
    · refine Fin.cases ?_ (fun a => ?_) a
      · have := ν.aux_sym_2687 hG h₁' (ν.aux_le_lem_111 hG)
        simp only [polyEvalDef_6, Fin.cons_zero]
        exact hG.up this (by omega)
      · simp only [polyEvalDef_6, Fin.cons_succ]
        exact hG.up (h₂ a) (by omega)

theorem le_of_poly_alg_hom_lem_3 {R : Type} [CommRing R] [Algebra ℚ R] (ν : AuxStruct2 R) {G : ℕ → ℕ} (hG : aux_sym_8606 G)
    (hν : ∀ j : ℕ, ν.size (algebraMap ℚ R (j : ℚ)⁻¹) ≤ j) {b r : ℕ} {p : R[X]} (hr : r ≤ b)
    (hp : ν.aux_decl_80.size p ≤ b) :
    ν.aux_decl_80.size (polyDef_189 r p) ≤ aux_sym_1727 G b ∧ ∀ a, ν.size (polyEvalDef_6 r p a) ≤ aux_sym_1727 G b := by
  obtain ⟨h₁, h₂⟩ := poly_le_of_alg_hom_lem ν hG hν r 0 b p hr hp
  have hle : 26 * r + 0 + 1 ≤ G^[99] b :=
    hG.up (hG.aux_le_lem_105 (hG.aux_sym_351 (hG.aux_le_lem_107 (i := 0) (x := 26) (by norm_num)) (hG.aux_sym_224 2 hr))) (by norm_num)
  exact ⟨h₁.trans (hG.aux_le_lem_5661 hle), fun a => (h₂ a).trans (hG.aux_le_lem_5661 hle)⟩

end AuxStruct2

end aux_sym_5167.aux_sym_3096
