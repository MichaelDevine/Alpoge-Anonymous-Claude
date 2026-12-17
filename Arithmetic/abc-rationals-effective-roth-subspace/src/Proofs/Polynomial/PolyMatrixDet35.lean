import Proofs.Polynomial.PolyFinsetCoeff10

noncomputable section
namespace aux_sym_4781.AuxNs6255
open Polynomial

variable {K : Type} [Field K]

private theorem of_poly_lem_104 {a : ℕ} {b : ℤ} {c : K[X]} (h : c ≠ 0 → (c.natDegree : ℤ) ≤ b) :
    aux_sym_5568 a b (C c) := by
  intro i hi
  rw [coeff_C] at hi ⊢
  split_ifs at hi ⊢ with h0
  · subst h0
    simpa using h hi
  · exact absurd rfl hi

private theorem sum_prod_mem_of_poly_lem_4 {a : ℕ} {ι : Type*} (s : Finset ι) (b : ι → ℤ) (f : ι → K[X][X])
    (h : ∀ i ∈ s, aux_sym_5568 a (b i) (f i)) : aux_sym_5568 a (∑ i ∈ s, b i) (∏ i ∈ s, f i) := by
  classical
  induction s using Finset.induction_on with
  | empty => simpa using of_poly_lem_104 (a := a) (b := 0) (c := (1 : K[X])) fun _ => by simp
  | insert j s hj ih =>
    rw [Finset.prod_insert hj, Finset.sum_insert hj]
    exact (h j (s.mem_insert_self j)).mul (ih fun i hi => h i (Finset.mem_insert_of_mem hi))

private theorem coeff_of_poly_lem_7 {G : K[X][X]} (hG : G.Monic) (u : K[X][X])
    (i j : Fin (AdjoinRoot.powerBasis' hG).dim) :
    Algebra.leftMulMatrix (AdjoinRoot.powerBasis' hG).basis (AdjoinRoot.mk G u) i j =
      ((u * X ^ (j : ℕ)) %ₘ G).coeff i := by
  rw [Algebra.leftMulMatrix_eq_repr_mul]
  simp only [PowerBasis.coe_basis, AdjoinRoot.powerBasis'_gen]
  rw [← AdjoinRoot.mk_X, ← map_pow, ← map_mul]
  rfl

private theorem of_poly_lem_166 {a N n : ℕ} {G u : K[X][X]} (hG : G.Monic)
    (hN : G.natDegree = N) (h_step_4985 : aux_sym_5568 a (a * N) G) (hu : aux_sym_5568 a n u) :
    aux_sym_5568 n (N * n : ℕ)
      (Algebra.leftMulMatrix (AdjoinRoot.powerBasis' hG).basis (AdjoinRoot.mk G u)).charpoly := by
  set M := Algebra.leftMulMatrix (AdjoinRoot.powerBasis' hG).basis (AdjoinRoot.mk G u) with hM
  have hentry : ∀ i j : Fin _, M i j ≠ 0 →
      ((M i j).natDegree : ℤ) + a * (i : ℕ) ≤ n + a * (j : ℕ) := by
    intro i j h
    rw [hM, coeff_of_poly_lem_7] at h ⊢
    have hX : aux_sym_5568 a (a * (j : ℕ) : ℕ) ((X : K[X][X]) ^ (j : ℕ)) := by
      simpa using aux_sym_5568.aux_sym_8920 (K := K) (a := a) 0 j
    simpa using ((aux_sym_5568.aux_sym_10262 hG hN h_step_4985 (hu.mul hX)).1 i h)
  have hchar : ∀ i j : Fin _,
      aux_sym_5568 n (n + a * (j : ℕ) - a * (i : ℕ)) (M.charmatrix i j) := by
    intro i j
    by_cases hij : i = j
    · subst hij
      have hX : aux_sym_5568 n n (X : K[X][X]) := by
        simpa using aux_sym_5568.aux_sym_8920 (K := K) (a := n) 0 1
      simpa using hX.aux_sym_60 (of_poly_lem_104 fun h => by linarith [hentry i i h])
    · simpa [hij] using (of_poly_lem_104 fun h => by linarith [hentry i j h]).aux_sym_191
  have hsum : ∀ σ : Equiv.Perm (Fin (AdjoinRoot.powerBasis' hG).dim),
      ∑ j : Fin _, ((n : ℤ) + a * (j : ℕ) - a * (σ j : ℕ)) = (N * n : ℕ) := by
    intro σ
    rw [Finset.sum_sub_distrib, Finset.sum_add_distrib,
      Equiv.sum_comp σ fun j => (a : ℤ) * (j : ℕ), add_sub_cancel_right, Finset.sum_const,
      Finset.card_univ, Fintype.card_fin, AdjoinRoot.powerBasis'_dim, hN, nsmul_eq_mul]
    push_cast
    ring
  change aux_sym_5568 n _ M.charmatrix.det
  rw [Matrix.det_apply]
  refine Finset.sum_induction _ (aux_sym_5568 n _) (fun _ _ => aux_sym_5568.add) (aux_sym_5568.aux_sym_256 _) ?_
  intro σ _
  have aux_sym_8200 := hsum σ ▸ sum_prod_mem_of_poly_lem_4 _ _ _ fun j _ => hchar (σ j) j
  rcases Int.units_eq_one_or (Equiv.Perm.sign σ) with h | h
  · simpa [h] using aux_sym_8200
  · simpa [h] using aux_sym_8200.aux_sym_191

theorem poly_coeff_le_lem_43 {K : Type} [Field K] {a N n : ℕ} {G u : K[X][X]}
    (hG : G.Monic) (hN : G.natDegree = N) (h_step_4985 : aux_sym_5568 a (a * N : ℕ) G)
    (hu : aux_sym_5568 a (n : ℕ) u) {i : ℕ} (hi : i ≤ N) :
    ((Algebra.leftMulMatrix (AdjoinRoot.powerBasis' hG).basis (AdjoinRoot.mk G u)).charpoly.coeff
      (N - i)).natDegree ≤ i * n := by
  have h := of_poly_lem_166 hG hN (by exact_mod_cast h_step_4985) hu
  set P := (Algebra.leftMulMatrix (AdjoinRoot.powerBasis' hG).basis (AdjoinRoot.mk G u)).charpoly
  by_cases h0 : P.coeff (N - i) = 0
  · simp [h0]
  · have e := h (N - i) h0
    push_cast [Nat.cast_sub hi] at e
    have key : ((P.coeff (N - i)).natDegree : ℤ) ≤ i * n := by linarith
    exact_mod_cast key

end aux_sym_4781.AuxNs6255
