import Proofs.WittSubspace.FixedDegreeSubmoduleStruct22

noncomputable section
namespace Arithmetic2.FixedDegree
open Arithmetic2.V.CombinatoricsGraphNs30 (wittSubmoduleWittDef_2 ArtinGaloisNs544)

section
variable {p : ℕ} [Fact p.Prime] {K : Type} [Field K] [CharP K p] {n : ℕ} {η S : Type} [CommRing S]
  [Algebra K S] {w : η → WittVector p S}

private theorem witt_subspace_prop_of_witt_lem_82 (h : Arithmetic2.V.CombinatoricsGraphNs30.IsWittPrimeMonoMemPred) {c c' : ℝ} (hc : c ≤ c') {a : WittVector p S}
    (ha : ArtinGaloisNs544 p K n w c a) : ArtinGaloisNs544 p K n w c' a := by
  intro j hj
  exact (h p K n η S w).1 (by gcongr) (ha j hj)

private theorem witt_prop_lem_40 (h : Arithmetic2.V.CombinatoricsGraphNs30.IsWittPrimeMonoMemPred) (c : ℕ) (k : ℤ) :
    ArtinGaloisNs544 p K n w (c : ℝ) (k : WittVector p S) :=
  witt_subspace_prop_of_witt_lem_82 h (Nat.cast_nonneg c) ((h p K n η S w).2.2.2.2.1 k)

private theorem sum_mem_of_witt_lem_4 (h : Arithmetic2.V.CombinatoricsGraphNs30.IsWittPrimeMonoMemPred) {ι : Type} (u : Finset ι) (f : ι → WittVector p S) (c : ℕ)
    (hf : ∀ i ∈ u, ArtinGaloisNs544 p K n w (c : ℝ) (f i)) : ArtinGaloisNs544 p K n w (c : ℝ) (∑ i ∈ u, f i) := by
  classical
  induction u using Finset.induction_on with
  | empty => simpa using witt_prop_lem_40 (K := K) (w := w) h c 0
  | insert i u hi ih =>
    rw [Finset.sum_insert hi]
    exact ((h p K n η S w).2.2.2.2.2.1 c _ _ (hf i (by simp)) (ih fun k hk => hf k (by simp [hk]))).1

private theorem sum_prod_mem_of_witt_lem_4 (h : Arithmetic2.V.CombinatoricsGraphNs30.IsWittPrimeMonoMemPred) {ι : Type} (u : Finset ι) (f : ι → WittVector p S) (c : ℕ)
    (hf : ∀ i ∈ u, ArtinGaloisNs544 p K n w (c : ℝ) (f i)) :
    ArtinGaloisNs544 p K n w ((u.card * c : ℕ) : ℝ) (∏ i ∈ u, f i) := by
  classical
  induction u using Finset.induction_on with
  | empty => simpa using witt_prop_lem_40 (K := K) (w := w) h 0 1
  | insert i u hi ih =>
    rw [Finset.prod_insert hi, Finset.card_insert_of_notMem hi, show (u.card + 1) * c = c + u.card * c by ring]
    exact (h p K n η S w).2.2.2.2.2.2.1 c (u.card * c) _ _ (hf i (by simp)) (ih fun k hk => hf k (by simp [hk]))

private theorem det_card_prop_of_witt_matrix_lem_2 (h : Arithmetic2.V.CombinatoricsGraphNs30.IsWittPrimeMonoMemPred) {ι : Type} [Fintype ι] [DecidableEq ι]
    (A : Matrix ι ι (WittVector p S)) (c : ℕ) (hA : ∀ a b, ArtinGaloisNs544 p K n w (c : ℝ) (A a b)) :
    ArtinGaloisNs544 p K n w ((Fintype.card ι * c : ℕ) : ℝ) A.det := by
  rw [Matrix.det_apply]
  refine sum_mem_of_witt_lem_4 h _ _ _ fun σ _ => ?_
  rw [Units.smul_def, zsmul_eq_mul]
  have := (h p K n η S w).2.2.2.2.2.2.1 0 (Finset.univ.card * c) _ _
    (witt_prop_lem_40 h 0 (Equiv.Perm.sign σ : ℤ))
    (sum_prod_mem_of_witt_lem_4 h Finset.univ (fun i => A (σ i) i) c fun i _ => hA _ _)
  rw [Finset.card_univ, zero_add] at this
  exact this

private theorem card_prop_of_witt_matrix_lem (h : Arithmetic2.V.CombinatoricsGraphNs30.IsWittPrimeMonoMemPred) {ι : Type} [Fintype ι] [DecidableEq ι]
    (A : Matrix ι ι (WittVector p S)) (c : ℕ) (hA : ∀ a b, ArtinGaloisNs544 p K n w (c : ℝ) (A a b)) (i l : ι) :
    ArtinGaloisNs544 p K n w ((Fintype.card ι * c : ℕ) : ℝ) (A.adjugate i l) := by
  rw [Matrix.adjugate_apply]
  refine det_card_prop_of_witt_matrix_lem_2 h _ c fun a b => ?_
  rw [Matrix.updateRow_apply]
  split_ifs
  · rw [Pi.single_apply]
    split_ifs
    · simpa using witt_prop_lem_40 (K := K) (w := w) h c 1
    · simpa using witt_prop_lem_40 (K := K) (w := w) h c 0
  · exact hA a b
end

theorem combinatorics_graph_eq_lem_908 : IsWittSubspaceEqPred568 := by
  intro h p _ m D W T θ B e t g K S η _ _ _ _ s r φ P ρ Q z w j hc
  obtain ⟨hx, -, diff_det_eq_of_matrix_lem_6⟩ := hc.units
  obtain ⟨h_le_hyp_4608, -, -⟩ := hc.elements
  set F : Matrix (Fin (s + r)) (Fin (s + r)) (WittVector p S) :=
    (P.matrixDef_10 z j).submatrix finSumFinEquiv.symm id with hF
  obtain ⟨-, δ, hδ, h_mem_hyp_26⟩ := (diff_det_eq_of_matrix_lem_6 j).1
  choose x' hx' h_step_hyp_11356 using fun l => (hx l).2
  have hC : P.matrixDef_68 z j = Matrix.diagonal z.x * F.submatrix finSumFinEquiv id := by
    ext l k
    simp [WittSubspaceNs422.matrixDef_68, F, Matrix.diagonal_mul]
  have hxx : Matrix.diagonal (fun l => x' l * z.x l) = 1 := by
    rw [← Matrix.diagonal_one]
    congr 1
    funext l
    rw [mul_comm, hx' l]
  have hxx' : Matrix.diagonal (fun l => z.x l * x' l) = 1 := by
    rw [← Matrix.diagonal_one]
    congr 1
    funext l
    rw [hx' l]
  have h_eq_hyp_8116 : ∀ a b, ArtinGaloisNs544 p K (m + 1) w (g : ℝ) (F a b) := by
    intro a b
    simp only [F, Matrix.submatrix_apply, id, WittSubspaceNs422.matrixDef_10]
    split_ifs
    · exact (h_le_hyp_4608 _).2 _
    · simpa using witt_prop_lem_40 (K := K) (w := w) (n := m + 1) h g 1
    · simpa using witt_prop_lem_40 (K := K) (w := w) (n := m + 1) h g 0
  have hsr : s + r ≤ g := by have := hc.size; omega
  refine ⟨(δ • F.adjugate).submatrix id finSumFinEquiv * Matrix.diagonal x', ?_, ?_, ?_⟩
  · rw [hC, Matrix.mul_assoc, ← Matrix.mul_assoc (Matrix.diagonal x'), Matrix.diagonal_mul_diagonal, hxx,
      Matrix.one_mul, Matrix.submatrix_mul_equiv, Matrix.smul_mul, Matrix.adjugate_mul, smul_smul, mul_comm, hδ,
      one_smul, Matrix.submatrix_id_id]
  · rw [hC, Matrix.mul_assoc, ← Matrix.mul_assoc (F.submatrix _ _),
      ← Matrix.submatrix_mul _ _ _ _ _ Function.bijective_id, Matrix.mul_smul,
      Matrix.mul_adjugate, smul_smul, mul_comm, hδ, one_smul, Matrix.submatrix_one_equiv, Matrix.one_mul,
      Matrix.diagonal_mul_diagonal, hxx']
  · intro i l
    rw [Matrix.mul_diagonal, Matrix.submatrix_apply, id, Matrix.smul_apply, smul_eq_mul]
    have hadj := card_prop_of_witt_matrix_lem (n := m + 1) h F g h_eq_hyp_8116 i (finSumFinEquiv l)
    rw [Fintype.card_fin] at hadj
    have := (h p K (m + 1) η S w).2.2.2.2.2.2.1 _ g _ _
      ((h p K (m + 1) η S w).2.2.2.2.2.2.1 g _ _ _ h_mem_hyp_26 hadj) (h_step_hyp_11356 l)
    refine witt_subspace_prop_of_witt_lem_82 h ?_ this
    have : (s + r) * g ≤ g * g := Nat.mul_le_mul_right g hsr
    exact_mod_cast (by nlinarith : g + (s + r) * g + g ≤ (g + 2) ^ 3)

end Arithmetic2.FixedDegree
