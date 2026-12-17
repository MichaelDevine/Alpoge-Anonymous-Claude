import Proofs.MvPolynomial.MvpolyMatrixComplexIff
import Proofs.Matrix.MatrixDetLinearMap13

set_option autoImplicit false
noncomputable section
namespace aux_sym_3620.C
open aux_sym_9078 aux_sym_9078.aux_sym_5475 aux_sym_9078.AuxNs20 aux_sym_9078.AuxNs20.aux_sym_1701 Matrix MvPolynomial Filter Topology
variable {g : ℕ}

def aux_sym_235 (n : ℕ) (A : complexDef_360 g → Matrix (aux_sym_10340 g) (aux_sym_10340 g) ℂ) : Prop :=
  ∀ i j, ∃ P : MvPolynomial (aux_sym_6959 g) ℂ, P.totalDegree ≤ n ∧ ∀ z, A z i j = eval z P

theorem aux_sym_235.aux_sym_2745 (n : ℕ) (A : Matrix (aux_sym_10340 g) (aux_sym_10340 g) ℂ) : aux_sym_235 n fun _ : complexDef_360 g => A := fun i j => ⟨C (A i j), by simp, by simp⟩

theorem aux_sym_235.aux_sym_60 {n : ℕ} {A B : complexDef_360 g → Matrix (aux_sym_10340 g) (aux_sym_10340 g) ℂ} (h : aux_sym_235 n A) (h' : aux_sym_235 n B) : aux_sym_235 n fun z => A z - B z :=
  fun i j => by
    obtain ⟨P, a, b⟩ := h i j
    obtain ⟨Q, c, d⟩ := h' i j
    exact ⟨P - Q, (totalDegree_sub _ _).trans (max_le a c), fun z => by simp [b, d]⟩

theorem aux_sym_235.mul {n m : ℕ} {A B : complexDef_360 g → Matrix (aux_sym_10340 g) (aux_sym_10340 g) ℂ} (h : aux_sym_235 n A) (h' : aux_sym_235 m B) :
    aux_sym_235 (n + m) fun z => A z * B z := fun i j => by
  choose P a b using h i
  choose Q c d using fun k => h' k j
  exact ⟨∑ k, P k * Q k, totalDegree_finsetSum_le fun k _ => (totalDegree_mul _ _).trans (add_le_add (a k) (c k)),
    fun z => by simp [Matrix.mul_apply, b, d]⟩

theorem aux_lem_15027 : aux_sym_235 1 fun z : complexDef_360 g => aux_sym_604 (sym z) := by
  rintro (i | i) (j | j)
  exacts [⟨C ((1 : aux_sym_3628 g) i j), by simp, by simp [aux_sym_604]⟩, ⟨-X (aux_sym_204 i j), by simp, by simp [aux_sym_604, aux_eq_lem_12467]⟩,
    ⟨0, by simp, by simp [aux_sym_604]⟩, ⟨0, by simp, by simp [aux_sym_604]⟩]

theorem aux_sym_235.aux_sym_162 {A Y B : complexDef_360 g → Matrix (aux_sym_10340 g) (aux_sym_10340 g) ℂ} (h1 : aux_sym_235 1 A) (h2 : aux_sym_235 2 Y) (h3 : aux_sym_235 1 B) (k : aux_sym_10340 g × aux_sym_10340 g) :
    ∃ c : aux_sym_2563 g → MvPolynomial (aux_sym_6959 g) ℂ, (∀ e, (c e).totalDegree ≤ 4) ∧
      ∀ d z, (A z * aux_decl_635 d (Y z) * B z) k.1 k.2 = ∑ e, d e * eval z (c e) := by
  choose P a b using h1
  choose Q c d using h2
  choose R e f using h3
  refine ⟨fun u => P k.1 u.1.1 * Q u.2.1 u.2.2 * R u.1.2 k.2, fun u => (totalDegree_mul _ _).trans (add_le_add
    ((totalDegree_mul _ _).trans (add_le_add (a _ _) (c _ _))) (e _ _)), fun w z => ?_⟩
  have : ∀ i j, aux_decl_635 w (Y z) i j = ∑ q : aux_sym_10340 g × aux_sym_10340 g, w ((i, j), q) * Y z q.1 q.2 := fun _ _ => rfl
  rw [Fintype.sum_prod_type, Fintype.sum_prod_type_right]
  simp only [Matrix.mul_apply, this, Finset.mul_sum, Finset.sum_mul, map_mul, ← b, ← d, ← f]
  exact Finset.sum_congr rfl fun _ _ => Finset.sum_congr rfl fun _ _ => Finset.sum_congr rfl fun _ _ => by ring

theorem aux_decl_445 : ∃ c : aux_sym_2563 g ⊕ aux_sym_2563 g ⊕ aux_sym_2563 g → aux_sym_2563 g → MvPolynomial (aux_sym_6959 g) ℂ, (∀ l e, (c l e).totalDegree ≤ 4) ∧
    ∀ d z, (∀ l, ∑ e, d e * eval z (c l e) = 0) ↔ aux_sym_7328 (aux_decl_635 d) (aux_sym_604 (sym z)) := by
  have a1 := aux_lem_15027 (g := g)
  have a2 := (aux_sym_235.aux_sym_2745 1 1).aux_sym_60 a1
  choose aux_sym_7579 d0 h0 using fun k : aux_sym_2563 g => a1.aux_sym_162 ((aux_sym_235.aux_sym_2745 2 (single k.1.1 k.1.2 1)).aux_sym_60
    ((a1.mul (aux_sym_235.aux_sym_2745 0 (single k.1.1 k.1.2 1))).mul a2)) a2 k.2
  choose aux_sym_6736 d1 h1 using fun k : aux_sym_2563 g => a1.aux_sym_162 ((a2.mul (aux_sym_235.aux_sym_2745 0 (single k.1.1 k.1.2 1))).mul a1) (aux_sym_235.aux_sym_2745 1 1) k.2
  choose aux_sym_7689 d2 h2 using fun k : aux_sym_2563 g => (aux_sym_235.aux_sym_2745 1 1).aux_sym_162 ((a2.mul (aux_sym_235.aux_sym_2745 0 (single k.1.1 k.1.2 1))).mul a1) a2 k.2
  refine ⟨Sum.elim aux_sym_7579 (Sum.elim aux_sym_6736 aux_sym_7689), by rintro (l | l | l); exacts [d0 l, d1 l, d2 l], fun d z => ?_⟩
  simp only [Sum.forall, Sum.elim_inl, Sum.elim_inr, ← h0, ← h1, ← h2, Matrix.mul_one, Matrix.one_mul]
  rw [aux_iff_lem_2092 _ _ (eq_of_matrix_complex_lem_17 _ _)]
  generalize aux_sym_604 (sym z) = U
  refine ⟨fun h => aux_lem_191 _ (fun Y Y' a b => ?_) (fun a Y b => ?_) (by simp) fun q =>
    ⟨Matrix.ext fun i j => h.1 (q, i, j), Matrix.ext fun i j => h.2.1 (q, i, j), Matrix.ext fun i j => h.2.2 (q, i, j)⟩,
    fun h => ⟨fun k => congrFun₂ (h _).1 _ _, fun k => congrFun₂ (h _).2.1 _ _, fun k => congrFun₂ (h _).2.2 _ _⟩⟩
  · rw [show Y + Y' - U * (Y + Y') * (1 - U) = (Y - U * Y * (1 - U)) + (Y' - U * Y' * (1 - U)) by noncomm_ring]
    simp only [map_add, mul_add, add_mul, a.1, a.2.1, a.2.2, b.1, b.2.1, b.2.2, add_zero, and_self]
  · simp only [mul_smul_comm, smul_mul_assoc, ← smul_sub, map_smul, b.1, b.2.1, b.2.2, smul_zero, and_self]

end aux_sym_3620.C
