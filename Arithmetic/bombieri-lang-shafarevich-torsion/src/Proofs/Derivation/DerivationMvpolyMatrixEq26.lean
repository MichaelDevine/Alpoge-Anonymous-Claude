import Mathlib

set_option autoImplicit false
noncomputable section
open MvPolynomial
namespace aux_sym_7646.AuxNs6332
variable {k : Type} [Field k] {N : ℕ}

theorem split [IsAlgClosed k] (Y : Matrix (Fin N) (Fin N) k) : ∃ (g : GL (Fin N) k) (y : Fin N → k) (Z : Matrix (Fin N) (Fin N) k),
    IsNilpotent Z ∧ Matrix.diagonal y * Z = Z * Matrix.diagonal y ∧ Y = g.val * (Matrix.diagonal y + Z) * (g⁻¹).val := by
  obtain ⟨n, hn, s, hs, nil, aux_sym_9323, e⟩ := Module.End.exists_isNilpotent_isSemisimple (f := (Matrix.toLin' Y : Module.End k (Fin N → k)))
  have cm : Commute s n := (Algebra.commute_of_mem_adjoin_singleton_of_commute hs (Algebra.commute_of_mem_adjoin_self hn).symm).symm
  have top : ⊤ ≤ Submodule.span k {v : Fin N → k | ∃ μ : k, s v = μ • v} := by
    rw [← aux_sym_9323.iSup_eigenspace_eq_top]
    exact iSup_le fun μ v aux_sym_6589 => Submodule.subset_span ⟨μ, Module.End.mem_eigenspace_iff.1 aux_sym_6589⟩
  let b₀ := Module.Basis.ofSpan top
  let p := Pi.basisFun k (Fin N)
  let b := b₀.reindex (b₀.indexEquiv p)
  have hb : ∀ i, ∃ μ : k, s (b i) = μ • b i := fun i => by
    have : b i ∈ Set.range b₀ := by rw [← Module.Basis.range_reindex b₀ (b₀.indexEquiv p)]; exact ⟨i, rfl⟩
    exact Module.Basis.ofSpan_subset top this
  choose y hy using hb
  have dg : LinearMap.toMatrixAlgEquiv b s = Matrix.diagonal y := by
    ext i j
    rw [LinearMap.toMatrixAlgEquiv_apply, hy, map_smul, Module.Basis.repr_self, Matrix.diagonal_apply]
    by_cases h : i = j
    · simp [h]
    · simp [h]
  refine ⟨⟨p.toMatrix b, b.toMatrix p, p.toMatrix_mul_toMatrix_flip b, b.toMatrix_mul_toMatrix_flip p⟩, y, LinearMap.toMatrixAlgEquiv b n,
    nil.map _, by rw [← dg, ← map_mul, ← map_mul, cm.eq], ?_⟩
  rw [← dg, ← map_add, add_comm, ← e]
  have := basis_toMatrix_mul_linearMap_toMatrix_mul_basis_toMatrix p b p b (Matrix.toLin' Y)
  rw [LinearMap.toMatrix_eq_toMatrix', LinearMap.toMatrix'_toLin'] at this
  exact this.symm

section aux_sym_1508
variable {σ : Type} (D : Derivation k (MvPolynomial σ k) (MvPolynomial σ k))

theorem sum_eq_lem_374 [Fintype σ] (F : MvPolynomial σ k) : D F = ∑ q, D (X q) * pderiv q F := by
  classical
  induction F using MvPolynomial.induction_on with
  | C c => simp
  | add p q hp hq => simp [hp, hq, mul_add, Finset.sum_add_distrib]
  | mul_X p i hp =>
    rw [Derivation.leibniz, hp]
    simp [Derivation.leibniz, mul_add, Finset.sum_add_distrib, Pi.single_apply, Finset.mul_sum, mul_left_comm, mul_comm]

theorem aux_lem_32594 (t : ℕ) : ∀ m n : ℕ, m + n = t → ∀ a b, D^[m] a = 0 → D^[n] b = 0 → D^[t] (a * b) = 0 := by
  have z : ∀ t, D^[t] 0 = 0 := fun t => Function.iterate_fixed (map_zero D) t
  induction t with
  | zero => intro m n h a b ha _; obtain rfl : m = 0 := by omega
            rw [show a = 0 from ha, zero_mul, z]
  | succ t ih =>
    intro m n h a b ha hb
    rcases m with _ | m
    · rw [show a = 0 from ha, zero_mul, z]
    rcases n with _ | n
    · rw [show b = 0 from hb, mul_zero, z]
    rw [Function.iterate_succ_apply, Derivation.leibniz, smul_eq_mul, smul_eq_mul, iterate_map_add,
      ih (m + 1) n (by omega) _ _ ha hb, ih (n + 1) m (by omega) _ _ hb ha, add_zero]

theorem aux_sym_209 (h : ∀ q, ∃ n, D^[n] (X q) = 0) (F : MvPolynomial σ k) : ∃ n, D^[n] F = 0 := by
  have z : ∀ t, D^[t] 0 = 0 := fun t => Function.iterate_fixed (map_zero D) t
  induction F using MvPolynomial.induction_on with
  | C c => exact ⟨1, by simp⟩
  | add p q hp hq =>
    obtain ⟨m, hm⟩ := hp
    obtain ⟨n, hn⟩ := hq
    refine ⟨m + n, ?_⟩
    rw [iterate_map_add, Function.iterate_add_apply D m n q, add_comm m n, Function.iterate_add_apply, hm, hn, z, z, add_zero]
  | mul_X p i hp =>
    obtain ⟨m, hm⟩ := hp
    obtain ⟨n, hn⟩ := h i
    exact ⟨m + n, aux_lem_32594 D _ m n rfl _ _ hm hn⟩

theorem aux_decl_431 [Fintype σ] (y : σ → k) (h : ∀ q, D (X q) = C (y q) * X q) (α : σ →₀ ℕ) (F : MvPolynomial σ k) :
    (D F).coeff α = (∑ q, y q * α q) * F.coeff α := by
  classical
  induction F using MvPolynomial.induction_on' with
  | add p q hp hq => simp [hp, hq, mul_add]
  | monomial β c =>
    rw [sum_eq_lem_374, coeff_sum, Finset.sum_mul]
    refine Finset.sum_congr rfl fun q _ => ?_
    rw [h, mul_assoc, X_mul_pderiv_monomial, coeff_C_mul, coeff_smul, coeff_monomial]
    by_cases e : β = α
    · simp [e, mul_assoc]
    · simp [e]

theorem aux_decl_453 [Fintype σ] (D' : Derivation k (MvPolynomial σ k) (MvPolynomial σ k)) (y : σ → k) (h : ∀ q, D (X q) = C (y q) * X q)
    (h' : ∀ q, ∃ n, D'^[n] (X q) = 0) (cm : ∀ q, D (D' (X q)) = D' (D (X q))) (F : MvPolynomial σ k) (hF : D F + D' F = 0) : D F = 0 := by
  have c0 : ⁅D, D'⁆ = 0 := derivation_ext fun q => by rw [Derivation.commutator_apply, cm]; simp
  have c1 : ∀ G, D (D' G) = D' (D G) := fun G => by
    have := Derivation.commutator_apply (D1 := D) (D2 := D') G
    rw [c0] at this
    exact sub_eq_zero.1 this.symm
  have key : ∀ (n : ℕ) G, D G + D' G = 0 → D'^[n] G = 0 → ∀ α, (∑ q, y q * α q) ^ n * G.coeff α = 0 := fun n => by
    induction n with
    | zero => intro G _ h0 α; rw [show G = 0 from h0]; simp
    | succ n ih =>
      intro G h1 h0 α
      have := ih (D' G) (by rw [c1, ← map_add, h1, map_zero]) h0 α
      rw [eq_neg_of_add_eq_zero_right h1, coeff_neg, aux_decl_431 D y h] at this
      linear_combination -this
  obtain ⟨n, hn⟩ := aux_sym_209 D' h' F
  ext α
  rw [aux_decl_431 D y h]
  change _ = (0 : k)
  rcases mul_eq_zero.1 (key n F hF hn α) with e | e
  · rw [eq_zero_of_pow_eq_zero e, zero_mul]
  · rw [e, mul_zero]
end aux_sym_1508

variable {L : Type}
def aux_sym_378 (M : Matrix (Fin N) (Fin N) k) (q : L × Fin N) : MvPolynomial (L × Fin N) k := ∑ j, C (M q.2 j) * X (q.1, j)

theorem ex (Y : Matrix (Fin N) (Fin N) k) :
    ∃ D : Derivation k (MvPolynomial (L × Fin N) k) (MvPolynomial (L × Fin N) k), ∀ q, D (X q) = aux_sym_378 Y q :=
  ⟨mkDerivation k (aux_sym_378 Y), mkDerivation_X k _⟩

variable {D : Derivation k (MvPolynomial (L × Fin N) k) (MvPolynomial (L × Fin N) k)} {Y : Matrix (Fin N) (Fin N) k}

theorem aux_sym_6243 (h : ∀ q, D (X q) = aux_sym_378 Y q) (M : Matrix (Fin N) (Fin N) k) (q : L × Fin N) : D (aux_sym_378 M q) = aux_sym_378 (M * Y) q := by
  rw [aux_sym_378, map_sum]
  simp only [Derivation.leibniz, derivation_C, mul_zero, add_zero, h, smul_eq_mul, aux_sym_378, Finset.mul_sum, Matrix.mul_apply, map_sum,
    map_mul, Finset.sum_mul, mul_assoc]
  exact Finset.sum_comm

theorem matrix_eq_lem_188 (y : Fin N → k) (q : L × Fin N) : aux_sym_378 (Matrix.diagonal y) q = C (y q.2) * X q := by
  rw [aux_sym_378, Finset.sum_eq_single q.2 (fun j _ h => by simp [Matrix.diagonal_apply_ne' _ h]) (by simp)]
  simp

theorem aux_eq_lem_11478 [Fintype L] (h : ∀ q, D (X q) = aux_sym_378 Y q) (F : MvPolynomial (L × Fin N) k) :
    D F = ∑ l, ∑ i, ∑ j, C (Y i j) * (X (l, j) * pderiv (l, i) F) := by
  rw [sum_eq_lem_374 D F, Fintype.sum_prod_type]
  simp only [h, aux_sym_378, Finset.sum_mul, mul_assoc]

theorem both [Fintype L] (y : Fin N → k) (Z : Matrix (Fin N) (Fin N) k) (aux_sym_5944 : IsNilpotent Z) (cm : Matrix.diagonal y * Z = Z * Matrix.diagonal y)
    (F : MvPolynomial (L × Fin N) k) (hF : ∑ l, ∑ i, ∑ j, C ((Matrix.diagonal y + Z) i j) * (X (l, j) * pderiv (l, i) F) = 0) :
    ∑ l, ∑ i, ∑ j, C (Matrix.diagonal y i j) * (X (l, j) * pderiv (l, i) F) = 0 ∧ ∑ l, ∑ i, ∑ j, C (Z i j) * (X (l, j) * pderiv (l, i) F) = 0 := by
  obtain ⟨A, hA⟩ := ex (L := L) (Matrix.diagonal y)
  obtain ⟨B, hB⟩ := ex (L := L) Z
  have ad : A F + B F = 0 := by
    rw [← hF, aux_eq_lem_11478 hA, aux_eq_lem_11478 hB]
    simp only [Matrix.add_apply, map_add, add_mul, Finset.sum_add_distrib]
  have aux_sym_1545 : ∀ q : L × Fin N, ∃ n, B^[n] (X q) = 0 := fun q => by
    obtain ⟨n, hn⟩ := aux_sym_5944
    have it : ∀ (n : ℕ) M, B^[n] (aux_sym_378 M q) = aux_sym_378 (M * Z ^ n) q := fun n => by
      induction n with
      | zero => simp
      | succ n ih => intro M; rw [Function.iterate_succ_apply, aux_sym_6243 hB, ih, pow_succ', mul_assoc]
    refine ⟨n + 1, ?_⟩
    rw [Function.iterate_succ_apply, hB, it, hn]
    simp [aux_sym_378]
  have h1 := aux_decl_453 A B (fun q : L × Fin N => y q.2) (fun q => (hA q).trans (matrix_eq_lem_188 y q)) aux_sym_1545
    (fun q => ((congrArg A (hB q)).trans (aux_sym_6243 hA _ q)).trans ((congrArg (aux_sym_378 · q) cm.symm).trans ((congrArg B (hA q)).trans (aux_sym_6243 hB _ q)).symm)) F ad
  exact ⟨(aux_eq_lem_11478 hA F).symm.trans h1, (aux_eq_lem_11478 hB F).symm.trans (by simpa [h1] using ad)⟩
end aux_sym_7646.AuxNs6332
