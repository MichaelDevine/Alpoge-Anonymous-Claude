import Proofs.IntermediateField.IntermediateFieldDerivationMvpoly59

set_option autoImplicit false
noncomputable section
namespace AuxNs2186.AuxNs758
open MvPolynomial Set
open aux_sym_9017 (aux_sym_6738 AuxStruct77 ht)
open aux_sym_10583 (aux_sym_407 Over)
variable {k K ι σ : Type} [Field k] [Field K] [Algebra k K]
theorem gen [CharZero k] (aux_sym_5809 : AuxNs2186.auxDef_11003) {n : ℕ} {z : Fin (n + 1) → K} (i : AlgebraicIndependent k (z ∘ Fin.succ)) {P : MvPolynomial (Fin (n + 1)) k} (p : P ≠ 0) (h : aeval z P = 0) :
    ∃ χ, Irreducible χ ∧ χ.totalDegree ≤ P.totalDegree ∧ aux_sym_407 k z = Ideal.span {χ} := by
  let e := renameEquiv k (_root_.finSuccEquiv n)
  have m : ∀ Q, e Q ∈ aux_sym_407 k (z ∘ (_root_.finSuccEquiv n).symm) ↔ Q ∈ aux_sym_407 k z := fun Q => by
    simp only [aux_sym_407, RingHom.mem_ker, e, renameEquiv_apply, aeval_rename, Function.comp_assoc, Equiv.symm_comp_self, Function.comp_id]
  obtain ⟨a, b⟩ := (aux_sym_5809 k K (Fin n)).2 (z ∘ (_root_.finSuccEquiv n).symm) (by
    convert i using 1
    exact _root_.funext fun j => by simp)
  obtain ⟨χ, c, d⟩ := b fun q => e.map_ne_zero_iff.2 p (q.le ((m P).2 h))
  obtain ⟨χ, rfl⟩ := e.surjective χ
  have f : aux_sym_407 k z = Ideal.span {χ} := Ideal.ext fun Q => by
    rw [← m, a _ c d, Ideal.mem_span_singleton, Ideal.mem_span_singleton, map_dvd_iff]
  exact ⟨χ, (MulEquiv.irreducible_iff e).1 d, totalDegree_le_of_dvd_of_isDomain (Ideal.mem_span_singleton.1 (f.le h)) p, f⟩
theorem aux_sym_9136 [IsAlgClosed k] [Finite ι] {z : ι → K} {χ : MvPolynomial ι k} (h : aux_sym_407 k z = Ideal.span {χ}) (P : MvPolynomial ι k) :
    aeval z P = 0 ↔ ∀ x ∈ {x : ι → k | ∀ A ∈ ({χ} : Set (MvPolynomial ι k)), eval x A = 0}, eval x P = 0 := by
  have : (aux_sym_407 k z).IsPrime := RingHom.ker_isPrime _
  change P ∈ aux_sym_407 k z ↔ _
  rw [← IsPrime.vanishingIdeal_zeroLocus (K := k) (aux_sym_407 k z), h, zeroLocus_span]
  rfl
variable [Fintype ι]
theorem aux_sym_62 (z : ι → K) (O : ValuationSubring K) : 1 ≤ ht z O := le_max_left _ _
theorem aux_lem_102 {O : ValuationSubring K} (o : Over k O) (z : ι → K) {P : MvPolynomial ι k} {d : ℕ} (h : P.totalDegree ≤ d) : O.valuation (aeval z P) ≤ ht z O ^ d := by
  rw [aeval_def, eval₂_eq']
  refine Valuation.map_sum_le _ fun α m => ?_
  rw [map_mul, map_prod]
  refine (mul_le_of_le_one_left' ((O.valuation_le_one_iff _).2 (o _))).trans ((Finset.prod_le_prod' (g := fun i => ht z O ^ α i) fun i _ => ?_).trans ?_)
  · rw [map_pow]
    exact pow_le_pow_left' ((Finset.le_sup (f := fun i => O.valuation (z i)) (Finset.mem_univ i)).trans (le_max_right _ _)) _
  · rw [Finset.prod_pow_eq_pow_sum]
    exact pow_le_pow_right' (aux_sym_62 z O) (((Finsupp.sum_fintype α (fun _ e => e) fun _ => rfl).ge.trans (le_totalDegree m)).trans h)
theorem aux_sym_10745 {μ : Type} [Fintype μ] {O : ValuationSubring K} (o : Over k O) (z : ι → K) {A : μ → MvPolynomial ι k} {B : MvPolynomial ι k} {d : ℕ} (h : ∀ i, (A i).totalDegree ≤ d)
    (h' : B.totalDegree ≤ d) : O.valuation (aeval z B) * (ht z O)⁻¹ ^ d ≤ (ht (fun i => aeval z (A i) / aeval z B) O)⁻¹ := by
  rcases eq_or_ne (aeval z B) 0 with e | n
  · simp [e]
  have p := O.valuation.pos_iff.2 n
  have q := pow_pos (zero_lt_one.trans_le (aux_sym_62 z O)) d
  rw [inv_pow, ← div_eq_mul_inv, ← inv_div]
  refine inv_anti₀ (zero_lt_one.trans_le (aux_sym_62 _ O)) (max_le ((one_le_div₀ p).2 (aux_lem_102 o z h')) (Finset.sup_le fun i _ => ?_))
  rw [map_div₀]
  exact div_le_div_of_nonneg_right (aux_lem_102 o z (h i)) p.le
theorem rel {μ : Type} [Fintype μ] {C C' : ℕ} {w : ι → K} {x : μ → K} (h : AuxNs297 k C w) (c : C ≤ C') (s : range x ⊆ range w) (m : Fintype.card μ ≤ Fintype.card ι) : AuxNs297 k C' x :=
  fun n a l b d => (h n (a.trans (Nat.succ_le_succ m)) l (fun i => Submodule.span_mono s (b i)) d).imp fun _ q => ⟨q.1, q.2.1.trans c, q.2.2⟩
omit [Fintype ι]
variable [Fintype σ] [DecidableEq σ] {D : σ → Derivation k K K}
theorem aux_sym_1573 {m : ℕ} {w w' : ∀ O : ValuationSubring K, O.ValueGroup} {g : K} (h : AuxStruct77 D m w g) (a : K) (j : ℕ) (e : ∀ O, Over k O → O.valuation a * w O ^ j ≤ w' O) : AuxStruct77 D (m * j) w' (a * g ^ j) :=
  fun O o => (h O o).imp fun u q => ⟨q.1, by
    rw [map_mul, map_pow, pow_mul]
    refine (mul_le_mul_right (pow_le_pow_left' q.2 j) _).trans ?_
    rw [mul_pow, ← mul_assoc]
    exact mul_le_mul_left (e O o.2) _⟩
end AuxNs2186.AuxNs758
