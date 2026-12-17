module

public import Proofs.Measure.MeasurableMeasureZmod4
public import Proofs.WittVector.MeasureWittSubmodule

@[expose] public section

open scoped BigOperators
noncomputable section
namespace aux_sym_4249.AuxNs4096.AuxNs5507

variable {B : Type} [DecidableEq B] {p : ℕ} [Fact p.Prime] {j : B → ℕ}

section Algebra
variable {A : Type} [Ring A] [Algebra (aux_sym_7328 p) A]

variable (p j A) in
def aux_sym_7951 (w : B → ℤ) : AddSubmonoid (aux_sym_9450.aux_sym_3628 p B (aux_sym_7328 p) → A) where
  carrier := {F | ∃ co : aux_sym_9450.aux_sym_87 (auxDef_1572 j) →₀ A, (∀ I ∈ co.support, ∀ β, (aux_sym_9450.aux_sym_8248 p I β : ℤ) = w β) ∧ ∀ ξ, F ξ = aux_sym_2167 co ξ}
  zero_mem' := ⟨0, by simp, fun ξ => by simp [aux_sym_9450.val]⟩
  add_mem' := by
    classical
    rintro F F' ⟨co, hw, hF⟩ ⟨aux_sym_9011, hw', hF'⟩
    refine ⟨co + aux_sym_9011, fun I hI => (Finset.mem_union.1 (Finsupp.support_add hI)).elim (hw I) (hw' I), fun ξ => ?_⟩
    rw [Pi.add_apply, hF, hF']
    exact (Finsupp.sum_add_index' (fun _ => smul_zero _) fun _ _ _ => smul_add _ _ _).symm

theorem mvpoly_mem_lem_11 {w : B → ℤ} {I : aux_sym_9450.aux_sym_87 (auxDef_1572 j)} (hI : ∀ β, (aux_sym_9450.aux_sym_8248 p I β : ℤ) = w β) (a : A) :
    (fun ξ => aux_sym_9450.ev (aux_sym_7328 p) (auxDef_1572 j) ξ (MvPolynomial.monomial I 1) • a) ∈ aux_sym_7951 p j A w := by
  refine ⟨Finsupp.single I a, fun J aux_sym_5952 => ?_, fun ξ => ?_⟩
  · rwa [Finset.mem_singleton.1 (Finsupp.support_single_subset aux_sym_5952)]
  · rw [aux_sym_2167, aux_sym_9450.val, Finsupp.sum_single_index (by exact smul_zero _)]

theorem aux_mem_lem_637 : 1 ∈ aux_sym_7951 p j A 0 := by
  have := mvpoly_mem_lem_11 (p := p) (j := j) (w := 0) (I := 0) (fun β => by simp [aux_sym_9450.aux_sym_8248]) (1 : A)
  simpa [Pi.one_def] using this

theorem aux_mem_lem_767 {w w' : B → ℤ} {F F' : aux_sym_9450.aux_sym_3628 p B (aux_sym_7328 p) → A} (h : F ∈ aux_sym_7951 p j A w) (h' : F' ∈ aux_sym_7951 p j A w') :
    F * F' ∈ aux_sym_7951 p j A (w + w') := by
  obtain ⟨co, hw, hF⟩ := h
  obtain ⟨aux_sym_9011, hw', hF'⟩ := h'
  have expand : F * F' = ∑ I ∈ co.support, ∑ J ∈ aux_sym_9011.support,
      fun ξ => aux_sym_9450.ev (aux_sym_7328 p) (auxDef_1572 j) ξ (MvPolynomial.monomial (I + J) 1) • (co I * aux_sym_9011 J) := by
    ext ξ
    simp only [Pi.mul_apply, hF, hF', aux_sym_9450.val, Finsupp.sum, Finset.sum_mul_sum, Finset.sum_apply, smul_mul_smul_comm,
      ← map_mul, MvPolynomial.monomial_mul_monomial, mul_one]
  rw [expand]
  refine sum_mem fun I hI => sum_mem fun J aux_sym_5952 => mvpoly_mem_lem_11 (fun β => ?_) _
  rw [Pi.add_apply, ← hw I hI, ← hw' J aux_sym_5952, aux_sym_9450.aux_sym_8248, map_add, Nat.cast_add]
  rfl

theorem sum_prod_mem_of_list_lem {w : B → B → ℤ} {F : B → aux_sym_9450.aux_sym_3628 p B (aux_sym_7328 p) → A} (h : ∀ β, F β ∈ aux_sym_7951 p j A (w β))
    (l : List B) : (fun ξ => (l.map fun β => F β ξ).prod) ∈ aux_sym_7951 p j A (l.map w).sum := by
  induction l with
  | nil => exact aux_mem_lem_637
  | cons β l ih => exact aux_mem_lem_767 (h β) ih
end Algebra

def auxDef_213 (β : B) (i : Fin (j β + 1)) : aux_sym_9450.aux_sym_384 (auxDef_1572 j) := ⟨(β, i), i.2⟩

variable (p) in
def finsuppSumDef_13 (β : B) (I : Fin (j β + 1) →₀ ℕ) : aux_sym_9450.aux_sym_87 (auxDef_1572 j) :=
  ∑ i, Finsupp.single (auxDef_213 β i) (p ^ (j β - i) * I i)

omit [DecidableEq B] in
theorem mvpoly_lem_68 (ξ : aux_sym_9450.aux_sym_3628 p B (aux_sym_7328 p)) (β : B) (I : Fin (j β + 1) →₀ ℕ) :
    aux_sym_9450.ev (aux_sym_7328 p) (auxDef_1572 j) ξ (MvPolynomial.monomial (finsuppSumDef_13 p β I) 1) = wittCoeffProdDef_2 (ξ β) I := by
  rw [finsuppSumDef_13, MvPolynomial.monomial_sum_one, map_prod, wittCoeffProdDef_2]
  refine Finset.prod_congr rfl fun i _ => ?_
  rw [← MvPolynomial.X_pow_eq_monomial, map_pow, aux_sym_9450.ev, MvPolynomial.aeval_X, pow_mul]
  rfl

omit [Fact p.Prime] in
theorem sum_eq_lem_783 (β β' : B) (I : Fin (j β + 1) →₀ ℕ) :
    aux_sym_9450.aux_sym_8248 p (finsuppSumDef_13 p β I) β' = if β = β' then (∑ i, I i) * p ^ j β else 0 := by
  have term : ∀ (i : Fin (j β + 1)) (m : ℕ),
      aux_sym_9450.aux_sym_8248 p (Finsupp.single (auxDef_213 β i) m) β' = m * if β = β' then p ^ (i : ℕ) else 0 :=
    fun i m => Finsupp.weight_single _ _ _
  rw [aux_sym_9450.aux_sym_8248, finsuppSumDef_13, map_sum]
  simp only [← aux_sym_9450.aux_sym_8248.eq_1, term]
  split_ifs
  · rw [Finset.sum_mul]
    refine Finset.sum_congr rfl fun i _ => ?_
    rw [mul_right_comm, ← pow_add, Nat.sub_add_cancel (Nat.le_of_lt_succ i.2), mul_comm]
  · simp

theorem _root_.aux_sym_4249.AuxNs4096.AuxNs427.mem_of_witt_lem_7 {M : aux_sym_3844.{0} (aux_sym_7328 p)} {β : B} {N : AuxNs5727 M} {D : ℕ}
    {f : WittVector p (aux_sym_7328 p) → aux_sym_340 M} {co : (Fin (j β + 1) →₀ ℕ) → aux_sym_340 M} (h : AuxNs427 N D f co) (a b : ℤ) :
    (fun ξ => N.aux_sym_297 p D a * f (ξ β) * N.aux_sym_297 p D b) ∈ aux_sym_7951 p j (aux_sym_340 M) (Pi.single β ((b - a) * p ^ j β)) := by
  rcases lt_or_ge b a with hab | hab
  · simp only [h.up _ a b hab]
    exact zero_mem _
  obtain ⟨k, rfl⟩ := Int.le.dest hab
  simp only [h.poly, ← mvpoly_lem_68]
  rw [← Finset.sum_fn]
  refine sum_mem fun I hI => mvpoly_mem_lem_11 (fun β' => ?_) _
  rw [sum_eq_lem_783, (Finset.mem_finsuppAntidiag.1 hI).1]
  by_cases e : β = β'
  · subst e
    simp
  · simp [e]

end aux_sym_4249.AuxNs4096.AuxNs5507
