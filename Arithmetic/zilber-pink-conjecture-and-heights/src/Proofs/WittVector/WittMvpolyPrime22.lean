module

public import Proofs.Measure.MeasurableMeasureZmod4
public import Proofs.WittVector.MeasureWittSubmodule3

@[expose] public section

open scoped BigOperators
noncomputable section
namespace aux_sym_4249.AuxNs4096.AuxNs5507

variable {B : Type} [DecidableEq B] {p : ℕ} [Fact p.Prime] {j : B → ℕ}

section Algebra
variable {A : Type} [Ring A] [Algebra (aux_sym_7328 p) A]

variable (p j A) in
def aux_sym_7951 (w : B → ℤ) : AddSubmonoid (aux_sym_9450.aux_sym_3628 p B (aux_sym_7328 p) → A) where
  carrier := {F | ∃ co : aux_sym_9450.aux_sym_87 (auxDef_1572 j) →₀ A,
    (∀ I ∈ co.support, ∀ β, (aux_sym_9450.aux_sym_8248 p I β : ℤ) = w β) ∧ ∀ ξ, F ξ = aux_sym_2167 co ξ}
  zero_mem' := ⟨0, by simp, fun ξ => by simp [aux_sym_9450.val]⟩
  add_mem' := by
    classical
    rintro F F' ⟨co, hw, hF⟩ ⟨aux_sym_9011, hw', hF'⟩
    refine ⟨co + aux_sym_9011, fun I hI => (Finset.mem_union.1 (Finsupp.support_add hI)).elim (hw I) (hw' I),
      fun ξ => ?_⟩
    rw [Pi.add_apply, hF, hF']
    exact (Finsupp.sum_add_index' (fun _ => smul_zero _) fun _ _ _ => smul_add _ _ _).symm

theorem mvpoly_mem_lem_11 {w : B → ℤ} {I : aux_sym_9450.aux_sym_87 (auxDef_1572 j)}
    (hI : ∀ β, (aux_sym_9450.aux_sym_8248 p I β : ℤ) = w β) (a : A) :
    (fun ξ => aux_sym_9450.ev (aux_sym_7328 p) (auxDef_1572 j) ξ (MvPolynomial.monomial I 1) • a) ∈ aux_sym_7951 p j A w :=
  ⟨.single I a, fun I' h' => Finset.mem_singleton.1 (Finsupp.support_single_subset h') ▸ hI,
    fun _ => by simp [aux_sym_9450.val]⟩

theorem aux_mem_lem_637 : 1 ∈ aux_sym_7951 p j A 0 := by
  convert mvpoly_mem_lem_11 (p := p) (j := j) (w := 0) (I := 0) (fun _ => by simp [aux_sym_9450.aux_sym_8248])
    (1 : A)
  simp [MvPolynomial.monomial_zero', MvPolynomial.C_1]

theorem aux_mem_lem_767 {w w' : B → ℤ} {F F' : aux_sym_9450.aux_sym_3628 p B (aux_sym_7328 p) → A} (h : F ∈ aux_sym_7951 p j A w)
    (h' : F' ∈ aux_sym_7951 p j A w') :
    F * F' ∈ aux_sym_7951 p j A (w + w') := by
  obtain ⟨co, hw, hF⟩ := h
  obtain ⟨aux_sym_9011, hw', hF'⟩ := h'
  rw [funext hF, funext hF']
  simp only [Pi.mul_def, aux_sym_2167, aux_sym_9450.val, Finsupp.sum, Finset.sum_mul_sum,
    smul_mul_smul_comm, ← map_mul, MvPolynomial.monomial_mul_monomial, mul_one]
  rw [← Finset.sum_fn]
  refine sum_mem fun I hI => ?_
  rw [← Finset.sum_fn]
  refine sum_mem fun I' hI' => mvpoly_mem_lem_11 (fun β => ?_) _
  simpa [aux_sym_9450.aux_sym_8248] using congrArg₂ (· + ·) (hw I hI β) (hw' I' hI' β)

theorem sum_prod_mem_of_list_lem {w : B → B → ℤ} {F : B → aux_sym_9450.aux_sym_3628 p B (aux_sym_7328 p) → A}
    (h : ∀ β, F β ∈ aux_sym_7951 p j A (w β)) (l : List B) :
    (fun ξ => (l.map fun β => F β ξ).prod) ∈ aux_sym_7951 p j A (l.map w).sum := by
  induction l with
  | nil => exact aux_mem_lem_637
  | cons β l ih => exact (List.sum_cons (a := w β) ▸ aux_mem_lem_767 (h β) ih :)
end Algebra

def auxDef_213 (β : B) (i : Fin (j β + 1)) : aux_sym_9450.aux_sym_384 (auxDef_1572 j) := ⟨(β, i), i.2⟩

variable (p) in
def finsuppSumDef_13 (β : B) (I : Fin (j β + 1) →₀ ℕ) : aux_sym_9450.aux_sym_87 (auxDef_1572 j) :=
  ∑ i, Finsupp.single (auxDef_213 β i) (p ^ (j β - i) * I i)

omit [DecidableEq B] in
theorem mvpoly_lem_68 (ξ : aux_sym_9450.aux_sym_3628 p B (aux_sym_7328 p)) (β : B) (I : Fin (j β + 1) →₀ ℕ) :
    aux_sym_9450.ev (aux_sym_7328 p) (auxDef_1572 j) ξ (MvPolynomial.monomial (finsuppSumDef_13 p β I) 1) =
      wittCoeffProdDef_2 (ξ β) I := by
  simp only [finsuppSumDef_13, MvPolynomial.monomial_sum_one, map_prod, aux_sym_9450.ev, auxDef_213, wittCoeffProdDef_2,
    Nat.add_sub_cancel]
  refine Finset.prod_congr rfl fun i _ => ?_
  simp only [MvPolynomial.aeval_monomial, map_one, one_mul]
  exact (Finsupp.prod_single_index (by simp)).trans (pow_mul _ _ _)

omit [Fact p.Prime] in
theorem sum_eq_lem_783 (β β' : B) (I : Fin (j β + 1) →₀ ℕ) :
    aux_sym_9450.aux_sym_8248 p (finsuppSumDef_13 p β I) β' = if β = β' then (∑ i, I i) * p ^ j β else 0 := by
  simp only [aux_sym_9450.aux_sym_8248, finsuppSumDef_13, map_sum]
  rcases eq_or_ne β β' with rfl | h
  · rw [if_pos rfl, Finset.sum_mul]
    refine Finset.sum_congr rfl fun i _ => (Finsupp.weight_single _ _ _).trans ?_
    simp only [smul_eq_mul, auxDef_213, if_true]
    rw [mul_right_comm, ← pow_add, Nat.sub_add_cancel (Nat.lt_succ_iff.1 i.2), mul_comm]
  · exact (if_neg h).symm ▸ Finset.sum_eq_zero fun i _ =>
      (Finsupp.weight_single _ _ _).trans (by simp [auxDef_213, h])

theorem _root_.aux_sym_4249.AuxNs4096.AuxNs427.mem_of_witt_lem_7 {M : aux_sym_3844.{0} (aux_sym_7328 p)} {β : B} {N : AuxNs5727 M} {D : ℕ}
    {f : WittVector p (aux_sym_7328 p) → aux_sym_340 M} {co : (Fin (j β + 1) →₀ ℕ) → aux_sym_340 M} (h : AuxNs427 N D f co)
    (a b : ℤ) :
    (fun ξ => N.aux_sym_297 p D a * f (ξ β) * N.aux_sym_297 p D b) ∈
      aux_sym_7951 p j (aux_sym_340 M) (Pi.single β ((b - a) * p ^ j β)) := by
  rcases lt_or_ge b a with hba | hab
  · convert zero_mem (aux_sym_7951 p j (aux_sym_340 M) _)
    exact h.up _ _ _ hba
  obtain ⟨k, rfl⟩ : ∃ k : ℕ, b = a + k := ⟨(b - a).toNat, by omega⟩
  simp_rw [h.poly, ← mvpoly_lem_68 (j := j), ← Finset.sum_fn]
  refine sum_mem fun I hI => mvpoly_mem_lem_11 (fun β' => ?_) _
  rw [sum_eq_lem_783]
  rcases eq_or_ne β β' with rfl | aux_sym_8036
  · rw [if_pos rfl, (Finset.mem_finsuppAntidiag.1 hI).1]
    simp
  · simp [aux_sym_8036, aux_sym_8036.symm]

end aux_sym_4249.AuxNs4096.AuxNs5507
