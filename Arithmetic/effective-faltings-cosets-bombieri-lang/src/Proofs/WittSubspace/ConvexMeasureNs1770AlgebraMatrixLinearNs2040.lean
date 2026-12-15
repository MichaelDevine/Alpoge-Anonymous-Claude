module

public import Proofs.ConvexMeasure.ConvexMeasureNs1770GeometryCoreArithmeticNs2718
public import Proofs.WittSubspace.MatrixLinearNs1650WittSubspaceEq

@[expose] public section

open scoped BigOperators
noncomputable section
namespace PlacedTensorLiouville.MatrixLinearNs1650.ConvexMeasureNs1770

variable {B : Type} [DecidableEq B] {p : ℕ} [Fact p.Prime] {j : B → ℕ}

section Algebra
variable {A : Type} [Ring A] [Algebra (CoreArithmeticNs2718 p) A]

variable (p j A) in
def MatrixLinearNs2040 (w : B → ℤ) : AddSubmonoid (WittSubspaceNs1048.ArtinGaloisNs1088 p B (CoreArithmeticNs2718 p) → A) where
  carrier := {F | ∃ co : WittSubspaceNs1048.CombinatoricsGraphNs4 (convexMeasureDef_112 j) →₀ A, (∀ I ∈ co.support, ∀ β, (WittSubspaceNs1048.absDef_436 p I β : ℤ) = w β) ∧ ∀ ξ, F ξ = coreArithmeticDef_584 co ξ}
  zero_mem' := ⟨0, by simp, fun ξ => by simp [WittSubspaceNs1048.val]⟩
  add_mem' := by
    classical
    rintro F F' ⟨co, hw, hF⟩ ⟨artin_galois_eq_zero_lem_818, hw', hF'⟩
    refine ⟨co + artin_galois_eq_zero_lem_818, fun I hI => (Finset.mem_union.1 (Finsupp.support_add hI)).elim (hw I) (hw' I), fun ξ => ?_⟩
    rw [Pi.add_apply, hF, hF']
    exact (Finsupp.sum_add_index' (fun _ => smul_zero _) fun _ _ _ => smul_add _ _ _).symm

theorem mvpoly_poly_mem_lem_94 {w : B → ℤ} {I : WittSubspaceNs1048.CombinatoricsGraphNs4 (convexMeasureDef_112 j)} (hI : ∀ β, (WittSubspaceNs1048.absDef_436 p I β : ℤ) = w β) (a : A) :
    (fun ξ => WittSubspaceNs1048.ev (CoreArithmeticNs2718 p) (convexMeasureDef_112 j) ξ (MvPolynomial.monomial I 1) • a) ∈ MatrixLinearNs2040 p j A w := by
  refine ⟨Finsupp.single I a, fun J matrix_eq_zero_lem_168 => ?_, fun ξ => ?_⟩
  · rwa [Finset.mem_singleton.1 (Finsupp.support_single_subset matrix_eq_zero_lem_168)]
  · rw [coreArithmeticDef_584, WittSubspaceNs1048.val, Finsupp.sum_single_index (by exact smul_zero _)]

theorem witt_subspace_mem_lem_116 : 1 ∈ MatrixLinearNs2040 p j A 0 := by
  have := mvpoly_poly_mem_lem_94 (p := p) (j := j) (w := 0) (I := 0) (fun β => by simp [WittSubspaceNs1048.absDef_436]) (1 : A)
  simpa [Pi.one_def] using this

theorem witt_subspace_mem_lem_160 {w w' : B → ℤ} {F F' : WittSubspaceNs1048.ArtinGaloisNs1088 p B (CoreArithmeticNs2718 p) → A} (h : F ∈ MatrixLinearNs2040 p j A w) (h' : F' ∈ MatrixLinearNs2040 p j A w') :
    F * F' ∈ MatrixLinearNs2040 p j A (w + w') := by
  obtain ⟨co, hw, hF⟩ := h
  obtain ⟨artin_galois_eq_zero_lem_818, hw', hF'⟩ := h'
  have expand : F * F' = ∑ I ∈ co.support, ∑ J ∈ artin_galois_eq_zero_lem_818.support,
      fun ξ => WittSubspaceNs1048.ev (CoreArithmeticNs2718 p) (convexMeasureDef_112 j) ξ (MvPolynomial.monomial (I + J) 1) • (co I * artin_galois_eq_zero_lem_818 J) := by
    ext ξ
    simp only [Pi.mul_apply, hF, hF', WittSubspaceNs1048.val, Finsupp.sum, Finset.sum_mul_sum, Finset.sum_apply, smul_mul_smul_comm,
      ← map_mul, MvPolynomial.monomial_mul_monomial, mul_one]
  rw [expand]
  refine sum_mem fun I hI => sum_mem fun J matrix_eq_zero_lem_168 => mvpoly_poly_mem_lem_94 (fun β => ?_) _
  rw [Pi.add_apply, ← hw I hI, ← hw' J matrix_eq_zero_lem_168, WittSubspaceNs1048.absDef_436, map_add, Nat.cast_add]
  rfl

theorem witt_subspace_mem_lem_250 {w : B → B → ℤ} {F : B → WittSubspaceNs1048.ArtinGaloisNs1088 p B (CoreArithmeticNs2718 p) → A} (h : ∀ β, F β ∈ MatrixLinearNs2040 p j A (w β))
    (l : List B) : (fun ξ => (l.map fun β => F β ξ).prod) ∈ MatrixLinearNs2040 p j A (l.map w).sum := by
  induction l with
  | nil => exact witt_subspace_mem_lem_116
  | cons β l ih => exact witt_subspace_mem_lem_160 (h β) ih
end Algebra

def wittSubspaceDef_26 (β : B) (i : Fin (j β + 1)) : WittSubspaceNs1048.ConvexMeasureNs106 (convexMeasureDef_112 j) := ⟨(β, i), i.2⟩

variable (p) in
def mvpolyPolySumDef_92 (β : B) (I : Fin (j β + 1) →₀ ℕ) : WittSubspaceNs1048.CombinatoricsGraphNs4 (convexMeasureDef_112 j) :=
  ∑ i, Finsupp.single (wittSubspaceDef_26 β i) (p ^ (j β - i) * I i)

omit [DecidableEq B] in
theorem mvpoly_poly_eq_lem_542 (ξ : WittSubspaceNs1048.ArtinGaloisNs1088 p B (CoreArithmeticNs2718 p)) (β : B) (I : Fin (j β + 1) →₀ ℕ) :
    WittSubspaceNs1048.ev (CoreArithmeticNs2718 p) (convexMeasureDef_112 j) ξ (MvPolynomial.monomial (mvpolyPolySumDef_92 p β I) 1) = wittCoeffProdDef (ξ β) I := by
  rw [mvpolyPolySumDef_92, MvPolynomial.monomial_sum_one, map_prod, wittCoeffProdDef]
  refine Finset.prod_congr rfl fun i _ => ?_
  rw [← MvPolynomial.X_pow_eq_monomial, map_pow, WittSubspaceNs1048.ev, MvPolynomial.aeval_X, pow_mul]
  rfl

omit [Fact p.Prime] in
theorem sum_eq_lem_2198 (β β' : B) (I : Fin (j β + 1) →₀ ℕ) :
    WittSubspaceNs1048.absDef_436 p (mvpolyPolySumDef_92 p β I) β' = if β = β' then (∑ i, I i) * p ^ j β else 0 := by
  have term : ∀ (i : Fin (j β + 1)) (m : ℕ),
      WittSubspaceNs1048.absDef_436 p (Finsupp.single (wittSubspaceDef_26 β i) m) β' = m * if β = β' then p ^ (i : ℕ) else 0 :=
    fun i m => Finsupp.weight_single _ _ _
  rw [WittSubspaceNs1048.absDef_436, mvpolyPolySumDef_92, map_sum]
  simp only [← WittSubspaceNs1048.absDef_436.eq_1, term]
  split_ifs
  · rw [Finset.sum_mul]
    refine Finset.sum_congr rfl fun i _ => ?_
    rw [mul_right_comm, ← pow_add, Nat.sub_add_cancel (Nat.le_of_lt_succ i.2), mul_comm]
  · simp

theorem _root_.PlacedTensorLiouville.MatrixLinearNs1650.MatrixLinearNs130.witt_subspace_mem_of_witt_lem_14 {M : ConvexMeasureNs826.{0} (CoreArithmeticNs2718 p)} {β : B} {N : ConvexMeasureCellNs8 M} {D : ℕ}
    {f : WittVector p (CoreArithmeticNs2718 p) → TensorLiouvilleTellNs M} {co : (Fin (j β + 1) →₀ ℕ) → TensorLiouvilleTellNs M} (h : MatrixLinearNs130 N D f co) (a b : ℤ) :
    (fun ξ => N.card_abs_prod_le_lem p D a * f (ξ β) * N.card_abs_prod_le_lem p D b) ∈ MatrixLinearNs2040 p j (TensorLiouvilleTellNs M) (Pi.single β ((b - a) * p ^ j β)) := by
  rcases lt_or_ge b a with hab | hab
  · simp only [h.up _ a b hab]
    exact zero_mem _
  obtain ⟨k, rfl⟩ := Int.le.dest hab
  simp only [h.poly, ← mvpoly_poly_eq_lem_542]
  rw [← Finset.sum_fn]
  refine sum_mem fun I hI => mvpoly_poly_mem_lem_94 (fun β' => ?_) _
  rw [sum_eq_lem_2198, (Finset.mem_finsuppAntidiag.1 hI).1]
  by_cases e : β = β'
  · subst e
    simp
  · simp [e]

end PlacedTensorLiouville.MatrixLinearNs1650.ConvexMeasureNs1770
