module

public import Proofs.ConvexMeasure.ConvexMeasureNs1770GeometryCoreArithmeticNs2718
public import Proofs.WittSubspace.MatrixLinearNs1650WittSubspaceEqPart2

@[expose] public section

open scoped BigOperators
noncomputable section
namespace PlacedTensorLiouville.MatrixLinearNs1650.ConvexMeasureNs1770

variable {B : Type} [DecidableEq B] {p : ℕ} [Fact p.Prime] {j : B → ℕ}

section Algebra
variable {A : Type} [Ring A] [Algebra (CoreArithmeticNs2718 p) A]

variable (p j A) in
def MatrixLinearNs2040 (w : B → ℤ) : AddSubmonoid (WittSubspaceNs1048.ArtinGaloisNs1088 p B (CoreArithmeticNs2718 p) → A) where
  carrier := {F | ∃ co : WittSubspaceNs1048.CombinatoricsGraphNs4 (convexMeasureDef_112 j) →₀ A,
    (∀ I ∈ co.support, ∀ β, (WittSubspaceNs1048.absDef_436 p I β : ℤ) = w β) ∧ ∀ ξ, F ξ = coreArithmeticDef_584 co ξ}
  zero_mem' := ⟨0, by simp, fun ξ => by simp [WittSubspaceNs1048.val]⟩
  add_mem' := by
    classical
    rintro F F' ⟨co, hw, hF⟩ ⟨artin_galois_eq_zero_lem_818, hw', hF'⟩
    refine ⟨co + artin_galois_eq_zero_lem_818, fun I hI => (Finset.mem_union.1 (Finsupp.support_add hI)).elim (hw I) (hw' I),
      fun ξ => ?_⟩
    rw [Pi.add_apply, hF, hF']
    exact (Finsupp.sum_add_index' (fun _ => smul_zero _) fun _ _ _ => smul_add _ _ _).symm

theorem mvpoly_poly_mem_lem_94 {w : B → ℤ} {I : WittSubspaceNs1048.CombinatoricsGraphNs4 (convexMeasureDef_112 j)}
    (hI : ∀ β, (WittSubspaceNs1048.absDef_436 p I β : ℤ) = w β) (a : A) :
    (fun ξ => WittSubspaceNs1048.ev (CoreArithmeticNs2718 p) (convexMeasureDef_112 j) ξ (MvPolynomial.monomial I 1) • a) ∈ MatrixLinearNs2040 p j A w :=
  ⟨.single I a, fun I' h' => Finset.mem_singleton.1 (Finsupp.support_single_subset h') ▸ hI,
    fun _ => by simp [WittSubspaceNs1048.val]⟩

theorem witt_subspace_mem_lem_116 : 1 ∈ MatrixLinearNs2040 p j A 0 := by
  convert mvpoly_poly_mem_lem_94 (p := p) (j := j) (w := 0) (I := 0) (fun _ => by simp [WittSubspaceNs1048.absDef_436])
    (1 : A)
  simp [MvPolynomial.monomial_zero', MvPolynomial.C_1]

theorem witt_subspace_mem_lem_160 {w w' : B → ℤ} {F F' : WittSubspaceNs1048.ArtinGaloisNs1088 p B (CoreArithmeticNs2718 p) → A} (h : F ∈ MatrixLinearNs2040 p j A w)
    (h' : F' ∈ MatrixLinearNs2040 p j A w') :
    F * F' ∈ MatrixLinearNs2040 p j A (w + w') := by
  obtain ⟨co, hw, hF⟩ := h
  obtain ⟨artin_galois_eq_zero_lem_818, hw', hF'⟩ := h'
  rw [funext hF, funext hF']
  simp only [Pi.mul_def, coreArithmeticDef_584, WittSubspaceNs1048.val, Finsupp.sum, Finset.sum_mul_sum,
    smul_mul_smul_comm, ← map_mul, MvPolynomial.monomial_mul_monomial, mul_one]
  rw [← Finset.sum_fn]
  refine sum_mem fun I hI => ?_
  rw [← Finset.sum_fn]
  refine sum_mem fun I' hI' => mvpoly_poly_mem_lem_94 (fun β => ?_) _
  simpa [WittSubspaceNs1048.absDef_436] using congrArg₂ (· + ·) (hw I hI β) (hw' I' hI' β)

theorem witt_subspace_mem_lem_250 {w : B → B → ℤ} {F : B → WittSubspaceNs1048.ArtinGaloisNs1088 p B (CoreArithmeticNs2718 p) → A}
    (h : ∀ β, F β ∈ MatrixLinearNs2040 p j A (w β)) (l : List B) :
    (fun ξ => (l.map fun β => F β ξ).prod) ∈ MatrixLinearNs2040 p j A (l.map w).sum := by
  induction l with
  | nil => exact witt_subspace_mem_lem_116
  | cons β l ih => exact (List.sum_cons (a := w β) ▸ witt_subspace_mem_lem_160 (h β) ih :)
end Algebra

def wittSubspaceDef_26 (β : B) (i : Fin (j β + 1)) : WittSubspaceNs1048.ConvexMeasureNs106 (convexMeasureDef_112 j) := ⟨(β, i), i.2⟩

variable (p) in
def mvpolyPolySumDef_92 (β : B) (I : Fin (j β + 1) →₀ ℕ) : WittSubspaceNs1048.CombinatoricsGraphNs4 (convexMeasureDef_112 j) :=
  ∑ i, Finsupp.single (wittSubspaceDef_26 β i) (p ^ (j β - i) * I i)

omit [DecidableEq B] in
theorem mvpoly_poly_eq_lem_542 (ξ : WittSubspaceNs1048.ArtinGaloisNs1088 p B (CoreArithmeticNs2718 p)) (β : B) (I : Fin (j β + 1) →₀ ℕ) :
    WittSubspaceNs1048.ev (CoreArithmeticNs2718 p) (convexMeasureDef_112 j) ξ (MvPolynomial.monomial (mvpolyPolySumDef_92 p β I) 1) =
      wittCoeffProdDef (ξ β) I := by
  simp only [mvpolyPolySumDef_92, MvPolynomial.monomial_sum_one, map_prod, WittSubspaceNs1048.ev, wittSubspaceDef_26, wittCoeffProdDef,
    Nat.add_sub_cancel]
  refine Finset.prod_congr rfl fun i _ => ?_
  simp only [MvPolynomial.aeval_monomial, map_one, one_mul]
  exact (Finsupp.prod_single_index (by simp)).trans (pow_mul _ _ _)

omit [Fact p.Prime] in
theorem sum_eq_lem_2198 (β β' : B) (I : Fin (j β + 1) →₀ ℕ) :
    WittSubspaceNs1048.absDef_436 p (mvpolyPolySumDef_92 p β I) β' = if β = β' then (∑ i, I i) * p ^ j β else 0 := by
  simp only [WittSubspaceNs1048.absDef_436, mvpolyPolySumDef_92, map_sum]
  rcases eq_or_ne β β' with rfl | h
  · rw [if_pos rfl, Finset.sum_mul]
    refine Finset.sum_congr rfl fun i _ => (Finsupp.weight_single _ _ _).trans ?_
    simp only [smul_eq_mul, wittSubspaceDef_26, if_true]
    rw [mul_right_comm, ← pow_add, Nat.sub_add_cancel (Nat.lt_succ_iff.1 i.2), mul_comm]
  · exact (if_neg h).symm ▸ Finset.sum_eq_zero fun i _ =>
      (Finsupp.weight_single _ _ _).trans (by simp [wittSubspaceDef_26, h])

theorem _root_.PlacedTensorLiouville.MatrixLinearNs1650.MatrixLinearNs130.witt_subspace_mem_of_witt_lem_14 {M : ConvexMeasureNs826.{0} (CoreArithmeticNs2718 p)} {β : B} {N : ConvexMeasureCellNs8 M} {D : ℕ}
    {f : WittVector p (CoreArithmeticNs2718 p) → TensorLiouvilleTellNs M} {co : (Fin (j β + 1) →₀ ℕ) → TensorLiouvilleTellNs M} (h : MatrixLinearNs130 N D f co)
    (a b : ℤ) :
    (fun ξ => N.card_abs_prod_le_lem p D a * f (ξ β) * N.card_abs_prod_le_lem p D b) ∈
      MatrixLinearNs2040 p j (TensorLiouvilleTellNs M) (Pi.single β ((b - a) * p ^ j β)) := by
  rcases lt_or_ge b a with hba | hab
  · convert zero_mem (MatrixLinearNs2040 p j (TensorLiouvilleTellNs M) _)
    exact h.up _ _ _ hba
  obtain ⟨k, rfl⟩ : ∃ k : ℕ, b = a + k := ⟨(b - a).toNat, by omega⟩
  simp_rw [h.poly, ← mvpoly_poly_eq_lem_542 (j := j), ← Finset.sum_fn]
  refine sum_mem fun I hI => mvpoly_poly_mem_lem_94 (fun β' => ?_) _
  rw [sum_eq_lem_2198]
  rcases eq_or_ne β β' with rfl | coeff_ne_zero_of_val_lem
  · rw [if_pos rfl, (Finset.mem_finsuppAntidiag.1 hI).1]
    simp
  · simp [coeff_ne_zero_of_val_lem, coeff_ne_zero_of_val_lem.symm]

end PlacedTensorLiouville.MatrixLinearNs1650.ConvexMeasureNs1770
