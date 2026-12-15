module

public import Proofs.ConvexMeasure.ConvexMeasureNs1770MeasurableAbsLePart2
import Proofs.MatrixLinear.WittSubspaceNs714SuppSumMem

@[expose] public section

open Filter Topology MeasureTheory ProbabilityTheory
open scoped NNReal BigOperators
noncomputable section
namespace PlacedTensorLiouville.MatrixLinearNs1650.ConvexMeasureNs1770
open ConvexMeasureNs826 CoreArithmeticNs170

variable {B : Type} [Fintype B] [DecidableEq B] {p : ℕ} [Fact p.Prime] {j : B → ℕ}
  {M : ConvexMeasureNs826.{0} (CoreArithmeticNs2718 p)} {c : ℕ}

def MatrixLinearNs2108 (p : ℕ) (j s : B → ℕ) : Type :=
  {I : WittSubspaceNs1048.CombinatoricsGraphNs4 (convexMeasureDef_112 j) // ∀ β, WittSubspaceNs1048.absDef_436 p I β ≤ s β}
instance (j s : B → ℕ) : Fintype (MatrixLinearNs2108 p j s) := (prime_supp_abs_mem_lem p (Fact.out : p.Prime).pos j s).fintype
def IsMvpolyPolySumEqZeroPred {s : B → ℕ} (ξ : WittSubspaceNs1048.ArtinGaloisNs1088 p B (CoreArithmeticNs2718 p)) (x : MatrixLinearNs2108 p j s → M.toCoreArithmeticNs170.W) : M.toCoreArithmeticNs170.W :=
  ∑ I, WittSubspaceNs1048.ev (CoreArithmeticNs2718 p) (convexMeasureDef_112 j) ξ (MvPolynomial.monomial I.1 1) • x I
theorem matrix_linear_eq_zero_of_mvpoly_poly_lem_100 {V : Type} [AddCommGroup V] [Module (CoreArithmeticNs2718 p) V]
    (x : WittSubspaceNs1048.CombinatoricsGraphNs4 (convexMeasureDef_112 j) →₀ V)
    (h : ∀ ξ : WittSubspaceNs1048.ArtinGaloisNs1088 p B (CoreArithmeticNs2718 p), (x.sum fun I v => WittSubspaceNs1048.ev (CoreArithmeticNs2718 p) (convexMeasureDef_112 j)
        ξ (MvPolynomial.monomial I 1) • v) = 0) :
    x = 0 :=
  WittSubspaceNs714.witt_subspace_eq_lem_2560 (p := p) fun ξ => (h ξ).trans (map_zero _).symm
theorem mvpoly_poly_submodule_mem_lem_10 {V : Type} [AddCommGroup V] [Module (CoreArithmeticNs2718 p) V] (x : WittSubspaceNs1048.CombinatoricsGraphNs4 (convexMeasureDef_112
    j) →₀ V) (J : WittSubspaceNs1048.CombinatoricsGraphNs4 (convexMeasureDef_112 j)) :
    x J ∈ Submodule.span (CoreArithmeticNs2718 p) (Set.range fun ξ : WittSubspaceNs1048.ArtinGaloisNs1088 p B (CoreArithmeticNs2718 p) =>
      x.sum fun I v => WittSubspaceNs1048.ev (CoreArithmeticNs2718 p) (convexMeasureDef_112 j) ξ (MvPolynomial.monomial I 1) • v) :=
  WittSubspaceNs714.witt_subspace_mem_of_submodule_lem (p := p) LinearMap.id (fun ξ => Submodule.subset_span
      (Set.mem_range_self ξ)) J
private def ext {s : B → ℕ} (x : MatrixLinearNs2108 p j s → M.toCoreArithmeticNs170.W) : WittSubspaceNs1048.CombinatoricsGraphNs4 (convexMeasureDef_112 j) →₀ M.toCoreArithmeticNs170.W :=
    ∑ I, Finsupp.single I.1 (x I)
private theorem matrix_linear_eq_lem_1272 {s : B → ℕ} (ξ : WittSubspaceNs1048.ArtinGaloisNs1088 p B (CoreArithmeticNs2718 p)) (x : MatrixLinearNs2108 p j s → M.toCoreArithmeticNs170.W) :
    WittSubspaceNs714.polynomial_rings_eq_lem_1228 ξ (ext x) = IsMvpolyPolySumEqZeroPred ξ x := by
  simp [ext, IsMvpolyPolySumEqZeroPred, WittSubspaceNs714.prime_sum_ne_zero_lem]
private theorem matrix_linear_eq_zero_lem_1464 {s : B → ℕ} (x : MatrixLinearNs2108 p j s → M.toCoreArithmeticNs170.W) (I : MatrixLinearNs2108 p j s) : ext x I.1 = x I :=
    by
  rw [ext, Finsupp.finsetSum_apply, Finset.sum_eq_single I
    (fun b _ hb => Finsupp.single_eq_of_ne fun e => hb (Subtype.ext e.symm)) (by simp)]
  exact Finsupp.single_eq_same
private theorem matrix_linear_eq_zero_lem_608 {s : B → ℕ} (x : MatrixLinearNs2108 p j s → M.toCoreArithmeticNs170.W)
    {I : WittSubspaceNs1048.CombinatoricsGraphNs4 (convexMeasureDef_112 j)}
    (hI : ¬ ∀ β, WittSubspaceNs1048.absDef_436 p I β ≤ s β) : ext x I = 0 := by
  simp only [ext, Finsupp.coe_finsetSum, Finset.sum_apply, Finsupp.single_apply]
  exact Finset.sum_eq_zero fun b _ => if_neg fun (e : b.1 = I) => hI (e ▸ b.2)
theorem matrix_linear_eq_zero_lem_956 {s : B → ℕ} {x : MatrixLinearNs2108 p j s → M.toCoreArithmeticNs170.W} (h : ∀ ξ : WittSubspaceNs1048.ArtinGaloisNs1088 p B (CoreArithmeticNs2718 p),
    IsMvpolyPolySumEqZeroPred ξ x = 0) : x = 0 := by
  funext I
  rw [← matrix_linear_eq_zero_lem_1464 x I, matrix_linear_eq_zero_of_mvpoly_poly_lem_100 (ext x) fun ξ => (matrix_linear_eq_lem_1272 ξ x).trans (h ξ)]
  rfl
open Classical in
def CoreArithmeticNs106.matrix_linear_le_lem_12 (w : CoreArithmeticNs106 M j c) (s d : B → ℕ) : Matrix (MatrixLinearNs2108 p j s) (MatrixLinearNs2108 p j s) M.toCoreArithmeticNs170.matrixLinearDef_1282 :=
  Matrix.diagonal fun I => w.G.card_abs_prod_le_lem {h | ∀ β, h β * p ^ j β + s β = d β + WittSubspaceNs1048.absDef_436 p I.1 β}

structure ArtinGaloisNs4 (w : CoreArithmeticNs106 M j c) (s : B → ℕ) where
  𝕄 : M.Sub (MatrixLinearNs2108 p j fun β => s β + c * p ^ j β)
  τ : WittSubspaceNs1048.CombinatoricsGraphNs4 (convexMeasureDef_112 j) →₀ Matrix (MatrixLinearNs2108 p j fun β => s β + c * p ^ j β) (MatrixLinearNs2108 p j fun β => s
      β + c * p ^ j β) M.toCoreArithmeticNs170.matrixLinearDef_1282
  base : ∀ x, (∀ I, ¬ (∀ β, WittSubspaceNs1048.absDef_436 p I.1 β ≤ s β) → x I = 0) → x ∈ 𝕄.1
  artin_galois_exists_of_submodule_lem : ∀ J, 𝕄.matrixMatrixDef_174 (τ J) ≤ 𝕄
  zero : ∀ x ∈ 𝕄.1, matrixSumMatrixDef_36 (τ 0) x = x
  val : ∀ x ∈ 𝕄.1, ∀ ξ ε : WittSubspaceNs1048.ArtinGaloisNs1088 p B (CoreArithmeticNs2718 p),
    IsMvpolyPolySumEqZeroPred ξ (τ.sum fun J t => WittSubspaceNs1048.ev (CoreArithmeticNs2718 p) (convexMeasureDef_112 j) ε (MvPolynomial.monomial J 1) •
            matrixSumMatrixDef_36 t x) =
      ((w.U ξ)⁻¹ * w.U (ξ + ε)).1.1 (IsMvpolyPolySumEqZeroPred (ξ + ε) x)
  IsMatrixLinearIffPred80 : ∀ d, 𝕄.matrixMatrixDef_174 (w.matrix_linear_le_lem_12 _ d) ≤ 𝕄
  hom : ∀ x ∈ 𝕄.1, ∀ J d, matrixSumMatrixDef_36 (τ J) (matrixSumMatrixDef_36 (w.matrix_linear_le_lem_12 _ d) x) = matrixSumMatrixDef_36 (w.matrix_linear_le_lem_12 _ (d +
      WittSubspaceNs1048.absDef_436 p J)) (matrixSumMatrixDef_36 (τ J) x)

section Proof
open WittSubspaceNs714
variable (w : CoreArithmeticNs106 M j c) {b : B → ℕ}

private theorem matrix_eq_lem_2864 {_ : DecidableEq (MatrixLinearNs2108 p j b)} (f : MatrixLinearNs2108 p j b → M.toCoreArithmeticNs170.matrixLinearDef_1282)
    (x : MatrixLinearNs2108 p j b → M.toCoreArithmeticNs170.W)
    (I : MatrixLinearNs2108 p j b) : matrixSumMatrixDef_36 (Matrix.diagonal f) x I = (f I).1 (x I) := by
  rw [matrix_sum_iff_lem_4, Finset.sum_eq_single I
    (fun i _ hi => by simp [Matrix.diagonal_apply_ne _ hi.symm]) (by simp),
        Matrix.diagonal_apply_eq]
private def MatrixLinearNs98 (x : MatrixLinearNs2108 p j b → M.toCoreArithmeticNs170.W) :
    Matrix (MatrixLinearNs2108 p j b) (MatrixLinearNs2108 p j b) M.toCoreArithmeticNs170.matrixLinearDef_1282 →ₗ[CoreArithmeticNs2718 p] (MatrixLinearNs2108 p j b → M.toCoreArithmeticNs170.W) where
  toFun t := matrixSumMatrixDef_36 t x
  map_add' t t' := by
    funext I
    simp [matrix_sum_iff_lem_4, Finset.sum_add_distrib]
  map_smul' r t := by
    funext I
    simp [matrix_sum_iff_lem_4, Finset.smul_sum]

variable (b) in
open Classical in
private def tau_2 : WittSubspaceNs1048.CombinatoricsGraphNs4 (convexMeasureDef_112 j) →₀ Matrix (MatrixLinearNs2108 p j b) (MatrixLinearNs2108 p j b) M.toCoreArithmeticNs170.matrixLinearDef_1282 :=
  Finsupp.onFinset (Finset.univ.biUnion fun I : MatrixLinearNs2108 p j b => (suppSumDef w I.1).support)
    (fun J => Matrix.of fun I' I => suppSumDef w I.1 J I'.1) fun J h => by
      by_contra matrix_eq_zero_lem_168
      refine h (Matrix.ext fun I' I => ?_)
      have : suppSumDef w I.1 J = 0 := by
        by_contra coeff_ne_zero_of_val_lem
        exact matrix_eq_zero_lem_168 (Finset.mem_biUnion.2 ⟨I, Finset.mem_univ I, Finsupp.mem_support_iff.2 coeff_ne_zero_of_val_lem⟩)
      rw [Matrix.of_apply, this]
      rfl
private theorem matrix_linear_eq_lem_1162 (J : WittSubspaceNs1048.CombinatoricsGraphNs4 (convexMeasureDef_112 j)) (I' I : MatrixLinearNs2108 p j b) : tau_2 w b J I' I =
    suppSumDef w I.1 J I'.1 := rfl

private def coeff_abs_eq_zero_lem (ε : WittSubspaceNs1048.ArtinGaloisNs1088 p B (CoreArithmeticNs2718 p)) : Module.End (CoreArithmeticNs2718 p) (MatrixLinearNs2108 p j b → M.toCoreArithmeticNs170.W) :=
    matrixSumMatrixDef_36 (polynomial_rings_eq_lem_1228 ε (tau_2 w b))

private theorem mvpoly_poly_eq_lem_890 (ε : WittSubspaceNs1048.ArtinGaloisNs1088 p B (CoreArithmeticNs2718 p)) (x : MatrixLinearNs2108 p j b → M.toCoreArithmeticNs170.W) : coeff_abs_eq_zero_lem w ε x =
    (tau_2 w b).sum fun J t => WittSubspaceNs1048.ev (CoreArithmeticNs2718 p) (convexMeasureDef_112 j) ε (MvPolynomial.monomial J 1) •
        matrixSumMatrixDef_36 t x := by
  change MatrixLinearNs98 x (polynomial_rings_eq_lem_1228 ε (tau_2 w b)) = _
  rw [prime_eq_lem_82, map_finsuppSum]
  simp only [map_smul]
  rfl

private def matrixLinearDef_452 (v : M.toCoreArithmeticNs170.W) : M.toCoreArithmeticNs170.matrixLinearDef_1282 →ₗ[CoreArithmeticNs2718 p] M.toCoreArithmeticNs170.W :=
  LinearMap.applyₗ v ∘ₗ M.toCoreArithmeticNs170.matrixLinearDef_1282.val.toLinearMap

private def coreArithmeticDef_8 (ε : WittSubspaceNs1048.ArtinGaloisNs1088 p B (CoreArithmeticNs2718 p)) (y : MatrixLinearNs2108 p j b → M.toCoreArithmeticNs170.W) :
    WittSubspaceNs1048.CombinatoricsGraphNs4 (convexMeasureDef_112 j) →₀ M.toCoreArithmeticNs170.W :=
  ∑ I, Finsupp.mapRange (matrixLinearDef_452 (y I)) (map_zero _) (polynomial_rings_eq_lem_1228 ε (suppSumDef w I.1))

private theorem sum_eq_lem_1064 (ε : WittSubspaceNs1048.ArtinGaloisNs1088 p B (CoreArithmeticNs2718 p)) (y : MatrixLinearNs2108 p j b → M.toCoreArithmeticNs170.W) (I' :
    WittSubspaceNs1048.CombinatoricsGraphNs4 (convexMeasureDef_112 j)) :
    coreArithmeticDef_8 w ε y I' = ∑ I, (polynomial_rings_eq_lem_1228 ε (suppSumDef w I.1) I').1 (y I) := by
  simp only [coreArithmeticDef_8, Finsupp.coe_finsetSum, Finset.sum_apply, Finsupp.mapRange_apply]
  rfl

private theorem matrix_linear_eq_lem_3272 (ξ ε : WittSubspaceNs1048.ArtinGaloisNs1088 p B (CoreArithmeticNs2718 p)) (y : MatrixLinearNs2108 p j b → M.toCoreArithmeticNs170.W) :
    polynomial_rings_eq_lem_1228 ξ (coreArithmeticDef_8 w ε y) = ((w.U ξ)⁻¹ * w.U (ξ + ε)).1.1 (IsMvpolyPolySumEqZeroPred (ξ + ε) y) := by
  simp only [coreArithmeticDef_8, IsMvpolyPolySumEqZeroPred, map_sum, ← witt_subspace_eq_lem_1114, polynomial_rings_eq_lem_5780, map_smul]
  rfl

private theorem matrix_linear_eq_lem_7728 (ε : WittSubspaceNs1048.ArtinGaloisNs1088 p B (CoreArithmeticNs2718 p)) (y : MatrixLinearNs2108 p j b → M.toCoreArithmeticNs170.W)
    (I' : MatrixLinearNs2108 p j b) : coeff_abs_eq_zero_lem w ε y I' = coreArithmeticDef_8 w ε y I'.1 := by
  have e : ∀ I, polynomial_rings_eq_lem_1228 ε (tau_2 w b) I' I = polynomial_rings_eq_lem_1228 ε (suppSumDef w I.1) I'.1 := fun I => by
    change Matrix.entryLinearMap (CoreArithmeticNs2718 p) _ I' I (polynomial_rings_eq_lem_1228 ε (tau_2 w b)) =
      Finsupp.lapply (R := CoreArithmeticNs2718 p) I'.1 (polynomial_rings_eq_lem_1228 ε (suppSumDef w I.1))
    rw [witt_subspace_eq_lem_1114, witt_subspace_eq_lem_1114]
    congr 1
    ext
    simp [matrix_linear_eq_lem_1162]
  simp only [coeff_abs_eq_zero_lem, matrix_sum_iff_lem_4, e, sum_eq_lem_1064]

private theorem matrix_linear_eq_lem_2532 {ε : WittSubspaceNs1048.ArtinGaloisNs1088 p B (CoreArithmeticNs2718 p)} {y z : MatrixLinearNs2108 p j b → M.toCoreArithmeticNs170.W}
    (h : ∀ ξ, IsMvpolyPolySumEqZeroPred ξ z = ((w.U ξ)⁻¹ * w.U (ξ + ε)).1.1 (IsMvpolyPolySumEqZeroPred (ξ + ε) y)) : coeff_abs_eq_zero_lem w ε y = z := by
  have e : coreArithmeticDef_8 w ε y = ext z := witt_subspace_eq_lem_2560 (p := p) fun ξ => by rw [matrix_linear_eq_lem_3272, matrix_linear_eq_lem_1272, h]
  funext I'
  rw [matrix_linear_eq_lem_7728, e, matrix_linear_eq_zero_lem_1464]

private theorem matrix_linear_eq_lem_7052 (y : MatrixLinearNs2108 p j b → M.toCoreArithmeticNs170.W) : matrixSumMatrixDef_36 (tau_2 w b 0) y = y := by
  have := matrix_linear_eq_lem_2532 w (ε := 0) (y := y) (z := y) fun ξ => by simp
  rwa [coeff_abs_eq_zero_lem, witt_subspace_eq_lem_790] at this

private theorem matrix_linear_eq_lem_7926 (ξ : WittSubspaceNs1048.ArtinGaloisNs1088 p B (CoreArithmeticNs2718 p)) (x y : MatrixLinearNs2108 p j b → M.toCoreArithmeticNs170.W) : IsMvpolyPolySumEqZeroPred ξ (x
    + y) = IsMvpolyPolySumEqZeroPred ξ x + IsMvpolyPolySumEqZeroPred ξ y := by
  simp [IsMvpolyPolySumEqZeroPred, smul_add, Finset.sum_add_distrib]
private theorem matrix_linear_eq_lem_11488 (ξ : WittSubspaceNs1048.ArtinGaloisNs1088 p B (CoreArithmeticNs2718 p)) (r : CoreArithmeticNs2718 p) (x : MatrixLinearNs2108 p j b → M.toCoreArithmeticNs170.W) :
    IsMvpolyPolySumEqZeroPred ξ (r • x) = r • IsMvpolyPolySumEqZeroPred ξ x := by
  rw [IsMvpolyPolySumEqZeroPred, IsMvpolyPolySumEqZeroPred, Finset.smul_sum]
  exact Finset.sum_congr rfl fun I _ => smul_comm _ _ _

variable (b) in
private def submoduleDef_50 : Submodule (CoreArithmeticNs2718 p) (MatrixLinearNs2108 p j b → M.toCoreArithmeticNs170.W) where
  carrier := {y | ∀ ξ ε, IsMvpolyPolySumEqZeroPred ξ (coeff_abs_eq_zero_lem w ε y) = ((w.U ξ)⁻¹ * w.U (ξ + ε)).1.1 (IsMvpolyPolySumEqZeroPred (ξ + ε) y)}
  add_mem' hx hy ξ ε := by rw [map_add, matrix_linear_eq_lem_7926, matrix_linear_eq_lem_7926, map_add, hx, hy]
  zero_mem' ξ ε := by simp [IsMvpolyPolySumEqZeroPred]
  smul_mem' r x hx ξ ε := by rw [map_smul, matrix_linear_eq_lem_11488, matrix_linear_eq_lem_11488, map_smul, hx]

private theorem matrix_linear_eq_lem_3660 {y : MatrixLinearNs2108 p j b → M.toCoreArithmeticNs170.W} (hy : y ∈ submoduleDef_50 w b)
    (ξ ε ε' : WittSubspaceNs1048.ArtinGaloisNs1088 p B (CoreArithmeticNs2718 p)) :
    IsMvpolyPolySumEqZeroPred ξ (coeff_abs_eq_zero_lem w (ε' + ε) y) = ((w.U ξ)⁻¹ * w.U (ξ + ε')).1.1 (IsMvpolyPolySumEqZeroPred (ξ + ε') (coeff_abs_eq_zero_lem w ε y)) := by
  rw [hy ξ, hy (ξ + ε'), ← Module.End.mul_apply, ← MulMemClass.coe_mul, ← Units.val_mul,
    mul_assoc, mul_inv_cancel_left, add_assoc]

private theorem matrix_linear_eq_lem_13286 {y : MatrixLinearNs2108 p j b → M.toCoreArithmeticNs170.W} (hy : y ∈ submoduleDef_50 w b)
    (ε ε' : WittSubspaceNs1048.ArtinGaloisNs1088 p B (CoreArithmeticNs2718 p)) :
    coeff_abs_eq_zero_lem w ε' (coeff_abs_eq_zero_lem w ε y) = coeff_abs_eq_zero_lem w (ε' + ε) y :=
  matrix_linear_eq_lem_2532 w fun ξ => matrix_linear_eq_lem_3660 w hy ξ ε ε'

private theorem matrix_linear_mem_of_submodule_lem_110 {N : Submodule (CoreArithmeticNs2718 p) (MatrixLinearNs2108 p j b → M.toCoreArithmeticNs170.W)} {y : MatrixLinearNs2108 p j b → M.toCoreArithmeticNs170.W}
    (h : ∀ ε, coeff_abs_eq_zero_lem w ε y ∈ N) (J : WittSubspaceNs1048.CombinatoricsGraphNs4 (convexMeasureDef_112 j)) : matrixSumMatrixDef_36 (tau_2 w b J) y ∈ N :=
  witt_subspace_mem_of_submodule_lem (p := p) (MatrixLinearNs98 y) h J

private theorem matrix_linear_mem_lem_118 {s : B → ℕ} (hb : ∀ β, s β + c * p ^ j β ≤ b β) {y : MatrixLinearNs2108 p j b → M.toCoreArithmeticNs170.W}
    (hy : ∀ I, ¬ (∀ β, WittSubspaceNs1048.absDef_436 p I.1 β ≤ s β) → y I = 0) : y ∈ submoduleDef_50 w b := fun ξ ε => by
  have e : ext (coeff_abs_eq_zero_lem w ε y) = coreArithmeticDef_8 w ε y := Finsupp.ext fun I' => by
    by_cases hI' : ∀ β, WittSubspaceNs1048.absDef_436 p I' β ≤ b β
    · exact (matrix_linear_eq_zero_lem_1464 _ ⟨I', hI'⟩).trans (matrix_linear_eq_lem_7728 w ε y ⟨I', hI'⟩)
    rw [matrix_linear_eq_zero_lem_608 _ hI', sum_eq_lem_1064]
    refine (Finset.sum_eq_zero fun I _ => ?_).symm
    by_cases hs : ∀ β, WittSubspaceNs1048.absDef_436 p I.1 β ≤ s β
    · obtain ⟨β, hβ⟩ := not_forall.1 hI'
      have h0 := witt_subspace_mem_of_submodule_lem_12 (N := ⊥) (Finsupp.lapply (R := CoreArithmeticNs2718 p) I') (x := suppSumDef w I.1) (fun J => by
        rw [Finsupp.lapply_apply, polynomial_rings_eq_zero_lem_378 w (β := β) (by have := hs β; have := hb β; omega)];
            exact zero_mem _) ε
      rw [← Finsupp.lapply_apply (R := CoreArithmeticNs2718 p), (Submodule.mem_bot _).1 h0]
      rfl
    rw [hy I hs, map_zero]
  rw [← matrix_linear_eq_lem_1272, e, matrix_linear_eq_lem_3272]

open Classical in
private theorem abs_eq_lem_1232 (J : WittSubspaceNs1048.CombinatoricsGraphNs4 (convexMeasureDef_112 j)) (d : B → ℕ) (x : MatrixLinearNs2108 p j b → M.toCoreArithmeticNs170.W) :
    matrixSumMatrixDef_36 (w.matrix_linear_le_lem_12 b d) (matrixSumMatrixDef_36 (tau_2 w b J) x) = matrixSumMatrixDef_36 (tau_2 w b J) fun I =>
      (w.G.card_abs_prod_le_lem {h | ∀ β, h β * p ^ j β + WittSubspaceNs1048.absDef_436 p J β + b β =
        d β + WittSubspaceNs1048.absDef_436 p I.1 β}).1 (x I) := by
  funext I'
  rw [CoreArithmeticNs106.matrix_linear_le_lem_12, matrix_eq_lem_2864]
  simp only [matrix_sum_iff_lem_4, map_sum, matrix_linear_eq_lem_1162]
  refine Finset.sum_congr rfl fun I _ => (LinearMap.congr_fun (congrArg Subtype.val
    (polynomial_rings_eq_lem_2798 w.G fun h' h coeff_ne_zero_of_val_lem => forall_congr' fun β => ?_)) (x I)).symm
  have := polynomial_rings_eq_lem_848 w coeff_ne_zero_of_val_lem β
  omega

open Classical in
private def small (M : ConvexMeasureNs826.{0} (CoreArithmeticNs2718 p)) (s b : B → ℕ) : M.Sub (MatrixLinearNs2108 p j b) :=
  Sub.matrixMatrixDef_174 (Matrix.diagonal fun I : MatrixLinearNs2108 p j b =>
    if ∀ β, WittSubspaceNs1048.absDef_436 p I.1 β ≤ s β then 1 else 0) ⊤

private theorem matrix_linear_iff_lem_1046 {s : B → ℕ} {x : MatrixLinearNs2108 p j b → M.toCoreArithmeticNs170.W} :
    x ∈ (small M s b).1 ↔ ∀ I, ¬ (∀ β, WittSubspaceNs1048.absDef_436 p I.1 β ≤ s β) → x I = 0 := by
  refine ⟨?_, fun h => ⟨x, trivial, funext fun I => ?_⟩⟩
  · rintro ⟨z, -, rfl⟩ I hI
    rw [matrix_eq_lem_2864, if_neg hI]
    rfl
  rw [matrix_eq_lem_2864]
  split_ifs with hI
  · rfl
  exact (h I hI).symm

variable (b) in
private def zmodZmodDef_10 (s : B → ℕ) : M.Sub (MatrixLinearNs2108 p j b) :=
  (tau_2 w b).support.sup fun J => (small M s b).matrixMatrixDef_174 (tau_2 w b J)

private theorem matrix_linear_mem_lem_1836 {s : B → ℕ} {x : MatrixLinearNs2108 p j b → M.toCoreArithmeticNs170.W} (hx : x ∈ (small M s b).1)
    (J : WittSubspaceNs1048.CombinatoricsGraphNs4 (convexMeasureDef_112 j)) : matrixSumMatrixDef_36 (tau_2 w b J) x ∈ (zmodZmodDef_10 w b s).1 := by
  by_cases matrix_eq_zero_lem_168 : J ∈ (tau_2 w b).support
  · exact Finset.le_sup (f := fun J => (small M s b).matrixMatrixDef_174 (tau_2 w b J)) matrix_eq_zero_lem_168 ⟨x, hx, rfl⟩
  rw [Finsupp.notMem_support_iff.1 matrix_eq_zero_lem_168]
  convert (zmodZmodDef_10 w b s).1.zero_mem
  funext I
  simp [matrix_sum_iff_lem_4]

private theorem matrix_linear_le_of_submodule_lem_58 {s : B → ℕ} {N : Submodule (CoreArithmeticNs2718 p) (MatrixLinearNs2108 p j b → M.toCoreArithmeticNs170.W)}
    (h : ∀ x ∈ (small M s b).1, ∀ J, matrixSumMatrixDef_36 (tau_2 w b J) x ∈ N) : (zmodZmodDef_10 w b s).1 ≤ N :=
  Finset.sup_induction (p := fun A : M.Sub _ => A.1 ≤ N) bot_le (fun _ h₁ _ h₂ => sup_le h₁ h₂)
    fun J _ => by rintro _ ⟨x, hx, rfl⟩; exact h x hx J
end Proof

theorem convex_measure_eq_lem_6604 (w : CoreArithmeticNs106 M j c) (s : B → ℕ) : Nonempty (ArtinGaloisNs4 w s) := by
  have hf : ∀ {x}, x ∈ (small M s fun β => s β + c * p ^ j β).1 → x ∈ submoduleDef_50 w _ :=
    fun hx => matrix_linear_mem_lem_118 w (fun _ => le_rfl) (matrix_linear_iff_lem_1046.1 hx)
  have h_eq_hyp_5914 : (zmodZmodDef_10 w _ s).1 ≤ submoduleDef_50 w _ :=
    matrix_linear_le_of_submodule_lem_58 w fun x hx => matrix_linear_mem_of_submodule_lem_110 w fun ε ξ ε' => by rw [matrix_linear_eq_lem_13286 w (hf hx), matrix_linear_eq_lem_3660 w (hf hx)]
  refine ⟨⟨zmodZmodDef_10 w _ s, tau_2 w _, fun x hx => ?_, fun J => ?_, fun x _ => matrix_linear_eq_lem_7052 w x,
    fun x hx ξ ε => ?_, fun d => ?_, fun x _ J d => ?_⟩⟩
  · have := matrix_linear_mem_lem_1836 w (matrix_linear_iff_lem_1046.2 hx) 0
    rwa [matrix_linear_eq_lem_7052] at this
  · refine Submodule.map_le_iff_le_comap.2 (matrix_linear_le_of_submodule_lem_58 w fun x hx J' => matrix_linear_mem_of_submodule_lem_110 w (fun ε => ?_) J')
    refine Submodule.mem_comap.2 (matrix_linear_mem_of_submodule_lem_110 w (fun ε' => ?_) J)
    rw [matrix_linear_eq_lem_13286 w (hf hx)]
    exact WittSubspaceNs714.witt_subspace_mem_of_submodule_lem_12 (MatrixLinearNs98 x) (matrix_linear_mem_lem_1836 w hx) _
  · rw [← mvpoly_poly_eq_lem_890]
    exact h_eq_hyp_5914 hx ξ ε
  · refine Submodule.map_le_iff_le_comap.2 (matrix_linear_le_of_submodule_lem_58 w fun x hx J => ?_)
    rw [Submodule.mem_comap, abs_eq_lem_1232]
    exact matrix_linear_mem_lem_1836 w (matrix_linear_iff_lem_1046.2 fun I hI => by rw [matrix_linear_iff_lem_1046.1 hx I hI, map_zero]) J
  rw [abs_eq_lem_1232]
  refine congrArg (matrixSumMatrixDef_36 (tau_2 w _ J)) (funext fun I => ?_)
  rw [CoreArithmeticNs106.matrix_linear_le_lem_12, matrix_eq_lem_2864]
  refine congrArg (fun S => (w.G.card_abs_prod_le_lem S).1 (x I)) (Set.ext fun h => ?_)
  simp only [Set.mem_setOf_eq, Pi.add_apply]
  exact forall_congr' fun β => by omega

end PlacedTensorLiouville.MatrixLinearNs1650.ConvexMeasureNs1770
