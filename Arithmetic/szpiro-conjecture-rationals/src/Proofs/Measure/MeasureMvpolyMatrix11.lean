module

public import Proofs.Measure.MeasurableMeasureFilter5
import Proofs.MvPolynomial.MvpolyLinearMapPrimeEq

@[expose] public section

open Filter Topology MeasureTheory ProbabilityTheory
open scoped NNReal BigOperators
noncomputable section
namespace aux_sym_4249.AuxNs4096.AuxNs5507
open aux_sym_3844 AuxStruct26

variable {B : Type} [Fintype B] [DecidableEq B] {p : ℕ} [Fact p.Prime] {j : B → ℕ} {M : aux_sym_3844.{0} (aux_sym_7328 p)} {c : ℕ}

def aux_sym_8115 (p : ℕ) (j s : B → ℕ) : Type := {I : aux_sym_9450.aux_sym_87 (auxDef_1572 j) // ∀ β, aux_sym_9450.aux_sym_8248 p I β ≤ s β}
instance (j s : B → ℕ) : Fintype (aux_sym_8115 p j s) := (aux_lem_15156 p (Fact.out : p.Prime).pos j s).fintype
def aux_sym_4186 {s : B → ℕ} (ξ : aux_sym_9450.aux_sym_3628 p B (aux_sym_7328 p)) (x : aux_sym_8115 p j s → M.toAuxStruct26.W) : M.toAuxStruct26.W :=
  ∑ I, aux_sym_9450.ev (aux_sym_7328 p) (auxDef_1572 j) ξ (MvPolynomial.monomial I.1 1) • x I
theorem aux_eq_zero_lem_1432 {V : Type} [AddCommGroup V] [Module (aux_sym_7328 p) V] (x : aux_sym_9450.aux_sym_87 (auxDef_1572 j) →₀ V)
    (h : ∀ ξ : aux_sym_9450.aux_sym_3628 p B (aux_sym_7328 p), (x.sum fun I v => aux_sym_9450.ev (aux_sym_7328 p) (auxDef_1572 j) ξ (MvPolynomial.monomial I 1) • v) = 0) :
    x = 0 := AuxNs4229.aux_eq_lem_11892 (p := p) fun ξ => (h ξ).trans (map_zero _).symm
theorem mvpoly_submodule_mem_lem_2 {V : Type} [AddCommGroup V] [Module (aux_sym_7328 p) V] (x : aux_sym_9450.aux_sym_87 (auxDef_1572 j) →₀ V) (J : aux_sym_9450.aux_sym_87 (auxDef_1572 j)) :
    x J ∈ Submodule.span (aux_sym_7328 p) (Set.range fun ξ : aux_sym_9450.aux_sym_3628 p B (aux_sym_7328 p) =>
      x.sum fun I v => aux_sym_9450.ev (aux_sym_7328 p) (auxDef_1572 j) ξ (MvPolynomial.monomial I 1) • v) :=
  AuxNs4229.aux_lem_381 (p := p) LinearMap.id (fun ξ => Submodule.subset_span (Set.mem_range_self ξ)) J
private def ext {s : B → ℕ} (x : aux_sym_8115 p j s → M.toAuxStruct26.W) : aux_sym_9450.aux_sym_87 (auxDef_1572 j) →₀ M.toAuxStruct26.W := ∑ I, Finsupp.single I.1 (x I)
private theorem aux_eq_lem_1576 {s : B → ℕ} (ξ : aux_sym_9450.aux_sym_3628 p B (aux_sym_7328 p)) (x : aux_sym_8115 p j s → M.toAuxStruct26.W) : AuxNs4229.aux_sym_2124 ξ (ext x) = aux_sym_4186 ξ x := by
  simp only [ext, aux_sym_4186, map_sum, AuxNs4229.finsupp_eq_lem_27]
private theorem aux_eq_lem_14349 {s : B → ℕ} (x : aux_sym_8115 p j s → M.toAuxStruct26.W) (I : aux_sym_8115 p j s) : ext x I.1 = x I := by
  rw [ext, Finsupp.finsetSum_apply, Finset.sum_eq_single I, Finsupp.single_eq_same]
  · exact fun I' _ hI' => Finsupp.single_eq_of_ne fun e => hI' (Subtype.ext e.symm)
  · exact fun h => absurd (Finset.mem_univ I) h
private theorem aux_eq_zero_lem_798 {s : B → ℕ} (x : aux_sym_8115 p j s → M.toAuxStruct26.W) {I : aux_sym_9450.aux_sym_87 (auxDef_1572 j)}
    (hI : ¬ ∀ β, aux_sym_9450.aux_sym_8248 p I β ≤ s β) : ext x I = 0 := by
  rw [ext, Finsupp.finsetSum_apply]
  exact Finset.sum_eq_zero fun I' _ => Finsupp.single_eq_of_ne fun e => hI (e ▸ I'.2)
theorem aux_eq_zero_lem_1256 {s : B → ℕ} {x : aux_sym_8115 p j s → M.toAuxStruct26.W} (h : ∀ ξ : aux_sym_9450.aux_sym_3628 p B (aux_sym_7328 p), aux_sym_4186 ξ x = 0) : x = 0 := by
  have h0 : ext x = 0 := aux_eq_zero_lem_1432 _ fun ξ => (aux_eq_lem_1576 ξ x).trans (h ξ)
  funext I
  rw [← aux_eq_lem_14349 x I, h0]
  rfl
open Classical in
def AuxNs218.aux_sym_92 (w : AuxNs218 M j c) (s d : B → ℕ) : Matrix (aux_sym_8115 p j s) (aux_sym_8115 p j s) M.toAuxStruct26.subalgebraDef_25 :=
  Matrix.diagonal fun I => w.G.aux_sym_297 {h | ∀ β, h β * p ^ j β + s β = d β + aux_sym_9450.aux_sym_8248 p I.1 β}

structure AuxNs39 (w : AuxNs218 M j c) (s : B → ℕ) where
  𝕄 : M.Sub (aux_sym_8115 p j fun β => s β + c * p ^ j β)
  τ : aux_sym_9450.aux_sym_87 (auxDef_1572 j) →₀ Matrix (aux_sym_8115 p j fun β => s β + c * p ^ j β) (aux_sym_8115 p j fun β => s β + c * p ^ j β) M.toAuxStruct26.subalgebraDef_25
  base : ∀ x, (∀ I, ¬ (∀ β, aux_sym_9450.aux_sym_8248 p I.1 β ≤ s β) → x I = 0) → x ∈ 𝕄.1
  aux_sym_472 : ∀ J, 𝕄.matrixDef_198 (τ J) ≤ 𝕄
  zero : ∀ x ∈ 𝕄.1, matrixLinearMapSumDef_5 (τ 0) x = x
  val : ∀ x ∈ 𝕄.1, ∀ ξ ε : aux_sym_9450.aux_sym_3628 p B (aux_sym_7328 p),
    aux_sym_4186 ξ (τ.sum fun J t => aux_sym_9450.ev (aux_sym_7328 p) (auxDef_1572 j) ε (MvPolynomial.monomial J 1) • matrixLinearMapSumDef_5 t x) =
      ((w.U ξ)⁻¹ * w.U (ξ + ε)).1.1 (aux_sym_4186 (ξ + ε) x)
  aux_sym_6678 : ∀ d, 𝕄.matrixDef_198 (w.aux_sym_92 _ d) ≤ 𝕄
  hom : ∀ x ∈ 𝕄.1, ∀ J d, matrixLinearMapSumDef_5 (τ J) (matrixLinearMapSumDef_5 (w.aux_sym_92 _ d) x) = matrixLinearMapSumDef_5 (w.aux_sym_92 _ (d + aux_sym_9450.aux_sym_8248 p J)) (matrixLinearMapSumDef_5 (τ J) x)

section Proof
open AuxNs4229
variable (w : AuxNs218 M j c) {b : B → ℕ}

private theorem matrix_eq_lem_328 {_ : DecidableEq (aux_sym_8115 p j b)} (f : aux_sym_8115 p j b → M.toAuxStruct26.subalgebraDef_25) (x : aux_sym_8115 p j b → M.toAuxStruct26.W)
    (I : aux_sym_8115 p j b) : matrixLinearMapSumDef_5 (Matrix.diagonal f) x I = (f I).1 (x I) := by
  rw [sum_eq_of_matrix_lem_36, Finset.sum_eq_single I (fun I' _ h => by simp [Matrix.diagonal_apply_ne' _ h]) (by simp),
    Matrix.diagonal_apply_eq]
private theorem aux_eq_lem_4773 (d : B → ℕ) (x : aux_sym_8115 p j b → M.toAuxStruct26.W) (I : aux_sym_8115 p j b) : matrixLinearMapSumDef_5 (w.aux_sym_92 b d) x I =
    (w.G.aux_sym_297 {h | ∀ β, h β * p ^ j β + b β = d β + aux_sym_9450.aux_sym_8248 p I.1 β}).1 (x I) := by
  rw [AuxNs218.aux_sym_92, matrix_eq_lem_328]

private def AuxNs283 (x : aux_sym_8115 p j b → M.toAuxStruct26.W) :
    Matrix (aux_sym_8115 p j b) (aux_sym_8115 p j b) M.toAuxStruct26.subalgebraDef_25 →ₗ[aux_sym_7328 p] (aux_sym_8115 p j b → M.toAuxStruct26.W) where
  toFun t := matrixLinearMapSumDef_5 t x
  map_add' t t' := by
    funext I
    simp [sum_eq_of_matrix_lem_36, Finset.sum_add_distrib]
  map_smul' r t := by
    funext I
    simp [sum_eq_of_matrix_lem_36, Finset.smul_sum]

variable (b) in
open Classical in
private def aux_sym_358 : aux_sym_9450.aux_sym_87 (auxDef_1572 j) →₀ Matrix (aux_sym_8115 p j b) (aux_sym_8115 p j b) M.toAuxStruct26.subalgebraDef_25 :=
  Finsupp.onFinset (Finset.univ.biUnion fun I : aux_sym_8115 p j b => (aux_sym_139 w I.1).support)
    (fun J => Matrix.of fun I' I => aux_sym_139 w I.1 J I'.1) fun J h => by
      by_contra aux_sym_5952
      refine h (Matrix.ext fun I' I => ?_)
      have : aux_sym_139 w I.1 J = 0 := by
        by_contra aux_sym_8036
        exact aux_sym_5952 (Finset.mem_biUnion.2 ⟨I, Finset.mem_univ I, Finsupp.mem_support_iff.2 aux_sym_8036⟩)
      rw [Matrix.of_apply, this]
      rfl
private theorem aux_lem_2799 (J : aux_sym_9450.aux_sym_87 (auxDef_1572 j)) (I' I : aux_sym_8115 p j b) : aux_sym_358 w b J I' I = aux_sym_139 w I.1 J I'.1 := rfl

private def aux_decl_268 (ε : aux_sym_9450.aux_sym_3628 p B (aux_sym_7328 p)) : Module.End (aux_sym_7328 p) (aux_sym_8115 p j b → M.toAuxStruct26.W) := matrixLinearMapSumDef_5 (aux_sym_2124 ε (aux_sym_358 w b))

private theorem mvpoly_sum_lem_7 (ε : aux_sym_9450.aux_sym_3628 p B (aux_sym_7328 p)) (x : aux_sym_8115 p j b → M.toAuxStruct26.W) : aux_decl_268 w ε x =
    (aux_sym_358 w b).sum fun J t => aux_sym_9450.ev (aux_sym_7328 p) (auxDef_1572 j) ε (MvPolynomial.monomial J 1) • matrixLinearMapSumDef_5 t x := by
  change AuxNs283 x (aux_sym_2124 ε (aux_sym_358 w b)) = _
  rw [sum_eq_lem_248, map_finsuppSum]
  simp only [map_smul]
  rfl

private def linearMapDef_37 (v : M.toAuxStruct26.W) : M.toAuxStruct26.subalgebraDef_25 →ₗ[aux_sym_7328 p] M.toAuxStruct26.W :=
  LinearMap.applyₗ v ∘ₗ M.toAuxStruct26.subalgebraDef_25.val.toLinearMap

private def aux_sym_21 (ε : aux_sym_9450.aux_sym_3628 p B (aux_sym_7328 p)) (y : aux_sym_8115 p j b → M.toAuxStruct26.W) : aux_sym_9450.aux_sym_87 (auxDef_1572 j) →₀ M.toAuxStruct26.W :=
  ∑ I, Finsupp.mapRange (linearMapDef_37 (y I)) (map_zero _) (aux_sym_2124 ε (aux_sym_139 w I.1))

private theorem sum_eq_lem_367 (ε : aux_sym_9450.aux_sym_3628 p B (aux_sym_7328 p)) (y : aux_sym_8115 p j b → M.toAuxStruct26.W) (I' : aux_sym_9450.aux_sym_87 (auxDef_1572 j)) :
    aux_sym_21 w ε y I' = ∑ I, (aux_sym_2124 ε (aux_sym_139 w I.1) I').1 (y I) := by
  rw [aux_sym_21, Finsupp.finsetSum_apply]
  rfl

private theorem aux_eq_lem_3975 (ξ ε : aux_sym_9450.aux_sym_3628 p B (aux_sym_7328 p)) (y : aux_sym_8115 p j b → M.toAuxStruct26.W) :
    aux_sym_2124 ξ (aux_sym_21 w ε y) = ((w.U ξ)⁻¹ * w.U (ξ + ε)).1.1 (aux_sym_4186 (ξ + ε) y) := by
  simp only [aux_sym_21, aux_sym_4186, map_sum, ← finsupp_eq_of_linear_map_lem, aux_eq_lem_12825, map_smul]
  rfl

private theorem aux_eq_lem_9044 (ε : aux_sym_9450.aux_sym_3628 p B (aux_sym_7328 p)) (y : aux_sym_8115 p j b → M.toAuxStruct26.W) (I' : aux_sym_8115 p j b) :
    aux_decl_268 w ε y I' = aux_sym_21 w ε y I'.1 := by
  rw [sum_eq_lem_367, aux_decl_268, sum_eq_of_matrix_lem_36]
  refine Finset.sum_congr rfl fun I _ => ?_
  have e : Matrix.entryLinearMap (aux_sym_7328 p) M.toAuxStruct26.subalgebraDef_25 I' I (aux_sym_2124 ε (aux_sym_358 w b)) =
      Finsupp.lapply (R := aux_sym_7328 p) I'.1 (aux_sym_2124 ε (aux_sym_139 w I.1)) := by
    rw [finsupp_eq_of_linear_map_lem, finsupp_eq_of_linear_map_lem]
    exact congrArg (aux_sym_2124 ε) (Finsupp.ext fun J => aux_lem_2799 w J I' I)
  exact congrArg (fun a : M.toAuxStruct26.subalgebraDef_25 => a.1 (y I)) e

private theorem aux_eq_lem_3170 {ε : aux_sym_9450.aux_sym_3628 p B (aux_sym_7328 p)} {y z : aux_sym_8115 p j b → M.toAuxStruct26.W}
    (h : ∀ ξ, aux_sym_4186 ξ z = ((w.U ξ)⁻¹ * w.U (ξ + ε)).1.1 (aux_sym_4186 (ξ + ε) y)) : aux_decl_268 w ε y = z := by
  have e : aux_sym_21 w ε y = ext z := aux_eq_lem_11892 (p := p) fun ξ => by rw [aux_eq_lem_3975, aux_eq_lem_1576, h]
  funext I'
  rw [aux_eq_lem_9044, e, aux_eq_lem_14349]

private theorem aux_eq_lem_11215 (y : aux_sym_8115 p j b → M.toAuxStruct26.W) : aux_decl_268 w 0 y = y :=
  aux_eq_lem_3170 w fun ξ => by rw [add_zero, inv_mul_cancel]; rfl

private theorem aux_eq_lem_8205 (y : aux_sym_8115 p j b → M.toAuxStruct26.W) : matrixLinearMapSumDef_5 (aux_sym_358 w b 0) y = y := by
  rw [← aux_eq_lem_3834 (p := p) (K := aux_sym_7328 p) (aux_sym_358 w b)]
  exact aux_eq_lem_11215 w y

private theorem aux_eq_lem_9266 (ξ : aux_sym_9450.aux_sym_3628 p B (aux_sym_7328 p)) (x y : aux_sym_8115 p j b → M.toAuxStruct26.W) : aux_sym_4186 ξ (x + y) = aux_sym_4186 ξ x + aux_sym_4186 ξ y := by
  simp only [aux_sym_4186, Pi.add_apply, smul_add, Finset.sum_add_distrib]
private theorem aux_eq_lem_13569 (ξ : aux_sym_9450.aux_sym_3628 p B (aux_sym_7328 p)) (r : aux_sym_7328 p) (x : aux_sym_8115 p j b → M.toAuxStruct26.W) :
    aux_sym_4186 ξ (r • x) = r • aux_sym_4186 ξ x := by
  simp only [aux_sym_4186, Pi.smul_apply, Finset.smul_sum, smul_comm r]

variable (b) in
private def aux_sym_1480 : Submodule (aux_sym_7328 p) (aux_sym_8115 p j b → M.toAuxStruct26.W) where
  carrier := {y | ∀ ξ ε, aux_sym_4186 ξ (aux_decl_268 w ε y) = ((w.U ξ)⁻¹ * w.U (ξ + ε)).1.1 (aux_sym_4186 (ξ + ε) y)}
  add_mem' hx hy ξ ε := by rw [map_add, aux_eq_lem_9266, aux_eq_lem_9266, map_add, hx, hy]
  zero_mem' ξ ε := by simp [aux_sym_4186]
  smul_mem' r x hx ξ ε := by rw [map_smul, aux_eq_lem_13569, aux_eq_lem_13569, map_smul, hx]

private theorem aux_eq_lem_15724 {y : aux_sym_8115 p j b → M.toAuxStruct26.W} (hy : y ∈ aux_sym_1480 w b) (ε ε' : aux_sym_9450.aux_sym_3628 p B (aux_sym_7328 p)) :
    aux_decl_268 w ε' (aux_decl_268 w ε y) = aux_decl_268 w (ε' + ε) y := by
  refine aux_eq_lem_3170 w fun ξ => ?_
  rw [hy, hy, add_assoc, ← Module.End.mul_apply, ← MulMemClass.coe_mul, ← Units.val_mul, mul_assoc,
    mul_inv_cancel_left]

private theorem aux_mem_lem_719 {y : aux_sym_8115 p j b → M.toAuxStruct26.W} (hy : y ∈ aux_sym_1480 w b) (ε : aux_sym_9450.aux_sym_3628 p B (aux_sym_7328 p)) :
    aux_decl_268 w ε y ∈ aux_sym_1480 w b := fun ξ ε' => by
  rw [aux_eq_lem_15724 w hy, hy, hy, add_assoc, ← Module.End.mul_apply, ← MulMemClass.coe_mul, ← Units.val_mul, mul_assoc,
    mul_inv_cancel_left]

private theorem aux_lem_13387 {N : Submodule (aux_sym_7328 p) (aux_sym_8115 p j b → M.toAuxStruct26.W)} {y : aux_sym_8115 p j b → M.toAuxStruct26.W}
    (h : ∀ ε, aux_decl_268 w ε y ∈ N) (J : aux_sym_9450.aux_sym_87 (auxDef_1572 j)) : matrixLinearMapSumDef_5 (aux_sym_358 w b J) y ∈ N := aux_lem_381 (p := p) (AuxNs283 y) h J

private theorem mem_of_submodule_lem_91 {N : Submodule (aux_sym_7328 p) (aux_sym_8115 p j b → M.toAuxStruct26.W)} {y : aux_sym_8115 p j b → M.toAuxStruct26.W}
    (h : ∀ J, matrixLinearMapSumDef_5 (aux_sym_358 w b J) y ∈ N) (ε : aux_sym_9450.aux_sym_3628 p B (aux_sym_7328 p)) : aux_decl_268 w ε y ∈ N := mem_of_submodule_linear_map_lem_5 (AuxNs283 y) h ε

private theorem aux_mem_lem_118 {s : B → ℕ} (hb : ∀ β, s β + c * p ^ j β ≤ b β) {y : aux_sym_8115 p j b → M.toAuxStruct26.W}
    (hy : ∀ I, ¬ (∀ β, aux_sym_9450.aux_sym_8248 p I.1 β ≤ s β) → y I = 0) : y ∈ aux_sym_1480 w b := fun ξ ε => by
  rw [← aux_eq_lem_3975, ← aux_eq_lem_1576]
  congr 1
  ext I'
  by_cases hI' : ∀ β, aux_sym_9450.aux_sym_8248 p I' β ≤ b β
  · exact (aux_eq_lem_14349 _ ⟨I', hI'⟩).trans (aux_eq_lem_9044 w ε y ⟨I', hI'⟩)
  rw [aux_eq_zero_lem_798 _ hI', sum_eq_lem_367]
  refine (Finset.sum_eq_zero fun I _ => ?_).symm
  by_cases hI : ∀ β, aux_sym_9450.aux_sym_8248 p I.1 β ≤ s β
  · obtain ⟨β, hβ⟩ := not_forall.1 hI'
    have hlt : aux_sym_9450.aux_sym_8248 p I.1 β + c * p ^ j β < aux_sym_9450.aux_sym_8248 p I' β := by have := hI β; have := hb β; omega
    have h0 : aux_sym_2124 ε (aux_sym_139 w I.1) I' = 0 :=
      mem_of_submodule_linear_map_lem_5 (N := ⊥) (Finsupp.lapply (R := aux_sym_7328 p) I') (fun J => aux_eq_zero_lem_1617 w hlt J) ε
    rw [h0]
    rfl
  · rw [hy I hI, map_zero]

open Classical in
private theorem aux_eq_lem_13405 (J : aux_sym_9450.aux_sym_87 (auxDef_1572 j)) (d : B → ℕ) (x : aux_sym_8115 p j b → M.toAuxStruct26.W) :
    matrixLinearMapSumDef_5 (w.aux_sym_92 b d) (matrixLinearMapSumDef_5 (aux_sym_358 w b J) x) = matrixLinearMapSumDef_5 (aux_sym_358 w b J) fun I =>
      (w.G.aux_sym_297 {h | ∀ β, h β * p ^ j β + aux_sym_9450.aux_sym_8248 p J β + b β = d β + aux_sym_9450.aux_sym_8248 p I.1 β}).1 (x I) := by
  funext I'
  rw [aux_eq_lem_4773, sum_eq_of_matrix_lem_36, sum_eq_of_matrix_lem_36, map_sum]
  refine Finset.sum_congr rfl fun I _ => ?_
  rw [← Module.End.mul_apply, ← Module.End.mul_apply, ← MulMemClass.coe_mul, ← MulMemClass.coe_mul, aux_lem_2799]
  refine congrArg (fun a : M.toAuxStruct26.subalgebraDef_25 => a.1 (x I)) (aux_eq_lem_6258 w.G fun h' h aux_sym_8036 => forall_congr' fun β => ?_).symm
  have := aux_lem_4110 w aux_sym_8036 β
  omega

open Classical in
private def small (M : aux_sym_3844.{0} (aux_sym_7328 p)) (s b : B → ℕ) : M.Sub (aux_sym_8115 p j b) :=
  Sub.matrixDef_198 (Matrix.diagonal fun I : aux_sym_8115 p j b => if ∀ β, aux_sym_9450.aux_sym_8248 p I.1 β ≤ s β then 1 else 0) ⊤

private theorem aux_iff_lem_1701 {s : B → ℕ} {x : aux_sym_8115 p j b → M.toAuxStruct26.W} :
    x ∈ (small M s b).1 ↔ ∀ I, ¬ (∀ β, aux_sym_9450.aux_sym_8248 p I.1 β ≤ s β) → x I = 0 := by
  constructor
  · rintro ⟨y, -, rfl⟩ I hI
    rw [matrix_eq_lem_328, ite_eq_right hI]
    rfl
  · refine fun h => ⟨x, trivial, funext fun I => ?_⟩
    rw [matrix_eq_lem_328]
    split_ifs with hI
    · rfl
    · exact (h I hI).symm

variable (b) in
private def aux_decl_327 (s : B → ℕ) : M.Sub (aux_sym_8115 p j b) :=
  (aux_sym_358 w b).support.sup fun J => (small M s b).matrixDef_198 (aux_sym_358 w b J)

private theorem aux_mem_lem_1792 {s : B → ℕ} {x : aux_sym_8115 p j b → M.toAuxStruct26.W} (hx : x ∈ (small M s b).1)
    (J : aux_sym_9450.aux_sym_87 (auxDef_1572 j)) : matrixLinearMapSumDef_5 (aux_sym_358 w b J) x ∈ (aux_decl_327 w b s).1 := by
  by_cases aux_sym_5952 : J ∈ (aux_sym_358 w b).support
  · exact Finset.le_sup (f := fun J => (small M s b).matrixDef_198 (aux_sym_358 w b J)) aux_sym_5952 ⟨x, hx, rfl⟩
  · change AuxNs283 x (aux_sym_358 w b J) ∈ _
    rw [Finsupp.notMem_support_iff.1 aux_sym_5952, map_zero]
    exact zero_mem _

private theorem le_of_submodule_lem_46 {s : B → ℕ} {N : Submodule (aux_sym_7328 p) (aux_sym_8115 p j b → M.toAuxStruct26.W)}
    (h : ∀ x ∈ (small M s b).1, ∀ J, matrixLinearMapSumDef_5 (aux_sym_358 w b J) x ∈ N) : (aux_decl_327 w b s).1 ≤ N := by
  refine Finset.sup_induction (p := fun A : M.Sub (aux_sym_8115 p j b) => A.1 ≤ N) bot_le
    (fun _ hA _ hA' => sup_le hA hA') fun J _ => ?_
  rintro _ ⟨x, hx, rfl⟩
  exact h x hx J
end Proof

theorem aux_lem_28708 (w : AuxNs218 M j c) (s : B → ℕ) : Nonempty (AuxNs39 w s) := by
  have h_step_34073 : ∀ x ∈ (small M s fun β => s β + c * p ^ j β).1, x ∈ aux_sym_1480 w _ := fun x hx =>
    aux_mem_lem_118 w (fun _ => le_rfl) (aux_iff_lem_1701.1 hx)
  refine ⟨⟨aux_decl_327 w _ s, aux_sym_358 w _, fun x hx => ?_, fun J => ?_, fun x _ => aux_eq_lem_8205 w x, fun x hx ξ ε => ?_,
    fun d => ?_, fun x _ J d => ?_⟩⟩
  · rw [← aux_eq_lem_8205 w x]
    exact aux_mem_lem_1792 w (aux_iff_lem_1701.2 hx) 0
  · refine Submodule.map_le_iff_le_comap.2 (le_of_submodule_lem_46 w fun x hx => aux_lem_13387 w fun ε => ?_)
    refine aux_lem_13387 w (fun ε' => ?_) J
    rw [aux_eq_lem_15724 w (h_step_34073 x hx)]
    exact mem_of_submodule_lem_91 w (aux_mem_lem_1792 w hx) _
  · rw [← mvpoly_sum_lem_7]
    exact le_of_submodule_lem_46 w (fun x hx => aux_lem_13387 w (aux_mem_lem_719 w (h_step_34073 x hx))) hx ξ ε
  · refine Submodule.map_le_iff_le_comap.2 (le_of_submodule_lem_46 w fun x hx J => ?_)
    rw [Submodule.mem_comap, aux_eq_lem_13405]
    exact aux_mem_lem_1792 w (aux_iff_lem_1701.2 fun I hI => by rw [aux_iff_lem_1701.1 hx I hI, map_zero]) J
  · rw [aux_eq_lem_13405]
    congr 1
    funext I
    rw [aux_eq_lem_4773]
    congr 3
    ext h
    refine forall_congr' fun β => ?_
    rw [Pi.add_apply]
    omega

end aux_sym_4249.AuxNs4096.AuxNs5507
