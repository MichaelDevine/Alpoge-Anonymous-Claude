import Proofs.MvPolynomial.MvpolyMatrixCard
import Proofs.Computability.PrimeComputableFinset
import Proofs.Scheme.SchemeNumberFieldRingHom2
import Proofs.Matrix.MatrixComplexDerivEq9

namespace aux_sym_9917

open AuxNs1944 aux_sym_1701 AuxNs2092.K Matrix
variable {ι : Type} [Fintype ι] [DecidableEq ι] {n : ι → Type} [∀ i, Fintype (n i)]
  [∀ i, DecidableEq (n i)]

def aux_sym_3763 (i : ι) : aux_sym_9092 (Σ i, n i) →ₗ[ℚ] aux_sym_9092 (n i) :=
  (LinearMap.funLeft ℚ ℚ (Sigma.mk i)).prodMap (LinearMap.funLeft ℚ ℚ (Sigma.mk i))

def aux_sym_229 (a : ∀ i, aux_sym_9092 (n i)) : aux_sym_9092 (Σ i, n i) := (fun x => (a x.1).1 x.2, fun x => (a x.1).2 x.2)

def auxDef_10514 {R : Type} (x : (Σ i, n i) → R) (i : ι) : n i → R := fun t => x ⟨i, t⟩

def auxDef_4047 {R : Type} (a : ((Σ i, n i) → R) × ((Σ i, n i) → R)) (i : ι) : (n i → R) × (n i → R) :=
  (auxDef_10514 a.1 i, auxDef_10514 a.2 i)

omit [DecidableEq ι] [∀ i, DecidableEq (n i)] in
theorem sum_eq_lem_576 {R : Type} [CommRing R] (x y : (Σ i, n i) → R) :
    x ⬝ᵥ y = ∑ i, auxDef_10514 x i ⬝ᵥ auxDef_10514 y i := Fintype.sum_sigma _

omit [∀ i, DecidableEq (n i)] in
theorem eq_of_matrix_lem_376 {R : Type} [CommRing R] (A : ∀ i, Matrix (n i) (n i) R) (x : (Σ i, n i) → R) (i) :
    auxDef_10514 (blockDiagonal' A *ᵥ x) i = A i *ᵥ auxDef_10514 x i := by
  funext t
  change blockDiagonal' A ⟨i, t⟩ ⬝ᵥ x = _
  rw [sum_eq_lem_576, Finset.sum_eq_single i (fun i' _ c => ?_) (by simp)]
  · exact congrArg (· ⬝ᵥ _) (funext fun s => blockDiagonal'_apply_eq _ _ _ _)
  · exact (congrArg (· ⬝ᵥ _) (funext fun s => blockDiagonal'_apply_ne _ _ _ c.symm)).trans
      (zero_dotProduct _)

section
variable {Ω : ∀ i, Matrix (n i) (n i) ℂ}

omit [∀ i, DecidableEq (n i)] in
theorem aux_eq_lem_3141 (a : V (Σ i, n i)) (i) :
    auxDef_10514 (aux_sym_5201 (blockDiagonal' Ω) a) i = aux_sym_5201 (Ω i) (auxDef_4047 a i) :=
  congrArg (· + aux_sym_822 (auxDef_10514 a.2 i)) (eq_of_matrix_lem_376 Ω (aux_sym_822 a.1) i)

omit [∀ i, DecidableEq (n i)] in
theorem aux_lem_22501 (h : ∀ i, aux_sym_4990 (Ω i)) : aux_sym_4990 (blockDiagonal' Ω) := by
  have s : (blockDiagonal' Ω).IsSymm := by
    rw [IsSymm, blockDiagonal'_transpose]
    simp only [fun i => (h i).1.eq]
  refine ⟨s, .of_dotProduct_mulVec_pos (isHermitian_iff_isSymm.2 (s.map _)) fun x hx => ?_⟩
  obtain ⟨⟨i, t⟩, hi⟩ := Function.ne_iff.1 hx
  rw [blockDiagonal'_map _ _ Complex.zero_im, star_trivial, sum_eq_lem_576]
  simp only [eq_of_matrix_lem_376]
  exact Finset.sum_pos' (fun i _ => (h i).2.posSemidef.dotProduct_mulVec_nonneg _)
    ⟨i, Finset.mem_univ _, (h i).2.dotProduct_mulVec_pos (Function.ne_iff.2 ⟨t, hi⟩)⟩

end

theorem sum_prod_eq_of_finset_lem_25 {k κ : Type} [Field k] {m : Type} [Fintype m] [DecidableEq m] {r : ℕ} {E : ℚ → k}
    {θ : aux_sym_9092 m → k} (h : AuxNs5024 r E θ) (s : Finset κ) (t : κ → ℚ) :
    E (∑ i ∈ s, t i) = ∏ i ∈ s, E (t i) := by
  have h0 : E 0 = 1 := by
    have := h.add 0 1
    rw [zero_add, h.one] at this
    linear_combination this
  classical
  induction s using Finset.induction_on with
  | empty => simpa
  | insert a s ha ih => rw [Finset.sum_insert ha, Finset.prod_insert ha, h.add, ih]

theorem sum_iff_lem_21 (a b : aux_sym_9092 (Σ i, n i)) (x : ∀ i, aux_sym_9092 (n i)) : (∀ i, aux_sym_3763 i (aux_sym_229 x) = x i) ∧
    (aux_sym_229 fun i => aux_sym_3763 i a) = a ∧ aux_sym_4960 a b = ∑ i, aux_sym_4960 (aux_sym_3763 i a) (aux_sym_3763 i b) ∧
      (a ∈ aux_sym_1701.AuxStruct291 _ ↔ ∀ i, aux_sym_3763 i a ∈ aux_sym_1701.AuxStruct291 _) := by
  refine ⟨fun _ => rfl, rfl, ?_, ?_⟩
  · simp only [aux_sym_4960, sum_eq_lem_576, ← Finset.sum_sub_distrib]
    rfl
  · simp only [aux_sym_1701.AuxStruct291, AddSubgroup.mem_prod, AddSubgroup.mem_pi, Set.mem_univ, true_imp_iff,
      Sigma.forall, forall_and]
    rfl

theorem sum_eq_lem_182 (a b : aux_sym_9092 (Σ i, n i)) : aux_sym_4960 a b = ∑ i, aux_sym_4960 (aux_sym_3763 i a) (aux_sym_3763 i b) :=
  (sum_iff_lem_21 a b 0).2.2.1

theorem aux_iff_lem_672 {a : aux_sym_9092 (Σ i, n i)} : a ∈ aux_sym_1701.AuxStruct291 _ ↔ ∀ i, aux_sym_3763 i a ∈ aux_sym_1701.AuxStruct291 _ :=
  (sum_iff_lem_21 a a 0).2.2.2

omit [Fintype ι] [DecidableEq ι] [∀ i, Fintype (n i)] [∀ i, DecidableEq (n i)] in
theorem aux_eq_lem_15925 {a b : aux_sym_9092 (Σ i, n i)} (h : ∀ i, aux_sym_3763 i a = aux_sym_3763 i b) : a = b :=
  congrArg aux_sym_229 (funext h)

def linearMapDef_36 (U : ∀ i, aux_sym_9092 (n i) →ₗ[ℚ] aux_sym_9092 (n i)) : aux_sym_9092 (Σ i, n i) →ₗ[ℚ] aux_sym_9092 (Σ i, n i) where
  toFun a := aux_sym_229 fun i => U i (aux_sym_3763 i a)
  map_add' a b := aux_eq_lem_15925 fun i => by rw [map_add]; exact (U i ∘ₗ aux_sym_3763 i).map_add a b
  map_smul' c a := aux_eq_lem_15925 fun i => by rw [map_smul]; exact (U i ∘ₗ aux_sym_3763 i).map_smul c a

noncomputable def matrixComplexDef_180 {m : Type} [Fintype m] [DecidableEq m] (Ω : Matrix m m ℂ) :
    aux_sym_9092 m →+ m → ℂ :=
  AddMonoidHom.mk' (fun a => aux_sym_5201 Ω (aux_sym_152 a)) fun a b => by
    rw [← aux_eq_lem_8190]
    congr 1
    ext <;> simp [aux_sym_152]

end aux_sym_9917
