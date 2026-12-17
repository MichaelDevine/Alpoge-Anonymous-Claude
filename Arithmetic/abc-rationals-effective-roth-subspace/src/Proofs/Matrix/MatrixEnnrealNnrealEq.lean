module

public import Proofs.Matrix.MatrixNormFinsetIff

@[expose] public section

open Finset Matrix
open scoped NNReal ENNReal
noncomputable section
namespace aux_sym_4249.AuxNs65.AuxNs2007
open AuxStruct26 AuxStruct26.Sub
variable {C R : Type} [Preorder C] [Preorder R] {r r' : AuxNs1445 C R}
  {ι κ κ' μ ν ν' aux_sym_6518 : Type} [Fintype ι] [Fintype κ] [Fintype κ'] [Fintype μ] [Fintype ν] [Fintype ν'] [Fintype aux_sym_6518]

section one
variable (ρ : AuxNs2179 r)

theorem aux_eq_lem_669 (a : ι → C) (b : κ → R) : ρ.M.rel (ρ.high a) (ρ.low b) = r.N b a fun _ _ => 1 := by
  rw [AuxNs2179.high, AuxNs2179.low, ← aux_eq_lem_11911, ← aux_eq_lem_4726, ρ.rel_eq]
  congr 2
  ext k i
  simp [mul_apply]

theorem aux_lem_32056 (a : C) (b : R) : ρ.M.rel (ρ.U a) (ρ.K b) = r.N (fun _ : Unit => b) (fun _ : Unit => a) 1 := by
  have h := aux_eq_lem_669 ρ (fun _ : Unit => a) fun _ : Unit => b
  have one : (fun (_ : Unit) (_ : Unit) => (1 : ℚ)) = (1 : Matrix Unit Unit ℚ) := by ext; simp
  simpa [AuxNs2179.high, AuxNs2179.low, one] using h

theorem aux_eq_lem_16401 {M : AuxStruct318.{0} ℚ} (X P P' : M.toAuxStruct26.Sub ι) :
    M.rel X (P ⊓ P') = M.rel X P + M.rel (X ⊓ P) P' := by
  rw [← M.fld_2898, ← inf_assoc, M.rel_add (inf_le_left : X ⊓ P ⊓ P' ≤ X ⊓ P) inf_le_left, M.fld_2898, M.fld_2898]

theorem of_matrix_lem_356 (a : ι → C) (b : κ → R) (b' : κ' → R) (q : Matrix ν ι ℚ) (p : Matrix κ ν ℚ) (p' : Matrix κ' ν ℚ) :
    r.N b a (p * q) + ρ.M.rel (aux_sym_3327 q (ρ.U ∘ a) ⊓ aux_sym_6674 p (ρ.K ∘ b)) (aux_sym_6674 p' (ρ.K ∘ b')) =
      r.N (Sum.elim b b') a (fromRows p p' * q) := by
  rw [← ρ.rel_eq, ← ρ.rel_eq, Sum.comp_elim, eq_of_matrix_lem_311, aux_eq_lem_16401]

theorem eq_of_matrix_lem_563 (b₀ : aux_sym_6518 → R) (m : Matrix μ ν ℚ) :
    ((ρ.low b₀).pow μ).aux_sym_254 m = aux_sym_6674 (m.submatrix Prod.fst id) (ρ.K ∘ b₀ ∘ (Prod.snd : μ × aux_sym_6518 → aux_sym_6518)) :=
  eq_of_matrix_lem_349 m _
end one

variable (ρ : AuxNs2179 r) (ρ' : AuxNs2179 r') (b₀ : aux_sym_6518 → R)

inductive aux_sym_9970 : ρ.Sub ν → ρ'.Sub ν → Prop
  | mk {ι κ : Type} [Fintype ι] [Fintype κ] (a : ι → C) (b : κ → R) (q : Matrix ν ι ℚ) (p : Matrix κ ν ℚ) :
      aux_sym_9970 (aux_sym_3327 q (ρ.U ∘ a) ⊓ aux_sym_6674 p (ρ.K ∘ b)) (aux_sym_3327 q (ρ'.U ∘ a) ⊓ aux_sym_6674 p (ρ'.K ∘ b))

inductive AuxNs285 : ρ.Sub μ → ρ'.Sub μ → Prop
  | mk {ν : Type} [Fintype ν] {X : ρ.Sub ν} {X' : ρ'.Sub ν} (h : aux_sym_9970 ρ ρ' X X') (m : Matrix μ ν ℚ) :
      AuxNs285 (X.map m ⊔ (ρ.low b₀).pow μ) (X'.map m ⊔ (ρ'.low b₀).pow μ)

variable {ρ ρ' b₀}

theorem aux_sym_9970.aux_sym_6126 {X : ρ.Sub ν} {X' : ρ'.Sub ν} {Y : ρ.Sub ν'} {Y' : ρ'.Sub ν'} (h : aux_sym_9970 ρ ρ' X X')
    (h' : aux_sym_9970 ρ ρ' Y Y') : aux_sym_9970 ρ ρ' (X.aux_sym_6126 Y) (X'.aux_sym_6126 Y') := by
  obtain ⟨a, b, q, p⟩ := h
  obtain ⟨a', b', q', p'⟩ := h'
  simpa only [Sum.comp_elim, eq_of_matrix_lem_106, eq_of_matrix_lem_366, aux_eq_lem_6102] using
    aux_sym_9970.mk (ρ := ρ) (ρ' := ρ') (Sum.elim a a') (Sum.elim b b') (fromBlocks q 0 0 q') (fromBlocks p 0 0 p')

theorem aux_sym_9970.of_matrix_lem_164 {X : ρ.Sub ν} {X' : ρ'.Sub ν} (h : aux_sym_9970 ρ ρ' X X') (b' : κ → R) (p' : Matrix κ ν ℚ) :
    aux_sym_9970 ρ ρ' (X ⊓ aux_sym_6674 p' (ρ.K ∘ b')) (X' ⊓ aux_sym_6674 p' (ρ'.K ∘ b')) := by
  obtain ⟨a, b, q, p⟩ := h
  simpa only [Sum.comp_elim, eq_of_matrix_lem_311, inf_assoc] using
    aux_sym_9970.mk (ρ := ρ) (ρ' := ρ') a (Sum.elim b b') q (fromRows p p')

namespace AuxNs285
variable {A B : ρ.Sub ι} {A' B' : ρ'.Sub ι}

theorem aux_decl_213 (hA : AuxNs285 ρ ρ' b₀ A A') (hB : AuxNs285 ρ ρ' b₀ B B') : AuxNs285 ρ ρ' b₀ (A ⊔ B) (A' ⊔ B') := by
  obtain ⟨h, m⟩ := hA
  obtain ⟨h', m'⟩ := hB
  simpa only [matrix_eq_lem_72, ← sup_sup_distrib_right] using AuxNs285.mk (b₀ := b₀) (h.aux_sym_6126 h') (fromCols m m')

theorem map (t : Matrix κ ι ℚ) (hA : AuxNs285 ρ ρ' b₀ A A') :
    AuxNs285 ρ ρ' b₀ (A.map t ⊔ (ρ.low b₀).pow κ) (A'.map t ⊔ (ρ'.low b₀).pow κ) := by
  obtain ⟨h, m⟩ := hA
  simpa only [Sub.of_matrix_lem_4, Sub.aux_eq_lem_195, sup_assoc, sup_eq_right.2 (le_of_matrix_lem_94 t _)] using
    AuxNs285.mk (b₀ := b₀) h (t * m)

theorem aux_sym_254 (t : Matrix κ ι ℚ) {B : ρ.Sub κ} {B' : ρ'.Sub κ} (hA : AuxNs285 ρ ρ' b₀ A A')
    (hB : AuxNs285 ρ ρ' b₀ B B') : AuxNs285 ρ ρ' b₀ (A ⊓ B.aux_sym_254 t) (A' ⊓ B'.aux_sym_254 t) := by
  obtain ⟨h, m⟩ := hA
  obtain ⟨h', m'⟩ := hB
  rw [of_matrix_lem_15, of_matrix_lem_15, eq_of_matrix_lem_563, eq_of_matrix_lem_563]
  exact .mk ((h.aux_sym_6126 h').of_matrix_lem_164 _ _) _

theorem aux_decl_208 (hA : AuxNs285 ρ ρ' b₀ A A') (hB : AuxNs285 ρ ρ' b₀ B B') : AuxNs285 ρ ρ' b₀ (A ⊓ B) (A' ⊓ B') := by
  classical
  simpa only [aux_lem_27450] using hA.aux_sym_254 1 hB

theorem aux_sym_7602 (hA : AuxNs285 ρ ρ' b₀ A A') : (ρ.low b₀).pow ι ≤ A ∧ (ρ'.low b₀).pow ι ≤ A' := by
  obtain ⟨h, m⟩ := hA
  exact ⟨le_sup_right, le_sup_right⟩
end AuxNs285

theorem aux_sym_9970.aux_ne_lem_71 {X : ρ.Sub ν} {X' : ρ'.Sub ν} (h : aux_sym_9970 ρ ρ' X X') (b' : κ → R) (p' : Matrix κ ν ℚ) :
    ρ.M.rel X (aux_sym_6674 p' (ρ.K ∘ b')) ≠ ∞ := by
  obtain ⟨a, b, q, p⟩ := h
  exact ne_top_of_le_ne_top ENNReal.coe_ne_top (le_add_self.trans (of_matrix_lem_356 ρ a b b' q p p').le)

theorem AuxNs285.aux_ne_lem_71 {A : ρ.Sub ι} {A' : ρ'.Sub ι} (h : AuxNs285 ρ ρ' b₀ A A') :
    ρ.M.rel A ((ρ.low b₀).pow ι) ≠ ∞ := by
  obtain ⟨h, m⟩ := h
  rw [ρ.M.rel_map, eq_of_matrix_lem_563]
  exact h.aux_ne_lem_71 _ _

variable {c : ℝ≥0} (hN : ∀ {ι κ : Type} [Fintype ι] [Fintype κ] (b : κ → R) (a : ι → C) (m : Matrix κ ι ℚ),
  r'.N b a m = c * r.N b a m)
include hN

theorem aux_sym_9970.aux_lem_343 {X : ρ.Sub ν} {X' : ρ'.Sub ν} (h : aux_sym_9970 ρ ρ' X X') (b' : κ → R) (p' : Matrix κ ν ℚ) :
    ρ'.M.rel X' (aux_sym_6674 p' (ρ'.K ∘ b')) = c * ρ.M.rel X (aux_sym_6674 p' (ρ.K ∘ b')) := by
  obtain ⟨a, b, q, p⟩ := h
  refine (ENNReal.add_right_inj (ENNReal.coe_ne_top (r := r'.N b a (p * q)))).1 ?_
  rw [of_matrix_lem_356, hN, hN, ENNReal.coe_mul, ENNReal.coe_mul, ← mul_add, of_matrix_lem_356]

theorem AuxNs285.aux_eq_lem_2670 {A : ρ.Sub ι} {A' : ρ'.Sub ι} (h : AuxNs285 ρ ρ' b₀ A A') :
    ρ'.M.rel A' ((ρ'.low b₀).pow ι) = c * ρ.M.rel A ((ρ.low b₀).pow ι) := by
  obtain ⟨h, m⟩ := h
  rw [ρ.M.rel_map, ρ'.M.rel_map, eq_of_matrix_lem_563, eq_of_matrix_lem_563]
  exact h.aux_lem_343 hN _ _

theorem AuxNs285.aux_lem_343 {A B : ρ.Sub ι} {A' B' : ρ'.Sub ι} (hA : AuxNs285 ρ ρ' b₀ A A') (hB : AuxNs285 ρ ρ' b₀ B B') :
    ρ'.M.rel A' B' = c * ρ.M.rel A B := by
  have h := (hA.aux_decl_213 hB).aux_eq_lem_2670 hN
  rw [ρ.M.rel_add hB.aux_sym_7602.1 le_sup_right, ρ'.M.rel_add hB.aux_sym_7602.2 le_sup_right, hB.aux_eq_lem_2670 hN, mul_add,
    ρ.M.aux_eq_lem_15046, ρ'.M.aux_eq_lem_15046] at h
  exact (ENNReal.add_left_inj (ENNReal.mul_ne_top ENNReal.coe_ne_top hB.aux_ne_lem_71)).1 h

end aux_sym_4249.AuxNs65.AuxNs2007
