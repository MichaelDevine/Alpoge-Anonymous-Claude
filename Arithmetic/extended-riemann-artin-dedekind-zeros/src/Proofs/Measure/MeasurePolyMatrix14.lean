module

public import Proofs.General.AuxModule46

@[expose] public section

open MeasureTheory Filter Topology Polynomial
open scoped NNReal ENNReal BigOperators
noncomputable section
namespace aux_sym_4249
open aux_sym_10020 AuxNs355

def AuxNs639.aux_sym_4638 {L : Type*} [aux_sym_7861 L] {f : ℝ → L} (h : AuxNs639 f) : aux_sym_6440 L := aux_sym_6440.aux_decl_157 f h
@[simp] theorem AuxNs639.aux_sym_1662 {L : Type*} [aux_sym_7861 L] {f : ℝ → L} (h : AuxNs639 f) (a : ℝ) :
    h.aux_sym_4638.step a = f a := rfl
namespace aux_sym_10033
variable {K : Type} [Field K] {M : aux_sym_3844.{0} K}

open Classical in
def aux_sym_3244 {J : Type} [Fintype J] (A : J → M.Sub Unit) : M.Sub J :=
  ⨅ j, (A j).aux_sym_254 fun (_ : Unit) i => if i = j then 1 else 0
def AuxNs2652 (z : M.F) (R : ℕ) : Prop :=
  (∀ a, z.step a = z.step (⌈a⌉ : ℤ)) ∧ z.step (-R) = ⊤ ∧ z.step (R + 1) = ⊥
def aux_decl_664 (R : ℕ) (z : M.F) : M.F := (z.aux_decl_133 R).aux_decl_82 1 0 one_pos

section Ring
variable {A : Type} [CommRing A] {B : Type} [CommRing B]
def polyMatrixDef_9 (g : Matrix (Fin 2) (Fin 2) A) (i : Fin 2) : A[X] := C (g i 0) * X + C (g i 1)
def matrixDef_277 (g : Matrix (Fin 2) (Fin 2) A) (e : ℕ) : Matrix (Fin e) (Fin e) A :=
  fun i j =>
  (polyMatrixDef_9 g 0 ^ (j : ℕ) * polyMatrixDef_9 g 1 ^ (e - 1 - j)).coeff i
def aux_sym_8762 (p : A × A) (e : ℕ) : Matrix Unit (Fin e) A :=
  fun _ i => p.1 ^ (i : ℕ) * p.2 ^ (e - 1 - i)
def polyMatrixCoeffDef_3 (q : A[X]) (e e' : ℕ) : Matrix (Fin e') (Fin e) A :=
  fun r i => (q * X ^ (i : ℕ)).coeff r
def auxDef_4167 (α β : A) (e : ℕ) : Matrix (Fin (e + 1)) (Fin e) A := fun i j =>
  (if (i : ℕ) = j + 1 then α else 0) + if (i : ℕ) = j then β else 0
def trunc (A : Type) [CommRing A] (q e : ℕ) : Matrix (Fin q) (Fin e) A :=
  fun i j => if (i : ℕ) = j then 1 else 0
def aux_sym_271 (A : Type) [CommRing A] (e i : ℕ) : Matrix Unit (Fin e) A :=
  fun _ j => if (j : ℕ) = i then 1 else 0
end Ring
def aux_sym_1536 (g : Matrix (Fin 2) (Fin 2) K) : K × K := (-g 0 1, g 0 0)
def aux_sym_439 (s : OnePoint K) : Matrix (Fin 2) (Fin 2) K :=
  s.elim !![0, 1; -1, 0] fun a => !![1, -a; 0, 1]
def aux_sym_283 (s : OnePoint K) : K × K := s.elim (1, 0) fun a => (a, 1)

def matrixDef_76 (g : Matrix (Fin 2) (Fin 2) K) (q e : ℕ) : Matrix (Fin q) (Fin e) K :=
  trunc K q e * (matrixDef_277 g e)⁻¹

structure AuxNs1460 (K : Type) [Field K] where
  q : ℕ
  q_pos : 0 < q
  φ : K ≃+* K
  aux_sym_5963 : ∀ x, φ x = x ^ q
  poly : ∀ s, (X - C s) ^ q = X ^ q - C (φ s)
namespace AuxNs1460
def aux_sym_62 (K : Type) [Field K] : AuxNs1460 K := ⟨1, one_pos, RingEquiv.refl K, by simp, by simp⟩
def aux_decl_111 (K : Type) [Field K] (p : ℕ) [Fact p.Prime] [CharP K p] [PerfectRing K p] : AuxNs1460 K :=
  ⟨p, (Fact.out : p.Prime).pos, frobeniusEquiv K p, fun _ => rfl, fun s => by
    rw [sub_pow_char, ← C_pow]; rfl⟩
variable (Λ : AuxNs1460 K)
def Q (f : ℕ) : ℝ≥0 := (Λ.q ^ f : ℕ)
def up (f : ℕ) : OnePoint K → OnePoint K := OnePoint.map Λ.φ^[f]
def aux_sym_196 (f : ℕ) : OnePoint K → OnePoint K := OnePoint.map Λ.φ.symm^[f]
theorem aux_lt_lem_1298 (f : ℕ) : 0 < Λ.Q f :=
  Nat.cast_pos.2 (pow_pos Λ.q_pos f)
@[simp] theorem aux_eq_lem_15753 (f : ℕ) : (aux_sym_62 K).Q f = 1 := by
  simp [Q, aux_sym_62]
end AuxNs1460

end aux_sym_10033
end aux_sym_4249
