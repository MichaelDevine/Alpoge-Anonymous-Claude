import Proofs.NumberField.NumberFieldMvpolyMatrix42
import Proofs.NumberField.NumberFieldMvpolyFinrank17

namespace AuxNs4304

open AuxNs2092.K Matrix

section
variable {ν : Type} [Fintype ν] [DecidableEq ν]

noncomputable def aux_decl_280 (Ω : Matrix ν ν ℂ) (A : Option ν → V ν) : ℂ := (of fun i j => aux_sym_3864 Ω (A i) j).det

def AuxNs56 (n : ℕ) (a a' : V ν) : Prop := ∃ l, a - a' = aux_decl_185 n l

noncomputable def matrixComplexDef_99 (i : ν) (Ω : Matrix ν ν ℂ) : Matrix ν ν ℂ := of fun j k =>
  if j = i then (if k = i then -1 else Ω i k) / Ω i i else if k = i then Ω j i / Ω i i
  else Ω j k - Ω j i * Ω i k / Ω i i

inductive AuxNs57 : Matrix ν ν ℂ → Matrix ν ν ℂ → Prop
  | translate (Ω : Matrix ν ν ℂ) (S : Matrix ν ν ℤ) (hS : S.IsSymm) : AuxNs57 Ω (Ω + S.map (↑))
  | rotate (Ω : Matrix ν ν ℂ) (U : Matrix ν ν ℤ) (hU : IsUnit U.det) : AuxNs57 Ω ((U.map (↑))ᵀ * Ω * U.map (↑))
  | invert (Ω : Matrix ν ν ℂ) (i : ν) : AuxNs57 Ω (matrixComplexDef_99 i Ω)

structure AuxNs4456 (ν : Type) where
  map : V ν ≃ V ν
  phase : V ν → ℂ
  fld_2461 : ∀ n a a', AuxNs56 n (map a) (map a') ↔ AuxNs56 n a a'
  map_zero : AuxNs56 2 (map 0) 0
  aux_sym_9126 : ∀ a, ‖phase a‖ = 1
  aux_sym_757 : ∀ M l, Even M → phase (aux_decl_185 M l) ^ (4 * M) = 1

def AuxNs4456.aux_sym_9908 (γ : AuxNs4456 ν) (Ω Ω' : Matrix ν ν ℂ) : Prop := ∃ c : ℂ, c ≠ 0 ∧
  (∀ a, aux_sym_4578 Ω a = c * γ.phase a * aux_sym_4578 Ω' (γ.map a)) ∧ ∀ A, aux_decl_280 Ω A ^ 4 =
    (c ^ (Fintype.card ν + 3) * (∏ i, γ.phase (A i)) * aux_decl_280 Ω' fun i => γ.map (A i)) ^ 4

def AuxNs4456.AuxNs90 (γ : AuxNs4456 ν) : Prop :=
  (∀ Ω, aux_sym_4990 Ω → ∃ Ω', aux_sym_4990 Ω' ∧ γ.aux_sym_9908 Ω Ω') ∧ ∀ Ω', aux_sym_4990 Ω' → ∃ Ω, aux_sym_4990 Ω ∧ γ.aux_sym_9908 Ω Ω'

def AuxNs734 (ε : ℝ) (Ω : Matrix ν ν ℂ) : Prop := ∀ x : ν → ℝ, ε * (x ⬝ᵥ x) ≤ x ⬝ᵥ Ω.map Complex.im *ᵥ x

noncomputable def aux_decl_145 (M : ℕ) (ξ : Sym2 ν → ℂ) : Matrix ν ν ℂ :=
  of fun i j => M ^ 2 * (ξ s(i, j) + if i = j then 2 * ξ s(i, i) + ∑ k, ξ s(i, k) else 0)

structure AuxNs5445 (N R : ℕ) (F : Set (Matrix ν ν ℂ)) : Prop where
  aux_sym_5808 : ∀ Ω ∈ F, aux_sym_4990 Ω
  reduce : ∀ Ω, aux_sym_4990 Ω → ∃ Ω' ∈ F, Relation.ReflTransGen AuxNs57 Ω Ω'
  fld_801 : ∀ Ω ∈ F, AuxNs734 (2 / R) Ω
  compact : ∀ r : ℝ, ∃ K, IsCompact K ∧ (∀ Ω ∈ K, aux_sym_4990 Ω) ∧ ∀ Ω ∈ F, Ω.trace.im ≤ r → Ω ∈ K
  null : ∀ Ω ∈ F, ∃ b : aux_sym_6119 ν N, 1 / 2 ≤ ‖aux_sym_4578 Ω (aux_sym_283 b)‖
  decay : ∃ c C s t : ℝ, 0 < c ∧ 4 ^ Fintype.card ν * s < t ∧ ∀ Ω ∈ F,
    (∀ a, ∃ I : Option ν → aux_sym_6119 ν N, c * Real.exp (-s * Ω.trace.im) ≤ ‖aux_decl_280 Ω fun i => a + aux_sym_283 (I i)‖) ∧
      ∃ q, AuxNs56 4 q 0 ∧ ∀ a, AuxNs56 2 a q → ‖aux_sym_4578 Ω a‖ ≤ C * Real.exp (-t * Ω.trace.im)
  complex_fld_17 : ∀ Ω ∈ F, ∀ (c : ℂ) (Z : Matrix ν ν ℂ), Z.IsSymm →
    (∀ b : aux_sym_6119 ν N, HasDerivAt (fun t : ℂ => aux_sym_4578 (Ω + t • Z) (aux_sym_283 b)) (c * aux_sym_4578 Ω (aux_sym_283 b)) 0) → Z = 0

end

def matrixComplexDef_175 : Prop := ∀ (g : ℕ) (Ω : Matrix (Fin g) (Fin g) ℂ), aux_sym_4990 Ω → ∀ a, aux_sym_3864 Ω a none = aux_sym_4578 Ω a ∧
  ∀ m j, aux_sym_3864 Ω (a + aux_sym_5846 m) j = ex (sym a (aux_sym_5846 m) + (m.1 ⬝ᵥ m.2 : ℤ)) * aux_sym_3864 Ω a j

def matrixComplexDef_11 : Prop := ∀ (g : ℕ) (Ω Ω' : Matrix (Fin g) (Fin g) ℂ), aux_sym_4990 Ω → Relation.ReflTransGen AuxNs57 Ω Ω' →
  ∃ γ : AuxNs4456 (Fin g), γ.AuxNs90 ∧ γ.aux_sym_9908 Ω Ω'

def matrixComplexDef_169 : Prop := ∀ (g : ℕ) (Ω : Matrix (Fin g) (Fin g) ℂ), aux_sym_4990 Ω → ∀ q, ∃ a, AuxNs56 2 a q ∧ aux_sym_4578 Ω a ≠ 0

def AuxNs353 : Prop := ∃ N R : ℕ → ℕ, Computable N ∧ Computable R ∧
  ∀ g, N g ≠ 0 ∧ 8 ∣ N g ∧ R g ≠ 0 ∧ ∃ F : Set (Matrix (Fin g) (Fin g) ℂ), AuxNs5445 (N g) (R g) F

def auxDef_6611 : Prop := ∀ (g R : ℕ) (Ω : Matrix (Fin g) (Fin g) ℂ), R ≠ 0 → AuxNs734 (1 / R) Ω →
  ∀ a j, ‖aux_sym_3864 Ω a j‖ ≤ (10 * R) ^ (g + 1)

def auxDef_10608 : Prop := ∀ (g M : ℕ) (b : aux_sym_6119 (Fin g) M) (j : Option (Fin g)),
  AuxNs2315.AuxNs5558 {ξ | aux_sym_4990 (aux_decl_145 M ξ)} (2 * g + 2) fun ξ => j.elim 1 (fun _ => (M : ℂ)) * aux_sym_3864 (aux_decl_145 M ξ) (aux_sym_283 b) j

end AuxNs4304
