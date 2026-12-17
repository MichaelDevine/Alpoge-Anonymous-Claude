module

public import Proofs.Polynomial.PolyFilterExp2

@[expose] public section

open Finset Filter Topology
noncomputable section
namespace aux_sym_4249.AuxNs65
variable {V P : Type} {X Y : V → Type} [Fintype V] [DecidableEq V] [∀ v, Fintype (X v)]
  [∀ v, Fintype (Y v)]

def AuxNs4433 (ℓ : ℕ) (m : ℤ) (T : (∀ v, X v) → ℚ) : Prop :=
  ∀ x, padicNorm ℓ (T x) ≤ (ℓ : ℚ) ^ (-m)

def expLogSumDef (F : AuxStruct18 P) (ℓ : ℕ) (G : ℝ) (T : (∀ v, X v) → ℚ) (y : V → P) : ℝ :=
  sInf {r | ∃ (J : ℕ) (t : Fin J → (∀ v, X v) → ℚ) (m : Fin J → ℤ),
    (∀ j, t j ≠ 0 ∧ AuxNs4433 ℓ (m j) (t j)) ∧
    T = ∑ j, t j ∧ r = G * Real.log (∑ j, Real.exp ((F.val (aux_sym_2072 (t j) y) - m j) / G))}

def aux_decl_224 (F : AuxStruct18 P) (ℓ : ℕ) (G : ℝ) (T : (∀ v, X v) → ℚ) (y : V → P) : ℝ :=
  sInf {r | ∃ n : ℕ, 0 < n ∧ r = expLogSumDef F ℓ G (aux_sym_9569 n T) y / n}

structure AuxNs453 (V : Type) where
  m : ℕ
  S : Fin m → Finset V
  n : Fin m → ℕ

def AuxNs453.aux_sym_4751 (z : AuxNs453 V) : (V → ∀ i, Fin (z.n i + 1)) → ℚ :=
  aux_decl_529 (X := fun i _ => Fin (z.n i + 1)) fun i => finset_aux (z.S i)

def auxDef_11726 (F : AuxStruct18 P) (ℓ : ℕ) (G : ℝ) (T : (∀ v, X v) → ℚ) (y : V → P) : ℝ :=
  sInf {r | ∃ z : AuxNs453 V, r = aux_decl_224 F ℓ G (aux_sym_6806 T z.aux_sym_4751) y - F.val (aux_sym_2072 z.aux_sym_4751 y)}

def AuxNs5212 (F : AuxStruct18 P) (ℓ : ℕ) (G : ℝ) (y : V → P) : Prop :=
  ∀ z : AuxNs453 V, F.val (aux_sym_2072 z.aux_sym_4751 y) ≤ aux_decl_224 F ℓ G z.aux_sym_4751 y

theorem AuxNs453.aux_ne_zero_lem_1179 (z : AuxNs453 V) : z.aux_sym_4751 ≠ 0 :=
  aux_ne_zero_lem_475 fun _ => ne_zero_of_finset_lem_31 _

theorem AuxNs453.aux_decl_440 (z : AuxNs453 V) : Integral z.aux_sym_4751 :=
  Integral.aux_decl_529 fun _ => of_finset_lem_158 _

end aux_sym_4249.AuxNs65
