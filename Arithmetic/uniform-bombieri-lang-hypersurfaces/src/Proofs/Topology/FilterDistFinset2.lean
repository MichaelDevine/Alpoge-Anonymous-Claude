module

public import Proofs.FlatCostsAndLiouville

@[expose] public section

open Finset Filter Topology

namespace aux_sym_4249

namespace AuxNs1051

abbrev aux_sym_7379 := Fin 2 × Bool
abbrev AuxNs2966 (g : ℕ) := Fin 2 → Fin g
abbrev AuxNs4045 (g : ℕ) := Fin 2 × Fin (g + 1) × Fin g
abbrev aux_sym_340 (g : ℕ) := Fin 2 × Bool × Fin g

variable {g k : ℕ} {Q : Type}

def auxDef_7949 (s : AuxNs2966 g) (l : aux_sym_7379) : AuxNs4045 g := (l.1, if l.2 then (s l.1).succ else (s l.1).castSucc, s l.1.rev)

def auxDef_172 (e : aux_sym_340 g) : AuxNs4045 g := (e.1, if e.2.1 then Fin.last g else 0, e.2.2)

def aux_sym_4875 (Q : Type) [DecidableEq Q] (z : aux_sym_7379 → Q) : ℚ := if ∀ i, z (i, true) = z (i, false) then 1 else 0

def aux_sym_51 (g : ℕ) (Q : Type) [DecidableEq Q] (x : aux_sym_340 g → Q) : ℚ :=
  if ∀ i j, x (i, true, j) = x (i, false, j) then 1 else 0

def aux_decl_423 [Fintype Q] [DecidableEq Q] (B : AuxNs2966 g → (aux_sym_7379 → Q) → ℚ) (x : aux_sym_340 g → Q) : ℚ :=
  ∑ e : AuxNs4045 g → Q, if ∀ p, e (auxDef_172 p) = x p then ∏ s, B s fun l => e (auxDef_7949 s l) else 0

def aux_decl_1013 (L : Fin 3 → (aux_sym_7379 → Q) → ℚ) (k : ℕ) (τ : Fin 3 → ℕ) (z : aux_sym_7379 → Fin k → Q) : ℚ :=
  ∑ ω : Fin k → Fin 3, if ∀ c, #{i | ω i = c} = τ c then ∏ i, L (ω i) fun l => z l i else 0

def aux_sym_5108 (L : Fin 3 → (aux_sym_7379 → Q) → ℚ) (k : ℕ) (τ : Fin 3 → ℕ) (M : Finset (Fin k)) (z : aux_sym_7379 → Fin k → Q) : ℚ :=
  ∑ ω : Fin k → Fin 3, if (∀ c, #{i | ω i = c} = τ c) ∧ (∀ i ∈ M, ω i = 0) ∧ ∀ i ∉ M, ω i = 0 → ∀ i' ∈ M, i' < i
    then ∏ i ∈ Mᶜ, L (ω i) fun l => z l i else 0

abbrev AuxNs4497 (g k : ℕ) := AuxNs2966 g → Fin 3 → Fin (k + 1)

def aux_sym_55 [Fintype Q] [DecidableEq Q] (L : Fin 3 → (aux_sym_7379 → Q) → ℚ) (τ : AuxNs4497 g k) : (aux_sym_340 g → Fin k → Q) → ℚ :=
  aux_decl_423 fun s => aux_decl_1013 L k fun c => τ s c

def aux_sym_4773 (g k j A A' : ℕ) : Finset (Fin j → AuxNs4497 g k) :=
  {τ | (∀ i s, ∑ c, (τ i s c : ℕ) = k) ∧ ∑ i, ∑ s, (τ i s 2 : ℕ) < A ∧ ∑ i, ∑ s, (τ i s 1 : ℕ) < A'}

structure AuxStruct11 [Fintype Q] [DecidableEq Q] (L : Fin 3 → (aux_sym_7379 → Q) → ℚ) (e b : ℝ) : Prop where
  sum : L 0 + L 1 + L 2 = aux_sym_4875 Q
  even : ∀ z, ∃ n : ℤ, L 2 z = 2 * n
  small : ∑ z, |(L 1 z : ℝ)| ≤ e
  le_one : e ≤ 1
  one_le : 1 ≤ b
  first : ∑ z, |(L 0 z : ℝ)| ≤ b
  last : ∑ z, |(L 2 z : ℝ)| ≤ b

noncomputable def auxDef_13147 (s : AuxNs2966 g) : AuxNs119 := WithLp.toLp 2 fun i => -1 + (2 * (s i : ℝ) + 1) / g

noncomputable def auxDef_2197 (e : AuxNs4045 g) : AuxNs119 :=
  WithLp.toLp 2 fun i => if i = e.1 then -1 + 2 * (e.2.1 : ℝ) / g else -1 + (2 * (e.2.2 : ℝ) + 1) / g

abbrev aux_sym_6503 (m : ℕ) := Fin 2 → Fin (4 * m + 1)

noncomputable def auxDef_4567 {m : ℕ} (p : aux_sym_6503 m) : AuxNs119 := WithLp.toLp 2 fun i => (p i : ℝ) / m - 2

def aux_sym_161 (m : ℕ) (a b : Bool) : aux_sym_6503 m := fun i => if ![a, b] i then Fin.last _ else 0

def target {m : ℕ} (α : AuxNs2966 (2 * m)) (l : aux_sym_7379) : aux_sym_6503 m := fun i =>
  ⟨if i = l.1 then (if l.2 then α i + 2 * m else α i) else α i + m, by have := (α i).2; split_ifs <;> omega⟩

def auxDef_7965 {m : ℕ} (e : aux_sym_340 (2 * m)) : aux_sym_6503 m := fun i =>
  ⟨if i = e.1 then (if e.2.1 then 3 * m else m) else e.2.2 + m, by have := e.2.2.2; split_ifs <;> omega⟩

def aux_decl_164 {a h : ℕ} (s : AuxNs2966 (a * h)) : AuxNs2966 a := fun i => (s i).divNat

def aux_decl_670 {a h : ℕ} (e : aux_sym_340 (a * h)) : aux_sym_340 a := (e.1, e.2.1, e.2.2.divNat)

def distDef {m : ℕ} (d : aux_sym_6503 m → aux_sym_6503 m → ℝ) : Prop :=
  ∀ p q, (∀ a b, (p, q) ≠ (aux_sym_161 m a b, aux_sym_161 m (!a) (!b))) → d p q ≤ dist (auxDef_4567 p) (auxDef_4567 q)

def auxDef_6804 {m : ℕ} (d : aux_sym_6503 m → aux_sym_6503 m → ℝ) : ℝ :=
  d (aux_sym_161 m true true) (aux_sym_161 m false false) + d (aux_sym_161 m true false) (aux_sym_161 m false true)

end AuxNs1051

end aux_sym_4249
