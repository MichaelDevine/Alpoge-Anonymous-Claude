import Proofs.MvPolynomial.MvpolySubmodulePrime21

open scoped NNReal BigOperators
noncomputable section
namespace aux_sym_5167.aux_sym_10514
open aux_sym_4249 aux_sym_4249.AuxNs4096.aux_sym_9450 MvPolynomial
open aux_sym_4249.AuxNs4096 (aux_sym_7815 finrankSubmoduleDef_10)

section aux_sym_3465
def aux_sym_2158 (k : ℕ) : ℝ := 1 / (12 * (k : ℝ) ^ 2)
def aux_sym_5202 (k : ℕ) : ℝ := (k : ℝ) ^ 2 + k
def aux_sym_6769 (k s j : ℕ) : ℝ := if j = 0 then 0 else 1 / (4 * aux_sym_5202 k) * (aux_sym_2158 k / (k : ℝ) ^ 2) ^ (s - j)
def auxDef_12410 (k s : ℕ) : ℝ := aux_sym_6769 k s 1 * aux_sym_2158 k / (20 * (k : ℝ) ^ 2)
def auxDef_10970 (k s j : ℕ) : ℝ := (1 + 2 * ((s - j : ℕ) : ℝ)) * auxDef_12410 k s
def finsetSumDef_30 (k s j : ℕ) : ℝ := auxDef_12410 k s + aux_sym_5202 k * ∑ i ∈ Finset.Ioc j s, aux_sym_6769 k s i
def aux_sym_10237 (k s j : ℕ) (N : ℝ) : ℕ := ⌊aux_sym_6769 k s j * N⌋₊
def aux_sym_2037 (k s j G : ℕ) : ℝ := G * (aux_sym_6769 k s j - 2 * aux_sym_6769 k s (j - 1) - 4 * auxDef_12410 k s) - 4 * auxDef_12410 k s
def auxDef_2222 (k s j G : ℕ) : ℝ := max 0 (aux_sym_2037 k s j G)
def auxDef_2407 (k s j : ℕ) (γ' : ℝ) : ℝ := aux_sym_6769 k s j * γ' + auxDef_10970 k s j + auxDef_12410 k s
def aux_sym_3479 (k s : ℕ) : ℕ := ⌈(k : ℝ) / auxDef_12410 k s⌉₊
def aux_sym_9892 (d n k s : ℕ) : ℕ := aux_sym_5025 d n (aux_sym_3479 k s)
def aux_sym_8628 (k s j : ℕ) : ℝ := ((k : ℝ) ^ 2 / (3 * aux_sym_2158 k) + 2) ^ (j + 1) / (aux_sym_6769 k s 1 * aux_sym_2158 k)
end aux_sym_3465

def aux_sym_1120 (ι : Type) [Fintype ι] (n s k : ℕ) : ℕ := aux_sym_9892 (Fintype.card ι) n k s

abbrev aux_sym_6157 (ι κ φ : Type) (s : ℕ) : Type := ι ⊕ κ ⊕ (Fin s × φ) ⊕ (Fin s × ι) ⊕ Unit
noncomputable instance (priority := high) h_step_40099 (ι κ φ : Type) (s : ℕ) : DecidableEq (aux_sym_6157 ι κ φ s) :=
    Classical.decEq _

abbrev aux_sym_10993 (ι : Type) (s B : ℕ) : Type := Unit ⊕ Fin s ⊕ (Fin s × (ι → Fin (B + 1)))

section listDef_82
variable (ι κ φ : Type) [Fintype ι] [Fintype κ] [Fintype φ] (n s k : ℕ)

def aux_sym_2524 : aux_sym_6157 ι κ φ s → ℕ
  | .inr (.inr (.inl _)) => 1
  | _ => n

variable {ι κ φ s k}

variable (κ)
open Classical in
def aux_sym_6772 (i : Fin s) : Finset (aux_sym_6157 ι κ φ s) :=
  Finset.univ.filter fun l => match l with
    | .inr (.inr (.inr (.inl (j, _)))) => j ≤ i
    | _ => True
open Classical in
def aux_sym_7994 : Finset (aux_sym_6157 ι κ φ s) :=
  Finset.univ.filter fun l => match l with
    | .inr (.inl _) => True
    | .inr (.inr (.inr (.inr _))) => True
    | _ => False
variable {κ}

variable (κ)
def aux_sym_10233 (i : Fin s) : aux_sym_7815 (AuxNs4792 (aux_sym_6157 ι κ φ s) (aux_sym_10993 ι s (aux_sym_1120 ι n s k))) :=
  .atom (.t (.inr (.inl i)) (aux_sym_6772 κ i) (auxDef_12410 k s))
def aux_sym_5747 : aux_sym_7815 (AuxNs4792 (aux_sym_6157 ι κ φ s) (aux_sym_10993 ι s (aux_sym_1120 ι n s k))) := .atom (.t (.inl ()) (aux_sym_7994 κ) (auxDef_12410 k s))

variable (ι φ s k)

end listDef_82

section aux_sym_5600
variable {ι κ φ : Type} [Fintype ι] [Fintype κ] [Fintype φ] {n s k : ℕ}
open Classical in
def aux_sym_5721 (n : ℕ) (z : ι → ℤ) (ρ : κ → MvPolynomial ι ℤ) (u : ℕ → φ → MvPolynomial ι ℤ) :
    aux_sym_10993 ι s (aux_sym_1120 ι n s k) → aux_sym_6157 ι κ φ s → ℤ
  | .inl _, _ => 0
  | .inr (.inl i), l => match l with
    | .inl m => z m
    | .inr (.inl _) => 0
    | .inr (.inr (.inl (j, f))) => eval z (u j f)
    | .inr (.inr (.inr (.inl (j, m)))) => if j ≤ i then z m else 0
    | .inr (.inr (.inr (.inr _))) => 0
  | .inr (.inr (i, g)), l => match l with
    | .inl m => (g m : ℤ)
    | .inr (.inl c) => eval (fun m => (g m : ℤ)) (ρ c)
    | .inr (.inr (.inl (j, f))) => eval (fun m => (g m : ℤ)) (u j f)
    | .inr (.inr (.inr (.inl (j, m)))) => if j ≤ i then (g m : ℤ) else 0
    | .inr (.inr (.inr (.inr _))) => 0

def auxDef_7101 (n : ℕ) (v : aux_sym_384 (fun _ : ι => n)) : aux_sym_384 (aux_sym_2524 ι κ φ n s) := ⟨(.inl v.1.1, v.1.2), v.2⟩
def aux_sym_240 (p : ℕ) [Fact p.Prime] (n : ℕ) :
    AuxStruct4 (aux_sym_1256.aux_sym_7932 p) (fun _ : ι => n) →ₐ[aux_sym_1256.aux_sym_7932 p] AuxStruct4 (aux_sym_1256.aux_sym_7932 p) (aux_sym_2524 ι κ φ n s) :=
  rename (auxDef_7101 (κ := κ) (φ := φ) (s := s) n)
end aux_sym_5600

end aux_sym_5167.aux_sym_10514
