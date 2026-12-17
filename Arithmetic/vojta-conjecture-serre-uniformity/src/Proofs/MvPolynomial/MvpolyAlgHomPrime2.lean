import Proofs.MvPolynomial.MvpolySubmodulePrime6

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
noncomputable instance (priority := high) h_step_40099 (ι κ φ : Type) (s : ℕ) : DecidableEq (aux_sym_6157 ι κ φ s) := Classical.decEq _

abbrev aux_sym_10993 (ι : Type) (s B : ℕ) : Type := Unit ⊕ Fin s ⊕ (Fin s × (ι → Fin (B + 1)))

abbrev AuxStruct7 (ι φ : Type) (s k : ℕ) : Type :=
  (ι → Fin (aux_sym_5464 k)) × (Fin s → Fin (k * k * aux_sym_5464 k + 1)) × (Fin s → φ → Fin (k + 1)) × (Fin s → φ → Bool)

section listDef_82
variable (ι κ φ : Type) [Fintype ι] [Fintype κ] [Fintype φ] (n s k : ℕ)

def aux_sym_2524 : aux_sym_6157 ι κ φ s → ℕ
  | .inr (.inr (.inl _)) => 1
  | _ => n

variable {ι κ φ s k}
def nnrealDef_175 (x : AuxStruct7 ι φ s k) (l : ι) : ℝ≥0 := ((max 2 (x.1 l : ℕ) : ℕ) : ℝ≥0) / (aux_sym_5464 k : ℝ≥0)
def auxDef_709 (x : AuxStruct7 ι φ s k) : aux_sym_6157 ι κ φ s → ℝ≥0
  | .inl l => nnrealDef_175 x l
  | .inr (.inr (.inr (.inl (_, l)))) => nnrealDef_175 x l
  | _ => 1
def auxDef_7742 (x : AuxStruct7 ι φ s k) (i : Fin s) : ℝ := (x.2.1 i : ℕ) / (aux_sym_5464 k : ℝ)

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
def aux_sym_10233 (i : Fin s) : aux_sym_7815 (AuxNs4792 (aux_sym_6157 ι κ φ s) (aux_sym_10993 ι s (aux_sym_1120 ι n s k))) := .atom (.t (.inr (.inl i)) (aux_sym_6772 κ i) (auxDef_12410 k s))
open Classical in
def aux_decl_973 (i : Fin s) : aux_sym_7815 (AuxNs4792 (aux_sym_6157 ι κ φ s) (aux_sym_10993 ι s (aux_sym_1120 ι n s k))) :=
  .listDef_3 (.atom (.t (.inr (.inr (i, fun _ => 0))) (aux_sym_6772 κ i) (2 * auxDef_12410 k s)))
    ((Finset.univ : Finset (ι → Fin (aux_sym_1120 ι n s k + 1))).toList.map fun g =>
      .atom (.t (.inr (.inr (i, g))) (aux_sym_6772 κ i) (2 * auxDef_12410 k s)))
def aux_sym_5747 : aux_sym_7815 (AuxNs4792 (aux_sym_6157 ι κ φ s) (aux_sym_10993 ι s (aux_sym_1120 ι n s k))) := .atom (.t (.inl ()) (aux_sym_7994 κ) (auxDef_12410 k s))

open Classical in
def nnrealDef_227 (x : AuxStruct7 ι φ s k) (i : Fin s) : aux_sym_6157 ι κ φ s → ℝ≥0 := fun l => if l ∈ aux_sym_6772 κ i then auxDef_709 x l else 0

open Classical in
def finsetDef_355 (x : AuxStruct7 ι φ s k) (i : Fin s) (Pre : aux_sym_7815 (AuxNs4792 (aux_sym_6157 ι κ φ s) (aux_sym_10993 ι s (aux_sym_1120 ι n s k)))) :
    AuxNs441 (aux_sym_6157 ι κ φ s) (aux_sym_10993 ι s (aux_sym_1120 ι n s k)) where
  z := .inr (.inl i)
  T := aux_sym_6772 κ i
  θ := auxDef_12410 k s
  ω := nnrealDef_227 κ x i
  γ := auxDef_2407 k s (i + 1) (auxDef_7742 x i)
  pl := ((Finset.univ : Finset φ).toList.filter fun f => x.2.2.2 i f).map fun f =>
    { ϖ := .inr (.inr (.inl (i, f))), g := auxDef_2222 k s (i + 1) (x.2.2.1 i f), P := Pre ⊓ aux_decl_973 κ n i ⊓ aux_sym_5747 κ n }

def auxDef_7199 (x : AuxStruct7 ι φ s k) : ℕ → aux_sym_7815 (AuxNs4792 (aux_sym_6157 ι κ φ s) (aux_sym_10993 ι s (aux_sym_1120 ι n s k)))
  | 0 => aux_sym_5747 κ n
  | j + 1 => if h : j < s then auxDef_7199 x j ⊓ (finsetDef_355 κ n x ⟨j, h⟩ (auxDef_7199 x j)).K (.inl ()) else auxDef_7199 x j

def aux_sym_1660 (x : AuxStruct7 ι φ s k) (i : Fin s) : aux_sym_7815 (AuxNs4792 (aux_sym_6157 ι κ φ s) (aux_sym_10993 ι s (aux_sym_1120 ι n s k))) :=
  (finsetDef_355 κ n x i (auxDef_7199 κ n x i)).K (.inl ())

variable (ι φ s k)
open Classical in
def listDef_82 (x : AuxStruct7 ι φ s k) : AuxNs4834 where
  ι := aux_sym_6157 ι κ φ s
  V := aux_sym_10993 ι s (aux_sym_1120 ι n s k)
  fin := inferInstance
  dec := h_step_40099 ι κ φ s
  k := aux_sym_5464 k
  n := n
  dep := aux_sym_2524 ι κ φ n s
  τ := auxDef_709 x
  o := .inl ()
  small := {v | ∀ i, v ≠ .inr (.inl i)}
  rules := (List.finRange s).map fun i => finsetDef_355 κ n x i (auxDef_7199 κ n x i)

open Classical in
def finsetListDef_2 : List AuxNs4834 := (Finset.univ : Finset (AuxStruct7 ι φ s k)).toList.map (listDef_82 ι κ φ n s k)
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
def aux_sym_240 (p : ℕ) [Fact p.Prime] (n : ℕ) : AuxStruct4 (aux_sym_1256.aux_sym_7932 p) (fun _ : ι => n) →ₐ[aux_sym_1256.aux_sym_7932 p] AuxStruct4 (aux_sym_1256.aux_sym_7932 p) (aux_sym_2524 ι κ φ n s) :=
  rename (auxDef_7101 (κ := κ) (φ := φ) (s := s) n)
end aux_sym_5600

end aux_sym_5167.aux_sym_10514
