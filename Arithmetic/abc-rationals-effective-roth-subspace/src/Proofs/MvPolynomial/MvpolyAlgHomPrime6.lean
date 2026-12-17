import Proofs.MvPolynomial.MvpolySubmodulePrime16
import Proofs.WittVector.WittNumberFieldMvpoly52
import Proofs.Submodule.FinrankSubmoduleZmod2
import Proofs.Measure.MeasureFilterNnreal5
import Proofs.WittVector.WittMvpolySubmodule34

section

noncomputable section
namespace aux_sym_4781.aux_sym_319
open scoped NNReal BigOperators
open aux_sym_4249 aux_sym_4249.AuxNs4096.aux_sym_9450 MvPolynomial
open aux_sym_4249.AuxNs4096 (aux_sym_7815 finrankSubmoduleDef_10)

section aux_sym_3465
def auxDef_13324 (k : ℕ) : ℝ := 1 / (12 * (k : ℝ) ^ 2)

def auxDef_12514 (k : ℕ) : ℝ := (k : ℝ) ^ 2 + k

def auxDef_10795 (k s j : ℕ) : ℝ := if j = 0 then 0 else 1 / (4 * auxDef_12514 k) *
    (auxDef_13324 k / (k : ℝ) ^ 2) ^ (s - j)

def auxDef_348 (k s : ℕ) : ℝ := auxDef_10795 k s 1 * auxDef_13324 k / (20 * (k : ℝ) ^ 2)

def auxDef_13431 (k s j : ℕ) : ℝ := (1 + 2 * ((s - j : ℕ) : ℝ)) * auxDef_348 k s

def finsetSumDef_42 (k s j : ℕ) : ℝ := auxDef_348 k s + auxDef_12514 k * ∑ i ∈ Finset.Ioc j s, auxDef_10795 k s i

def auxDef_305 (k s j : ℕ) (N : ℝ) : ℕ := ⌊auxDef_10795 k s j * N⌋₊

def auxDef_7025 (k s j G : ℕ) : ℝ := G *
    (auxDef_10795 k s j - 2 * auxDef_10795 k s (j - 1) - 4 * auxDef_348 k s) - 4 * auxDef_348 k s

def auxDef_11084 (k s j G : ℕ) : ℝ := max 0 (auxDef_7025 k s j G)

def auxDef_1037 (k s j : ℕ) (γ' : ℝ) : ℝ := auxDef_10795 k s j * γ' + auxDef_13431 k s j + auxDef_348 k s

def auxDef_4674 (k s : ℕ) : ℕ := ⌈(k : ℝ) / auxDef_348 k s⌉₊

def aux_sym_9927 (d n k s : ℕ) : ℕ := aux_sym_5167.aux_sym_10514.aux_sym_5025 d n (auxDef_4674 k s)

def auxDef_3219 (k s j : ℕ) : ℝ :=
    ((k : ℝ) ^ 2 / (3 * auxDef_13324 k) + 2) ^ (j + 1) / (auxDef_10795 k s 1 * auxDef_13324 k)

end aux_sym_3465
def auxDef_4559 (ι : Type) [Fintype ι] (n s k : ℕ) : ℕ := aux_sym_9927 (Fintype.card ι) n k s

abbrev AuxNs6835 (ι κ φ : Type) (s : ℕ) : Type := ι ⊕ κ ⊕ (Fin s × φ) ⊕ (Fin s × ι) ⊕ Unit

noncomputable instance (priority := high) h_step_34270 (ι κ φ : Type) (s : ℕ) :
    DecidableEq (AuxNs6835 ι κ φ s) := Classical.decEq _

abbrev AuxNs395 (ι : Type) (s B : ℕ) : Type := Unit ⊕ Fin s ⊕ (Fin s × (ι → Fin (B + 1)))

section listDef_82
variable (ι κ φ : Type) [Fintype ι] [Fintype κ] [Fintype φ] (n s k : ℕ)
def aux_sym_7386 : AuxNs6835 ι κ φ s → ℕ
  | .inr (.inr (.inl _)) => 1
  | _ => n

variable {ι κ φ s k}
variable (κ)
open Classical in
def aux_sym_7844 (i : Fin s) : Finset (AuxNs6835 ι κ φ s) :=
  Finset.univ.filter fun l => match l with
    | .inr (.inr (.inr (.inl (j, _)))) => j ≤ i
    | _ => True

open Classical in
def aux_sym_10646 : Finset (AuxNs6835 ι κ φ s) :=
  Finset.univ.filter fun l => match l with
    | .inr (.inl _) => True
    | .inr (.inr (.inr (.inr _))) => True
    | _ => False

open Classical in
def finsetDef_76 (i : Fin s) : aux_sym_7815 (aux_sym_5167.AuxNs4792 (AuxNs6835 ι κ φ s) (AuxNs395 ι s (auxDef_4559 ι n s k))) :=
  .listDef_3 (.atom (.t (.inr (.inr (i, fun _ => 0))) (aux_sym_7844 κ i) (2 * auxDef_348 k s)))
    ((Finset.univ : Finset (ι → Fin (auxDef_4559 ι n s k + 1))).toList.map fun g =>
      .atom (.t (.inr (.inr (i, g))) (aux_sym_7844 κ i) (2 * auxDef_348 k s)))

def auxDef_7834 : aux_sym_7815 (aux_sym_5167.AuxNs4792 (AuxNs6835 ι κ φ s) (AuxNs395 ι s (auxDef_4559 ι n s k))) :=
    .atom (.t (.inl ()) (aux_sym_10646 κ) (auxDef_348 k s))

end listDef_82
section aux_sym_5600
variable {ι κ φ : Type} [Fintype ι] [Fintype κ] [Fintype φ] {n s k : ℕ}
open Classical in
def aux_sym_2469 (n : ℕ) (z : ι → ℤ) (ρ : κ → MvPolynomial ι ℤ) (u : ℕ → φ → MvPolynomial ι ℤ) :
    AuxNs395 ι s (auxDef_4559 ι n s k) → AuxNs6835 ι κ φ s → ℤ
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

def auxDef_11643 (n : ℕ) (v : aux_sym_384 (fun _ : ι => n)) : aux_sym_384 (aux_sym_7386 ι κ φ n s) :=
    ⟨(.inl v.1.1, v.1.2), v.2⟩

def algHomPrimeDef_14 (p : ℕ) [Fact p.Prime] (n : ℕ) :
    AuxStruct4 (aux_sym_1256.aux_sym_7932 p) (fun _ : ι => n) →ₐ[aux_sym_1256.aux_sym_7932 p] AuxStruct4 (aux_sym_1256.aux_sym_7932 p)
    (aux_sym_7386 ι κ φ n s) :=
  rename (auxDef_11643 (κ := κ) (φ := φ) (s := s) n)

end aux_sym_5600
end aux_sym_4781.aux_sym_319
