import Proofs.MvPolynomial.MvpolyAlgHomPrime10

open scoped NNReal BigOperators
noncomputable section
namespace aux_sym_5167.aux_sym_10514.AuxNs3032
open aux_sym_4249 aux_sym_4249.AuxNs4096.aux_sym_9450 MvPolynomial
open aux_sym_4249.AuxNs4096 (aux_sym_7815 finrankSubmoduleDef_10)

class AuxNs32 where
  sz : ℕ → ℕ
  aux_sym_7269 : ∀ k, 100 * k ^ 3 + 24 ≤ sz k
  aux_sym_7090 : ℕ → ℕ → ℕ → ℕ
  aux_sym_6022 : ∀ d n M, aux_sym_7090 d n M ≤ aux_sym_5025 d n M

variable [AuxNs32]

abbrev AuxStruct7 (ι φ : Type) (s k : ℕ) : Type :=
  (ι → Fin (AuxNs32.sz k)) × (Fin s → Fin (k * k * AuxNs32.sz k + 1)) × (Fin s → φ → Fin (k + 1)) ×
      (Fin s → φ → Bool)

def aux_sym_389 (ι : Type) [Fintype ι] (n s k : ℕ) : ℕ := AuxNs32.aux_sym_7090 (Fintype.card ι) n (aux_sym_3479 k s)
def auxDef_12959 {ι : Type} [Fintype ι] {n s k : ℕ} (g : ι → Fin (aux_sym_389 ι n s k + 1)) (m : ι) :
    Fin (aux_sym_1120 ι n s k + 1) :=
  (g m).castLE (Nat.succ_le_succ (AuxNs32.aux_sym_6022 _ _ _))

section listDef_82
variable (ι κ φ : Type) [Fintype ι] [Fintype κ] [Fintype φ] (n s k : ℕ)

structure AuxNs6177 : Prop where
  le : s ≤ k
  pos : 0 < auxDef_12410 k s
  count : aux_sym_8628 k s s / AuxNs32.sz k < (auxDef_12410 k s / 2) ^ Fintype.card (aux_sym_384 (aux_sym_2524 ι κ φ n s))
  theta : 3 ≤ auxDef_12410 k s * AuxNs32.sz k
  aux_sym_7090 : aux_sym_389 ι n s k < AuxNs32.sz k
  log : (k + 1 : ℝ) * Real.log ((aux_sym_9892 (Fintype.card ι) n k s + 2) * (k + 1)) + 2 ≤
      aux_sym_2158 k / k * AuxNs32.sz k
  aux_sym_4681 : (k + 2) ^ s * ((1 + (aux_sym_389 ι n s k + 1) ^ Fintype.card ι) + 4) ≤ AuxNs32.sz k

variable {ι κ φ s k}
def nnrealDef_175 (x : AuxStruct7 ι φ s k) (l : ι) : ℝ≥0 := ((max 2 (x.1 l : ℕ) : ℕ) : ℝ≥0) / (AuxNs32.sz k : ℝ≥0)
def auxDef_709 (x : AuxStruct7 ι φ s k) : aux_sym_6157 ι κ φ s → ℝ≥0
  | .inl l => nnrealDef_175 x l
  | .inr (.inr (.inr (.inl (_, l)))) => nnrealDef_175 x l
  | _ => 1
def auxDef_7742 (x : AuxStruct7 ι φ s k) (i : Fin s) : ℝ := (x.2.1 i : ℕ) / (AuxNs32.sz k : ℝ)

variable (κ)
open Classical in
def aux_decl_973 (i : Fin s) : aux_sym_7815 (AuxNs4792 (aux_sym_6157 ι κ φ s) (aux_sym_10993 ι s (aux_sym_1120 ι n s k))) :=
  .listDef_3 (.atom (.t (.inr (.inr (i, fun _ => 0))) (aux_sym_6772 κ i) (2 * auxDef_12410 k s)))
    ((Finset.univ : Finset (ι → Fin (aux_sym_389 ι n s k + 1))).toList.map fun g =>
      .atom (.t (.inr (.inr (i, auxDef_12959 g))) (aux_sym_6772 κ i) (2 * auxDef_12410 k s)))

open Classical in
def nnrealDef_227 (x : AuxStruct7 ι φ s k) (i : Fin s) : aux_sym_6157 ι κ φ s → ℝ≥0 :=
  fun l => if l ∈ aux_sym_6772 κ i then auxDef_709 x l else 0

open Classical in
def finsetDef_355 (x : AuxStruct7 ι φ s k) (i : Fin s) (Pre : aux_sym_7815 (AuxNs4792 (aux_sym_6157 ι κ φ s) (aux_sym_10993 ι s (aux_sym_1120 ι n s k)))) :
    AuxNs441 (aux_sym_6157 ι κ φ s) (aux_sym_10993 ι s (aux_sym_1120 ι n s k)) where
  z := .inr (.inl i)
  T := aux_sym_6772 κ i
  θ := auxDef_12410 k s
  ω := nnrealDef_227 κ x i
  γ := auxDef_2407 k s (i + 1) (auxDef_7742 x i)
  pl := ((Finset.univ : Finset φ).toList.filter fun f => x.2.2.2 i f).map fun f =>
    { ϖ := .inr (.inr (.inl (i, f))), g := auxDef_2222 k s (i + 1) (x.2.2.1 i f), P :=
        Pre ⊓ aux_decl_973 κ n i ⊓ aux_sym_5747 κ n }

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
  k := AuxNs32.sz k
  n := n
  dep := aux_sym_2524 ι κ φ n s
  τ := auxDef_709 x
  o := .inl ()
  small := {v | ∀ i, v ≠ .inr (.inl i)}
  rules := (List.finRange s).map fun i => finsetDef_355 κ n x i (auxDef_7199 κ n x i)
end listDef_82

end aux_sym_5167.aux_sym_10514.AuxNs3032
