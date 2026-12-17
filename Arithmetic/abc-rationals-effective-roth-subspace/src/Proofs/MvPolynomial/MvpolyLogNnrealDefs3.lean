import Proofs.MvPolynomial.MvpolyAlgHomPrime6

open scoped NNReal BigOperators
noncomputable section
namespace aux_sym_4781.AuxNs6241
open aux_sym_5167 aux_sym_5167.aux_sym_10514
open aux_sym_4249 aux_sym_4249.AuxNs4096.aux_sym_9450 MvPolynomial
open aux_sym_4249.AuxNs4096 (aux_sym_7815 finrankSubmoduleDef_10)

class AuxNs32 where
  sz : ℕ → ℕ
  aux_sym_7269 : ∀ k, 100 * k ^ 3 + 24 ≤ sz k
  aux_sym_7090 : ℕ → ℕ → ℕ → ℕ
  aux_sym_6022 : ∀ d n M, aux_sym_7090 d n M ≤ aux_sym_5025 d n M

variable [AuxNs32]

abbrev auxDef_1677 (ι φ : Type) (s k : ℕ) : Type :=
  (ι → Fin (AuxNs32.sz k)) × (Fin s → Fin (k * k * AuxNs32.sz k + 1)) × (Fin s → φ → Fin (k + 1)) ×
      (Fin s → φ → Bool)

def auxDef_4559 (ι : Type) [Fintype ι] (n s k : ℕ) : ℕ := AuxNs32.aux_sym_7090 (Fintype.card ι) n
    (aux_sym_319.auxDef_4674 k s)
def auxDef_13973 {ι : Type} [Fintype ι] {n s k : ℕ} (g : ι → Fin (auxDef_4559 ι n s k + 1))
    (m : ι) : Fin (aux_sym_319.auxDef_4559 ι n s k + 1) :=
  (g m).castLE (Nat.succ_le_succ (AuxNs32.aux_sym_6022 _ _ _))

section listDef_46
variable (ι κ φ : Type) [Fintype ι] [Fintype κ] [Fintype φ] (n s k : ℕ)

structure aux_decl_998 : Prop where
  le : s ≤ k
  pos : 0 < aux_sym_319.auxDef_348 k s
  count : aux_sym_319.auxDef_3219 k s s / AuxNs32.sz k < (aux_sym_319.auxDef_348 k s / 2) ^ Fintype.card (aux_sym_384
      (aux_sym_319.aux_sym_7386 ι κ φ n s))
  theta : 3 ≤ aux_sym_319.auxDef_348 k s * AuxNs32.sz k
  aux_sym_7090 : auxDef_4559 ι n s k < AuxNs32.sz k
  log : (k + 1 : ℝ) * Real.log ((aux_sym_319.aux_sym_9927 (Fintype.card ι) n k s + 2) *
      (k + 1)) + 2 ≤ aux_sym_319.auxDef_13324 k / k * AuxNs32.sz k
  aux_sym_4681 : (k + 2) ^ s * ((1 + (auxDef_4559 ι n s k + 1) ^ Fintype.card ι) + 4) ≤ AuxNs32.sz k

variable {ι κ φ s k}
def nnrealDef_118 (x : auxDef_1677 ι φ s k) (l : ι) : ℝ≥0 := ((max 2 (x.1 l : ℕ) : ℕ) : ℝ≥0) /
    (AuxNs32.sz k : ℝ≥0)
def aux_sym_7156 (x : auxDef_1677 ι φ s k) : aux_sym_319.AuxNs6835 ι κ φ s → ℝ≥0
  | .inl l => nnrealDef_118 x l
  | .inr (.inr (.inr (.inl (_, l)))) => nnrealDef_118 x l
  | _ => 1
def auxDef_12385 (x : auxDef_1677 ι φ s k) (i : Fin s) : ℝ := (x.2.1 i : ℕ) / (AuxNs32.sz k : ℝ)

variable (κ)
open Classical in
def finsetDef_76 (i : Fin s) : aux_sym_7815 (AuxNs4792 (aux_sym_319.AuxNs6835 ι κ φ s) (aux_sym_319.AuxNs395 ι s
    (aux_sym_319.auxDef_4559 ι n s k))) :=
  .listDef_3 (.atom (.t (.inr (.inr (i,
      fun _ => 0))) (aux_sym_319.aux_sym_7844 κ i) (2 * aux_sym_319.auxDef_348 k s)))
    ((Finset.univ : Finset (ι → Fin (auxDef_4559 ι n s k + 1))).toList.map fun g =>
      .atom (.t (.inr (.inr (i, auxDef_13973 g))) (aux_sym_319.aux_sym_7844 κ i) (2 * aux_sym_319.auxDef_348
          k s)))

open Classical in
def nnrealDef_105 (x : auxDef_1677 ι φ s k) (i : Fin s) : aux_sym_319.AuxNs6835 ι κ φ s → ℝ≥0 := fun l =>
    if l ∈ aux_sym_319.aux_sym_7844 κ i then aux_sym_7156 x l else 0

open Classical in
def finsetDef_35 (x : auxDef_1677 ι φ s k) (i : Fin s) (Pre : aux_sym_7815 (AuxNs4792 (aux_sym_319.AuxNs6835 ι κ φ s)
    (aux_sym_319.AuxNs395 ι s
    (aux_sym_319.auxDef_4559 ι n s k)))) :
    AuxNs441 (aux_sym_319.AuxNs6835 ι κ φ s) (aux_sym_319.AuxNs395 ι s (aux_sym_319.auxDef_4559 ι n s k)) where
  z := .inr (.inl i)
  T := aux_sym_319.aux_sym_7844 κ i
  θ := aux_sym_319.auxDef_348 k s
  ω := nnrealDef_105 κ x i
  γ := aux_sym_319.auxDef_1037 k s (i + 1) (auxDef_12385 x i)
  pl := ((Finset.univ : Finset φ).toList.filter fun f => x.2.2.2 i f).map fun f =>
    { ϖ := .inr (.inr (.inl (i, f))), g := aux_sym_319.auxDef_11084 k s (i + 1) (x.2.2.1 i f), P :=
        Pre ⊓ finsetDef_76 κ n i ⊓ aux_sym_319.auxDef_7834 κ n }

def auxDef_9583 (x : auxDef_1677 ι φ s k) : ℕ → aux_sym_7815 (AuxNs4792 (aux_sym_319.AuxNs6835 ι κ φ s)
    (aux_sym_319.AuxNs395 ι s (aux_sym_319.auxDef_4559 ι n s k)))
  | 0 => aux_sym_319.auxDef_7834 κ n
  | j + 1 => if h : j < s then auxDef_9583 x j ⊓ (finsetDef_35 κ n x ⟨j, h⟩ (auxDef_9583 x j)).K (.inl
      ()) else auxDef_9583 x j

def auxDef_14131 (x : auxDef_1677 ι φ s k) (i : Fin s) : aux_sym_7815 (AuxNs4792 (aux_sym_319.AuxNs6835 ι κ φ s)
    (aux_sym_319.AuxNs395 ι s
    (aux_sym_319.auxDef_4559 ι n s k))) :=
  (finsetDef_35 κ n x i (auxDef_9583 κ n x i)).K (.inl ())

variable (ι φ s k)
open Classical in
def listDef_46 (x : auxDef_1677 ι φ s k) : AuxNs4834 where
  ι := aux_sym_319.AuxNs6835 ι κ φ s
  V := aux_sym_319.AuxNs395 ι s (aux_sym_319.auxDef_4559 ι n s k)
  fin := inferInstance
  dec := aux_sym_319.h_step_34270 ι κ φ s
  k := AuxNs32.sz k
  n := n
  dep := aux_sym_319.aux_sym_7386 ι κ φ n s
  τ := aux_sym_7156 x
  o := .inl ()
  small := {v | ∀ i, v ≠ .inr (.inl i)}
  rules := (List.finRange s).map fun i => finsetDef_35 κ n x i (auxDef_9583 κ n x i)
end listDef_46

end aux_sym_4781.AuxNs6241
