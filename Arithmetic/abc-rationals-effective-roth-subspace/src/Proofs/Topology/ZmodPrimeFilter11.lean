import Proofs.WittVector.WittNumberFieldMvpoly52
import Proofs.Topology.ZmodPrimeTendsto2
import Proofs.General.AuxLemmas405

open Filter Topology
open scoped NNReal
noncomputable section
namespace aux_sym_5167.G
open aux_sym_4249 aux_sym_4249.AuxNs1028
open aux_sym_4249.AuxNs4096 (aux_sym_7815 aux_sym_2678 AuxStruct286)

section h_step_14433
variable {ι : Type} (dep : ι → ℕ)

abbrev aux_sym_788 : Type := AuxNs4096.aux_sym_9450.aux_sym_384 dep

def aux_sym_788.aux_sym_73 {dep : ι → ℕ} (β : aux_sym_788 dep) : ι := β.1.1

def aux_sym_788.aux_decl_404 {dep : ι → ℕ} (β : aux_sym_788 dep) : ℕ := β.1.2

abbrev AuxStruct196 : Type := aux_sym_788 dep × Bool

def aux_sym_53 {A M : Type} [SMul A M] [Add M] (y : ι → A) (E : AuxStruct196 dep → M) : AuxStruct196 dep → M
  | (β, false) => E (β, false) + y (aux_sym_788.aux_sym_73 β) • E (β, true)
  | (β, true) => E (β, true)

def wt {n : ℕ} (s t : aux_sym_788 dep → ℝ≥0) : AuxStruct196 dep × Fin n → ℝ≥0 := fun q =>
  if (q.2 : ℕ) = aux_sym_788.aux_decl_404 q.1.1 then (if q.1.2 then t q.1.1 else s q.1.1) else 0

open Classical in
def aux_sym_5 [Fintype ι] (T : Finset ι) : ℕ := (Finset.univ.filter fun β : aux_sym_788 dep => aux_sym_788.aux_sym_73 β ∈ T).card

structure AuxNs470 (V : Type) where
  y : V
  s : aux_sym_788 dep → ℝ≥0
  t : aux_sym_788 dep → ℝ≥0
  β : ℝ

variable {dep}

def AuxNs470.map {V V' : Type} (f : V → V') (x : AuxNs470 dep V) : AuxNs470 dep V' := ⟨f x.y, x.s, x.t, x.β⟩

def aux_sym_7011 [Fintype ι] [DecidableEq ι] {p : ℕ} [Fact p.Prime] [NeZero p] {W : aux_sym_1256.zmodPrimeDef_17 p}
    {n : ℕ} (ζ : AuxNs1028.AuxNs5297 W n) (E : AuxStruct196 dep → aux_sym_1256.aux_sym_1797 → ZMod (p ^ n)) (σ : ℝ)
    (x : AuxNs470 dep (ι → ZMod (p ^ n))) : W.M.Sub Unit :=
  (ζ (aux_sym_53 dep x.y E) (wt dep x.s x.t)).step (x.β * σ)

def auxDef_14061 {V V' : Type} (f : V → V') : AuxNs4792 ι V → AuxNs4792 ι V'
  | .t z T θ => .t (f z) T θ
  | .c ω γ => .c ω γ

namespace AuxStruct286
variable (dep) (s : AuxStruct286) [Fintype ι] [DecidableEq ι] {V : Type} [Zero V]

def aux_sym_10069 (β : aux_sym_788 dep) (α : ℝ) : AuxNs470 dep V := ⟨0, Pi.single β 1, Pi.single β 1, α⟩

def aux_sym_23 (ω : ι → ℝ≥0) (γ : ℝ) : AuxNs470 dep V := ⟨0, 0, fun β => ω (aux_sym_788.aux_sym_73 β), γ * s.N⟩

def aux_sym_3679 (z : V) (T : Finset ι) (θ : ℝ) : AuxNs470 dep V :=
  ⟨z, fun β => if aux_sym_788.aux_sym_73 β ∈ T then 1 else 0, 0, aux_sym_5 dep T * s.A - θ * s.N⟩

def aux_sym_1920 (β : aux_sym_788 dep) : aux_sym_7815 (AuxNs470 dep V) := .atom (aux_sym_10069 dep β s.A) ⊓ .atom ⟨0, 0, Pi.single β 1, 0⟩

def M : aux_sym_7815 (AuxNs470 dep V) :=
  match (Finset.univ : Finset (aux_sym_788 dep)).toList with
  | [] => .atom ⟨0, 0, 0, s.A⟩
  | β :: l => .listDef_6 (aux_sym_1920 dep s β) (l.map (aux_sym_1920 dep s))

def AuxStruct4 : aux_sym_7815 (AuxNs470 dep V) :=
  M dep s ⊓ .listDef_3 (.atom (aux_sym_23 dep s 1 1)) ((Finset.univ : Finset (aux_sym_788 dep)).toList.map fun β =>
    .atom (aux_sym_10069 dep β (s.A + s.ε * s.N)))

def S : AuxNs4792 ι V → aux_sym_7815 (AuxNs470 dep V)
  | .t z T θ => (M dep s ⊓ .atom (aux_sym_3679 dep s z T θ)) ⊔ AuxStruct4 dep s
  | .c ω γ => (M dep s ⊓ .atom (aux_sym_23 dep s ω γ)) ⊔ AuxStruct4 dep s

end AuxStruct286

end h_step_14433

section Mod
variable {ι : Type} [Fintype ι] [DecidableEq ι] {dep : ι → ℕ} {p : ℕ} [Fact p.Prime] [NeZero p]
  {W : aux_sym_1256.zmodPrimeDef_17 p} {n : ℕ}

def aux_sym_7206 (s : AuxStruct286) (ζ : AuxNs1028.AuxNs5297 W n) (E : AuxStruct196 dep → aux_sym_1256.aux_sym_1797 → ZMod (p ^ n)) (σ : ℝ)
    {V : Type} (y : V → ι → ℤ) (x : aux_sym_7815 (AuxNs4792 ι V)) : W.M.Sub Unit :=
  (x.aux_decl_5 fun a => AuxStruct286.S dep s (auxDef_14061 (fun v l => ((y v l : ℤ) : ZMod (p ^ n))) a)).eval
    (aux_sym_7011 ζ E σ)

end Mod

end aux_sym_5167.G
