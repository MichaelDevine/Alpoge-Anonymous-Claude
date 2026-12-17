module
public import Proofs.Measure.MeasureZmodPrime176
public import Proofs.Measure.MeasurePolyPrime4
public import Proofs.Measure.MeasureAlgHomZmod6

namespace aux_sym_4249.aux_sym_6157
end aux_sym_4249.aux_sym_6157
open aux_sym_4249.aux_sym_6157

@[expose] public section
open Filter Topology MeasureTheory ProbabilityTheory
open scoped NNReal BigOperators
noncomputable section
namespace aux_sym_4249.aux_sym_6157.aux_sym_4249.AuxNs4096
open _root_.aux_sym_4249
open aux_sym_10020 AuxNs355 aux_sym_1256

section Modules
variable {p m : ℕ}

abbrev aux_sym_10453 (p m : ℕ) : Type := Submodule (ZMod (p ^ (m + 1))) (aux_sym_7019 p m)

def AuxNs3202 (N : aux_sym_10453 p m) : Prop := ∀ᶠ l in atTop, aux_sym_253 l ∈ N

def AuxNs3625 (N : aux_sym_10453 p m) : Prop := N.FG ∨ AuxNs3202 N

def auxDef_5109 (A B : aux_sym_10453 p m) : ℝ := Real.logb p (B.toAddSubgroup.relIndex A.toAddSubgroup)

def aux_sym_192 (g : aux_sym_2902 p m) (N : aux_sym_10453 p m) : aux_sym_10453 p m := N.map g.1.toLinearMap

def aux_decl_292 (a : aux_sym_7019 p m) (j : ℕ) : aux_sym_10453 p m := Submodule.span _ {(p : ZMod (p ^ (m + 1))) ^ (m + 1 - j) • a}

def aux_decl_431 (g : aux_sym_2902 p m) {d : ℕ} (j : Fin d → ℕ) : aux_sym_10453 p m := ⨆ l : Fin d, aux_decl_292 (aux_sym_1256.aux_sym_53 g l) (j l)

def aux_sym_3399 (g : aux_sym_2902 p m) (d : ℕ) : aux_sym_10453 p m := Submodule.span _ (aux_sym_1256.aux_sym_53 g '' Set.Ici d)

def hyp (g : aux_sym_2902 p m) (l : ℕ) : aux_sym_10453 p m := Submodule.span _ (aux_sym_1256.aux_sym_53 g '' {l}ᶜ)

def AuxStruct11 (g : aux_sym_2902 p m) (N : aux_sym_10453 p m) : Prop :=
  ∃ (d : ℕ) (j : Fin d → ℕ), (∀ l, j l ≤ m + 1) ∧ (N = aux_decl_431 g j ∨ N = aux_decl_431 g j ⊔ aux_sym_3399 g d)

def AuxNs6004 (g : aux_sym_2902 p m) (l : ℕ) (N : aux_sym_10453 p m) : Prop := (N.FG ∧ N ≤ hyp g l) ∨ (AuxNs3202 N ∧ aux_sym_1256.aux_sym_53 g l ∈ N)

def submoduleZmodDef (g : aux_sym_2902 p m) (s : ZMod (p ^ (m + 1))) : aux_sym_10453 p m :=
  Submodule.span _ {aux_sym_1256.aux_sym_53 g 0 + s • aux_sym_1256.aux_sym_53 g 1, (p : ZMod (p ^ (m + 1))) • aux_sym_1256.aux_sym_53 g 1}

end Modules

inductive Cone {L : Type} [aux_sym_7861 L] (gen : Set (aux_sym_6440 L)) : aux_sym_6440 L → Prop
  | gen {y} : y ∈ gen → Cone gen y
  | zero : Cone gen 0
  | box {y y'} : Cone gen y → Cone gen y' → Cone gen (y ⊞₂ y')
  | smul {y} (c : ℝ≥0) : Cone gen y → Cone gen (c • y)

def AuxNs285 {L : Type} [aux_sym_7861 L] (y : aux_sym_6440 L) : Prop := y.aux_decl_3 = gaussianReal 0 (aux_sym_2804 y ^ 2).toNNReal

variable {p : ℕ} [Fact p.Prime]

open Classical in
def aux_sym_8347 {M : aux_sym_3844.{0} (aux_sym_7932 p)} (a b c : M.F) (v : OnePoint (aux_sym_7932 p)) : M.F :=
  if v = ((0 : aux_sym_7932 p) : OnePoint (aux_sym_7932 p)) then a else if v = ((1 : aux_sym_7932 p) : OnePoint (aux_sym_7932 p)) then b else c

open Classical in
def auxDef_8627 (p : ℕ) [Fact p.Prime] : Finset (OnePoint (aux_sym_7932 p)) :=
  {((0 : aux_sym_7932 p) : OnePoint (aux_sym_7932 p)), ((1 : aux_sym_7932 p) : OnePoint (aux_sym_7932 p)), OnePoint.infty}

structure AuxStruct90 (m : ℕ) {M : aux_sym_3844.{0} (aux_sym_7932 p)} (κ : ℝ) (ζ : aux_sym_10453 p m → M.F) : Prop where
  mass : M.aux_sym_127 = 1
  pos : 0 < κ
  bot : ζ ⊥ = 0
  top : ζ ⊤ = 0
  mod : ∀ N N', AuxNs3625 N → AuxNs3625 N' → ζ N ⊞₂ ζ N' = ζ (N ⊔ N') ⊞₂ ζ (N ⊓ N')
  fld_1128 : ∀ N N' : aux_sym_10453 p m, N.FG → N'.FG → aux_sym_6129 (ζ N) (ζ N') = κ * auxDef_5109 (N ⊓ N') ⊥
  aux_sym_1507 : ∀ N C : aux_sym_10453 p m, N.FG → AuxNs3202 C → aux_sym_6129 (ζ N) (ζ C) = -(κ * auxDef_5109 N C)
  aux_sym_9702 : ∀ C C' : aux_sym_10453 p m, AuxNs3202 C → AuxNs3202 C' → aux_sym_6129 (ζ C) (ζ C') = κ * auxDef_5109 ⊤ (C ⊔ C')

structure AuxNs5396 (m : ℕ) {M : aux_sym_3844.{0} (aux_sym_7932 p)} (κ : ℝ) (ζ : aux_sym_10453 p m → M.F) : Prop extends AuxStruct90 m κ ζ where
  flat : ∀ g, AuxNs938 {y | Cone (ζ '' {N | AuxStruct11 g N}) y}
  normal : ∀ g y, Cone (ζ '' {N | AuxStruct11 g N}) y → AuxNs285 y
  base : ∀ g, aux_sym_48 p (auxDef_8627 p) (aux_sym_8347 (ζ (.span _ {aux_sym_1256.aux_sym_53 g 0})) (ζ (submoduleZmodDef g 1)) (ζ (.span _ {aux_sym_1256.aux_sym_53 g 1}))) =
    aux_sym_48 p (auxDef_8627 p) (aux_sym_8347 (ζ (submoduleZmodDef g 0)) (ζ (.span _ {aux_sym_1256.aux_sym_53 g 0 + aux_sym_1256.aux_sym_53 g 1})) (ζ (.span _ {aux_sym_1256.aux_sym_53 g 1})))
  zmod_fld_7 : ∀ g (s : ZMod p),
    aux_sym_10283 p (auxDef_8627 p) (aux_sym_8347 (ζ (.span _ {aux_sym_1256.aux_sym_53 g 0})) (ζ (submoduleZmodDef g 1)) (ζ (.span _ {aux_sym_1256.aux_sym_53 g 1}))) (aux_sym_138 p s) =
      ζ (.span _ {aux_sym_1256.aux_sym_53 g 0, aux_sym_1256.aux_sym_53 g 1}) ⊞₂ ζ (submoduleZmodDef g s.val)

structure AuxNs2134 (m : ℕ) (Ω : aux_sym_3844.{0} (aux_sym_7932 p)) (κ : ℝ) where
  act : aux_sym_3844.AuxStruct247 (aux_sym_2902 p m) Ω
  ζ : aux_sym_10453 p m → Ω.F
  aux_sym_8186 : AuxNs5396 m κ ζ
  aux_sym_2144 : ∀ g N, AuxNs3625 N → act.aux_sym_4638 g (ζ N) = ζ (aux_sym_192 g N)
  aux_sym_5985 : ∀ g l j, j ≤ m + 1 → ∃ (M : aux_sym_3844.{0} (aux_sym_7932 p)) (φ : Ω.toAuxStruct26.Hom M.toAuxStruct26) (h : aux_sym_3844.AuxNs2400 φ) (o : M.F),
    aux_sym_6440.aux_sym_9799 (aux_sym_3844.aux_decl_926 φ (h Unit) (ζ (aux_decl_292 (aux_sym_1256.aux_sym_53 g l) j))) o ∧
    ∀ N, (∃ j' ≤ j, N = aux_decl_292 (aux_sym_1256.aux_sym_53 g l) j') ∨ AuxNs6004 g l N →
      aux_sym_6440.AuxNs5301 (aux_sym_3844.aux_decl_926 φ (h Unit) (ζ (aux_decl_292 (aux_sym_1256.aux_sym_53 g l) j))) o (aux_sym_3844.aux_decl_926 φ (h Unit) (ζ N))

variable [NeZero p] {W : zmodPrimeDef_17 p} {n : ℕ}

structure AuxNs338 (ζ : AuxNs1028.AuxNs5297 W n) (κ : ℝ) {σ : Type} (j : σ → ℕ) (E : σ × Bool → aux_sym_1797 → ZMod (p ^ n)) where
  Ω : σ → aux_sym_3844.{0} (aux_sym_7932 p)
  X : ∀ β, AuxNs2134 (j β) (Ω β) κ
  φ : ∀ β, (Ω β).toAuxStruct26.Hom W.M.toAuxStruct26
  aux_sym_6360 : ∀ β, aux_sym_3844.AuxNs2400 (φ β)
  aux_sym_8686 : ∀ β β' N N', β ≠ β' → AuxNs3625 N → AuxNs3625 N' →
    aux_sym_6129 (aux_sym_3844.aux_decl_926 (φ β) (aux_sym_6360 β Unit) ((X β).ζ N)) (aux_sym_3844.aux_decl_926 (φ β') (aux_sym_6360 β' Unit) ((X β').ζ N')) = 0
  zmod_fld_4 : ∀ β (y : ZMod (p ^ n)) (i : Fin n), (i : ℕ) ≤ j β →
    aux_sym_3844.aux_decl_926 (φ β) (aux_sym_6360 β Unit) ((X β).ζ (aux_decl_292 (aux_sym_253 0 + aux_sym_27 p (j β + 1) y • aux_sym_253 1) (i + 1))) =
      ζ (fun _ : Unit => E (β, false) + y • E (β, true)) (Pi.single ((), i) 1)
  aux_sym_10197 : ∀ β (i : Fin n), (i : ℕ) ≤ j β →
    aux_sym_3844.aux_decl_926 (φ β) (aux_sym_6360 β Unit) ((X β).ζ (aux_decl_292 (aux_sym_253 1) (i + 1))) = ζ (fun _ : Unit => E (β, true)) (Pi.single ((), i) 1)

structure AuxNs124 (ζ : AuxNs1028.AuxNs5297 W n) (κ : ℝ) : Prop where
  pos : 0 < κ
  zeta : ∃ κ₁ l, AuxNs1028.ZmodDistNnrealStruct ζ κ κ₁ l
  normal : ∀ {σ : Type} [Fintype σ] [DecidableEq σ] (E : σ → aux_sym_1797 → ZMod (p ^ n)) a,
    AuxNs2909 (fun ω α => E α ω) → AuxNs285 (ζ E a)
  blocks : ∀ {σ : Type} [Fintype σ] [DecidableEq σ] (j : σ → ℕ) (E : σ × Bool → aux_sym_1797 → ZMod (p ^ n)),
    (∀ β, j β < n) → AuxNs2909 (fun ω α => E α ω) → Nonempty (AuxNs338 ζ κ j E)

end aux_sym_4249.aux_sym_6157.aux_sym_4249.AuxNs4096
