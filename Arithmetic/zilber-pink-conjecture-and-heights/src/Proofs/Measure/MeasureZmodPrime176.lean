module

public import Proofs.Measure.MeasureIntegralMatrixEq8
public import Proofs.Measure.MeasureIntegralSubgroup2

namespace aux_sym_4249.aux_sym_6157.aux_sym_4249.aux_sym_1256
export _root_.aux_sym_4249.aux_sym_1256 (aux_sym_5807)
end aux_sym_4249.aux_sym_6157.aux_sym_4249.aux_sym_1256
namespace aux_sym_4249.aux_sym_6157
end aux_sym_4249.aux_sym_6157
open aux_sym_4249.aux_sym_6157

@[expose] public section

open Filter Topology MeasureTheory
open scoped NNReal BigOperators
noncomputable section
namespace aux_sym_4249.aux_sym_6157.aux_sym_4249.aux_sym_1256
open _root_.aux_sym_4249 _root_.aux_sym_4249.aux_sym_1256
open aux_sym_10020 AuxNs355
variable {p : ℕ} [Fact p.Prime] {W : zmodPrimeDef_17 p} {j : ℕ}

def aux_sym_5913 : ℕ ↪ ℕ := ⟨fun l => 2 * l, fun _ _ h => by simpa using h⟩
def auxDef_6369 : ℕ ↪ ℕ := ⟨fun l => 2 * l + 1, fun _ _ h => by simpa using h⟩
abbrev aux_sym_7019 (p j : ℕ) : Type := ℕ →₀ ZMod (p ^ (j + 1))
abbrev aux_sym_2902 (p j : ℕ) := AuxNs4788 (ZMod (p ^ (j + 1)))
abbrev aux_sym_9634 (a : aux_sym_7019 p j) : aux_sym_1797 → ZMod (p ^ (j + 1)) := aux_sym_198 _ aux_sym_5913 a
abbrev aux_sym_253 (l : ℕ) : aux_sym_7019 p j := Finsupp.single l 1
abbrev aux_sym_53 (g : aux_sym_2902 p j) (l : ℕ) : aux_sym_7019 p j := g.1 (aux_sym_253 l)
def auxDef_9214 (ι : ℕ ↪ ℕ) (g : aux_sym_2902 p j) (l : ℕ) : aux_sym_788 := ⟨aux_sym_7793 _ ι g, {aux_sym_225 (p ^ (j + 1)) (ι l)}⟩
def aux_sym_318 (W : zmodPrimeDef_17 p) (ι : ℕ ↪ ℕ) (g : aux_sym_2902 p j) (β : ℕ →₀ ℝ) : W.M.F :=
  aux_sym_4518 β.support fun l => aux_sym_5807 ((auxDef_9214 ι g l).top W) ((auxDef_9214 ι g l).aux_sym_191 W) (β l)
def aux_sym_2010 (G : aux_sym_6687 W j) (g : aux_sym_2902 p j) (s : Finset ℕ) : W.M.F :=
  aux_sym_4518 s fun l => G.up (j + 1) (aux_sym_9634 (aux_sym_53 g l))
def aux_sym_1152 (G : aux_sym_6687 W j) (d : ℕ) : W.M.F := aux_sym_2010 G 1 (Finset.range d)
def aux_decl_715 (p j d : ℕ) (σ : auxDef_4947) : Prop :=
  Renaming σ.1 (finsetDef_233 (p ^ (j + 1)) aux_sym_5913 d ∪ finsetDef_233 (p ^ (j + 1)) auxDef_6369 d) ∧ ∀ l < d,
    aux_decl_574 σ (aux_sym_271 (p ^ (j + 1)) (aux_sym_5913 l)) =
      (fun ω => aux_sym_271 (p ^ (j + 1)) (aux_sym_5913 l) ω + aux_sym_271 (p ^ (j + 1)) (auxDef_6369 l) ω) ∧
    aux_decl_574 σ (aux_sym_271 (p ^ (j + 1)) (auxDef_6369 l)) = aux_sym_271 (p ^ (j + 1)) (auxDef_6369 l)
def auxDef_3612 (p j : ℕ) (u : W.M.F) : Prop := ∃ I, AuxNs6681 I u ∧ ∀ l, aux_sym_225 (p ^ (j + 1)) (auxDef_6369 l) ∉ I
def AuxNs4587 (p j : ℕ) (u : W.M.F) : Prop := ∃ I, AuxNs6681 I u ∧ ∀ l, aux_sym_225 (p ^ (j + 1)) l ∉ I
def finsetDef_341 (p j : ℕ) {Δ : Type} (Z : aux_sym_1797 → Δ) : Prop :=
  ∃ I : Finset aux_sym_247, DependsOn Z (I : Set aux_sym_247) ∧ ∀ l, aux_sym_225 (p ^ (j + 1)) l ∉ I
def auxDef_25 (d : ℕ) (g : aux_sym_2902 p j) (β : ℕ →₀ ℝ) (u : W.M.F) : Prop :=
  auxDef_3612 p j u ∧
    aux_sym_6440.AuxNs5301 ((aux_sym_788.aux_decl_51 (finsetDef_233 (p ^ (j + 1)) aux_sym_5913 d)).top W) (finsetDef_215 W (finsetDef_233 (p ^ (j + 1)) aux_sym_5913 d)) u ∧
    ∀ σ, aux_decl_715 p j d σ → σ • (u ⊞₂ aux_sym_318 W auxDef_6369 g β) = u ⊞₂ aux_sym_318 W auxDef_6369 g β
def AuxNs1563 (G : aux_sym_6687 W j) (g : aux_sym_2902 p j) (β : ℕ →₀ ℝ) (u : W.M.F) : Prop :=
  ∀ᶠ d in atTop, auxDef_25 d g β u ∧ aux_sym_6129 (aux_sym_1152 G d) u = aux_sym_6129 (aux_sym_1152 G d) (aux_sym_318 W aux_sym_5913 g β)
def auxDef_14229 (G : aux_sym_6687 W j) (g : aux_sym_2902 p j) : Set W.M.F := closure {u | ∃ β, AuxNs1563 G g β u}
theorem aux_eq_lem_11921 (W : zmodPrimeDef_17 p) (j : ℕ) :
    ∃ a : AuxStruct247 (aux_sym_2902 p j) W.M, ∀ g y, a.aux_sym_4638 g y = aux_sym_7793 _ aux_sym_5913 g • y :=
  ⟨⟨W.act.aux_sym_254 _, fun _ => W.fld_1840 _⟩, fun _ _ => rfl⟩
def auxDef_8671 (W : zmodPrimeDef_17 p) (j : ℕ) : AuxStruct247 (aux_sym_2902 p j) W.M := (aux_eq_lem_11921 W j).choose
theorem aux_eq_lem_8247 (g : aux_sym_2902 p j) (y : W.M.F) : (auxDef_8671 W j).aux_sym_4638 g y = aux_sym_7793 _ aux_sym_5913 g • y :=
  (aux_eq_lem_11921 W j).choose_spec g y
end aux_sym_4249.aux_sym_6157.aux_sym_4249.aux_sym_1256
