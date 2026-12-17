module

public import Proofs.Matrix.MatrixFilterExp3
import Proofs.Matrix.MatrixEnnreal4
import Proofs.Measure.MeasurableMeasureIntegralEq39
import Proofs.Matrix.MatrixEnnrealNnrealLe4

@[expose] public section

open Finset Filter Topology
open scoped NNReal ENNReal
noncomputable section
namespace aux_sym_4249.AuxNs65
open aux_sym_10020
variable {r : aux_sym_9784 (aux_sym_1917 auxDef_9505) (aux_sym_1917 auxDef_9505)}

theorem of_finset_lem_146 (I : Finset auxDef_9505) : AuxNs2717 I aux_sym_1917.aux_sym_256 := AuxNs6898.of_finset_lem_146 I

theorem AuxNs2717.aux_decl_870 {I : Finset auxDef_9505} {x : aux_sym_1917 auxDef_9505} (h : AuxNs2717 I x) (y : ℝ) : AuxNs2717 I (aux_decl_870 x y) :=
  AuxNs6898.aux_lem_3610 h y

theorem AuxNs2717.add {I I' : Finset auxDef_9505} {x x' : aux_sym_1917 auxDef_9505} (h : AuxNs2717 I x) (h' : AuxNs2717 I' x') :
    AuxNs2717 (I ∪ I') (x.add x') := AuxNs6898.aux_lem_10582 h h'

theorem AuxNs2717.mono {I J : Finset auxDef_9505} {x : aux_sym_1917 auxDef_9505} (h : AuxNs2717 I x) (aux_sym_5952 : I ⊆ J) : AuxNs2717 J x :=
  AuxNs6898.aux_lem_9189 h aux_sym_5952

theorem AuxNs2717.move {I : Finset auxDef_9505} {x : aux_sym_1917 auxDef_9505} (h : AuxNs2717 I x) {g : Equiv.Perm (auxDef_77 auxDef_9505)}
    (hg : Renaming g I) : AuxNs2717 I (x.move g) := AuxNs6898.aux_lem_3909 h hg

theorem aux_sym_627 (x : aux_sym_1917 auxDef_9505) : x.add aux_sym_1917.aux_sym_256 = x ∧ aux_sym_1917.aux_sym_256.add x = x :=
  AuxNs6898.aux_eq_lem_168 x

theorem aux_sym_8125 (x x' : aux_sym_1917 auxDef_9505) (y : ℝ) : aux_decl_870 (x.add x') y = (aux_decl_870 x y).add (aux_decl_870 x' y) :=
  AuxNs6898.aux_sym_8125 x x' y

theorem AuxNs2717.of_finset_lem_24 {I : Finset auxDef_9505} {x : aux_sym_1917 auxDef_9505} (h : AuxNs2717 I x) : aux_sym_1917.AuxNs6159 I x x :=
  AuxNs6898.aux_lem_15274 h.2

theorem aux_sym_4642 (I : Finset auxDef_9505) (x : aux_sym_1917 auxDef_9505) : 0 ≤ aux_sym_1917.aux_sym_4755 I x x :=
  AuxNs6898.aux_sym_4642 I x

private theorem aux_sym_874 {J : Type} {x : J → aux_sym_1917 auxDef_9505} : ∀ j, aux_decl_870 (x j) 0 = aux_sym_1917.aux_sym_256 :=
  fun _ => AuxNs6898.aux_eq_lem_15105 _

namespace AuxNs2687
variable (h : AuxNs2687 r) (ρ : AuxNs2179 r)
include h

private theorem aux_sym_227 {I : Finset auxDef_9505} {x : aux_sym_1917 auxDef_9505} (hx : AuxNs2717 I x) :
    AuxNs1711 r (fun _ : Bool => aux_decl_870 x) (fun _ => aux_decl_870 x) fun _ _ => aux_sym_1917.aux_sym_4755 I x x :=
  h.chain I (fun _ => x) (fun _ => hx.1) hx.of_finset_lem_24

theorem aux_nonempty_lem_106 : Nonempty (AuxStruct305 ρ) := by
  have h0 := aux_sym_227 h (of_finset_lem_146 ∅)
  obtain ⟨W⟩ := aux_lem_6461 ρ.M _ _ le_sup_right
    (by rw [AuxNs6898.aux_eq_lem_7330 h0 aux_sym_874 aux_sym_874 ρ true]; simp)
  classical
  let F : aux_sym_1917 auxDef_9505 → W.N.F := fun x => if hx : x.AuxNs423 then
    aux_sym_6440.aux_decl_157 _ (AuxNs6898.aux_lem_832 (aux_sym_227 h ⟨hx, hx.1.choose_spec⟩) aux_sym_874 aux_sym_874 W true) else 0
  exact ⟨⟨W, F, fun x hx b => by simp [F, hx]⟩⟩

variable {ρ} (m : AuxStruct305 ρ)

theorem aux_sym_127 : m.W.N.aux_sym_127 = 1 := AuxNs6898.aux_eq_lem_14889 (aux_sym_227 h (of_finset_lem_146 ∅)) aux_sym_874 aux_sym_874 m.W true

theorem aux_sym_7184 {σ κ : Type} [Fintype σ] [Fintype κ] (v : Matrix σ κ ℤ) (x : κ → aux_sym_1917 auxDef_9505)
    (a : κ → ℝ) (g : Equiv.Perm (auxDef_77 auxDef_9505)) (hx : ∀ i, (x i).AuxNs423) (hg : AuxNs4763 g) :
    aux_sym_3844.aux_sym_6360 (matrixISupDef_2 v fun i => (m.F ((x i).move g)).step (a i)) =
      aux_sym_3844.aux_sym_6360 (matrixISupDef_2 v fun i => (m.F (x i)).step (a i)) := by
  have hc : ∀ i, ((x i).move g).AuxNs423 := fun i => by
    obtain ⟨I, hI⟩ := (hx i).1
    obtain ⟨J, aux_sym_5952⟩ := hg
    exact ((AuxNs2717.mono ⟨hx i, hI⟩ subset_union_left).move
      (AuxNs2836.aux_lem_29551 aux_sym_5952 subset_union_right)).1
  have read := fun y : κ → aux_sym_1917 auxDef_9505 => AuxNs4112.of_matrix_lem_292 m.W le_sup_right v
    (fun i => AuxNs6898.aux_lem_20811 ρ _ (aux_decl_870 (y i)) 0 (a i))
    (fun i => AuxNs6898.aux_sym_10251 ρ _ (AuxNs6898.aux_eq_lem_15105 (y i)) 0 (a i))
  simp only [m.step _ (hc _), m.step _ (hx _)]
  rw [read, read, AuxNs6898.of_matrix_lem_99 h ρ _ hx a hg]

theorem aux_lem_415 : AuxNs1559 aux_sym_1917.AuxNs423 m.F := by
  intro I x x' hx hx' hI p q s hp hq hs a b
  rw [m.step x hx, m.step x' hx']
  have hF := h.chain I (fun j => cond j x' x) (fun j => by cases j <;> assumption) hI
  exact AuxNs6898.aux_eq_lem_7263 hF aux_sym_874 aux_sym_874 m.W (j := false) (j' := true) hp hq hs a b

theorem add' (I I' : Finset auxDef_9505) (x x' : aux_sym_1917 auxDef_9505) (hx : x.AuxNs423) (hx' : x'.AuxNs423) (hI : x.AuxNs6217 I)
    (hI' : x'.AuxNs6217 I') (hd : Disjoint I I') : m.F (x.add x') = m.F x ⊞₂ m.F x' := by
  have hF := h.add I I' x x' ⟨hx, hI⟩ ⟨hx', hI'⟩ hd
  have hc : ∀ j, (![x, x', x.add x'] j).AuxNs423 := by
    have := (AuxNs2717.add ⟨hx, hI⟩ ⟨hx', hI'⟩).1
    intro j; fin_cases j <;> assumption
  have g := fun j j' p q s hp hq hs => AuxNs6898.aux_eq_lem_3734 hF aux_sym_874 aux_sym_874 m.W (j := j) (j' := j')
    (p := p) (q := q) (s := s) hp hq hs (m.step _ (hc j)) (m.step _ (hc j'))
  have h0 := aux_sym_4642 I x
  have h1 := aux_sym_4642 I' x'
  have h2 := add_nonneg h0 h1
  set u := aux_sym_1917.aux_sym_4755 I x x
  set w := aux_sym_1917.aux_sym_4755 I' x' x'
  have aux_sym_4166 : aux_sym_6129 (m.F x) (m.F x) = u := g 0 0 (√u) (√u) 0 (by simp [h0]) (by simp [h0]) (by simp [h0])
  have aux_sym_6666 : aux_sym_6129 (m.F x') (m.F x') = w := g 1 1 (√w) (√w) 0 (by simp [h1]) (by simp [h1])
    (by simp [h1])
  have aux_sym_797 : aux_sym_6129 (m.F x) (m.F x') = 0 := g 0 1 (√u) 0 (√w) (by simp [h0]) (by simp) (by simp [h1])
  have xz : aux_sym_6129 (m.F x) (m.F (x.add x')) = u := g 0 2 (√u) (√u) (√w) (by simp [h0]) (by simp [h0])
    (by simp [h0, h1])
  have yz : aux_sym_6129 (m.F x') (m.F (x.add x')) = w := g 1 2 (√w) (√w) (√u) (by simp [h1])
    (by simp [h1]) (by simp [h0, h1, add_comm])
  have aux_sym_5578 : aux_sym_6129 (m.F (x.add x')) (m.F (x.add x')) = u + w := g 2 2 (√(u + w)) (√(u + w)) 0
    (by simp [h2]) (by simp [h2]) (by simp [h2])
  have hb : aux_sym_2804 (m.F x ⊞₂ m.F x') ^ 2 = u + w := by
    rw [aux_eq_lem_15214, ← aux_sym_2604, ← aux_sym_2604, aux_sym_4166, aux_sym_6666, aux_sym_797]; ring
  refine aux_eq_lem_16131 ((sq_le_sq₀ (aux_sym_6881 _) (aux_sym_6881 _)).1 ?_) ?_
  · rw [hb, ← aux_sym_2604, aux_sym_5578]
  · rw [hb, aux_sym_876 _ (m.F x), aux_sym_876 _ (m.F x'), xz, yz]

end AuxNs2687
end aux_sym_4249.AuxNs65
