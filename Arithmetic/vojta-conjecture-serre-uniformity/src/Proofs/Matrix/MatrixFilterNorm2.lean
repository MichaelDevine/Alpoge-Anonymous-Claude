module

public import Proofs.Matrix.MatrixFilterExp
import Proofs.Matrix.MatrixEnnreal2
import Proofs.Measure.MeasureIntegrableIntegralEq5
import Proofs.Matrix.MatrixEnnrealNnrealLe2

@[expose] public section

open Finset Filter Topology
open scoped NNReal ENNReal
noncomputable section
namespace aux_sym_4249.AuxNs65
open aux_sym_10020
variable {r : aux_sym_9784 (aux_sym_1917 auxDef_9505) (aux_sym_1917 auxDef_9505)}

theorem of_finset_lem_146 (I : Finset auxDef_9505) : AuxNs2717 I aux_sym_1917.aux_sym_256 := AuxNs6898.of_finset_lem_146 I
theorem AuxNs2717.aux_decl_870 {I : Finset auxDef_9505} {x : aux_sym_1917 auxDef_9505} (h : AuxNs2717 I x) (y : ℝ) : AuxNs2717 I (aux_decl_870 x y) := AuxNs6898.aux_lem_3610 h y
theorem AuxNs2717.add {I I' : Finset auxDef_9505} {x x' : aux_sym_1917 auxDef_9505} (h : AuxNs2717 I x) (h' : AuxNs2717 I' x') : AuxNs2717 (I ∪ I') (x.add x') :=
  AuxNs6898.aux_lem_10582 h h'
theorem AuxNs2717.mono {I J : Finset auxDef_9505} {x : aux_sym_1917 auxDef_9505} (h : AuxNs2717 I x) (aux_sym_5952 : I ⊆ J) : AuxNs2717 J x := AuxNs6898.aux_lem_9189 h aux_sym_5952
theorem AuxNs2717.move {I : Finset auxDef_9505} {x : aux_sym_1917 auxDef_9505} (h : AuxNs2717 I x) {g : Equiv.Perm (auxDef_77 auxDef_9505)} (hg : Renaming g I) :
    AuxNs2717 I (x.move g) := AuxNs6898.aux_lem_3909 h hg
theorem aux_sym_627 (x : aux_sym_1917 auxDef_9505) : x.add aux_sym_1917.aux_sym_256 = x ∧ aux_sym_1917.aux_sym_256.add x = x := AuxNs6898.aux_eq_lem_168 x
theorem aux_sym_8125 (x x' : aux_sym_1917 auxDef_9505) (y : ℝ) : aux_decl_870 (x.add x') y = (aux_decl_870 x y).add (aux_decl_870 x' y) := AuxNs6898.aux_sym_8125 x x' y
theorem AuxNs2717.of_finset_lem_24 {I : Finset auxDef_9505} {x : aux_sym_1917 auxDef_9505} (h : AuxNs2717 I x) : aux_sym_1917.AuxNs6159 I x x := AuxNs6898.aux_lem_15274 h.2
theorem aux_sym_4642 (I : Finset auxDef_9505) (x : aux_sym_1917 auxDef_9505) : 0 ≤ aux_sym_1917.aux_sym_4755 I x x :=
  AuxNs6898.aux_sym_4642 I x

namespace AuxNs2687
variable (h : AuxNs2687 r) (ρ : AuxNs2179 r)
include h

private theorem aux_sym_227 {I : Finset auxDef_9505} {x : aux_sym_1917 auxDef_9505} (hx : AuxNs2717 I x) :
    AuxNs1711 r (fun _ : Bool => aux_decl_870 x) (fun _ => aux_decl_870 x) fun _ _ => aux_sym_1917.aux_sym_4755 I x x :=
  h.chain I (fun _ => x) (fun _ => hx.1) hx.of_finset_lem_24

theorem aux_nonempty_lem_106 : Nonempty (AuxStruct305 ρ) := by
  classical
  obtain ⟨W⟩ := aux_lem_6461 ρ.M _ _ le_sup_right
    ((AuxNs6898.aux_eq_lem_7330 (h.aux_sym_227 (of_finset_lem_146 ∅)) (fun _ => AuxNs6898.aux_eq_lem_15105 _) (fun _ => AuxNs6898.aux_eq_lem_15105 _) ρ true).trans_ne
      ENNReal.one_ne_top)
  have aux_sym_6511 : ∀ x : aux_sym_1917 auxDef_9505, x.AuxNs423 → AuxNs639 fun b => W.read Unit (auxDef_4415 ρ x 0 b) := fun x hx =>
    let ⟨_, on⟩ := hx.1
    AuxNs6898.aux_lem_832 (h.aux_sym_227 ⟨hx, on⟩) (fun _ => AuxNs6898.aux_eq_lem_15105 _) (fun _ => AuxNs6898.aux_eq_lem_15105 _) W true
  exact ⟨⟨W, fun x => if hx : x.AuxNs423 then .aux_decl_157 _ (aux_sym_6511 x hx) else 0, fun x hx b => by rw [dite_eq_left hx]⟩⟩

variable {ρ} (m : AuxStruct305 ρ)

theorem aux_sym_127 : m.W.N.aux_sym_127 = 1 :=
  AuxNs6898.aux_eq_lem_14889 (h.aux_sym_227 (of_finset_lem_146 ∅)) (fun _ => AuxNs6898.aux_eq_lem_15105 _) (fun _ => AuxNs6898.aux_eq_lem_15105 _) m.W true

theorem aux_sym_7184 {σ κ : Type} [Fintype σ] [Fintype κ] (v : Matrix σ κ ℤ) (x : κ → aux_sym_1917 auxDef_9505) (a : κ → ℝ)
    (g : Equiv.Perm (auxDef_77 auxDef_9505)) (hx : ∀ i, (x i).AuxNs423) (hg : AuxNs4763 g) :
    aux_sym_3844.aux_sym_6360 (matrixISupDef_2 v fun i => (m.F ((x i).move g)).step (a i)) =
      aux_sym_3844.aux_sym_6360 (matrixISupDef_2 v fun i => (m.F (x i)).step (a i)) := by
  have aux_sym_864 : ∀ i, ((x i).move g).AuxNs423 := fun i => by
    obtain ⟨I, on⟩ := (hx i).1
    obtain ⟨J, hg⟩ := hg
    exact ((AuxNs2717.mono ⟨hx i, on⟩ subset_union_left).move (AuxNs2836.aux_lem_29551 hg subset_union_right)).1
  have read : ∀ y : κ → aux_sym_1917 auxDef_9505, (∀ i, (y i).AuxNs423) → aux_sym_3844.aux_sym_6360 (matrixISupDef_2 v fun i => (m.F (y i)).step (a i)) = _ :=
    fun y hy => by
      simp only [fun i => m.step (y i) (hy i)]
      exact AuxNs4112.of_matrix_lem_292 m.W le_sup_right v (fun i => AuxNs6898.aux_lem_20811 ρ _ _ _ _)
        fun i => AuxNs6898.aux_sym_10251 ρ _ (AuxNs6898.aux_eq_lem_15105 _) _ _
  rw [read _ aux_sym_864, read x hx, AuxNs6898.of_matrix_lem_99 h ρ _ hx a hg]

theorem aux_lem_415 : AuxNs1559 aux_sym_1917.AuxNs423 m.F := fun I x x' hx hx' one p q s hp hq hs a b => by
  rw [m.step x hx, m.step x' hx']
  exact AuxNs6898.aux_eq_lem_7263 (h.chain I (fun j => cond j x' x) (Bool.rec hx hx') one) (fun _ => AuxNs6898.aux_eq_lem_15105 _)
    (fun _ => AuxNs6898.aux_eq_lem_15105 _) m.W (j := false) (j' := true) hp hq hs a b

theorem add' (I I' : Finset auxDef_9505) (x x' : aux_sym_1917 auxDef_9505) (hx : x.AuxNs423) (hx' : x'.AuxNs423) (hI : x.AuxNs6217 I)
    (hI' : x'.AuxNs6217 I') (hd : Disjoint I I') : m.F (x.add x') = m.F x ⊞₂ m.F x' := by
  have frame := h.add I I' x x' ⟨hx, hI⟩ ⟨hx', hI'⟩ hd
  have hz := (AuxNs2717.add ⟨hx, hI⟩ ⟨hx', hI'⟩).1
  obtain ⟨σ, hσ⟩ : ∃ σ : ℝ, σ ^ 2 = aux_sym_1917.aux_sym_4755 I x x := ⟨_, Real.sq_sqrt (aux_sym_4642 I x)⟩
  obtain ⟨τ, hτ⟩ : ∃ τ : ℝ, τ ^ 2 = aux_sym_1917.aux_sym_4755 I' x' x' := ⟨_, Real.sq_sqrt (aux_sym_4642 I' x')⟩
  obtain ⟨ν, hν⟩ : ∃ ν : ℝ, ν ^ 2 = σ ^ 2 + τ ^ 2 := ⟨_, Real.sq_sqrt (by positivity)⟩
  rw [← hσ, ← hτ] at frame
  have gram := @AuxNs6898.aux_eq_lem_3734 _ _ _ _ _ _ _ _ _ _ frame (fun _ => AuxNs6898.aux_eq_lem_15105 _) (fun _ => AuxNs6898.aux_eq_lem_15105 _) m.W
  have aux_sym_4166 : aux_sym_6129 (m.F x) (m.F x) = σ ^ 2 :=
    gram (j := 0) (j' := 0) (p := σ) (q := σ) (s := 0) rfl (sq σ).symm (by simp) (m.step x hx) (m.step x hx)
  have h_step_4954 : aux_sym_6129 (m.F x') (m.F x') = τ ^ 2 :=
    gram (j := 1) (j' := 1) (p := τ) (q := τ) (s := 0) rfl (sq τ).symm (by simp) (m.step x' hx') (m.step x' hx')
  have h_step_46350 : aux_sym_6129 (m.F x) (m.F x') = 0 :=
    gram (j := 0) (j' := 1) (p := σ) (q := 0) (s := τ) rfl (mul_zero σ) (by simp) (m.step x hx) (m.step x' hx')
  have xz : aux_sym_6129 (m.F x) (m.F (x.add x')) = σ ^ 2 :=
    gram (j := 0) (j' := 2) (p := σ) (q := σ) (s := τ) rfl (sq σ).symm rfl (m.step x hx) (m.step _ hz)
  have h_step_9056 : aux_sym_6129 (m.F x') (m.F (x.add x')) = τ ^ 2 :=
    gram (j := 1) (j' := 2) (p := τ) (q := τ) (s := σ) rfl (sq τ).symm (add_comm _ _) (m.step x' hx') (m.step _ hz)
  have aux_sym_5578 : aux_sym_6129 (m.F (x.add x')) (m.F (x.add x')) = σ ^ 2 + τ ^ 2 :=
    gram (j := 2) (j' := 2) (p := ν) (q := ν) (s := 0) hν ((sq ν).symm.trans hν) (by simpa using hν)
      (m.step _ hz) (m.step _ hz)
  have norm : aux_sym_2804 (m.F x ⊞₂ m.F x') ^ 2 = σ ^ 2 + τ ^ 2 := by
    rw [aux_eq_lem_15214, ← aux_sym_2604, ← aux_sym_2604, aux_sym_4166, h_step_4954, h_step_46350, mul_zero, add_zero]
  refine aux_eq_lem_16131 ?_ ?_
  · rw [← sq_le_sq₀ (aux_sym_6881 _) (aux_sym_6881 _), norm, ← aux_sym_2604, aux_sym_5578]
  · rw [norm, aux_sym_876, xz, aux_sym_876, h_step_9056]

end AuxNs2687
end aux_sym_4249.AuxNs65
