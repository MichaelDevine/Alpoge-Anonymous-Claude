import Proofs.Matrix.MatrixZmodPrime11

noncomputable section
namespace aux_sym_5167.aux_sym_10058.aux_sym_8238
open aux_sym_4249 aux_sym_4249.AuxNs4096 aux_sym_5167.aux_sym_10058

namespace AuxNs6172

def aux_decl_13 {α : Type} : aux_sym_7815 α → List α
  | .atom a => [a]
  | .sup x y => aux_decl_13 x ++ aux_decl_13 y
  | .inf x y => aux_decl_13 x ++ aux_decl_13 y

theorem aux_mem_lem_244 {α : Type} (x : aux_sym_7815 α) : x.AuxNs366 (· ∈ aux_decl_13 x) := by
  induction x with
  | atom a => exact List.mem_singleton_self a
  | sup x y ih ih' =>
    exact ⟨ih.mono fun _ h => List.mem_append_left _ h, ih'.mono fun _ h => List.mem_append_right _ h⟩
  | inf x y ih ih' =>
    exact ⟨ih.mono fun _ h => List.mem_append_left _ h, ih'.mono fun _ h => List.mem_append_right _ h⟩

end AuxNs6172

open AuxNs6172 in
theorem aux_lem_26349 (h₁ : AuxNs5194) (h₂ : AuxNs2001) : AuxNs6172 := by
  intro p _ _ W n ζ ξ κ l ι A _ _ _ _ dep Z w σ x hc aux_sym_5944 hw
  obtain ⟨E, hE, aux_sym_3679⟩ := hc.transport (τ := fun _ : Fin (aux_decl_13 x).length => G.AuxStruct196 dep) Z (Matrix.of w)
    (fun i => matrixDef_230 dep ((aux_decl_13 x).get i).y)
    (fun i => G.wt dep ((aux_decl_13 x).get i).s ((aux_decl_13 x).get i).t) aux_sym_5944 hw fun i => (h₁ p dep _ w).1
  refine ⟨E, hE, (h₂ x (fun a => ξ E (matrixDef_230 dep a.y) (G.wt dep a.s a.t))
    (fun a => ξ Z (Matrix.of (G.aux_sym_53 dep a.y w)) (G.wt dep a.s a.t)) (fun a => a.β * σ) ?_).symm⟩
  intro ε hε
  obtain ⟨Φ, -, hΦ, -, -, hn⟩ := aux_sym_3679 ε hε
  refine ⟨(Φ.app Unit : _), fun u => hΦ Unit u, (aux_mem_lem_244 x).mono fun a ha c => ?_⟩
  obtain ⟨i, rfl⟩ := List.get_of_mem ha
  have hi := hn i
  rw [← (h₁ p dep ((aux_decl_13 x).get i).y w).2] at hi
  exact ⟨hi.1 c, hi.2 c⟩

end aux_sym_5167.aux_sym_10058.aux_sym_8238
