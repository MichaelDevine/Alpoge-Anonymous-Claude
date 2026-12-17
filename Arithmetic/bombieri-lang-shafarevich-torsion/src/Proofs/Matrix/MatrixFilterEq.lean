module

public import Proofs.Matrix.MatrixTendstoNhdsDefs
public import Proofs.Matrix.MatrixSubmoduleFilterEq

@[expose] public section

open Filter Topology Matrix
open scoped BigOperators
noncomputable section
namespace aux_sym_4249

variable {N : Type} [AuxClass N] [DecidableEq N] {Q : aux_sym_1917 N → Prop} {J f : auxDef_6965 N} {Δ : ℕ → auxDef_6965 N}
  {hQ : AuxNs3830 Q} {h : AuxNs6188 Q J Δ} {hf : AuxNs144 Q J f} (W : (hf.auxDef_6115 hQ h).Real)

namespace AuxNs144
theorem aux_eq_lem_10986 (l : aux_sym_8500 Q) : W.U l = W.C.aux_sym_9569 (-l.β) (W.U ⟨l.x, l.mem, 0⟩) := by
  rw [← W.aux_sym_6494]
  exact congrArg W.U (by simp [AuxNs144.auxDef_6115, aux_sym_8500.aux_sym_76])

theorem eq_of_matrix_lem_372 {ρ κ : Type} [Fintype ρ] [DecidableEq ρ] [Fintype κ] (v : Matrix ρ κ ℤ) (l : κ → aux_sym_8500 Q)
    (aux_sym_6589 : (aux_sym_8500.aux_sym_376 v l).AuxNs91 Q) : AuxStruct26.Sub.aux_decl_369 v (fun i => W.U (l i)) ∈ W.C.L ρ ∧
      W.C.toAuxStruct262.aux_sym_10069 (AuxStruct26.Sub.aux_decl_369 v fun i => W.U (l i)) = f (aux_sym_8500.aux_sym_376 v l) := by
  have e : ∀ φ, W.C.toAuxStruct262.aux_sym_10069 (W.C.aux_sym_3054 φ (AuxStruct26.Sub.aux_decl_369 v fun i => W.U (l i))) = f ((aux_sym_8500.aux_sym_376 v l).aux_sym_3054 φ) :=
    fun φ => (W.value φ v l).trans (sub_eq_iff_eq_add.2 (aux_sym_8500.aux_eq_lem_58 φ v l))
  have hL := aux_sym_223.aux_mem_lem_2742 (aux_sym_223.mem_of_matrix_lem_32 v fun i => W.mem (l i))
    fun φ => (hf.aux_sym_8186.aux_le_lem_5036 hQ.zero aux_sym_6589 φ).trans (e φ).ge
  exact ⟨hL, tendsto_nhds_unique ((aux_sym_223.tendsto_nhds_lem_41 hL).congr e) (hf.tendsto_nhds_lem_79 hQ h aux_sym_6589)⟩

theorem aux_mem_lem_1589 (l : aux_sym_8500 Q) : W.U l ∈ W.C.L Unit := by
  have := (eq_of_matrix_lem_372 W 1 (fun _ : Unit => l) (aux_sym_10109.aux_lem_4578 (fun _ => l.mem) _)).1
  rwa [AuxStruct26.Sub.matrix_eq_lem_257] at this

open Classical in
def auxDef_7335 (x : aux_sym_1917 N) : W.C.Sub Unit := if hx : Q x then W.U ⟨x, hx, 0⟩ else ⊥

theorem aux_eq_lem_356 {x : aux_sym_1917 N} (hx : Q x) : auxDef_7335 W x = W.U ⟨x, hx, 0⟩ := dite_eq_left hx

theorem aux_eq_lem_10918 : auxDef_7335 W aux_sym_1917.aux_sym_256 = W.C.o := (aux_eq_lem_356 W hQ.zero).trans W.fld_718

theorem aux_lem_23213 : W.C.toAuxStruct262.AuxStruct27 fun p : {x // Q x} × ℝ => W.C.aux_sym_9569 p.2 (auxDef_7335 W p.1.1) := by
  refine ⟨fun p => aux_sym_223.aux_mem_lem_1060 _ (aux_eq_lem_356 W p.1.2 ▸ aux_mem_lem_1589 W _), fun ι _ S hS ε hε => ?_⟩
  obtain ⟨e, he⟩ := W.gen.2 ι S hS ε hε
  obtain ⟨e', aux_sym_7719⟩ := aux_sym_8988.aux_eq_lem_4536 (V := fun p : {x // Q x} × ℝ => W.C.aux_sym_9569 p.2 (auxDef_7335 W p.1.1))
    (U := fun p : aux_sym_8500 Q × ℝ => W.C.aux_sym_3054 p.2 (W.U p.1)) (fun p => by
      have := aux_sym_8988.aux_sym_475 (fun p : {x // Q x} × ℝ => W.C.aux_sym_9569 p.2 (auxDef_7335 W p.1.1)) (⟨p.1.x, p.1.mem⟩, -p.1.β)
        (⟨_, hQ.zero⟩, p.2)
      rwa [aux_eq_lem_10918, aux_eq_lem_356 W p.1.mem, ← aux_eq_lem_10986, ← AuxStruct26.Sub.aux_eq_lem_16223 W.C.o] at this) e
  exact ⟨e', aux_sym_7719 ▸ he⟩

def auxDef_4288 : AuxNs5217 Q f where
  T := W.C
  U := auxDef_7335 W
  U_zero := aux_eq_lem_10918 W
  mem _ hx := aux_eq_lem_356 W hx ▸ W.mem _
  gen := aux_lem_23213 W
  value s hs := by
    have := (eq_of_matrix_lem_372 W s.v (fun i => ⟨s.x i, hs.1 i, s.β i⟩) hs).2
    simp only [aux_eq_lem_10986 W ⟨_, _, s.β _⟩, ← aux_eq_lem_356] at this
    exact this
end AuxNs144

end aux_sym_4249
