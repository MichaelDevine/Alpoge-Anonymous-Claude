module
public import Proofs.Matrix.MatrixTendstoNhdsDefs4
public import Proofs.Matrix.MatrixSubmoduleFilterEq3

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
  exact congrArg W.U (show l = aux_sym_8500.aux_sym_76 l.β ⟨l.x, l.mem, 0⟩ by cases l; simp [aux_sym_8500.aux_sym_76])

theorem eq_of_matrix_lem_372 {ρ κ : Type} [Fintype ρ] [DecidableEq ρ] [Fintype κ] (v : Matrix ρ κ ℤ) (l : κ → aux_sym_8500 Q)
    (aux_sym_6589 : (aux_sym_8500.aux_sym_376 v l).AuxNs91 Q) : AuxStruct26.Sub.aux_decl_369 v (fun i => W.U (l i)) ∈ W.C.L ρ ∧
      W.C.toAuxStruct262.aux_sym_10069 (AuxStruct26.Sub.aux_decl_369 v fun i => W.U (l i)) = f (aux_sym_8500.aux_sym_376 v l) := by
  have hC := aux_sym_223.mem_of_matrix_lem_32 v fun i => W.mem (l i)
  have hvol : ∀ φ, W.C.toAuxStruct262.aux_sym_10069 (W.C.aux_sym_3054 φ (AuxStruct26.Sub.aux_decl_369 v fun i => W.U (l i))) =
      f ((aux_sym_8500.aux_sym_376 v l).aux_sym_3054 φ) := fun φ => by
    rw [W.value]
    show aux_sym_8500.aux_decl_128 f φ v l - _ = _
    rw [aux_sym_8500.aux_eq_lem_58]
    ring
  have hL := aux_sym_223.aux_mem_lem_2742 hC fun φ => by rw [hvol]; exact hf.aux_sym_8186.aux_le_lem_5036 hQ.zero aux_sym_6589 φ
  exact ⟨hL, tendsto_nhds_unique (aux_sym_223.tendsto_nhds_lem_41 hL)
    ((AuxNs144.tendsto_nhds_lem_79 hQ h hf aux_sym_6589).congr fun φ => (hvol φ).symm)⟩

theorem aux_mem_lem_1589 (l : aux_sym_8500 Q) : W.U l ∈ W.C.L Unit := by
  have aux_sym_6589 : (aux_sym_8500.aux_sym_376 (1 : Matrix Unit Unit ℤ) fun _ => l).AuxNs91 Q :=
    aux_sym_10109.aux_lem_4578 (fun _ => l.mem) _
  simpa only [AuxStruct26.Sub.matrix_eq_lem_257] using (eq_of_matrix_lem_372 W 1 (fun _ => l) aux_sym_6589).1

open Classical in
def auxDef_7335 (x : aux_sym_1917 N) : W.C.Sub Unit := if hx : Q x then W.U ⟨x, hx, 0⟩ else ⊥

theorem aux_eq_lem_356 {x : aux_sym_1917 N} (hx : Q x) : auxDef_7335 W x = W.U ⟨x, hx, 0⟩ := by simp [auxDef_7335, hx]

theorem aux_eq_lem_10918 : auxDef_7335 W aux_sym_1917.aux_sym_256 = W.C.o := by rw [aux_eq_lem_356 W hQ.zero]; exact W.fld_718

theorem aux_lem_23213 : W.C.toAuxStruct262.AuxStruct27 fun p : {x // Q x} × ℝ => W.C.aux_sym_9569 p.2 (auxDef_7335 W p.1.1) := by
  refine ⟨fun p => ?_, fun ι _ S hS ε hε => ?_⟩
  · show W.C.aux_sym_9569 p.2 (auxDef_7335 W p.1.1) ∈ W.C.L Unit
    rw [aux_eq_lem_356 W p.1.2]; exact aux_sym_223.aux_mem_lem_1060 _ (aux_mem_lem_1589 W _)
  obtain ⟨e, he⟩ := W.gen.2 ι S hS ε hε
  obtain ⟨e', aux_sym_7719⟩ := aux_sym_8988.aux_eq_lem_4536 (U := fun p : aux_sym_8500 Q × ℝ => W.C.aux_sym_3054 p.2 (W.U p.1)) (fun a => by
    obtain ⟨d, hd⟩ := aux_sym_8988.aux_sym_475 (fun p : {x // Q x} × ℝ => W.C.aux_sym_9569 p.2 (auxDef_7335 W p.1.1))
      (⟨a.1.x, a.1.mem⟩, -a.1.β) (⟨aux_sym_1917.aux_sym_256, hQ.zero⟩, a.2)
    refine ⟨d, hd.trans ?_⟩
    dsimp only
    rw [aux_sym_223.aux_sym_3054, aux_sym_223.aux_eq_lem_16223, aux_eq_lem_10918, aux_eq_lem_356 W a.1.mem, ← aux_eq_lem_10986 W a.1]) e
  exact ⟨e', by rw [aux_sym_7719]; exact he⟩

def auxDef_4288 : AuxNs5217 Q f where
  T := W.C
  U := auxDef_7335 W
  U_zero := aux_eq_lem_10918 W
  mem _ hx := by rw [aux_eq_lem_356 W hx]; exact W.mem _
  gen := aux_lem_23213 W
  value s hs := by
    have e : (fun i => W.C.aux_sym_9569 (-s.β i) (auxDef_7335 W (s.x i))) = fun i => W.U ⟨s.x i, hs.1 i, s.β i⟩ :=
      funext fun i => by rw [aux_eq_lem_356 W (hs.1 i)]; exact (aux_eq_lem_10986 W ⟨s.x i, hs.1 i, s.β i⟩).symm
    show W.C.toAuxStruct262.aux_sym_10069 (AuxStruct26.Sub.aux_decl_369 s.v fun i => W.C.aux_sym_9569 (-s.β i) (auxDef_7335 W (s.x i))) = f s
    rw [e]; exact (eq_of_matrix_lem_372 W s.v (fun i => ⟨s.x i, hs.1 i, s.β i⟩) hs).2
end AuxNs144

end aux_sym_4249
