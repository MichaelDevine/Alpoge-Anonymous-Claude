import Proofs.Scheme.SchemePolyComplex
import Proofs.Matrix.MatrixTraceSubmodule14
import Proofs.Scheme.SchemeNumberFieldMvpoly9

set_option autoImplicit false
noncomputable section
namespace AuxNs893.S
open aux_sym_9078 aux_sym_2832 aux_sym_2832.aux_sym_3964
open aux_sym_3620 (aux_sym_6058 E aux_sym_8248 Le)
attribute [local irreducible] aux_sym_3620.E aux_sym_3620.aux_sym_8248

theorem aux_lem_17724 {g R : ℕ} (hR : aux_sym_6058 R) (h : g ≤ R) : aux_sym_9078.N.aux_sym_27 g ≤ E 1 R := by
  have a : Le 0 R g := .aux_decl_256 h
  have n : ∀ a, a ≤ 9 → Le 0 R a := fun a h => .aux_lem_283 (by omega)
  have n1 := n 1 (by omega)
  have aux_sym_6544 := n 2 (by omega)
  exact aux_sym_3620.aux_sym_10407 hR ((aux_sym_255 aux_sym_6544 (aux_sym_255 (aux_sym_255 (aux_sym_6979 (ad a n1) aux_sym_6544) (aux_sym_6979 (n 4 (by omega)) a))
    (ad (aux_sym_6979 (ad aux_sym_6544 (aux_sym_255 (aux_sym_255 aux_sym_6544 (aux_sym_6979 a aux_sym_6544)) (aux_sym_6979 aux_sym_6544 a))) a) n1))).mono (by norm_num))

theorem aux_lem_19148 (aux_sym_1009 : aux_sym_9078.N.aux_sym_7693) (h : traceSubmoduleComplexDef_2) : auxDef_3834 := fun g M lv r R aux_sym_8806 => by
  have hR : aux_sym_6058 R := (lv.aux_decl_868.E 95).mono aux_sym_8806.1
  have hg : g ≤ R := (Nat.le_add_right _ _).trans aux_sym_8806.2
  obtain ⟨e, e1, e2⟩ := h g r (1 / aux_sym_9078.N.aux_sym_27 g) (by unfold aux_sym_9078.N.aux_sym_27; positivity) (E 1 R) (hR.E 1) (aux_sym_3620.aux_sym_8093 1 hg)
    (aux_sym_3620.aux_sym_8093 1 ((Nat.le_add_left _ _).trans aux_sym_8806.2)) (by rw [one_div, inv_inv]; exact Nat.cast_le.2 (aux_lem_17724 hR hg))
  rw [aux_sym_3620.aux_eq_lem_9873] at e1
  refine ⟨e, e1.trans (aux_sym_3620.aux_le_lem_9176 (by norm_num) R), fun 𝔥 T N a b c => ?_⟩
  obtain ⟨H, _, d1, d2, -⟩ := e2 𝔥 T N ⟨a.1, (aux_sym_1009 g).2 _ a.2.1, a.2.2⟩ b c
  exact ⟨H, fun k i j => (d1 k i j).1, d2⟩

theorem aux_lem_5606 (f : aux_sym_3620.aux_sym_4831) (G : AuxStruct184) (l : aux_sym_3875) (b : aux_sym_10213) (aux_sym_1009 : aux_sym_9078.N.aux_sym_7693) (aux_sym_7426 : auxDef_9242) (cn : mvpolyComplexDistDef_10) (al : schemeFinrankDef_2 6)
    (ms : traceSubmoduleComplexDef_2) : auxDef_13382 := aux_lem_21109 f G l b aux_sym_1009 aux_sym_7426 cn (fun g M h r 𝔲 D => (al g M h r 𝔲 D).1) (aux_lem_19148 aux_sym_1009 ms)

end AuxNs893.S
