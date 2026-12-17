import Proofs.IntermediateField.IntermediateFieldMatrixDetLe9
import Proofs.MvPolynomial.MvpolyMatrixFinrank28

set_option autoImplicit false
noncomputable section
namespace aux_sym_4729.M
open aux_sym_6671 aux_sym_6671.aux_sym_4702 aux_sym_6671.aux_sym_3000 Matrix
variable {F : ℕ → ℕ} {S : aux_sym_10109} (g : AuxStruct114 F) (sp : aux_sym_5021.auxDef_12405 F) {D : AuxStruct54} {c : aux_sym_3583 D.n ℝ} {𝔱 : aux_sym_5898 D.n} {R : ℕ}
theorem aux_sym_7239 (h : AuxNs3439 F S) : aux_sym_941 F S := fun D _ R e s M l => e ▸ h.nm D M R s l
include sp
theorem aux_sym_3305.aux_sym_1493 (h : aux_sym_3305 D c 𝔱 R) : aux_sym_5021.AuxNs3992 R D c 𝔱 := ⟨h.1, h.2.1, (sp R _ 𝔱 h.1.1 h.1.2.1.1).2 h.2.2.2, aux_sym_5021.aux_sym_1496.1 h.2.2.1⟩
theorem aux_lem_18319 (aux_sym_1168 : aux_sym_5021.aux_sym_5127 F) : aux_sym_10087 F := fun D c 𝔱 R h => (aux_sym_1168.1 D c 𝔱 R (h.aux_sym_1493 sp)).2.2
include g
theorem aux_lem_8347 (h : aux_sym_5021.AuxNs3992 R D c 𝔱) : aux_sym_3305 D c 𝔱 (F R) :=
  ⟨aux_lem_30134 h.1 (g.aux_sym_3 R), h.2.1, aux_lem_25768 (aux_sym_5021.aux_sym_1496.2 h.2.2.2) (g.aux_sym_3 R), (sp R _ 𝔱 h.1.1 h.1.2.1.1).1 h.2.2.1⟩
theorem aux_lem_4570 (aux_sym_8154 : aux_sym_5021.auxDef_1136 F) : auxDef_1136 F := fun D 𝔱 R o h => (aux_sym_8154 D 𝔱 R h.1 (h.aux_sym_1493 sp).2.2.1 o).imp fun _ k =>
  ⟨o, aux_lem_3846 h.2.2.2 (g.aux_sym_3 R), fun i => aux_sym_5021.aux_sym_1496.2 (k.1 i), fun i j => aux_lem_32994 (k.2 i j)⟩
theorem aux_lem_2560 (aux_sym_6786 : aux_sym_5021.auxDef_4967 F) : auxDef_4967 (aux_sym_8270 F) := fun D c 𝔱 R h U r =>
  let ⟨D₁, h_step_7904, φ, z, l, a, b, e, f⟩ := aux_sym_6786 D c 𝔱 U R (h.aux_sym_1493 sp) r
  ⟨D₁, h_step_7904, φ, z, l, (aux_lem_8347 g sp ⟨a, l.one.1.1, b, aux_sym_5021.aux_sym_1496.1 a.2.2⟩).up (g.aux_sym_4537 2), aux_lem_33514 (fun i j => aux_lem_32994 (e i j)) (g.aux_sym_4537 1),
    aux_lem_25768 (aux_sym_5021.aux_sym_1496.2 f) (g.aux_sym_4537 1)⟩
theorem aux_lem_16304 (tr : aux_sym_5021.auxDef_11570 F) (aux_sym_3644 : aux_sym_5021.auxDef_3777 F) : auxDef_3777 (aux_sym_8270 F) := fun D R s => by
  refine ⟨?_, fun k => (aux_sym_3644 D R s k).1.imp fun _ h => (aux_lem_8347 g sp h).up (g.aux_sym_4537 2)⟩
  obtain ⟨y, -, 𝔱, a, b, -, e⟩ := tr D R Set.univ s isOpen_univ (fun _ _ _ _ _ _ => trivial) ⟨_, trivial, mem_connectedComponentIn D.mem⟩
  have le : D.aux_decl_364 y ≤ 𝔱 := sInf_le a.2
  refine ⟨y, ⟨a.1, Submodule.span_eq_bot.2 ?_⟩, aux_lem_25768 (aux_sym_5021.aux_sym_1496.2 e) (g.aux_sym_4537 1)⟩
  rintro _ ⟨x, hx, x', hx', rfl⟩
  exact L.aux_iff_lem_1823.1 (b.ge (le hx')) x (le hx)

end aux_sym_4729.M
