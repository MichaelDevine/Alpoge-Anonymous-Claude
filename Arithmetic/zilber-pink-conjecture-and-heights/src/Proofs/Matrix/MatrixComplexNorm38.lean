import Proofs.Matrix.MatrixDetSubmodule19

set_option autoImplicit false
noncomputable section
namespace aux_sym_6671.L
open Matrix Complex Finset Topology
open NormedSpace (exp)
variable {n : ℕ} {D : AuxStruct54} {y b : aux_sym_3583 D.n ℝ} {w : aux_sym_3583 D.n ℂ}

theorem aux_lem_7866 : N.auxDef_10148 := fun D y h H m => by
  have p := aux_sym_10142 h
  obtain ⟨c⟩ := aux_nonempty_lem_25 (aux_lem_13689 p) (((aux_iff_lem_1958 p).1 m).sym p)
  obtain ⟨t, t1, o, k⟩ := spec p ((aux_iff_lem_1958 p).1 m) c
  let σ : Fin t.card ≃ t := Fin.revPerm.trans (t.orderIsoOfFin rfl).toEquiv
  have o' : aux_sym_9333 D.L y fun i => c.E (σ i) *ᵥ y := ⟨fun i j => ⟨(o.aux_sym_1126 _ _).1, fun d => (o.aux_sym_1126 _ _).2 (σ.injective.ne d)⟩, fun i => by
    rw [σ.sum_comp fun a => c.E a *ᵥ y + aux_sym_2332 D.L y *ᵥ c.E a *ᵥ y]; exact o.aux_sym_5108 _, fun i => o.sl2 _⟩
  exact ⟨_, _, fun i => σ i, fun i j d => (t.orderIsoOfFin rfl).strictMono (Fin.rev_lt_rev.2 d), fun i => t1 _ (σ i).2,
    ⟨o'.aux_sym_1126, o'.aux_sym_5108, o'.sl2, o'.aux_sym_209 p⟩, k.trans ((σ.sum_comp _).symm.trans (sum_congr rfl fun i _ => by
      rw [aux_decl_24, smul_smul, mul_comm]; rfl))⟩


end aux_sym_6671.L
