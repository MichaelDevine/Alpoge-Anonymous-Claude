module

public import Proofs.Submodule.SubmoduleLinearMapTendstoIff2

@[expose] public section

noncomputable section
namespace aux_sym_4249
universe u

namespace aux_sym_3844
variable {R : Type} [CommRing R] {M : aux_sym_3844.{u} R}

theorem aux_lem_12063 {x x' : M.F} (h : aux_sym_6440.aux_sym_9799 x x') {a : ℝ} (ha : x.aux_decl_3 {a} = 0) :
    IsCompl (x.step a) (x'.step (-a)) :=
  h.aux_lem_330 ha
end aux_sym_3844
end aux_sym_4249
