import Proofs.MvPolynomial.MvpolyPolyPowerSeries18
import Proofs.MvPolynomial.MvpolyMatrixDetLe37
import Proofs.MvPolynomial.MvpolyPolySubmodule42

set_option autoImplicit false
noncomputable section
namespace aux_sym_6671.aux_sym_6390
open aux_sym_4504

instance : E.RingHomAlgHomClass := ⟨MvpolyMatrixNs36.ring_hom_alg_hom_le_lem_3⟩
theorem aux_sym_241 : aux_sym_8539 := fun _ _ _ _ _ _ _ _ _ c h _ a m => E.aux_sym_241 c h a m
theorem ex : aux_sym_9697 := fun _ _ _ _ _ => E.ex
theorem aux_sym_10091 : aux_sym_8415 := fun _ _ _ _ _ _ _ _ _ => E.aux_sym_10091
theorem aux_decl_401 : ringHomSumDef := fun _ _ _ _ => E.aux_decl_401
def aux_sym_8950.aux_sym_7136 {p m : ℕ} {W V : Type} [CommRing W] [CommRing V] (U : aux_sym_8950 p W m) (π : U.S →+* V) (c : AuxNs4262 p V) (h : AuxNs2954 p π) : aux_sym_8950 p W m where
  S := V
  j := π.comp U.j
  t i := π (U.t i)
  pad := c
  aux_sym_4369 := MvPolynomial.comp_eval₂Hom U.j U.t π ▸ E.aux_sym_9612.comp U.aux_sym_4369 h
theorem aux_sym_8389 : auxDef_12116 := fun _ _ _ _ U w => ⟨E.aux_lem_5963 w U.pad U.aux_sym_4369, E.aux_sym_6549 w U.aux_sym_4369, fun _ => E.aux_sym_283 w U.pad U.aux_sym_4369,
  fun f d => E.aux_sym_9054 w U.pad U.aux_sym_4369 f fun z a => d z a trivial,
  fun h => let ⟨_, _, π, a, b, c⟩ := E.aux_decl_367 U.pad.1 h; ⟨U.aux_sym_7136 π a b, π, ⟨rfl, fun _ => rfl⟩, c⟩, E.aux_exists_lem_471 w U.pad U.aux_sym_4369⟩

end aux_sym_6671.aux_sym_6390
