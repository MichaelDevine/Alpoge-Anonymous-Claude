import Mathlib
import Reductions.Scheme.SchemeSheafMvpolyEq9
import Reductions.Scheme.SchemeSheafSubmodule
import Reductions.Scheme.SchemeSheafRingHom22
import Reductions.Scheme.SchemeSheafRingHom10
import Reductions.Scheme.SchemeSheafListDefs4
import Reductions.Scheme.SchemeSheafList60
import Reductions.Scheme.SchemeSheafIdeal8

universe u

open CategoryTheory AlgebraicGeometry

namespace AuxNs6572

theorem of_sheaf_ring_hom_lem_9 (T : AuxNs6492.{u}) (hV : T.AuxNs91)
    (K : Type u) [Field K] (f : T.base →+* K)
    (E' : List (T.aux_sym_125 K f).scheme.IdealSheafData) (m : ℕ) :
    aux_sym_2398 ((T.aux_sym_125 K f).aux_sym_5079 E').ideal m =
      (ringHomDef_27 T K f) ⁻¹' aux_sym_2398 T.ideal m := by
  have : CharZero T.base := hV.charZero
  have : CharZero K := (RingHom.charZero_iff f.injective).mp hV.charZero
  have : AlgebraicGeometry.Smooth T.aux_sym_535 := hV.smooth
  exact scheme_comap_of_sheaf_lem_18 T.aux_sym_535 (CommRingCat.ofHom f) T.ideal m

end AuxNs6572
