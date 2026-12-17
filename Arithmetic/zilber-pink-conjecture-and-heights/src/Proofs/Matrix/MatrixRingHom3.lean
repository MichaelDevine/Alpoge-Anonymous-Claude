import Proofs.Matrix.MatrixRingHom2
import Proofs.IntermediateField.IntermediateFieldDetComplex
import Proofs.PowerSeries.PowerSeriesMatrixIdeal2
set_option synthInstance.maxSize 9999
set_option exponentiation.threshold 999
set_option linter.all false
variable [aux_sym_4729.AuxNs5718.aux_sym_703]
set_option autoImplicit false
noncomputable section
namespace aux_sym_6671.aux_sym_6390
open Matrix MvPowerSeries aux_sym_4504
open Lie (AuxNs120)
def ringHomDef_6 : Prop := AuxNs5224 (h_step_10426 := (aux_sym_4729.Y.aux_sym_326 5)) (Sₜ := aux_sym_4729.Y.AuxStruct232.top) fun {p} e r _ => ∀ m (R R' : Type) [CommRing R] [CommRing R'] (a : AuxStruct76 _ m R) (a' : AuxStruct76 _ m R') (U V : aux_sym_8950 p e.W m) N
  (I : aux_sym_4592 p e.H e.μ e.ringHomDef_149 (4 * N + 1) a U) (I' : aux_sym_4592 p e.H e.μ e.ringHomDef_149 (4 * N + 1) a V) π, ∀ x ∈ AuxNs420 p e.H e.μ e.ringHomDef_149 N,
  ∀ (y : R' →+* V.S) g G' (f : U.S →+* aux_sym_4890 1 e.W) (F : V.S →+* r.O), a.AuxNs149 p e.H e.μ ⊤ → a'.AuxNs149 p e.H e.μ ⊤ → a'.aux_sym_10453 p → I.AuxNs1905 I' π →
    AuxNs120 e.H.L g → AuxNs6441 e.H e.μ g → (∀ d, derivationRingHomSumDef e.H I'.c a' d (RingHom.id _) y (g * x.map V.j)) → aux_sym_7528 p e.H a' I'.c.φ y G' →
    AuxNs4985 I'.c.φ I'.c.G G' (g * x.map V.j) → f.comp U.j = C → F.comp π = r.ι.comp f → AuxNs3229 r.ρ (F.comp y) →
    (∀ i, IsAlgebraic r.ι.range (F (y (a'.t i)))) → (∀ i j, IsAlgebraic r.ι.range (F (g i j))) →
      aux_sym_4191 π (constantCoeff.comp f) (Set.range y ∪ {u | ∃ i j, u = g i j})
end aux_sym_6671.aux_sym_6390
