import Proofs.Galois.GaloisIntermediateFieldNumberField
import Proofs.NumberField.NumberFieldPadicFinrankNonempty

namespace AuxNs372.AuxNs119

open NumberField AuxNs1944
variable {K : AuxStruct297}
variable [NumberField K] {w : AuxNs5604 K}

theorem aux_eq_lem_3630 (E : AuxNs79 w) {N q : ℕ} (hw : ¬ aux_sym_4569 w N) {g : RingAut aux_sym_4014} (hg : ringHomPrimeNormDef_7 E.e q g)
    {z : aux_sym_4014} (hz : z ^ N = 1) : g z = z ^ q := by
  rw [E.aux_iff_lem_249, Int.natCast_dvd_natCast] at hw
  by_contra e
  have h1 := hg z (AuxNs5077.norm_eq_lem_83 hw (by rw [← map_pow, hz, map_one])).le
  rw [map_sub] at h1
  exact (AuxNs5077.norm_le_lem_272 hw (by rw [← map_pow, ← map_pow, hz, map_one, map_one])
    (by rw [← map_pow, pow_right_comm, hz, one_pow, map_one])
    fun e' => e (E.e.injective e')).not_gt h1

variable {R M : Type} [CommRing R] [AddCommGroup M] [Module R M] {ρ : Representation R (AuxNs181 K) M}
end AuxNs372.AuxNs119
