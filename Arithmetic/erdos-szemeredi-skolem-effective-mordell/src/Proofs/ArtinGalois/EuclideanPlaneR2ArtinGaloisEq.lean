import Proofs.ArtinGalois.ArtinGaloisNs2322CoreArithmeticLe
import Proofs.CoreArithmetic.SchemesCurvesNs36CoreArithmeticEq

namespace SchemesCurvesNs36.EuclideanPlaneR2

open NumberField ArtinGaloisNs790
variable {K : AlgClosureLoc10}
variable [NumberField K] {w : ArtinGaloisNs2550 K}

theorem artin_galois_eq_lem_2200 (E : CoreArithmeticNs40 w) {N q : ℕ} (hw : ¬ CoreArithmeticNs1746 w N) {g : RingAut AlgebraicNumbers} (hg : IsNormAbsPrimeLePred E.e q g)
    {z : AlgebraicNumbers} (hz : z ^ N = 1) : g z = z ^ q := by
  rw [E.val_iff_lem_74, Int.natCast_dvd_natCast] at hw
  by_contra e
  have h1 := hg z (ArtinGaloisNs2322.norm_ne_zero_lem_42 hw (by rw [← map_pow, hz, map_one])).le
  rw [map_sub] at h1
  exact (ArtinGaloisNs2322.norm_le_lem_1042 hw (by rw [← map_pow, ← map_pow, hz, map_one, map_one])
    (by rw [← map_pow, pow_right_comm, hz, one_pow, map_one])
    fun e' => e (E.e.injective e')).not_gt h1

variable {R M : Type} [CommRing R] [AddCommGroup M] [Module R M] {ρ : Representation R (CoreArithmeticNs92 K) M}
end SchemesCurvesNs36.EuclideanPlaneR2
