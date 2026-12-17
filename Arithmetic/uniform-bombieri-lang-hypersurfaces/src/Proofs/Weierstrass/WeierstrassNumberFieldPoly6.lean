module
public import Proofs.Weierstrass.WeierstrassNumberFieldPoly9
import Proofs.Calculus.ComplexDerivTendsto4
import Proofs.Weierstrass.WeierstrassComplexDeriv2
import Proofs.Weierstrass.WeierstrassComplexFilter
import Proofs.Weierstrass.WeierstrassComplexAnalytic2

@[expose] public section

namespace AuxNs3019.AuxNs273

open aux_sym_4157 IsDedekindDomain NumberField Real Module UpperHalfPlane Matrix Polynomial
open scoped MatrixGroups Classical NNReal

theorem weierstrass_of_complex_lem_3 (L : PeriodPair) {z t : ℂ} (hz : z ∉ L.lattice)
    (ht : t ∉ L.lattice) (aux_sym_8036 : L.weierstrassP z ≠ L.weierstrassP t) :
    L.weierstrassP (z - t) - L.weierstrassP t =
      (4 * L.weierstrassP t ^ 3 - L.g₂ * L.weierstrassP t - L.g₃) /
          (2 * (L.weierstrassP z - L.weierstrassP t) ^ 2) +
        (12 * L.weierstrassP t ^ 2 - L.g₂) / (4 * (L.weierstrassP z - L.weierstrassP t)) +
        L.derivWeierstrassP z * L.derivWeierstrassP t /
          (2 * (L.weierstrassP z - L.weierstrassP t) ^ 2) := by
  have hmt : -t ∉ L.lattice := fun h => ht (by simpa using neg_mem h)
  have hne' : L.weierstrassP z ≠ L.weierstrassP (-t) := by rwa [PeriodPair.weierstrassP_neg]
  have aux_sym_1264 := aux_lem_28773 aux_sym_6140 aux_lem_20397
    aux_lem_29806 L z (-t) hz hmt hne'
  rw [← sub_eq_add_neg] at aux_sym_1264
  rw [aux_sym_1264, aux_sym_5740, PeriodPair.weierstrassP_neg, PeriodPair.derivWeierstrassP_neg]
  have hd : L.weierstrassP z - L.weierstrassP t ≠ 0 := sub_ne_zero.mpr aux_sym_8036
  have hz2 := L.derivWeierstrassP_sq z hz
  have aux_sym_4050 := L.derivWeierstrassP_sq t ht
  field_simp
  linear_combination (2 : ℂ) * (hz2 + aux_sym_4050)

end AuxNs3019.AuxNs273
