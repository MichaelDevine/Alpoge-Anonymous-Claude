module
public import Proofs.Galois.GaloisNumberFieldMvpoly4

@[expose] public section

noncomputable section
namespace aux_sym_5167.AuxNs105.AuxNs6835.AuxNs276
open Polynomial

namespace AuxNs3920

theorem sum_lem_146 {d : ℕ} (c : ℚ) (u u' : Fin d → ℚ) :
    (∑ i, C ((c • u + u') i) * X ^ (i : ℕ)) =
      c • (∑ i, C (u i) * X ^ (i : ℕ)) + ∑ i, C (u' i) * X ^ (i : ℕ) := by
  simp only [Pi.add_apply, Pi.smul_apply, smul_eq_mul, C_add, C_mul, add_mul, Finset.sum_add_distrib,
    Finset.smul_sum, smul_eq_C_mul, mul_assoc]

end AuxNs3920

theorem aux_lem_29728 : AuxNs3920 := by
  intro F _ _ d x₀ c u u'
  simp only [aux_sym_5167.One.AuxNs336]
  rw [AuxNs3920.sum_lem_146, map_add, map_smul, map_add, map_smul, Algebra.smul_def, eq_ratCast]
  ring

end aux_sym_5167.AuxNs105.AuxNs6835.AuxNs276
