module
public import Proofs.Ideal.IdealRingHomPrime
public import Proofs.Measure.MeasurePolyFilterEq5

@[expose] public section

noncomputable section
open scoped NNReal
namespace aux_sym_9833.Field
open aux_sym_4249 aux_sym_10020 aux_sym_10033

namespace aux_sym_5890
variable {𝔽 O : Type} [Field 𝔽] [CharZero 𝔽] [CommRing O] [IsDomain O] [Algebra O 𝔽] {M : aux_sym_3844.{0} 𝔽}
  {P : Nat.Primes} {𝔓 : Ideal O} {B : AuxNs281 𝔽 O M P 𝔓} {ι : O →+* aux_sym_7243 P} {R : aux_sym_3844.{0} (aux_sym_7243 P)}
  (Z : aux_sym_5890 B ι R)

def aux_decl_713 (c : AuxStruct209 M) (k : ℕ) (a₀ : ℝ≥0) : AuxNs4528 (primeDef_6 P) R := ((k : ℝ≥0) * a₀)⁻¹ • Z.auxDef_9229 c

theorem nnreal_eq_lem_74 (c : AuxStruct209 M) (k : ℕ) (a₀ : ℝ≥0) (s : OnePoint (aux_sym_7243 P)) :
    (Z.aux_decl_713 c k a₀).aux_sym_347 s = ((k : ℝ≥0) * a₀)⁻¹ • Z.aux_sym_6016 c (aux_sym_283 s) := by
  simp only [aux_decl_713, AuxNs4528.aux_eq_lem_6979, Z.aux_eq_lem_6971]

theorem eq_of_nnreal_lem_409 (c : AuxStruct209 M) (k : ℕ) (a₀ : ℝ≥0) (s : OnePoint (aux_sym_7243 P)) (z : R.F) :
    AuxNs4528.aux_sym_281 s z (Z.aux_decl_713 c k a₀) = AuxNs4528.aux_sym_281 s z (Z.auxDef_9229 c) / ((k : ℝ) * a₀) := by
  rw [aux_decl_713, AuxNs4528.eq_of_nnreal_lem_86, div_eq_inv_mul]
  push_cast
  ring

theorem eq_of_nnreal_lem_68 (c : AuxStruct209 M) (k : ℕ) (a₀ : ℝ≥0) :
    aux_sym_2804 (Z.aux_decl_713 c k a₀) = aux_sym_2804 (Z.auxDef_9229 c) / ((k : ℝ) * a₀) := by
  rw [aux_decl_713, aux_eq_lem_14871, div_eq_inv_mul]
  push_cast
  ring

theorem of_nnreal_lem_184 (c : AuxStruct209 M) (k : ℕ) (a₀ : ℝ≥0) : (Z.aux_decl_713 c k a₀).AuxNs1207 := by
  unfold AuxNs4528.AuxNs1207
  rw [aux_decl_713, AuxNs4528.aux_eq_lem_6298]
  exact ENNReal.mul_ne_top ENNReal.coe_ne_top (Z.aux_le_lem_3709 c).1

theorem eq_of_nnreal_lem_65 (c : AuxStruct209 M) (k : ℕ) (a₀ : ℝ≥0) :
    (Z.aux_decl_713 c k a₀).aux_sym_92 = (Z.auxDef_9229 c).aux_sym_92 / ((k : ℝ) * a₀) := by
  unfold AuxNs4528.aux_sym_92
  rw [aux_decl_713, AuxNs4528.aux_eq_lem_6298, ENNReal.toReal_mul, ENNReal.coe_toReal, div_eq_inv_mul]
  push_cast
  ring

end aux_sym_5890

end aux_sym_9833.Field
