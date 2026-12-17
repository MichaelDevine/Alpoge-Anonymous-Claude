module
public import Proofs.Ideal.IdealRingHomFilterEq
public import Proofs.Measure.MeasurePolyTendstoLe3
public import Proofs.Measure.MeasurableMeasureIntegrableEq43

@[expose] public section

noncomputable section
namespace aux_sym_9833.Field
open aux_sym_4249 aux_sym_10020 aux_sym_10033

def primeDef_6 (P : Nat.Primes) : AuxNs1460 (aux_sym_7243 P) :=
  haveI : Fact P.1.Prime := ⟨P.2⟩
  AuxNs1460.aux_decl_111 (aux_sym_7243 P) P.1

theorem aux_eq_lem_560 (P : Nat.Primes) : (primeDef_6 P).Q 0 = 1 := by
  simp [AuxNs1460.Q]

namespace aux_sym_5890
variable {𝔽 O : Type} [Field 𝔽] [CharZero 𝔽] [CommRing O] [IsDomain O] [Algebra O 𝔽] {M : aux_sym_3844.{0} 𝔽}
  {P : Nat.Primes} {𝔓 : Ideal O} {B : AuxNs281 𝔽 O M P 𝔓} {ι : O →+* aux_sym_7243 P} {R : aux_sym_3844.{0} (aux_sym_7243 P)}
  (Z : aux_sym_5890 B ι R)

def auxDef_9229 (c : AuxStruct209 M) : AuxNs4528 (primeDef_6 P) R := (Z.auxDef_5548 c).auxDef_782 (primeDef_6 P) 0

theorem aux_eq_lem_6971 (c : AuxStruct209 M) (s : OnePoint (aux_sym_7243 P)) : (Z.auxDef_9229 c).aux_sym_347 s = Z.aux_sym_6016 c (aux_sym_283 s) := by
  unfold auxDef_9229
  rw [AuxStruct209.aux_eq_lem_3806]
  cases s <;> rfl

theorem aux_eq_lem_3942 (c : AuxStruct209 M) (s : OnePoint (aux_sym_7243 P)) (z : R.F) :
    AuxNs4528.aux_sym_281 s z (Z.auxDef_9229 c) = (Z.auxDef_5548 c).aux_sym_281 (aux_sym_439 s) z := by
  unfold auxDef_9229
  rw [AuxStruct209.aux_eq_lem_4000, aux_eq_lem_560, one_smul, NNReal.coe_one, div_one]
  cases s <;> rfl

theorem aux_le_lem_3709 (c : AuxStruct209 M) : (Z.auxDef_9229 c).AuxNs1207 ∧ (Z.auxDef_9229 c).aux_sym_92 ≤ (Z.auxDef_5548 c).aux_sym_92 := by
  have h := (Z.auxDef_5548 c).aux_le_lem_6552 (Λ := primeDef_6 P) 0
  rw [aux_eq_lem_560, NNReal.coe_one, div_one] at h
  exact h

theorem aux_ne_zero_lem_515 (s : OnePoint (aux_sym_7243 P)) : aux_sym_283 s ≠ 0 := by
  cases s <;> simp [aux_sym_283]

theorem aux_eq_lem_16381 (c : AuxStruct209 M) {p : 𝔽 × 𝔽} (hp : p ≠ 0) : (Z.auxDef_9229 c).aux_decl_3 = (c.aux_sym_347 p).aux_decl_3 := by
  rw [← AuxNs4528.aux_lem_27678 (Z.auxDef_9229 c) OnePoint.infty, aux_eq_lem_6971]
  exact Z.aux_eq_lem_7280 c (aux_ne_zero_lem_515 _) hp

theorem aux_eq_lem_10174 (c : AuxStruct209 M) {p : 𝔽 × 𝔽} (hp : p ≠ 0) : aux_sym_2804 (Z.auxDef_9229 c) = aux_sym_2804 (c.aux_sym_347 p) := by
  rw [← AuxNs4528.aux_eq_lem_8989 (Z.auxDef_9229 c) OnePoint.infty]
  have h : aux_sym_2804 ((Z.auxDef_9229 c).aux_sym_347 OnePoint.infty) ^ 2 = aux_sym_2804 (c.aux_sym_347 p) ^ 2 := by
    rw [aux_sym_6440.integral_eq_lem_94, aux_sym_6440.integral_eq_lem_94, AuxNs4528.aux_lem_27678, Z.aux_eq_lem_16381 c hp]
  exact (pow_left_inj₀ dist_nonneg dist_nonneg two_ne_zero).1 h

end aux_sym_5890
end aux_sym_9833.Field
