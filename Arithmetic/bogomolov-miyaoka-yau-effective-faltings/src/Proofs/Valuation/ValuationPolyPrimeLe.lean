module
public import Proofs.Valuation.ValuationMvpolyPoly7
public import Proofs.Derivation.DerivationPrime
public import Proofs.IntermediateField.IntermediateFieldDerivationPolyEqZero2

@[expose] public section

noncomputable section
namespace aux_sym_5167.aux_sym_3096
open aux_sym_6463.V AuxNs4718 Polynomial AuxNs2295
open scoped WithZero Polynomial.Bivariate
variable {p : ℕ} [Fact p.Prime] {k K A α : Type} [Field k] [Field K] [Algebra k K] [CommRing A]
  [Algebra (AuxNs2295 p k) A] [CharP K p] [IsAlgClosed k] [aux_sym_6047 k K]

private theorem aux_le_lem_7286 {a b c : ℤᵐ⁰} (hc : c ≠ 0)
    (h : c * a ≤ c * b) : a ≤ b := by
  simpa [inv_mul_cancel_left₀ hc] using mul_le_mul_right h c⁻¹

private theorem exp_le_lem_268 {a b : ℤᵐ⁰} {n : ℤ} (h : WithZero.exp n * a ≤ b) :
    a ≤ WithZero.exp (-n) * b := by
  calc a = (WithZero.exp n)⁻¹ * (WithZero.exp n * a) :=
        (inv_mul_cancel_left₀ WithZero.exp_ne_zero a).symm
    _ ≤ (WithZero.exp n)⁻¹ * b := mul_le_mul_right h _
    _ = WithZero.exp (-n) * b := by rw [WithZero.exp_neg]

namespace AuxNs5611
variable {M : AuxNs5611 p k K A} {E : α → A} {P : aux_sym_360 k K} (hx : auxDef_12956 k M.aux_sym_363) {φ ψ : M.Lift}
include hx

theorem AuxNs19.of_exp_lem_23 (hφ : M.AuxNs19 E P φ)
    (h : P.1 (ψ.aux_decl_293 M.coord - φ.aux_decl_293 M.coord) ≤ WithZero.exp (-(p * aux_sym_10661 k M.aux_sym_363 P))) :
    M.AuxNs19 E P ψ := by
  intro b hb a
  have hd := aux_eq_lem_14274 hx
  have h1 := hφ b hb a
  have hr : P.1 (M.red (E a * Ring.inverse (E b))) ≤ 1 := by
    rw [map_mul, M.aux_eq_lem_13743, map_mul, map_inv₀]
    have aux_sym_989 : P.1 (M.red (E b)) ≠ 0 := (Valuation.ne_zero_iff _).2 hb.1
    calc P.1 (M.red (E a)) * (P.1 (M.red (E b)))⁻¹ ≤ P.1 (M.red (E b)) * (P.1 (M.red (E b)))⁻¹ :=
          mul_le_mul_left (hb.2 a) _
      _ = 1 := mul_inv_cancel₀ aux_sym_989
  have hD := exp_le_lem_329 hx P hr
  have hsub := M.aux_eq_lem_15837 hd φ ψ (E a * Ring.inverse (E b))
  rw [sub_eq_iff_eq_add'] at hsub
  rw [hsub]
  refine Valuation.map_add_le _ h1 ?_
  rw [map_mul, map_pow]
  calc _ ≤ WithZero.exp (aux_sym_10661 k M.aux_sym_363 P) ^ p * WithZero.exp (-(p * aux_sym_10661 k M.aux_sym_363 P)) :=
        mul_le_mul' (pow_le_pow_left' hD p) h
    _ = 1 := by rw [← WithZero.exp_nsmul, ← WithZero.exp_add, nsmul_eq_mul, add_neg_cancel, WithZero.exp_zero]

theorem AuxNs19.aux_lem_490 (hc : M.expDef_55 E P) (hφ : M.AuxNs19 E P φ) (hψ : M.AuxNs19 E P ψ) :
    P.1 (ψ.aux_decl_293 M.coord - φ.aux_decl_293 M.coord) ≤ WithZero.exp (-(p * aux_sym_10661 k M.aux_sym_363 P)) := by
  obtain ⟨z, hz, h_step_24935⟩ := hc
  have hd := aux_eq_lem_14274 hx
  have h1 := ((aux_iff_lem_1147.1 hz) φ hφ).2
  have h2 := ((aux_iff_lem_1147.1 hz) ψ hψ).2
  have hle : P.1 (ψ.aux_decl_293 z - φ.aux_decl_293 z) ≤ 1 := Valuation.map_sub_le _ h2 h1
  rw [M.aux_eq_lem_15837 hd φ ψ z, map_mul, map_pow, h_step_24935, ← WithZero.exp_nsmul, nsmul_eq_mul] at hle
  exact (exp_le_lem_268 hle).trans_eq (mul_one _)

theorem AuxNs19.of_exp_lem_22 (hφ : M.AuxNs19 E P φ) {u : A} (hu : aux_sym_1376 k M.aux_sym_363 (M.red u) ≠ 0)
    (h : P.1 (φ.aux_decl_293 u) ≤ P.1 (aux_sym_1376 k M.aux_sym_363 (M.red u)) ^ p * WithZero.exp (-(p * aux_sym_10661 k M.aux_sym_363 P)))
    (hψ : ψ.aux_decl_293 u = 0) : M.AuxNs19 E P ψ := by
  refine AuxNs19.of_exp_lem_23 hx hφ ?_
  have hd := aux_eq_lem_14274 hx
  have hsub := M.aux_eq_lem_15837 hd ψ φ u
  rw [hψ, sub_zero] at hsub
  rw [hsub, map_mul, map_pow] at h
  have hD : P.1 (aux_sym_1376 k M.aux_sym_363 (M.red u)) ^ p ≠ 0 := pow_ne_zero _ ((Valuation.ne_zero_iff _).2 hu)
  rw [Valuation.map_sub_swap]
  exact aux_le_lem_7286 hD h

theorem AuxNs19.of_exp_lem_20 (hφ : M.AuxNs19 E P φ) {u : A} (hu : u ∈ M.valuationSubalgebraDef E P)
    (h : P.1 (aux_sym_1376 k M.aux_sym_363 (M.red u)) = WithZero.exp (aux_sym_10661 k M.aux_sym_363 P)) (hψ : ψ.aux_decl_293 u = 0) :
    M.AuxNs19 E P ψ := by
  refine AuxNs19.of_exp_lem_22 hx hφ ?_ ?_ hψ
  · intro h0
    rw [h0, map_zero] at h
    exact WithZero.exp_ne_zero h.symm
  · rw [h, ← WithZero.exp_nsmul, ← WithZero.exp_add, nsmul_eq_mul, add_neg_cancel, WithZero.exp_zero]
    exact ((aux_iff_lem_1147.1 hu) φ hφ).2

theorem AuxNs19.aux_sym_1081 (hc : M.expDef_55 E P) (hφ : M.AuxNs19 E P φ) :
    P.1 (M.aux_sym_363 ^ (p - 1) + aux_sym_1376 k M.aux_sym_363 (φ.aux_decl_293 M.coord)) ≤
      WithZero.exp ((1 - (p : ℤ)) * aux_sym_10661 k M.aux_sym_363 P) := by
  obtain ⟨z, hz, h_step_24935⟩ := hc
  have hd := aux_eq_lem_14274 hx
  obtain ⟨h_step_18726, aux_sym_10234⟩ := (aux_iff_lem_1147.1 hz) φ hφ
  have hle : P.1 (M.red z ^ (p - 1) * aux_sym_1376 k M.aux_sym_363 (M.red z) + aux_sym_1376 k M.aux_sym_363 (φ.aux_decl_293 z)) ≤
      WithZero.exp (aux_sym_10661 k M.aux_sym_363 P) := by
    refine Valuation.map_add_le _ ?_ (exp_le_lem_329 hx P aux_sym_10234)
    rw [map_mul, map_pow, h_step_24935]
    exact mul_le_of_le_one_left' (pow_le_one' h_step_18726 _)
  rw [M.aux_lem_28527 _ hd φ z, map_mul, map_pow, h_step_24935, ← WithZero.exp_nsmul, nsmul_eq_mul] at hle
  refine (exp_le_lem_268 hle).trans_eq ?_
  rw [← WithZero.exp_add]
  congr 1
  ring

end AuxNs5611
end aux_sym_5167.aux_sym_3096
