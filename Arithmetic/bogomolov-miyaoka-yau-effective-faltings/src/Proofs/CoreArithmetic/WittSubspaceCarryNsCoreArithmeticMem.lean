module
public import Proofs.WittSubspace.WittSubspaceCarryNsCharPWittSubspaceEq

@[expose] public section

noncomputable section
namespace Arithmetic2.CurveReduction.WittSubspaceCarryNs
open Polynomial
variable {p : ℕ} [Fact p.Prime] {R S : Type*} [CommRing R] [CommRing S]

omit [Fact p.Prime] in
private theorem core_arithmetic_mem_lem_1254 {O : Subring R} {a b : R} (ha : a ∈ O) (hb : b ∈ O) : sumDef_32 p a b ∈ O :=
  O.neg_mem (O.sum_mem fun _ _ => O.mul_mem (O.mul_mem (O.pow_mem ha _) (O.pow_mem hb _)) (natCast_mem O _))

variable (p) in
def coreArithmeticDef_74 (O : Subring R) : Subring (WittSubspaceCarryNs p R) where
  carrier := {u | wittSubspaceDef_76 u ∈ O ∧ coeffDef_92 u ∈ O}
  mul_mem' := by
    intro u v hu core_arithmetic_eq_lem_15176
    change wittSubspaceDef_76 u ∈ O ∧ coeffDef_92 u ∈ O at hu
    change wittSubspaceDef_76 v ∈ O ∧ coeffDef_92 v ∈ O at core_arithmetic_eq_lem_15176
    change wittSubspaceDef_76 (u * v) ∈ O ∧ coeffDef_92 (u * v) ∈ O
    rw [map_mul, witt_subspace_eq_lem_2780]
    exact ⟨O.mul_mem hu.1 core_arithmetic_eq_lem_15176.1, O.add_mem (O.add_mem (O.mul_mem (O.pow_mem hu.1 _) core_arithmetic_eq_lem_15176.2)
      (O.mul_mem (O.pow_mem core_arithmetic_eq_lem_15176.1 _) hu.2)) (O.mul_mem (natCast_mem O _) (O.mul_mem hu.2 core_arithmetic_eq_lem_15176.2))⟩
  one_mem' := by
    change wittSubspaceDef_76 (1 : WittSubspaceCarryNs p R) ∈ O ∧ coeffDef_92 (1 : WittSubspaceCarryNs p R) ∈ O
    rw [map_one, witt_subspace_eq_zero_lem_186]
    exact ⟨O.one_mem, O.zero_mem⟩
  add_mem' := by
    intro u v hu core_arithmetic_eq_lem_15176
    change wittSubspaceDef_76 u ∈ O ∧ coeffDef_92 u ∈ O at hu
    change wittSubspaceDef_76 v ∈ O ∧ coeffDef_92 v ∈ O at core_arithmetic_eq_lem_15176
    change wittSubspaceDef_76 (u + v) ∈ O ∧ coeffDef_92 (u + v) ∈ O
    rw [map_add, witt_subspace_eq_lem_2932]
    exact ⟨O.add_mem hu.1 core_arithmetic_eq_lem_15176.1, O.add_mem (O.add_mem hu.2 core_arithmetic_eq_lem_15176.2) (core_arithmetic_mem_lem_1254 hu.1 core_arithmetic_eq_lem_15176.1)⟩
  zero_mem' := by
    change wittSubspaceDef_76 (0 : WittSubspaceCarryNs p R) ∈ O ∧ coeffDef_92 (0 : WittSubspaceCarryNs p R) ∈ O
    rw [map_zero, witt_coeff_eq_zero_lem_4]
    exact ⟨O.zero_mem, O.zero_mem⟩
  neg_mem' := by
    intro u hu
    change wittSubspaceDef_76 u ∈ O ∧ coeffDef_92 u ∈ O at hu
    change wittSubspaceDef_76 (-u) ∈ O ∧ coeffDef_92 (-u) ∈ O
    rw [map_neg, witt_subspace_eq_lem_1812]
    exact ⟨O.neg_mem hu.1, O.sub_mem (O.neg_mem hu.2) (core_arithmetic_mem_lem_1254 hu.1 (O.neg_mem hu.1))⟩

theorem core_arithmetic_iff_lem_190 {O : Subring R} {u : WittSubspaceCarryNs p R} :
    u ∈ coreArithmeticDef_74 p O ↔ wittSubspaceDef_76 u ∈ O ∧ coeffDef_92 u ∈ O := Iff.rfl

omit [Fact p.Prime] in
theorem core_arithmetic_mem_lem_842 {O : Subring R} {a b : R} (ha : a ∈ O) (hb : b ∈ O) : sumDef_32 p a b ∈ O :=
  core_arithmetic_mem_lem_1254 ha hb

theorem core_arithmetic_mem_lem_120 {O : Subring R} {a : R} (ha : a ∈ O) : witt_teichmuller_prop_lem_4 a ∈ coreArithmeticDef_74 p O := by
  rw [core_arithmetic_iff_lem_190, prime_eq_zero_lem_64, witt_coeff_eq_zero_lem]
  exact ⟨ha, O.zero_mem⟩

theorem core_arithmetic_mem_lem_1100 {O : Subring S} {f : R →+* S} (hf : ∀ a, f a ∈ O) (u : WittSubspaceCarryNs p R) :
    IsTensorLiouvilleEqPred8 f u ∈ coreArithmeticDef_74 p O := by
  rw [core_arithmetic_iff_lem_190, witt_subspace_eq_lem_846, witt_subspace_eq_lem_280]
  exact ⟨hf _, hf _⟩

private theorem core_arithmetic_mem_of_coeff_lem_4 {O : Subring R} {Q : (WittSubspaceCarryNs p R)[X]} (hQ : ∀ i, Q.coeff i ∈ coreArithmeticDef_74 p O)
    {y : WittSubspaceCarryNs p R} (hy : y ∈ coreArithmeticDef_74 p O) : Q.eval y ∈ coreArithmeticDef_74 p O := by
  rw [eval_eq_sum_range]
  exact Subring.sum_mem _ fun i _ => Subring.mul_mem _ (hQ i) (Subring.pow_mem _ hy _)

variable [CharP R p]

theorem core_arithmetic_mem_lem_1076 {O : Subring R} {u v : WittSubspaceCarryNs p R} (hu : u ∈ coreArithmeticDef_74 p O) (h : u * v = 1)
    (core_arithmetic_eq_lem_15176 : wittSubspaceDef_76 v ∈ O) : v ∈ coreArithmeticDef_74 p O := by
  have h0 := congrArg wittSubspaceDef_76 h
  rw [map_mul, map_one] at h0
  have h1 := congrArg coeffDef_92 h
  rw [witt_subspace_eq_lem_2108, witt_subspace_eq_zero_lem_186] at h1
  have deriv_coeff_nat_deg_le_lem_6 : (wittSubspaceDef_76 u * wittSubspaceDef_76 v) ^ p = 1 := by rw [h0, one_pow]
  have hv1 : coeffDef_92 v = -(wittSubspaceDef_76 v ^ p * (wittSubspaceDef_76 v ^ p * coeffDef_92 u)) := by
    linear_combination wittSubspaceDef_76 v ^ p * h1 - coeffDef_92 v * deriv_coeff_nat_deg_le_lem_6
  rw [core_arithmetic_iff_lem_190] at hu ⊢
  rw [hv1]
  exact ⟨core_arithmetic_eq_lem_15176, O.neg_mem (O.mul_mem (O.pow_mem core_arithmetic_eq_lem_15176 _) (O.mul_mem (O.pow_mem core_arithmetic_eq_lem_15176 _) hu.2))⟩

theorem deriv_eq_lem_836 (Q : (WittSubspaceCarryNs p R)[X]) (y : WittSubspaceCarryNs p R) (b : R) :
    Q.eval (y + wittSubspaceDef_42 b) = Q.eval y + wittSubspaceDef_42 (wittSubspaceDef_76 ((derivative Q).eval y) ^ p * b) := by
  have h2 : (wittSubspaceDef_42 b : WittSubspaceCarryNs p R) ^ 2 = 0 := by rw [sq, prime_eq_zero_lem_50]
  rw [eval_add_of_sq_eq_zero Q y _ h2, prime_eq_zero_lem_8]

theorem core_arithmetic_mem_of_deriv_coeff_lem {O : Subring R} {Q : (WittSubspaceCarryNs p R)[X]} (hQ : ∀ i, Q.coeff i ∈ coreArithmeticDef_74 p O)
    {y : WittSubspaceCarryNs p R} (h0 : Q.eval y = 0) (hy : wittSubspaceDef_76 y ∈ O) {c : R} (hc : c ∈ O)
    (h1 : c * wittSubspaceDef_76 ((derivative Q).eval y) = 1) : y ∈ coreArithmeticDef_74 p O := by
  have matrix_linear_eq_of_mvpoly_poly_lem_12 := deriv_eq_lem_836 Q (witt_teichmuller_prop_lem_4 (wittSubspaceDef_76 y)) (coeffDef_92 y)
  rw [witt_subspace_eq_lem_2870, h0] at matrix_linear_eq_of_mvpoly_poly_lem_12
  have hd : wittSubspaceDef_76 ((derivative Q).eval (witt_teichmuller_prop_lem_4 (wittSubspaceDef_76 y))) = wittSubspaceDef_76 ((derivative Q).eval y) := by
    rw [← eval₂_at_apply, ← eval₂_at_apply, prime_eq_zero_lem_64]
  rw [hd] at matrix_linear_eq_of_mvpoly_poly_lem_12
  have he := congrArg coeffDef_92 matrix_linear_eq_of_mvpoly_poly_lem_12
  rw [witt_coeff_eq_zero_lem_4, witt_subspace_eq_lem_1066] at he
  have hE := (core_arithmetic_iff_lem_190.1 (core_arithmetic_mem_of_coeff_lem_4 hQ (core_arithmetic_mem_lem_120 (p := p) hy))).2
  have deriv_coeff_nat_deg_le_lem_6 : (c * wittSubspaceDef_76 ((derivative Q).eval y)) ^ p = 1 := by rw [h1, one_pow]
  have hy1 : coeffDef_92 y = -(c ^ p * coeffDef_92 (Q.eval (witt_teichmuller_prop_lem_4 (wittSubspaceDef_76 y)))) := by
    linear_combination (-c ^ p) * he - coeffDef_92 y * deriv_coeff_nat_deg_le_lem_6
  refine core_arithmetic_iff_lem_190.2 ⟨hy, ?_⟩
  rw [hy1]
  exact O.neg_mem (O.mul_mem (O.pow_mem hc _) hE)

end Arithmetic2.CurveReduction.WittSubspaceCarryNs
