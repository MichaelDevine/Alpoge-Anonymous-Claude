module
public import Proofs.IntermediateField.IntermediateFieldDerivationPolyEq9

@[expose] public section

noncomputable section

open aux_sym_6463.V IntermediateField
open scoped WithZero

namespace AuxNs4718

variable {k F : Type} [Field k] [IsAlgClosed k] [Field F] [Algebra k F] [aux_sym_6047 k F]

omit [IsAlgClosed k] [aux_sym_6047 k F] in
private theorem exp_eq_lem_3 (P : aux_sym_360 k F) (m : ℤ) :
    P.1 (P.u ^ m) = WithZero.exp (-m) := by
  rw [map_zpow₀, P.exp_ne_zero_lem_2.1, ← WithZero.exp_zsmul, smul_eq_mul, mul_neg, mul_one]

private theorem aux_eq_lem_7588 {x : F} (hx : auxDef_12956 k x) (P : aux_sym_360 k F) :
    aux_sym_1376 k P.u x * aux_sym_1376 k x P.u = 1 := by
  rw [← aux_eq_lem_9095 (aux_lem_28459 P) hx, aux_eq_lem_14274 (aux_lem_28459 P)]

private theorem aux_eq_lem_11901 {x : F} (hx : auxDef_12956 k x) (P : aux_sym_360 k F) :
    auxDef_1521 k x P = -P.aux_sym_61 (aux_sym_1376 k x P.u) := by
  have h := aux_eq_lem_7588 hx P
  have h1 : aux_sym_1376 k P.u x ≠ 0 := left_ne_zero_of_mul_eq_one h
  have h2 : aux_sym_1376 k x P.u ≠ 0 := right_ne_zero_of_mul_eq_one h
  have := P.aux_lem_136 h1 h2
  rw [h, ← algebraMap.coe_one (R := k) (A := F), P.alg_hom_eq_zero_lem_20] at this
  rw [auxDef_1521]
  omega

theorem aux_eq_lem_946 {x : F} (hx : auxDef_12956 k x) (P : aux_sym_360 k F) : aux_sym_10661 k x P = auxDef_1521 k x P := by
  have hd : aux_sym_1376 k x ≠ 0 := fun e => by
    simpa [e] using aux_eq_lem_14274 hx
  obtain ⟨W, hW⟩ := exists_of_derivation_lem_6 hd
  have hfin : (Function.support fun P : aux_sym_360 k F => auxDef_1521 k x P).Finite :=
    W.hasFiniteSupport.subset fun Q hQ => by
      simpa [Function.mem_support, hW Q, aux_eq_lem_11901 hx Q] using hQ
  simp only [aux_sym_10661, hfin, ↓reduceDIte, Finsupp.ofSupportFinite_coe]

theorem aux_eq_lem_2051 {x t : F} (hx : auxDef_12956 k x) (ht : auxDef_12956 k t) :
    aux_sym_10661 k t = aux_sym_10661 k x + aux_sym_3308 k (aux_sym_1376 k x t) := by
  ext P
  have h1 : aux_sym_1376 k P.u x ≠ 0 := left_ne_zero_of_mul_eq_one (aux_eq_lem_7588 hx P)
  have h2 : aux_sym_1376 k x t ≠ 0 := (aux_iff_lem_1412 hx).1 ht
  rw [Finsupp.add_apply, aux_eq_lem_946 hx, aux_eq_lem_946 ht, aux_eq_lem_1001, auxDef_1521, auxDef_1521,
    aux_eq_lem_9095 (aux_lem_28459 P) hx, P.aux_lem_136 h1 h2]

omit [IsAlgClosed k] [aux_sym_6047 k F] in
private theorem aux_eq_lem_12318 (P : aux_sym_360 k F) {f : F} (hf : f ≠ 0) :
    ∃ w : F, P.1 w = 1 ∧ f = w * P.u ^ P.aux_sym_61 f := by
  refine ⟨f * P.u ^ (-P.aux_sym_61 f), ?_, ?_⟩
  · rw [map_mul, exp_eq_lem_3, P.aux_eq_lem_12141 hf, neg_neg, ← WithZero.exp_add, neg_add_cancel,
      WithZero.exp_zero]
  · rw [mul_assoc, ← zpow_add₀ P.exp_ne_zero_lem_2.2.2, neg_add_cancel, zpow_zero, mul_one]

theorem aux_le_lem_2068 (P : aux_sym_360 k F) {f : F} (hf : P.1 f ≤ 1) :
    P.1 (aux_sym_1376 k P.u f) ≤ 1 := by
  have := aux_sym_10098 (aux_sym_1376 k P.u) P hf
  rwa [aux_eq_lem_14274 (aux_lem_28459 P), map_one] at this

private theorem alg_hom_lem_39 (P : aux_sym_360 k F) (w : F) (n : ℤ) :
    aux_sym_1376 k P.u (w * P.u ^ n) =
      algebraMap k F (n : k) * w * P.u ^ (n - 1) + P.u ^ n * aux_sym_1376 k P.u w := by
  rw [Derivation.leibniz, Derivation.leibniz_zpow, aux_eq_lem_14274 (aux_lem_28459 P)]
  simp only [smul_eq_mul, zsmul_eq_mul, mul_one, map_intCast]
  ring

theorem exp_le_lem_306 (P : aux_sym_360 k F) {f : F} (hf : f ≠ 0) :
    P.1 (aux_sym_1376 k P.u f) ≤ WithZero.exp (1 - P.aux_sym_61 f) := by
  obtain ⟨w, hw, hfw⟩ := aux_eq_lem_12318 P hf
  conv_lhs => rw [hfw]
  rw [alg_hom_lem_39]
  refine P.1.map_add_le ?_ ?_
  · rw [map_mul, map_mul, hw, mul_one, exp_eq_lem_3, neg_sub]
    exact mul_le_of_le_one_left' (alg_hom_le_lem_19 P _)
  · rw [map_mul, exp_eq_lem_3]
    exact (mul_le_of_le_one_right' (aux_le_lem_2068 P hw.le)).trans
      (WithZero.exp_le_exp.2 (by omega))

theorem aux_ne_zero_lem_743 (P : aux_sym_360 k F) {f : F} (hf : f ≠ 0) (hn : (P.aux_sym_61 f : k) ≠ 0) :
    aux_sym_1376 k P.u f ≠ 0 ∧ P.aux_sym_61 (aux_sym_1376 k P.u f) = P.aux_sym_61 f - 1 := by
  obtain ⟨w, hw, hfw⟩ := aux_eq_lem_12318 P hf
  have h1 : P.1 (algebraMap k F (P.aux_sym_61 f : k) * w * P.u ^ (P.aux_sym_61 f - 1)) =
      WithZero.exp (1 - P.aux_sym_61 f) := by
    rw [map_mul, map_mul, hw, mul_one, exp_eq_lem_3, neg_sub, P.2.2 _ hn, one_mul]
  have h2 : P.1 (P.u ^ P.aux_sym_61 f * aux_sym_1376 k P.u w) < WithZero.exp (1 - P.aux_sym_61 f) := by
    rw [map_mul, exp_eq_lem_3]
    exact (mul_le_of_le_one_right' (aux_le_lem_2068 P hw.le)).trans_lt
      (WithZero.exp_lt_exp.2 (by omega))
  have aux_sym_6589 : P.1 (aux_sym_1376 k P.u f) = WithZero.exp (1 - P.aux_sym_61 f) := by
    conv_lhs => rw [hfw]
    rw [alg_hom_lem_39, P.1.map_add_eq_of_lt_left (h1 ▸ h2), h1]
  have h0 : aux_sym_1376 k P.u f ≠ 0 := fun e => by
    rw [e, map_zero] at aux_sym_6589
    exact WithZero.exp_ne_zero aux_sym_6589.symm
  refine ⟨h0, ?_⟩
  rw [aux_sym_360.aux_sym_61, aux_sym_6589, WithZero.log_exp]
  omega

end AuxNs4718
