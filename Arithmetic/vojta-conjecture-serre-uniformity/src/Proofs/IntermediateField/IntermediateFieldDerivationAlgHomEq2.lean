module
public import Proofs.IntermediateField.IntermediateFieldAlgHomLe

@[expose] public section

noncomputable section

open aux_sym_6463.V IntermediateField
open scoped WithZero

namespace AuxNs4718

variable {k F : Type} [Field k] [IsAlgClosed k] [Field F] [Algebra k F] [aux_sym_6047 k F]

theorem aux_eq_lem_6433 {x t : F} (hx : auxDef_12956 k x) (ht : auxDef_12956 k t) (P : aux_sym_360 k F)
    (h : F) : aux_sym_269 k t P h = aux_sym_269 k x P (h * aux_sym_1376 k x t) := by
  unfold aux_sym_269
  rw [aux_eq_lem_9095 (aux_lem_28459 P) hx t]
  congr 1
  ring

private theorem aux_eq_lem_1644 {x : F} (hx : auxDef_12956 k x) (P : aux_sym_360 k F) (h : F) :
    aux_sym_269 k x P h = aux_sym_269 k P.u P (h * aux_sym_1376 k P.u x) :=
  aux_eq_lem_6433 (aux_lem_28459 P) hx P h

private theorem aux_eq_zero_lem_653 (P : aux_sym_360 k F) {g : F} (hg : P.1 g ≤ 1) :
    aux_sym_269 k P.u P g = 0 :=
  aux_eq_zero_lem_1551 (aux_lem_28459 P) P (by
    rw [aux_eq_lem_14274 (aux_lem_28459 P), mul_one]
    exact hg)

private theorem alg_hom_eq_zero_lem_22 (P : aux_sym_360 k F) (a : k) {n : ℤ} (hn : n ≠ -1) :
    aux_sym_269 k P.u P (algebraMap k F a * P.u ^ n) = 0 := by
  rw [aux_eq_lem_9274 (aux_lem_28459 P), aux_eq_lem_1886]
  simp [hn]

private theorem aux_eq_zero_lem_1379 (P : aux_sym_360 k F) (n : ℕ) :
    ∀ f : F, P.1 (f * P.u ^ n) ≤ 1 → aux_sym_269 k P.u P (aux_sym_1376 k P.u f) = 0 := by
  have hsep := aux_lem_28459 P
  have hu0 : P.u ≠ 0 := P.exp_ne_zero_lem_2.2.2
  induction n with
  | zero =>
    intro f hf
    rw [pow_zero, mul_one] at hf
    exact aux_eq_zero_lem_653 P (aux_le_lem_2068 P hf)
  | succ n ih =>
    intro f hf
    set a := P.ev (f * P.u ^ (n + 1)) with ha
    set g := f - algebraMap k F a * P.u ^ (-((n : ℤ) + 1)) with hg
    have h_step_36715 : P.u ^ (-((n : ℤ) + 1)) * (P.u ^ n * P.u) = 1 := by
      rw [← pow_succ, zpow_neg, show (n : ℤ) + 1 = ((n + 1 : ℕ) : ℤ) by push_cast; ring,
        zpow_natCast, inv_mul_cancel₀ (pow_ne_zero _ hu0)]
    have hgu : g * P.u ^ n * P.u = f * P.u ^ (n + 1) - algebraMap k F a := by
      calc g * P.u ^ n * P.u
          = f * (P.u ^ n * P.u) -
              algebraMap k F a * (P.u ^ (-((n : ℤ) + 1)) * (P.u ^ n * P.u)) := by
            rw [hg]
            ring
        _ = f * P.u ^ (n + 1) - algebraMap k F a := by rw [h_step_36715, ← pow_succ, mul_one]
    have hreg : P.1 (g * P.u ^ n) ≤ 1 := by
      rcases eq_or_ne (g * P.u ^ n) 0 with h0 | h0
      · rw [h0, map_zero]
        exact zero_le
      · have hlt : P.1 (g * P.u ^ n * P.u) < 1 := by
          rw [hgu]
          exact P.aux_lem_12156 hf
        rw [← P.aux_lem_281 (mul_ne_zero h0 hu0), P.aux_lem_136 h0 hu0, P.exp_ne_zero_lem_2.2.1] at hlt
        exact (P.aux_lem_29087 _).1 (by omega)
    have hfg : f = g + algebraMap k F a * P.u ^ (-((n : ℤ) + 1)) := by
      rw [hg, sub_add_cancel]
    have hd : aux_sym_1376 k P.u (algebraMap k F a * P.u ^ (-((n : ℤ) + 1))) =
        algebraMap k F (a * ((-((n : ℤ) + 1) : ℤ) : k)) * P.u ^ (-((n : ℤ) + 1) - 1) := by
      rw [← Algebra.smul_def, Derivation.map_smul, Derivation.leibniz_zpow, aux_eq_lem_14274 hsep,
        smul_eq_mul, mul_one, zsmul_eq_mul, Algebra.smul_def, map_mul, map_intCast]
      ring
    rw [hfg, map_add, aux_eq_lem_8275 hsep, ih g hreg, hd,
      alg_hom_eq_zero_lem_22 P _ (by omega), add_zero]

private theorem aux_eq_zero_lem_1075 (P : aux_sym_360 k F) (f : F) :
    aux_sym_269 k P.u P (aux_sym_1376 k P.u f) = 0 := by
  refine aux_eq_zero_lem_1379 P (-P.aux_sym_61 f).toNat f ?_
  rcases eq_or_ne f 0 with rfl | hf
  · rw [zero_mul, map_zero]
    exact zero_le
  · rw [← P.aux_lem_29087, P.aux_lem_136 hf (pow_ne_zero _ P.exp_ne_zero_lem_2.2.2), ← zpow_natCast, P.aux_eq_lem_11419,
      P.exp_ne_zero_lem_2.2.1]
    omega

theorem aux_eq_lem_7321 {x : F} (hx : auxDef_12956 k x) (P : aux_sym_360 k F) {f : F} (hf : f ≠ 0) :
    aux_sym_269 k x P (aux_sym_1376 k x f / f) = (P.aux_sym_61 f : k) := by
  have hsep := aux_lem_28459 P
  have hu0 : P.u ≠ 0 := P.exp_ne_zero_lem_2.2.2
  set m := P.aux_sym_61 f with hm
  set w := f * P.u ^ (-m) with hw
  have hw0 : w ≠ 0 := mul_ne_zero hf (zpow_ne_zero _ hu0)
  have hwv : P.1 w = 1 := by
    rw [P.aux_eq_lem_12141 hw0, hw, P.aux_lem_136 hf (zpow_ne_zero _ hu0), P.aux_eq_lem_11419, P.exp_ne_zero_lem_2.2.1]
    simp [hm]
  have hfw : f = P.u ^ m * w := by
    rw [hw, ← mul_assoc, mul_comm (P.u ^ m), mul_assoc, ← zpow_add₀ hu0, add_neg_cancel,
      zpow_zero, mul_one]
  have aux_sym_5417 : aux_sym_1376 k P.u f / f =
      aux_sym_1376 k P.u w / w + algebraMap k F (m : k) * P.u ^ (-1 : ℤ) := by
    rw [hfw, Derivation.leibniz, Derivation.leibniz_zpow, aux_eq_lem_14274 hsep, smul_eq_mul,
      smul_eq_mul, smul_eq_mul, mul_one, zsmul_eq_mul, map_intCast, zpow_sub_one₀ hu0,
      zpow_neg_one]
    field_simp
  rw [aux_eq_lem_1644 hx, ← mul_div_right_comm, mul_comm,
    ← aux_eq_lem_9095 hsep hx f, aux_sym_5417, aux_eq_lem_8275 hsep, aux_eq_lem_9274 hsep, aux_eq_lem_1886,
    aux_eq_zero_lem_653 P ?_]
  · simp
  · rw [map_div₀, hwv, div_one]
    exact aux_le_lem_2068 P hwv.le

theorem aux_eq_zero_lem_463 {x : F} (hx : auxDef_12956 k x) (P : aux_sym_360 k F) (f : F) :
    aux_sym_269 k x P (aux_sym_1376 k x f) = 0 := by
  rw [aux_eq_lem_1644 hx, mul_comm, ← aux_eq_lem_9095 (aux_lem_28459 P) hx f]
  exact aux_eq_zero_lem_1075 P f

end AuxNs4718
