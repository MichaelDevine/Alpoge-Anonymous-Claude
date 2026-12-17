module

public import Proofs.Polynomial.PolyMatrixLogEq3
public import Proofs.Polynomial.PolyMatrixLog3
public import Proofs.Measure.MeasureIntegrableIntegralEq39
public import Proofs.Polynomial.PolyMatrixLogLe2

@[expose] public section

noncomputable section

namespace aux_sym_10207.aux_sym_4778.AuxNs4377

open aux_sym_4249 aux_sym_4249.aux_sym_279 aux_sym_4249.aux_sym_10033 Matrix Polynomial aux_sym_10020 aux_sym_10207.aux_sym_4778

variable {A : aux_sym_279} {k : ℕ} (F : AuxNs5834 A k)

theorem log_finset_ne_lem {a : ℕ} (ha : 1 ≤ a) (hu : ∀ w v, F.u a w v ≠ 0) (c : Fin k) (n : ℕ) :
    Real.log (F.finsetProdDef_33 a c n) = ((2 * n + 1 - n / k : ℕ) : ℝ) * Real.log a +
      ∑ m ∈ (Finset.range n).filter (fun m => F.aux_decl_47 c m ≠ F.aux_decl_47 c n),
        Real.log |((F.node (F.aux_decl_47 c n) - F.node (F.aux_decl_47 c m) : ℤ) : ℝ)| -
      ((2 * F.aux_sym_7579 : ℕ) : ℝ) * ∑ v, Real.log |((F.u a (F.aux_decl_47 c n) v : ℤ) : ℝ)| := by
  have hne1 : ∀ m ∈ (Finset.range n).filter (fun m => F.aux_decl_47 c m ≠ F.aux_decl_47 c n),
      |((F.node (F.aux_decl_47 c n) - F.node (F.aux_decl_47 c m) : ℤ) : ℝ)| ≠ 0 := fun m hm => by
    have h := (Finset.mem_filter.1 hm).2
    have : F.node (F.aux_decl_47 c n) ≠ F.node (F.aux_decl_47 c m) := fun e => h (F.inj e).symm
    exact abs_ne_zero.2 (Int.cast_ne_zero.2 (sub_ne_zero.2 this))
  have hne2 : ∀ v, |((F.u a (F.aux_decl_47 c n) v : ℤ) : ℝ)| ≠ 0 := fun v =>
    abs_ne_zero.2 (Int.cast_ne_zero.2 (hu _ v))
  have ha0 : (a : ℝ) ≠ 0 := Nat.cast_ne_zero.2 (by omega)
  unfold AuxNs5834.finsetProdDef_33
  rw [Real.log_mul (mul_ne_zero (pow_ne_zero _ ha0) (Finset.prod_ne_zero_iff.2 hne1))
      (Finset.prod_ne_zero_iff.2 fun v _ => zpow_ne_zero _ (hne2 v)),
    Real.log_mul (pow_ne_zero _ ha0) (Finset.prod_ne_zero_iff.2 hne1), Real.log_pow,
    Real.log_prod hne1, Real.log_prod (fun v _ => zpow_ne_zero _ (hne2 v))]
  simp only [Real.log_zpow, Finset.mul_sum]
  push_cast
  simp only [neg_mul, Finset.sum_neg_distrib]
  ring

theorem log_finset_le_lem_48 (d : AuxNs273 A) {a : ℕ} (ha : 1 ≤ a) (hu : ∀ w v, F.u a w v ≠ 0) (c : Fin k)
    (n : Fin (k * (2 * F.aux_sym_7579))) :
    ((2 * (n : ℕ) + 1 - (n : ℕ) / k : ℕ) : ℝ) * F.E.aux_sym_7793 (k * (2 * F.aux_sym_7579) - n) * Real.log a +
        F.E.aux_sym_7793 (k * (2 * F.aux_sym_7579) - n) * ∑ m ∈ (Finset.range n).filter (fun m => F.aux_decl_47 c m ≠ F.aux_decl_47 c n),
          Real.log |((F.node (F.aux_decl_47 c n) - F.node (F.aux_decl_47 c m) : ℤ) : ℝ)| -
        ∑ v, Real.log |((F.u a (F.aux_decl_47 c n) v : ℤ) : ℝ)| * F.aux_sym_10288 v n ≤
      F.E.aux_sym_7793 (k * (2 * F.aux_sym_7579) - n) * Real.log (F.finsetProdDef_33 a c n) +
        A.aux_sym_358 (aux_sym_8762 (F.aux_sym_283 a (F.aux_decl_47 c n)) (k * (2 * F.aux_sym_7579) - n)) (F.E.aux_decl_973 (k * (2 * F.aux_sym_7579) - n)) := by
  have he1 : 1 ≤ k * (2 * F.aux_sym_7579) - (n : ℕ) := by have := n.2; omega
  have aux_sym_5187 : k * (2 * F.aux_sym_7579) - (n : ℕ) ≤ 2 * F.E.aux_sym_5734 :=
    calc k * (2 * F.aux_sym_7579) - (n : ℕ) ≤ k * (2 * F.aux_sym_7579) := Nat.sub_le _ _
      _ = 2 * F.E.aux_sym_5734 := by rw [aux_eq_lem_12023]; ring
  obtain ⟨cc, hc1, -, hc3⟩ := log_ennreal_le_lem d F.E (aux_lem_21323 F a (F.aux_decl_47 c n))
    (aux_lem_16534 F ha hu (F.aux_decl_47 c n)) he1 aux_sym_5187
  have hρ : (F.E.aux_sym_7152 (k * (2 * F.aux_sym_7579) - n)).aux_sym_332 = F.E.aux_sym_7793 (k * (2 * F.aux_sym_7579) - n) :=
    F.E.toAuxStruct29.aux_eq_lem_9195 _
  have hlu : ∀ v, 0 ≤ Real.log |((F.u a (F.aux_decl_47 c n) v : ℤ) : ℝ)| := fun v =>
    Real.log_nonneg (by exact_mod_cast Int.one_le_abs (hu _ v))
  have h_step_8070 : ∀ v, ((2 * F.aux_sym_7579 : ℕ) : ℝ) * F.E.aux_sym_7793 (k * (2 * F.aux_sym_7579) - n) - F.aux_sym_10288 v n ≤ cc v := fun v => by
    have h := hc1 v
    rw [F.aux_sym_3438 v, hρ] at h
    simp only [AuxNs5834.aux_sym_10288]
    rw [hρ]
    push_cast
    linarith
  have hsum : ∑ v, Real.log |((F.u a (F.aux_decl_47 c n) v : ℤ) : ℝ)| *
      (((2 * F.aux_sym_7579 : ℕ) : ℝ) * F.E.aux_sym_7793 (k * (2 * F.aux_sym_7579) - n) - F.aux_sym_10288 v n) ≤
      A.aux_sym_358 (aux_sym_8762 (F.aux_sym_283 a (F.aux_decl_47 c n)) (k * (2 * F.aux_sym_7579) - n)) (F.E.aux_decl_973 (k * (2 * F.aux_sym_7579) - n)) := by
    refine le_trans (Finset.sum_le_sum fun v _ => mul_le_mul_of_nonneg_left (h_step_8070 v) (hlu v)) ?_
    simpa only [aux_eq_lem_9455] using hc3
  have hsplit : ∑ v, Real.log |((F.u a (F.aux_decl_47 c n) v : ℤ) : ℝ)| *
      (((2 * F.aux_sym_7579 : ℕ) : ℝ) * F.E.aux_sym_7793 (k * (2 * F.aux_sym_7579) - n) - F.aux_sym_10288 v n) =
      ((2 * F.aux_sym_7579 : ℕ) : ℝ) * F.E.aux_sym_7793 (k * (2 * F.aux_sym_7579) - n) * ∑ v, Real.log |((F.u a (F.aux_decl_47 c n) v : ℤ) : ℝ)| -
        ∑ v, Real.log |((F.u a (F.aux_decl_47 c n) v : ℤ) : ℝ)| * F.aux_sym_10288 v n := by
    rw [Finset.mul_sum, ← Finset.sum_sub_distrib]
    exact Finset.sum_congr rfl fun v _ => by ring
  rw [log_finset_ne_lem F ha hu c n]
  rw [hsplit] at hsum
  linarith

def logFinsetSumDef_11 (a n : ℕ) (w : Fin k) : ℝ :=
  ((2 * n + 1 - n / k : ℕ) : ℝ) * F.E.aux_sym_7793 (k * (2 * F.aux_sym_7579) - n) * Real.log a +
    ((n : ℝ) / k - 1) * F.E.aux_sym_7793 (k * (2 * F.aux_sym_7579) - n) * F.aux_sym_2064 w -
    ∑ v ∈ Finset.univ.erase w, (Real.log a + Real.log |((F.node w - F.node v : ℤ) : ℝ)| +
      1 / |((F.node w - F.node v : ℤ) : ℝ)|) * F.aux_sym_10288 v n

theorem log_le_lem_721 (d : AuxNs273 A) {a : ℕ} (ha : 1 ≤ a) (hu : ∀ w v, F.u a w v ≠ 0) (c : Fin k)
    (n : Fin (k * (2 * F.aux_sym_7579))) :
    logFinsetSumDef_11 F a n (F.aux_decl_47 c n) ≤
      F.E.aux_sym_7793 (k * (2 * F.aux_sym_7579) - n) * Real.log (F.finsetProdDef_33 a c n) +
        A.aux_sym_358 (aux_sym_8762 (F.aux_sym_283 a (F.aux_decl_47 c n)) (k * (2 * F.aux_sym_7579) - n)) (F.E.aux_decl_973 (k * (2 * F.aux_sym_7579) - n)) := by
  have aux_sym_10077 := log_finset_le_lem_48 F d ha hu c n
  set w := F.aux_decl_47 c n with hw
  have h_step_22640 : 0 ≤ F.E.aux_sym_7793 (k * (2 * F.aux_sym_7579) - n) := aux_le_lem_602 F (aux_lem_16534 F ha hu w) _
  have hi : ((n : ℝ) / k - 1) * F.aux_sym_2064 w ≤ ∑ m ∈ (Finset.range n).filter (fun m => F.aux_decl_47 c m ≠ w),
      Real.log |((F.node w - F.node (F.aux_decl_47 c m) : ℤ) : ℝ)| := by
    rw [aux_sym_2466, Finset.mul_sum, ← Finset.sum_fiberwise_of_maps_to (t := Finset.univ.erase w)
      (g := fun m => F.aux_decl_47 c m) (fun m hm => Finset.mem_erase.2 ⟨(Finset.mem_filter.1 hm).2, Finset.mem_univ _⟩)]
    refine Finset.sum_le_sum fun y hy => ?_
    have hyw : y ≠ w := Finset.ne_of_mem_erase hy
    have aux_sym_8036 : F.node w ≠ F.node y := fun h => hyw (F.inj h).symm
    have hl : 0 ≤ Real.log |((F.node w - F.node y : ℤ) : ℝ)| :=
      Real.log_nonneg (by exact_mod_cast Int.one_le_abs (sub_ne_zero.2 aux_sym_8036))
    rw [Finset.sum_congr rfl (g := fun _ => Real.log |((F.node w - F.node y : ℤ) : ℝ)|)
      (fun m hm => by rw [(Finset.mem_filter.1 hm).2]), Finset.sum_const, nsmul_eq_mul]
    have hcard : (((Finset.range n).filter (fun m => F.aux_decl_47 c m ≠ w)).filter (fun m => F.aux_decl_47 c m = y)).card =
        ((Finset.range n).filter (fun m => F.aux_decl_47 c m = y)).card := by
      congr 1
      ext m
      simp only [Finset.mem_filter]
      constructor
      · rintro ⟨⟨h1, _⟩, h3⟩
        exact ⟨h1, h3⟩
      · rintro ⟨h1, h3⟩
        exact ⟨⟨h1, fun e => hyw (h3.symm.trans e)⟩, h3⟩
    rw [hcard]
    exact mul_le_mul_of_nonneg_right (F.finset_card_le_lem_43 c n y) hl
  have hii : ∑ v, Real.log |((F.u a w v : ℤ) : ℝ)| * F.aux_sym_10288 v n ≤
      ∑ v ∈ Finset.univ.erase w, (Real.log a + Real.log |((F.node w - F.node v : ℤ) : ℝ)| +
        1 / |((F.node w - F.node v : ℤ) : ℝ)|) * F.aux_sym_10288 v n := by
    rw [← Finset.add_sum_erase _ _ (Finset.mem_univ w)]
    have h1 : F.u a w w = 1 := by simp [AuxNs5834.u]
    rw [h1]
    simp only [Int.cast_one, abs_one, Real.log_one, zero_mul, zero_add]
    exact Finset.sum_le_sum fun v aux_sym_6589 =>
      mul_le_mul_of_nonneg_right (F.log_le_lem_119 ha (Finset.ne_of_mem_erase aux_sym_6589).symm) (F.aux_le_lem_2907 v n)
  have hi' := mul_le_mul_of_nonneg_left hi h_step_22640
  unfold logFinsetSumDef_11
  linarith

end aux_sym_10207.aux_sym_4778.AuxNs4377
