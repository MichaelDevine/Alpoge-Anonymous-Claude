module

public import Proofs.Polynomial.PolyMatrixLogEq2
public import Proofs.Measure.MeasureEnnrealFinsetMem
public import Proofs.Polynomial.PolyMatrixSubmoduleLe
public import Proofs.Measure.MeasurePolyMatrixMem
public import Proofs.Polynomial.PolyMatrixFinsetEq4
public import Proofs.General.ExpLogLe15

@[expose] public section

noncomputable section

namespace aux_sym_10207.aux_sym_4778

open aux_sym_4249 aux_sym_4249.aux_sym_279 aux_sym_4249.aux_sym_10033 Matrix Polynomial aux_sym_10020 aux_sym_10207.aux_sym_4778.AuxNs4377

namespace AuxNs5834

set_option maxHeartbeats 800000 in
theorem exp_log_ne_zero_lem_6 : ∃ C : ℝ, ∀ (A : aux_sym_279) (d : AuxNs273 A) (k : ℕ) (F : AuxNs5834 A k) (a H : ℕ),
    1 ≤ a → 1 ≤ H → (∀ v, |F.node v| ≤ H) → (∀ w v, F.u a w v ≠ 0) →
      (1 / k : ℝ) * ∑ w, d.D (F.E.aux_sym_347 (aux_sym_154 (F.aux_sym_283 a w))) ≤
        ∑ v, d.D (F.E.z v) + Real.log a * F.aux_sym_10325 + 1 / 2 * ∑ v, F.aux_sym_2064 v * aux_sym_2804 (F.aux_sym_9445 v) ^ 2 -
          A.aux_sym_358 F.AuxNs51 F.S + C * k * (2 * F.aux_sym_7579 : ℕ) ^ 2 * Real.log (Real.exp 1 * k) +
          C * k ^ 2 * (2 * F.aux_sym_7579 : ℕ) * Real.log (2 * a * H * k * (2 * F.aux_sym_7579 : ℕ)) := by
  obtain ⟨aux_sym_7491, hG⟩ := log_sum_ne_zero_lem
  refine ⟨max aux_sym_7491 0 + 5, fun A d k F a H ha hH aux_sym_10268 hu => ?_⟩
  have aux_sym_969 : 2 ≤ k := F.two_le
  have aux_sym_6142 : (0 : ℝ) < k := by exact_mod_cast (by omega : 0 < k)
  have aux_sym_6640 : (1 : ℝ) ≤ k := by exact_mod_cast (by omega : 1 ≤ k)
  have h_step_20551 : 0 ≤ Real.log a := Real.log_nonneg (by exact_mod_cast ha)
  have h_step_22291 : 1 ≤ F.aux_sym_7579 := F.fld_2981
  obtain ⟨aux_sym_6643⟩ : Nonempty (Fin k) := ⟨⟨0, by omega⟩⟩
  have hp0 := aux_lem_16534 F ha hu aux_sym_6643
  have h_step_33565 : aux_sym_154 (F.aux_sym_283 a aux_sym_6643) ≠ 0 := hp0.1
  have h_step_24058 := F.E.toAuxStruct29.aux_eq_lem_13012 hp0
  obtain ⟨K0, hK0⟩ : ∃ K0 : ℝ, K0 = (k * (2 * F.aux_sym_7579 : ℕ) ^ 2 * Real.log 4 +
      aux_sym_7491 * (k * (2 * F.aux_sym_7579) : ℕ) * Real.log (2 * (k * (2 * F.aux_sym_7579) : ℕ))) + ∑ v, d.D (F.E.z v) -
      A.aux_sym_358 F.AuxNs51 F.S + Real.log a * (∑ v, ∑ j : Fin (2 * F.aux_sym_7579),
        ((2 * F.aux_sym_7579 - j : ℕ) : ℝ) * aux_sym_3844.aux_sym_6360 ((F.E.z v).step ((F.aux_sym_7579 : ℝ) - j))) := ⟨_, rfl⟩
  have hper : ∀ c : Fin k, ∑ n : Fin (k * (2 * F.aux_sym_7579)),
      -d.deg ((F.E.aux_sym_347 (aux_sym_154 (F.aux_sym_283 a (F.aux_decl_47 c n)))).step ((F.E.aux_sym_5734 : ℝ) - (((k * (2 * F.aux_sym_7579)) - n - 1 : ℕ) : ℝ))) ≤
      K0 - ∑ n : Fin (k * (2 * F.aux_sym_7579)), logFinsetSumDef_11 F a n (F.aux_decl_47 c n) := by
    intro c
    have hg := hG A d k F a ha hu c
    have aux_sym_5060 : ∑ n : Fin (k * (2 * F.aux_sym_7579)), d.deg ((F.aux_sym_1595 a c n).map (F.matrixDef_137 a c n) : A.M.Sub Unit) =
        ∑ n : Fin (k * (2 * F.aux_sym_7579)), d.deg ((F.E.aux_sym_347 (aux_sym_154 (F.aux_sym_283 a (F.aux_decl_47 c n)))).step
          ((F.E.aux_sym_5734 : ℝ) - (((k * (2 * F.aux_sym_7579)) - n - 1 : ℕ) : ℝ))) :=
      Finset.sum_congr rfl fun n _ => by rw [(F.aux_eq_lem_15298 ha hu c n).1]
    rw [aux_sym_5060, F.log_sum_lem_6 d ha hu c, sum_eq_lem_454 F d] at hg
    have hT : ∑ n : Fin (k * (2 * F.aux_sym_7579)), logFinsetSumDef_11 F a n (F.aux_decl_47 c n) ≤ ∑ n : Fin (k * (2 * F.aux_sym_7579)),
        (F.E.aux_sym_7793 ((k * (2 * F.aux_sym_7579)) - n) * Real.log (F.finsetProdDef_33 a c n) +
          A.aux_sym_358 (aux_sym_8762 (F.aux_sym_283 a (F.aux_decl_47 c n)) ((k * (2 * F.aux_sym_7579)) - n)) (F.E.aux_decl_973 ((k * (2 * F.aux_sym_7579)) - n))) :=
      Finset.sum_le_sum fun n _ => log_le_lem_721 F d ha hu c n
    rw [Finset.sum_neg_distrib, hK0]
    linarith
  have hsum : ∑ w, d.D (F.E.aux_sym_347 (aux_sym_154 (F.aux_sym_283 a w))) ≤
      k * K0 - ∑ w, ∑ n : Fin (k * (2 * F.aux_sym_7579)), logFinsetSumDef_11 F a n w := by
    have h := Finset.sum_le_sum fun c (_ : c ∈ Finset.univ) => hper c
    rw [Finset.sum_sub_distrib, Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul,
      sum_eq_lem_889 F (k * (2 * F.aux_sym_7579)) (fun n w => logFinsetSumDef_11 F a n w)] at h
    have hW : ∑ c : Fin k, ∑ n : Fin (k * (2 * F.aux_sym_7579)), -d.deg ((F.E.aux_sym_347 (aux_sym_154 (F.aux_sym_283 a (F.aux_decl_47 c n)))).step
        ((F.E.aux_sym_5734 : ℝ) - (((k * (2 * F.aux_sym_7579)) - n - 1 : ℕ) : ℝ))) = ∑ w, d.D (F.E.aux_sym_347 (aux_sym_154 (F.aux_sym_283 a w))) :=
      (sum_eq_lem_889 F (k * (2 * F.aux_sym_7579)) (fun n w => -d.deg ((F.E.aux_sym_347 (aux_sym_154 (F.aux_sym_283 a w))).step
        ((F.E.aux_sym_5734 : ℝ) - (((k * (2 * F.aux_sym_7579)) - n - 1 : ℕ) : ℝ))))).trans
        (Finset.sum_congr rfl fun w _ => (sum_eq_lem_346 F d ha hu w).symm)
    linarith
  rw [log_finset_mem_lem_2 F a] at hsum
  obtain ⟨y, hy⟩ : ∃ y : ℝ, y = aux_sym_2804 ((F.E.aux_sym_347 (aux_sym_154 (F.aux_sym_283 a aux_sym_6643))).aux_sym_366 F.E.aux_sym_5734) := ⟨_, rfl⟩
  have hy0 : 0 ≤ y := by rw [hy]; exact dist_nonneg
  have aux_sym_7333 := F.sum_lem_173 hp0
  have hM1 := F.sum_le_lem_224 hp0
  have hM2 := F.sum_le_lem_229 hp0
  rw [← hy] at aux_sym_7333 hM1 hM2
  have h_step_46061 := F.sum_eq_lem_605 h_step_33565
  rw [h_step_24058, ← hy] at h_step_46061
  have hip : ∀ v, aux_sym_6129 (F.aux_sym_9445 v) ((F.E.aux_sym_228.aux_sym_347 ((F.node v : ℚ), 1)).aux_sym_366 F.E.aux_sym_5734) ≤ aux_sym_2804 (F.aux_sym_9445 v) * y ∧
      aux_sym_6129 (F.aux_sym_9445 v) ((F.E.aux_sym_228.aux_sym_347 ((F.node v : ℚ), 1)).aux_sym_366 F.E.aux_sym_5734) ≤
        (2 * F.aux_sym_7579 : ℕ) * ((k * (2 * F.aux_sym_7579)) : ℕ) := fun v => by
    have h := F.aux_le_lem_1215 v h_step_33565
    rw [h_step_24058, ← hy] at h
    exact h
  have h_step_52616 : Real.log (Real.exp 1 * k) = 1 + Real.log k := by
    rw [Real.log_mul (Real.exp_pos 1).ne' aux_sym_6142.ne', Real.log_exp]
  have aux_sym_9303 : 1 ≤ Real.log (Real.exp 1 * k) := by rw [h_step_52616]; linarith [Real.log_nonneg aux_sym_6640]
  have h_step_21385 : ∀ v, 0 ≤ ∑ n : Fin (k * (2 * F.aux_sym_7579)), F.aux_sym_10288 v n := fun v =>
    Finset.sum_nonneg fun n _ => F.aux_le_lem_2907 v n
  have hKM : ∀ v, ∑ n : Fin (k * (2 * F.aux_sym_7579)), F.aux_sym_10288 v n -
      ∑ n : Fin (k * (2 * F.aux_sym_7579)), (((n : ℕ) : ℝ) / k - 1) * F.E.aux_sym_7793 (k * (2 * F.aux_sym_7579) - n) ≤
      (k : ℝ) / 2 * aux_sym_2804 (F.aux_sym_9445 v) ^ 2 + 2 * k * (2 * F.aux_sym_7579 : ℕ) := fun v => by
    have h1 := F.sum_le_lem_43 v
    have h2 := (hip v).1
    have q : aux_sym_2804 (F.aux_sym_9445 v) * y - y ^ 2 / (2 * k) ≤ (k : ℝ) / 2 * aux_sym_2804 (F.aux_sym_9445 v) ^ 2 := by
      have h0 : 0 ≤ ((k : ℝ) * aux_sym_2804 (F.aux_sym_9445 v) - y) ^ 2 / (2 * k) := by positivity
      have e : (k : ℝ) / 2 * aux_sym_2804 (F.aux_sym_9445 v) ^ 2 - (aux_sym_2804 (F.aux_sym_9445 v) * y - y ^ 2 / (2 * k)) =
          ((k : ℝ) * aux_sym_2804 (F.aux_sym_9445 v) - y) ^ 2 / (2 * k) := by
        field_simp
        ring
      linarith
    linarith [hM2]
  have h_step_22868 : ∀ v, (∑ w ∈ Finset.univ.erase v, (Real.log a + Real.log |((F.node w - F.node v : ℤ) : ℝ)| +
      1 / |((F.node w - F.node v : ℤ) : ℝ)|)) = ((k : ℝ) - 1) * Real.log a + F.aux_sym_2064 v +
      ∑ w ∈ Finset.univ.erase v, 1 / |((F.node w - F.node v : ℤ) : ℝ)| := fun v => by
    rw [Finset.sum_add_distrib, Finset.sum_add_distrib, Finset.sum_const, Finset.card_erase_of_mem (Finset.mem_univ v),
      Finset.card_univ, Fintype.card_fin, nsmul_eq_mul, aux_sym_2466]
    have e1 : ((k - 1 : ℕ) : ℝ) = (k : ℝ) - 1 := by rw [Nat.cast_sub (by omega)]; simp
    have e2 : ∑ w ∈ Finset.univ.erase v, Real.log |((F.node w - F.node v : ℤ) : ℝ)| =
        ∑ w ∈ Finset.univ.erase v, Real.log |((F.node v - F.node w : ℤ) : ℝ)| :=
      Finset.sum_congr rfl fun w _ => by
        rw [show ((F.node w - F.node v : ℤ) : ℝ) = -((F.node v - F.node w : ℤ) : ℝ) by push_cast; ring, abs_neg]
    rw [e1, e2]
  have aux_sym_6589 : ∀ v, (∑ w ∈ Finset.univ.erase v, (Real.log a + Real.log |((F.node w - F.node v : ℤ) : ℝ)| +
        1 / |((F.node w - F.node v : ℤ) : ℝ)|)) * ∑ n : Fin (k * (2 * F.aux_sym_7579)), F.aux_sym_10288 v n -
      F.aux_sym_2064 v * ∑ n : Fin (k * (2 * F.aux_sym_7579)), (((n : ℕ) : ℝ) / k - 1) * F.E.aux_sym_7793 (k * (2 * F.aux_sym_7579) - n) ≤
      ((k : ℝ) - 1) * Real.log a * aux_sym_6129 (F.aux_sym_9445 v) ((F.E.aux_sym_228.aux_sym_347 ((F.node v : ℚ), 1)).aux_sym_366 F.E.aux_sym_5734) +
        F.aux_sym_2064 v * ((k : ℝ) / 2 * aux_sym_2804 (F.aux_sym_9445 v) ^ 2 + 2 * k * (2 * F.aux_sym_7579 : ℕ)) +
        2 * Real.log (Real.exp 1 * k) * ((2 * F.aux_sym_7579 : ℕ) * ((k * (2 * F.aux_sym_7579)) : ℕ)) := fun v => by
    rw [h_step_22868 v]
    have a1 : ((k : ℝ) - 1) * Real.log a * ∑ n : Fin (k * (2 * F.aux_sym_7579)), F.aux_sym_10288 v n ≤
        ((k : ℝ) - 1) * Real.log a * aux_sym_6129 (F.aux_sym_9445 v) ((F.E.aux_sym_228.aux_sym_347 ((F.node v : ℚ), 1)).aux_sym_366 F.E.aux_sym_5734) :=
      mul_le_mul_of_nonneg_left (F.sum_le_lem_43 v) (mul_nonneg (by linarith) h_step_20551)
    have a2 : (∑ w ∈ Finset.univ.erase v, 1 / |((F.node w - F.node v : ℤ) : ℝ)|) *
        ∑ n : Fin (k * (2 * F.aux_sym_7579)), F.aux_sym_10288 v n ≤
        2 * Real.log (Real.exp 1 * k) * ((2 * F.aux_sym_7579 : ℕ) * ((k * (2 * F.aux_sym_7579)) : ℕ)) :=
      mul_le_mul (F.exp_log_le_lem_116 v) ((F.sum_le_lem_43 v).trans (hip v).2) (h_step_21385 v) (by linarith)
    have a3 := mul_le_mul_of_nonneg_left (hKM v) (aux_sym_1683 F v)
    linarith
  have hVs := Finset.sum_le_sum fun v (_ : v ∈ Finset.univ) => aux_sym_6589 v
  have s1 : ∑ v, ((∑ w ∈ Finset.univ.erase v, (Real.log a + Real.log |((F.node w - F.node v : ℤ) : ℝ)| +
        1 / |((F.node w - F.node v : ℤ) : ℝ)|)) * ∑ n : Fin (k * (2 * F.aux_sym_7579)), F.aux_sym_10288 v n -
      F.aux_sym_2064 v * ∑ n : Fin (k * (2 * F.aux_sym_7579)), (((n : ℕ) : ℝ) / k - 1) * F.E.aux_sym_7793 (k * (2 * F.aux_sym_7579) - n)) =
      ∑ v, (∑ w ∈ Finset.univ.erase v, (Real.log a + Real.log |((F.node w - F.node v : ℤ) : ℝ)| +
        1 / |((F.node w - F.node v : ℤ) : ℝ)|)) * ∑ n : Fin (k * (2 * F.aux_sym_7579)), F.aux_sym_10288 v n -
      (∑ v, F.aux_sym_2064 v) * ∑ n : Fin (k * (2 * F.aux_sym_7579)), (((n : ℕ) : ℝ) / k - 1) * F.E.aux_sym_7793 (k * (2 * F.aux_sym_7579) - n) := by
    rw [Finset.sum_sub_distrib, Finset.sum_mul]
  have t1 : ∑ v, ((k : ℝ) - 1) * Real.log a * aux_sym_6129 (F.aux_sym_9445 v) ((F.E.aux_sym_228.aux_sym_347 ((F.node v : ℚ), 1)).aux_sym_366 F.E.aux_sym_5734) =
      ((k : ℝ) - 1) * Real.log a * ∑ v, aux_sym_6129 (F.aux_sym_9445 v) ((F.E.aux_sym_228.aux_sym_347 ((F.node v : ℚ), 1)).aux_sym_366 F.E.aux_sym_5734) :=
    (Finset.mul_sum _ _ _).symm
  have t2 : ∑ v, F.aux_sym_2064 v * ((k : ℝ) / 2 * aux_sym_2804 (F.aux_sym_9445 v) ^ 2 + 2 * k * (2 * F.aux_sym_7579 : ℕ)) =
      (k : ℝ) / 2 * ∑ v, F.aux_sym_2064 v * aux_sym_2804 (F.aux_sym_9445 v) ^ 2 + 2 * k * (2 * F.aux_sym_7579 : ℕ) * ∑ v, F.aux_sym_2064 v := by
    rw [Finset.mul_sum, Finset.mul_sum, ← Finset.sum_add_distrib]
    exact Finset.sum_congr rfl fun v _ => by ring
  have aux_sym_9222 : ∑ _v : Fin k, 2 * Real.log (Real.exp 1 * k) * ((2 * F.aux_sym_7579 : ℕ) * ((k * (2 * F.aux_sym_7579)) : ℕ) : ℝ) =
      k * (2 * Real.log (Real.exp 1 * k) * ((2 * F.aux_sym_7579 : ℕ) * ((k * (2 * F.aux_sym_7579)) : ℕ))) := by
    simp
  rw [Finset.sum_add_distrib, Finset.sum_add_distrib, t1, t2, aux_sym_9222, s1] at hVs
  have hX : ∑ v, ∑ j : Fin (2 * F.aux_sym_7579), ((2 * F.aux_sym_7579 - j : ℕ) : ℝ) * aux_sym_3844.aux_sym_6360 ((F.E.z v).step ((F.aux_sym_7579 : ℝ) - j)) ≤
      1 / 2 * ∑ v, aux_sym_2804 (F.aux_sym_9445 v) ^ 2 + k * F.aux_sym_7579 := by
    calc _ ≤ ∑ v, (1 / 2 * aux_sym_2804 (F.aux_sym_9445 v) ^ 2 + (F.aux_sym_7579 : ℝ)) :=
          Finset.sum_le_sum fun v _ => sum_le_lem_449 (F.aux_sym_3438 v ▸ F.E.int v) (F.E.fin v)
      _ = _ := by rw [Finset.sum_add_distrib, ← Finset.mul_sum]; simp
  have h_step_6856 := mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left hX h_step_20551) aux_sym_6142.le
  have hSE : ∑ n : Fin (k * (2 * F.aux_sym_7579)), ((2 * (n : ℕ) + 1 - (n : ℕ) / k : ℕ) : ℝ) * F.E.aux_sym_7793 (k * (2 * F.aux_sym_7579) - n) =
      ∑ n : Fin (k * (2 * F.aux_sym_7579)), (2 * ((n : ℕ) : ℝ) + 1) * F.E.aux_sym_7793 (k * (2 * F.aux_sym_7579) - n) -
      ∑ n : Fin (k * (2 * F.aux_sym_7579)), (((n : ℕ) / k : ℕ) : ℝ) * F.E.aux_sym_7793 (k * (2 * F.aux_sym_7579) - n) := by
    rw [← Finset.sum_sub_distrib]
    refine Finset.sum_congr rfl fun n _ => ?_
    rw [Nat.cast_sub ((Nat.div_le_self _ _).trans (by omega))]
    push_cast
    ring
  have h_step_32904 : Real.log a * (k * y ^ 2 - y ^ 2 / 2) ≤ k * (Real.log a * ∑ n : Fin (k * (2 * F.aux_sym_7579)),
      ((2 * (n : ℕ) + 1 - (n : ℕ) / k : ℕ) : ℝ) * F.E.aux_sym_7793 (k * (2 * F.aux_sym_7579) - n)) := by
    have h : y ^ 2 - y ^ 2 / (2 * k) ≤ ∑ n : Fin (k * (2 * F.aux_sym_7579)),
        ((2 * (n : ℕ) + 1 - (n : ℕ) / k : ℕ) : ℝ) * F.E.aux_sym_7793 (k * (2 * F.aux_sym_7579) - n) := by
      rw [hSE]; linarith
    have e : (k : ℝ) * (y ^ 2 - y ^ 2 / (2 * k)) = k * y ^ 2 - y ^ 2 / 2 := by field_simp
    have h2 := mul_le_mul_of_nonneg_left h aux_sym_6142.le
    rw [e] at h2
    have h3 := mul_le_mul_of_nonneg_left h2 h_step_20551
    linarith
  have h_step_28826 : (k : ℝ) * (Real.log a * F.aux_sym_10325) = Real.log a * (((k : ℝ) - 1) *
      ∑ v, aux_sym_6129 (F.aux_sym_9445 v) ((F.E.aux_sym_228.aux_sym_347 ((F.node v : ℚ), 1)).aux_sym_366 F.E.aux_sym_5734)) -
      Real.log a * (k * y ^ 2 - y ^ 2 / 2) + Real.log a * ((k : ℝ) / 2 * ∑ v, aux_sym_2804 (F.aux_sym_9445 v) ^ 2) := by
    rw [h_step_46061]
    field_simp
  have aux_sym_9614 : ∑ v, F.aux_sym_2064 v ≤ k * (k * Real.log (2 * H)) := by
    calc ∑ v, F.aux_sym_2064 v ≤ ∑ _v : Fin k, (k : ℝ) * Real.log (2 * H) :=
          Finset.sum_le_sum fun v _ => aux_sym_1290 F hH aux_sym_10268 v
      _ = _ := by simp
  have h_step_19626 := mul_le_mul_of_nonneg_left (aux_sym_6813 aux_sym_7491 (by omega : 1 ≤ k) h_step_22291 ha hH aux_sym_9614) aux_sym_6142.le
  rw [one_div, inv_mul_le_iff₀ aux_sym_6142]
  have aux_sym_1292 : ∑ w, d.D (F.E.aux_sym_347 (aux_sym_154 (F.aux_sym_283 a w))) ≤ k * K0 - k * (Real.log a * ∑ n : Fin (k * (2 * F.aux_sym_7579)),
      ((2 * (n : ℕ) + 1 - (n : ℕ) / k : ℕ) : ℝ) * F.E.aux_sym_7793 (k * (2 * F.aux_sym_7579) - n)) +
      (((k : ℝ) - 1) * Real.log a * ∑ v, aux_sym_6129 (F.aux_sym_9445 v) ((F.E.aux_sym_228.aux_sym_347 ((F.node v : ℚ), 1)).aux_sym_366 F.E.aux_sym_5734) +
        ((k : ℝ) / 2 * ∑ v, F.aux_sym_2064 v * aux_sym_2804 (F.aux_sym_9445 v) ^ 2 + 2 * k * (2 * F.aux_sym_7579 : ℕ) * ∑ v, F.aux_sym_2064 v) +
        k * (2 * Real.log (Real.exp 1 * k) * ((2 * F.aux_sym_7579 : ℕ) * ((k * (2 * F.aux_sym_7579)) : ℕ)))) := by
    linarith only [hsum, hVs]
  have aux_sym_8772 : (k : ℝ) * K0 ≤ k * (k * (2 * F.aux_sym_7579 : ℕ) ^ 2 * Real.log 4 +
      aux_sym_7491 * (k * (2 * F.aux_sym_7579) : ℕ) * Real.log (2 * (k * (2 * F.aux_sym_7579) : ℕ))) + k * ∑ v, d.D (F.E.z v) -
      k * A.aux_sym_358 F.AuxNs51 F.S + k * (Real.log a * (1 / 2 * ∑ v, aux_sym_2804 (F.aux_sym_9445 v) ^ 2 + k * F.aux_sym_7579)) := by
    rw [hK0]; linarith only [h_step_6856]
  linarith only [aux_sym_1292, aux_sym_8772, h_step_32904, h_step_28826, h_step_19626]

end AuxNs5834

end aux_sym_10207.aux_sym_4778
