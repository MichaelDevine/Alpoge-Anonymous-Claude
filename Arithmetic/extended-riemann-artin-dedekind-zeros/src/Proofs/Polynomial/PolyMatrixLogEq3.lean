module

public import Proofs.Polynomial.PolyMatrixLog2
public import Proofs.Polynomial.PolyMatrixExpEq
public import Proofs.Measure.MeasureIntegrableIntegralEq41
public import Proofs.Finset.DetNnrealFinset
public import Proofs.Measure.MeasureMatrixDetLe7
public import Proofs.Measure.MeasureMatrixEventuallyMem2

@[expose] public section

noncomputable section

namespace aux_sym_10207.aux_sym_4778.AuxNs4377

open aux_sym_4249 aux_sym_4249.aux_sym_279 aux_sym_4249.aux_sym_10033 Matrix Polynomial aux_sym_10020 aux_sym_10207.aux_sym_4778

variable {A : aux_sym_279} {k : ℕ} (F : AuxNs5834 A k)

theorem aux_eq_lem_12023 : F.E.aux_sym_5734 = k * F.aux_sym_7579 := by
  show ∑ v, F.E.R v = k * F.aux_sym_7579
  simp [F.aux_sym_3438]

theorem aux_eq_lem_9455 (a : ℕ) (w v : Fin k) : F.E.u v (F.aux_sym_283 a w) = F.u a w v := by
  have h : F.E.aux_sym_9587 v 0 0 = 1 ∧ F.E.aux_sym_9587 v 0 1 = -F.node v := by
    rw [F.fld_1395 v]; simp [aux_sym_3825]
  simp only [aux_sym_279.AuxNs3693.u, h.1, h.2, AuxNs5834.aux_sym_283, AuxNs5834.u]
  ring

theorem aux_lem_21323 (a : ℕ) (w : Fin k) : IsCoprime (F.aux_sym_283 a w).1 (F.aux_sym_283 a w).2 :=
  ⟨1, -F.node w, by simp only [AuxNs5834.aux_sym_283]; ring⟩

theorem aux_lem_16534 {a : ℕ} (ha : 1 ≤ a) (hu : ∀ w v, F.u a w v ≠ 0) (w : Fin k) : F.E.aux_sym_10349 (aux_sym_154 (F.aux_sym_283 a w)) := by
  refine ⟨fun h => ?_, fun v => ?_⟩
  · have h2 := congrArg Prod.snd h
    simp [aux_sym_154, AuxNs5834.aux_sym_283] at h2
    omega
  · have e : F.E.aux_sym_378 v (aux_sym_154 (F.aux_sym_283 a w)) = ((F.E.u v (F.aux_sym_283 a w) : ℤ) : ℚ) := by
      simp only [aux_sym_10033.AuxStruct29.aux_sym_378, F.E.cast v, aux_sym_279.AuxNs3693.u, aux_sym_154, aux_sym_9362, Matrix.map_apply]
      push_cast
      ring
    rw [e, aux_eq_lem_9455]
    exact_mod_cast hu w v

theorem aux_le_lem_602 {p : ℚ × ℚ} (hp : F.E.aux_sym_10349 p) (e : ℕ) : 0 ≤ F.E.aux_sym_7793 e := by
  rw [← F.E.toAuxStruct29.aux_eq_lem_6395 hp e]
  exact aux_sym_3844.aux_le_lem_9167 _

theorem aux_sym_2466 (w : Fin k) :
    F.aux_sym_2064 w = ∑ v ∈ Finset.univ.erase w, Real.log |((F.node w - F.node v : ℤ) : ℝ)| := by
  have hd : F.aux_sym_8326 w = ∏ v ∈ Finset.univ.erase w, (F.node w - F.node v) := by
    simp [AuxNs5834.aux_sym_8326, AuxNs5834.polyFinsetProdDef_3, Polynomial.eval_prod]
  rw [AuxNs5834.aux_sym_2064, hd, Int.cast_prod, Finset.abs_prod, Real.log_prod]
  intro v aux_sym_6589
  have : F.node w ≠ F.node v := fun h => (Finset.ne_of_mem_erase aux_sym_6589) (F.inj h).symm
  exact abs_ne_zero.2 (Int.cast_ne_zero.2 (sub_ne_zero.2 this))

theorem aux_sym_1683 (w : Fin k) : 0 ≤ F.aux_sym_2064 w := by
  rw [aux_sym_2466]
  refine Finset.sum_nonneg fun v aux_sym_6589 => Real.log_nonneg ?_
  have : F.node w ≠ F.node v := fun h => (Finset.ne_of_mem_erase aux_sym_6589) (F.inj h).symm
  exact_mod_cast Int.one_le_abs (sub_ne_zero.2 this)

theorem aux_sym_1290 {H : ℕ} (hH : 1 ≤ H) (aux_sym_10268 : ∀ v, |F.node v| ≤ H) (w : Fin k) :
    F.aux_sym_2064 w ≤ k * Real.log (2 * H) := by
  have h_step_47210 : (1 : ℝ) ≤ H := by exact_mod_cast hH
  have hl : 0 ≤ Real.log (2 * H) := Real.log_nonneg (by linarith)
  rw [aux_sym_2466]
  calc ∑ v ∈ Finset.univ.erase w, Real.log |((F.node w - F.node v : ℤ) : ℝ)|
      ≤ ∑ v ∈ Finset.univ.erase w, Real.log (2 * H) := by
        refine Finset.sum_le_sum fun v aux_sym_6589 => ?_
        have aux_sym_8036 : F.node w ≠ F.node v := fun h => (Finset.ne_of_mem_erase aux_sym_6589) (F.inj h).symm
        have h1 : (1 : ℝ) ≤ |((F.node w - F.node v : ℤ) : ℝ)| := by
          exact_mod_cast Int.one_le_abs (sub_ne_zero.2 aux_sym_8036)
        refine Real.log_le_log (by linarith) ?_
        have h2 : |F.node w - F.node v| ≤ 2 * (H : ℤ) := by
          have := abs_sub (F.node w) (F.node v)
          linarith [aux_sym_10268 w, aux_sym_10268 v]
        have h3 : ((|F.node w - F.node v| : ℤ) : ℝ) ≤ ((2 * (H : ℤ) : ℤ) : ℝ) := by exact_mod_cast h2
        push_cast at h3 ⊢
        linarith
    _ ≤ ∑ _v : Fin k, Real.log (2 * H) :=
        Finset.sum_le_sum_of_subset_of_nonneg (Finset.subset_univ _) fun _ _ _ => hl
    _ = k * Real.log (2 * H) := by simp

theorem sum_eq_lem_454 (d : AuxNs273 A) : d.deg F.S = -∑ v, d.D (F.E.z v) := by
  have hw : ∀ v, A.AuxNs457 (aux_sym_640 (F.E.z v) F.aux_sym_7579) := fun v => aux_sym_279.aux_lem_25029 fun i => (F.E.fin v).2 _
  rw [AuxNs5834.S, d.sum_eq_lem_175 hw, ← Finset.sum_neg_distrib]
  refine Finset.sum_congr rfl fun v _ => ?_
  have hR : aux_sym_10033.AuxNs2652 (F.E.z v) F.aux_sym_7579 := F.aux_sym_3438 v ▸ F.E.int v
  rw [aux_sym_9833.finset_sum_eq_lem_7 d (F.E.fin v) hR, neg_neg, aux_sym_640, d.sum_eq_lem_266 fun i => (F.E.fin v).2 _]
  refine Finset.sum_bij (fun i _ => (F.aux_sym_7579 : ℤ) - (i : ℕ)) (fun i _ => ?_) (fun i _ j _ h => ?_)
    (fun b hb => ?_) (fun i _ => ?_)
  · have := i.2
    simp only [Finset.mem_Ioc]
    omega
  · apply Fin.ext
    omega
  · simp only [Finset.mem_Ioc] at hb
    refine ⟨⟨((F.aux_sym_7579 : ℤ) - b).toNat, by omega⟩, Finset.mem_univ _, ?_⟩
    simp only
    omega
  · congr 2
    push_cast
    ring

theorem sum_eq_lem_346 (d : AuxNs273 A) {a : ℕ} (ha : 1 ≤ a) (hu : ∀ w v, F.u a w v ≠ 0) (w : Fin k) :
    d.D (F.E.aux_sym_347 (aux_sym_154 (F.aux_sym_283 a w))) = ∑ n : Fin (k * (2 * F.aux_sym_7579)),
      -d.deg ((F.E.aux_sym_347 (aux_sym_154 (F.aux_sym_283 a w))).step ((F.E.aux_sym_5734 : ℝ) - (((k * (2 * F.aux_sym_7579)) - n - 1 : ℕ) : ℝ))) := by
  rw [aux_sym_9833.MeasureIntegrableNs16.finset_sum_eq_lem_61 d F.E (aux_lem_21323 F a w) (aux_lem_16534 F ha hu w)]
  have h2 : 2 * F.E.aux_sym_5734 = k * (2 * F.aux_sym_7579) := by rw [aux_eq_lem_12023]; ring
  rw [h2, Fin.sum_univ_eq_sum_range (fun n => -d.deg ((F.E.aux_sym_347 (aux_sym_154 (F.aux_sym_283 a w))).step
      ((F.E.aux_sym_5734 : ℝ) - (((k * (2 * F.aux_sym_7579)) - n - 1 : ℕ) : ℝ)))) (k * (2 * F.aux_sym_7579)),
    ← Finset.sum_range_reflect (fun n => -d.deg ((F.E.aux_sym_347 (aux_sym_154 (F.aux_sym_283 a w))).step
      ((F.E.aux_sym_5734 : ℝ) - (((k * (2 * F.aux_sym_7579)) - n - 1 : ℕ) : ℝ)))) (k * (2 * F.aux_sym_7579))]
  refine Finset.sum_congr rfl fun j hj => ?_
  have hj' := Finset.mem_range.1 hj
  have e : k * (2 * F.aux_sym_7579) - (k * (2 * F.aux_sym_7579) - 1 - j) - 1 = j := by omega
  simp only [e]

theorem sum_eq_lem_296 (f : Fin k → ℝ) (n : ℕ) : ∑ c, f (F.aux_decl_47 c n) = ∑ w, f w := by
  rw [← Finset.sum_fiberwise Finset.univ (fun c => F.aux_decl_47 c n) (fun c => f (F.aux_decl_47 c n))]
  refine Finset.sum_congr rfl fun w _ => ?_
  rw [Finset.sum_congr rfl (g := fun _ => f w) (fun c hc => by rw [(Finset.mem_filter.1 hc).2]),
    Finset.sum_const, F.finset_card_eq_lem_5, one_smul]

end aux_sym_10207.aux_sym_4778.AuxNs4377
