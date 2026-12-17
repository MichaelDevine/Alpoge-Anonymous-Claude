module

public import Proofs.Polynomial.PolyMatrixFinset11
public import Proofs.Polynomial.PolyMatrixLog2
public import Proofs.Polynomial.PolyMatrixDetEq33
public import Proofs.Polynomial.PolyMatrixFinset18
public import Proofs.Polynomial.PolyMatrixDet48
public import Proofs.Measure.MeasureIntegrableIntegralEq41
public import Proofs.Measure.MeasureIntegralMatrixEq5
public import Proofs.Finset.DetNnrealFinset
public import Proofs.Polynomial.PolyMatrixLog
public import Proofs.Measure.MeasureMatrixEventuallyMem2
public import Proofs.Measure.MeasureMatrixDetLe7

@[expose] public section

noncomputable section

namespace aux_sym_10207.aux_sym_4778

open aux_sym_4249 aux_sym_4249.aux_sym_279 aux_sym_4249.aux_sym_10033 Matrix Polynomial aux_sym_10020

namespace AuxNs6776

open aux_sym_10207.aux_sym_4778.AuxNs6776.AuxNs3676

variable {k : ℕ}

def auxDef_8981 (R : ℕ) : Fin (2 * R) × Fin k ≃ Fin (2 * R * k) := (aux_sym_8052 R).trans Fin.revPerm

theorem aux_eq_lem_792 {R : ℕ} (p : Fin (2 * R) × Fin k) :
    ((auxDef_8981 R p : Fin (2 * R * k)) : ℕ) = 2 * R * k - 1 - (aux_sym_8052 R p : ℕ) := by
  simp [auxDef_8981, Fin.val_rev]
  omega

theorem aux_eq_lem_15819 {W : Type*} [AddCommGroup W] [Module ℚ W] {ι κ : Type} [Fintype ι] [Fintype κ]
    (e : ι ≃ κ) (x : ι → W) (j : κ) : aux_sym_47 W (aux_sym_2775 ℚ e) x j = x (e.symm j) := by
  rw [aux_sym_4249.aux_sym_9294, Finset.sum_eq_single (e.symm j)]
  · simp [aux_sym_2775]
  · intro i _ hi
    have : e i ≠ j := fun h => hi (by rw [← h, Equiv.symm_apply_apply])
    simp [aux_sym_2775, this]
  · simp

theorem aux_eq_lem_11102 {W : Type*} [AddCommGroup W] [Module ℚ W] (d : ℕ) (y : Fin (d + 1) → W) (u : Unit) :
    aux_sym_47 W (aux_sym_8762 ((1 : ℚ), 0) (d + 1)) y u = y (Fin.last d) := by
  rw [aux_sym_4249.aux_sym_9294, Finset.sum_eq_single (Fin.last d)]
  · simp [aux_sym_8762]
  · intro i _ hi
    have hi' : (i : ℕ) < d := Fin.val_lt_last hi
    simp [aux_sym_8762]
    left
    omega
  · simp

theorem aux_eq_zero_lem_28 {W : Type*} [AddCommGroup W] [Module ℚ W] (node : Fin k → ℤ) {R d : ℕ}
    (x : Fin (2 * R) × Fin k → W) (hx : ∀ p, d < (aux_sym_8052 R p : ℕ) → x p = 0) (m : Fin (2 * R * k))
    (hm : d < (m : ℕ)) : aux_sym_47 W (aux_sym_9362 ℚ (matrixDef_123 node R)) x m = 0 := by
  rw [aux_sym_4249.aux_sym_9294]
  refine Finset.sum_eq_zero fun p _ => ?_
  rcases lt_or_ge (aux_sym_8052 R p : ℕ) m with h | h
  · simp [aux_sym_9362, aux_eq_zero_lem_469 node h]
  · simp [hx p (by omega)]

theorem aux_eq_lem_3730 {W : Type*} [AddCommGroup W] [Module ℚ W] (node : Fin k → ℤ) {R d : ℕ}
    (x : Fin (2 * R) × Fin k → W) (hx : ∀ p, d < (aux_sym_8052 R p : ℕ) → x p = 0) (hd : d < 2 * R * k) :
    aux_sym_47 W (aux_sym_9362 ℚ (matrixDef_123 node R)) x ⟨d, hd⟩ = x ((aux_sym_8052 R).symm ⟨d, hd⟩) := by
  rw [aux_sym_4249.aux_sym_9294, Finset.sum_eq_single ((aux_sym_8052 R).symm ⟨d, hd⟩)]
  · have h1 := aux_eq_lem_9144 node ((aux_sym_8052 R).symm ⟨d, hd⟩)
    rw [Equiv.apply_symm_apply] at h1
    simp [aux_sym_9362, h1]
  · intro p _ hp
    have aux_sym_8036 : (aux_sym_8052 R p : ℕ) ≠ d := fun h => hp (by rw [Equiv.eq_symm_apply]; exact Fin.ext h)
    rcases lt_or_gt_of_ne aux_sym_8036 with h | h
    · simp [aux_sym_9362, aux_eq_zero_lem_469 node (n := ⟨d, hd⟩) h]
    · simp [hx p h]
  · simp

theorem aux_lem_14709 {A : aux_sym_279} (E : AuxNs3693 A k) (node : Fin k → ℤ) (hg : ∀ v, E.aux_sym_9587 v = aux_sym_3825 (node v))
    {R : ℕ} (hR : ∀ v, E.R v = R) {n : ℕ} (hn : n < 2 * R * k) :
    aux_sym_9833.aux_decl_958 n (aux_sym_279.aux_decl_290 (auxDef_8981 R) (pull node R (aux_sym_2956 E.z R))) =
      (E.aux_decl_973 (2 * R * k - 1 - n + 1)).map (aux_sym_8762 ((1 : ℚ), 0) (2 * R * k - 1 - n + 1)) := by
  obtain ⟨d, hd⟩ : ∃ d, 2 * R * k - 1 - n = d := ⟨_, rfl⟩
  rw [hd]
  have h_step_27621 : d < 2 * R * k := by omega
  have hP := aux_eq_lem_6232 E node hg hR
  have hsymm : (auxDef_8981 R).symm ⟨n, hn⟩ = (aux_sym_8052 R).symm ⟨d, h_step_27621⟩ := by
    rw [Equiv.symm_apply_eq]
    ext
    rw [aux_eq_lem_792, Equiv.apply_symm_apply]
    simp only
    omega
  ext c
  rw [aux_sym_9833.aux_iff_lem_1943 hn, AuxStruct26.Sub.aux_sym_206]
  constructor
  · rintro ⟨g, h_step_47354, h0, hc⟩
    obtain ⟨x, hx, rfl⟩ := AuxStruct26.Sub.aux_sym_206.1 h_step_47354
    have hxv : ∀ p, d < (aux_sym_8052 R p : ℕ) → x p = 0 := fun p hp => by
      have h := h0 (auxDef_8981 R p) (by rw [aux_eq_lem_792]; omega)
      rwa [aux_eq_lem_15819, Equiv.symm_apply_apply] at h
    rw [hP, AuxStruct26.Sub.iff_of_matrix_lem] at hx
    refine ⟨fun m => aux_sym_47 A.M.W (aux_sym_9362 ℚ (matrixDef_123 node R)) x (Fin.castLE h_step_27621 m),
      (aux_iff_lem_1453 E node hg hR h_step_27621 _ (aux_eq_zero_lem_28 node x hxv)).1 hx, ?_⟩
    funext u
    rw [aux_eq_lem_11102, ← hc, aux_eq_lem_15819, hsymm, ← aux_eq_lem_3730 node x hxv h_step_27621]
    rfl
  · rintro ⟨y', hy', hc⟩
    let y : Fin (2 * R * k) → A.M.W := fun m => if h : (m : ℕ) ≤ d then y' ⟨m, by omega⟩ else 0
    have hyv : ∀ m : Fin (2 * R * k), d < (m : ℕ) → y m = 0 := fun m hm => by
      simp [y, not_le.2 hm]
    have aux_sym_6778 : (fun m : Fin (d + 1) => y (Fin.castLE h_step_27621 m)) = y' := by
      funext m
      have hm : (m : ℕ) ≤ d := Nat.lt_succ_iff.1 m.isLt
      simp [y, hm]
    have hy : y ∈ (E.aux_decl_973 (2 * R * k)).1 := (aux_iff_lem_1453 E node hg hR h_step_27621 y hyv).2 (aux_sym_6778 ▸ hy')
    obtain ⟨x, hxB, hxv⟩ := aux_eq_zero_lem_227 node y d hyv
    refine ⟨aux_sym_47 A.M.W (aux_sym_2775 ℚ (auxDef_8981 R)) x,
      AuxStruct26.Sub.aux_sym_206.2 ⟨x, by rw [hP, AuxStruct26.Sub.iff_of_matrix_lem, hxB]; exact hy, rfl⟩, fun j hj => ?_, ?_⟩
    · rw [aux_eq_lem_15819]
      refine hxv _ ?_
      have h := aux_eq_lem_792 (R := R) ((auxDef_8981 R).symm j)
      rw [Equiv.apply_symm_apply] at h
      omega
    · rw [aux_eq_lem_15819, hsymm, ← aux_eq_lem_3730 node x hxv h_step_27621, hxB, ← hc, aux_eq_lem_11102]
      simp [y]
      rfl

theorem log_le_lem_727 : ∃ C : ℝ, ∀ (A : aux_sym_279) (d : AuxNs273 A) (k : ℕ) (E : AuxNs3693 A k) (node : Fin k → ℤ)
    (R : ℕ), 1 ≤ k → Function.Injective node → (∀ v, E.aux_sym_9587 v = aux_sym_3825 (node v)) → (∀ v, E.R v = R) → 1 ≤ R →
      d.D (E.aux_sym_347 (1, 0)) ≤ -d.deg (pull node R (aux_sym_2956 E.z R)) + C * k * R * Real.log (2 * k * R) := by
  refine ⟨4, fun A d k E node R hk _ hg hR hR1 => ?_⟩
  have hN2 : 2 ≤ 2 * R * k := by
    calc 2 = 2 * 1 * 1 := rfl
      _ ≤ 2 * R * k := by gcongr
  have h_step_5868 : A.AuxNs457 (pull node R (aux_sym_2956 E.z R)) :=
    aux_sym_279.of_matrix_lem_107 _ (aux_sym_279.aux_lem_31152 fun v => aux_sym_279.aux_lem_25029 fun m => (E.fin v).2 _)
  have h_step_4985 : A.AuxNs457 (aux_sym_279.aux_decl_290 (auxDef_8981 R) (pull node R (aux_sym_2956 E.z R))) := aux_sym_279.of_matrix_lem_316 _ h_step_5868
  have h_step_24349 := aux_sym_9833.log_finset_le_lem_31 d h_step_4985
  rw [d.reindex _ _ h_step_5868] at h_step_24349
  have aux_sym_5603 : E.aux_sym_10349 ((1 : ℚ), 0) := by
    refine ⟨by simp, fun v => ?_⟩
    simp [aux_sym_10033.AuxStruct29.aux_sym_378, E.cast v, hg v, aux_sym_3825, aux_sym_9362]
  have h_step_14496 : ∑ n ∈ Finset.range (2 * R * k),
      d.deg (aux_sym_9833.aux_decl_958 n (aux_sym_279.aux_decl_290 (auxDef_8981 R) (pull node R (aux_sym_2956 E.z R)))) =
        ∑ j ∈ Finset.range (2 * R * k), d.deg ((E.aux_sym_347 ((1 : ℚ), 0)).step ((E.aux_sym_5734 : ℝ) - (j : ℕ))) := by
    rw [← Finset.sum_range_reflect (fun j : ℕ => d.deg ((E.aux_sym_347 ((1 : ℚ), 0)).step ((E.aux_sym_5734 : ℝ) - (j : ℕ))))]
    refine Finset.sum_congr rfl fun n hn => ?_
    rw [Finset.mem_range] at hn
    rw [aux_lem_14709 E node hg hR hn, AuxNs6798.aux_eq_lem_7220 E.toAuxStruct29 aux_sym_5603]
  have h_step_10213 : 2 * E.aux_sym_5734 = 2 * R * k := by
    simp [aux_sym_10033.AuxStruct29.aux_sym_5734, hR, Finset.sum_const, Finset.card_univ, Fintype.card_fin]
    ring
  have hq : aux_sym_154 ((1 : ℤ), (0 : ℤ)) = ((1 : ℚ), (0 : ℚ)) := by simp [aux_sym_154]
  have hD := aux_sym_9833.MeasureIntegrableNs16.finset_sum_eq_lem_61 d E (p := ((1 : ℤ), (0 : ℤ))) isCoprime_one_left (hq ▸ aux_sym_5603)
  rw [hq, Finset.sum_neg_distrib, h_step_10213] at hD
  have hc1 : 1 ≤ Nat.clog 2 (2 * R * k) := Nat.clog_pos (by norm_num) hN2
  have aux_sym_5406 : 2 ^ (Nat.clog 2 (2 * R * k) - 1) < 2 * R * k := by
    have := Nat.pow_pred_clog_lt_self (b := 2) (by norm_num) hN2
    simpa [Nat.pred_eq_sub_one] using this
  have aux_sym_5417 : ((Nat.clog 2 (2 * R * k) : ℝ) - 1) * Real.log 2 < Real.log ((2 * R * k : ℕ) : ℝ) := by
    have h := Real.log_lt_log (by positivity)
      (show ((2 : ℝ) ^ (Nat.clog 2 (2 * R * k) - 1)) < ((2 * R * k : ℕ) : ℝ) by exact_mod_cast aux_sym_5406)
    rw [Real.log_pow, Nat.cast_sub hc1, Nat.cast_one] at h
    exact h
  have aux_sym_7560 : Real.log 2 ≤ Real.log ((2 * R * k : ℕ) : ℝ) :=
    Real.log_le_log (by norm_num) (by exact_mod_cast hN2)
  have h_step_42370 : ((2 * R * k : ℕ) : ℝ) = 2 * k * R := by push_cast; ring
  have hconst : ((2 * R * k : ℕ) : ℝ) * (Nat.clog 2 (2 * R * k) : ℝ) * Real.log 2 ≤
      4 * k * R * Real.log (2 * k * R) := by
    calc ((2 * R * k : ℕ) : ℝ) * (Nat.clog 2 (2 * R * k) : ℝ) * Real.log 2
        = ((2 * R * k : ℕ) : ℝ) * ((Nat.clog 2 (2 * R * k) : ℝ) * Real.log 2) := by ring
      _ ≤ ((2 * R * k : ℕ) : ℝ) * (2 * Real.log ((2 * R * k : ℕ) : ℝ)) := by
        refine mul_le_mul_of_nonneg_left ?_ (by positivity)
        rw [sub_mul, one_mul] at aux_sym_5417
        linarith
      _ = 4 * k * R * Real.log (2 * k * R) := by rw [h_step_42370]; ring
  linarith

theorem finset_sum_eq_lem_57 (f : ℝ → ℝ) (R : ℕ) :
    ∑ m : Fin (2 * R), f ((R : ℝ) - (m : ℕ)) = ∑ i ∈ Finset.Ioc (-(R : ℤ)) R, f (i : ℝ) := by
  rw [Fin.sum_univ_eq_sum_range (fun m => f ((R : ℝ) - (m : ℕ)))]
  refine Finset.sum_nbij' (fun m : ℕ => (R : ℤ) - m) (fun i : ℤ => ((R : ℤ) - i).toNat) ?_ ?_ ?_ ?_ ?_
  · intro m hm
    simp only [Finset.mem_coe, Finset.mem_range, Finset.mem_Ioc] at hm ⊢
    omega
  · intro i hi
    simp only [Finset.mem_coe, Finset.mem_range, Finset.mem_Ioc] at hi ⊢
    omega
  · intro m _
    simp
  · intro i hi
    simp only [Finset.mem_coe, Finset.mem_Ioc] at hi
    omega
  · intro m _
    push_cast
    rfl

theorem sum_eq_lem_40 {A : aux_sym_279} (d : AuxNs273 A) {k : ℕ} (E : AuxNs3693 A k) {R : ℕ} (hR : ∀ v, E.R v = R) :
    d.deg (aux_sym_2956 E.z R) = -∑ v, d.D (E.z v) := by
  have hw : ∀ v (m : Fin (2 * R)), A.AuxNs457 ((E.z v).step ((R : ℝ) - (m : ℕ))) := fun v m => (E.fin v).2 _
  rw [aux_sym_2956, d.sum_eq_lem_175 (fun v => aux_sym_279.aux_lem_25029 (hw v)), ← Finset.sum_neg_distrib]
  refine Finset.sum_congr rfl fun v _ => ?_
  have hint : aux_sym_10033.AuxNs2652 (E.z v) R := hR v ▸ E.int v
  rw [d.sum_eq_lem_266 (hw v), aux_sym_9833.finset_sum_eq_lem_7 d (E.fin v) hint, neg_neg]
  exact finset_sum_eq_lem_57 (fun a => d.deg ((E.z v).step a)) R

end AuxNs6776

end aux_sym_10207.aux_sym_4778
