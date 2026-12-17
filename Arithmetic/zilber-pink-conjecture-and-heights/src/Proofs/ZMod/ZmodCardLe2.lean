module
public import Proofs.ZMod.ZmodFinsetCard36
public import Proofs.ZMod.ZmodNnrealFinsetLe2
public import Proofs.Measure.MeasurableMeasureFinsetLe2

namespace aux_sym_4249.aux_sym_6157
end aux_sym_4249.aux_sym_6157
open aux_sym_4249.aux_sym_6157

@[expose] public section

noncomputable section
namespace aux_sym_9833
open aux_sym_4249 aux_sym_4249.aux_sym_1256

variable {p n H N' : ℕ} {v : ℤ}

theorem aux_le_lem_4263 (x : auxDef_9358 H N') : 0 ≤ auxDef_5674 x := by
  unfold auxDef_5674 auxDef_4533 auxDef_7242
  positivity

theorem aux_le_lem_5591 (x : auxDef_9358 H N') : 0 ≤ auxDef_5674 x + H * auxDef_6355 x := by
  have e : auxDef_5674 x + H * auxDef_6355 x = auxDef_4533 x + H * auxDef_8134 x := by unfold auxDef_5674 auxDef_6355; ring
  rw [e]
  unfold auxDef_4533 auxDef_8134
  positivity

theorem aux_le_lem_9663 (hN : 2 ≤ N') {w : ℤ} {K : ℕ} (hw : |w| ≤ K) (x : auxDef_9358 H N') :
    |w * auxDef_6355 x| ≤ ((K * N' : ℕ) : ℤ) := by
  obtain ⟨a0, a1⟩ := aux_le_lem_1640 (H := H) hN x
  obtain ⟨aux_sym_3389, aux_sym_8407⟩ := aux_le_lem_3449 (H := H) hN x
  have hY : |auxDef_6355 x| ≤ N' := by
    unfold auxDef_6355
    rw [abs_le]
    constructor <;> omega
  rw [abs_mul]
  push_cast
  exact mul_le_mul hw hY (abs_nonneg _) (by positivity)

theorem aux_le_lem_2884 (hH : 2 ≤ H) (hN : 2 ≤ N') (K M : ℕ) :
    aux_sym_297 (fun o => auxDef_3995 H N' o < K ∨ (M : ℤ) ≤ auxDef_3995 H N' o) ≤
      ((K + (H * N' - M) : ℕ) : ℝ) / ((H * N' : ℕ) : ℝ) := by
  classical
  have : NeZero (H * N') := ⟨Nat.pos_iff_ne_zero.mp (Nat.mul_pos (by omega) (by omega))⟩
  obtain ⟨X, hX, h_step_36681⟩ := zmod_eq_lem_213 hH hN
  have e : (fun o => auxDef_3995 H N' o < K ∨ (M : ℤ) ≤ auxDef_3995 H N' o) =
      fun o => (fun x : ZMod (H * N') => x.val < K ∨ M ≤ x.val) (X o) := by
    funext o
    rw [← h_step_36681]
    simp only [aux_sym_1850]
    apply propext
    omega
  rw [e, aux_sym_1069.aux_eq_lem_2616 hX (fun x : ZMod (H * N') => x.val < K ∨ M ≤ x.val)]
  unfold aux_sym_10343.aux_sym_297
  rw [ZMod.card]
  apply div_le_div_of_nonneg_right _ (by positivity)
  exact_mod_cast (by convert zmod_finset_le_lem_33 (N := H * N') K M)

theorem aux_eq_lem_1831 (hH : 2 ≤ H) (hN : 2 ≤ N') (P : ℤ → Prop) :
    aux_sym_297 (fun o => P (auxDef_3995 H N' o + H * auxDef_10829 N' o)) = aux_sym_297 (fun o => P (auxDef_3995 H N' o)) := by
  have : NeZero (H * N') := ⟨Nat.pos_iff_ne_zero.mp (Nat.mul_pos (by omega) (by omega))⟩
  obtain ⟨g, hg, -⟩ := aux_eq_lem_10394 hH hN
  obtain ⟨X, hX, h_step_36681⟩ := zmod_eq_lem_213 hH hN
  have hloc : Loc (fun o => P (auxDef_3995 H N' o)) := by
    rw [← h_step_36681]
    exact hX.1.comp (fun x : ZMod (H * N') => P ((x.val : ℕ) : ℤ))
  rw [← aux_eq_lem_7317 g hloc]
  have e : ∀ o, auxDef_3995 H N' o + H * auxDef_10829 N' o = auxDef_3995 H N' (g.1.symm o) := fun o => (congrFun hg o).symm
  simp only [e]
  rfl

theorem aux_le_lem_6451 [NeZero p] (hH : 2 ≤ H) (hN : 2 ≤ N') {H' : ℕ} (aux_sym_6589 : |v| ≤ H')
    (hv' : |v + p - H| ≤ 2 * H') :
    aux_sym_297 (fun o => ¬ auxDef_9807 p n H N' v (aux_sym_9859 (finsetDef_292 H N') o)) ≤
      6 * (H' : ℝ) / H + 2 * (p : ℝ) ^ (n + 1) / (H * N') := by
  have hQ : 0 < p ^ (n + 1) := pow_pos (Nat.pos_of_ne_zero (NeZero.ne p)) _
  have h_step_3798 : H * N' < H * N' / p ^ (n + 1) * p ^ (n + 1) + p ^ (n + 1) := Nat.lt_div_mul_add hQ
  have aux_sym_3543 : |v + p - H| ≤ ((2 * H' : ℕ) : ℤ) := by push_cast; exact hv'
  have aux_sym_8407 : aux_sym_297 (fun o => ¬ (0 ≤ aux_sym_2083 v (aux_sym_9859 (finsetDef_292 H N') o) ∧
      aux_sym_2083 v (aux_sym_9859 (finsetDef_292 H N') o) < ((H * N' / p ^ (n + 1) * p ^ (n + 1) : ℕ) : ℤ))) ≤
      ((H' * N' + (H * N' - (H * N' / p ^ (n + 1) * p ^ (n + 1) - H' * N')) : ℕ) : ℝ) /
        ((H * N' : ℕ) : ℝ) := by
    refine le_trans (AuxNs325.aux_le_lem_3747 ?_)
      (aux_le_lem_2884 hH hN (H' * N') (H * N' / p ^ (n + 1) * p ^ (n + 1) - H' * N'))
    intro o ho
    rw [aux_eq_lem_14223 hH hN o]
    have hw := abs_le.mp (aux_le_lem_9663 hN aux_sym_6589 (aux_sym_9859 (finsetDef_292 H N') o))
    have hU := aux_le_lem_4263 (aux_sym_9859 (finsetDef_292 H N') o)
    unfold aux_sym_2083 at ho
    generalize v * auxDef_6355 (aux_sym_9859 (finsetDef_292 H N') o) = w at ho hw
    generalize auxDef_5674 (aux_sym_9859 (finsetDef_292 H N') o) = U at ho hw hU ⊢
    generalize H' * N' = K at ho hw ⊢
    generalize H * N' / p ^ (n + 1) * p ^ (n + 1) = C at ho hw ⊢
    omega
  have aux_sym_6691 : aux_sym_297 (fun o => ¬ (0 ≤ aux_sym_2083 (v + p) (aux_sym_9859 (finsetDef_292 H N') o) ∧
      aux_sym_2083 (v + p) (aux_sym_9859 (finsetDef_292 H N') o) < ((H * N' / p ^ (n + 1) * p ^ (n + 1) : ℕ) : ℤ))) ≤
      ((2 * H' * N' + (H * N' - (H * N' / p ^ (n + 1) * p ^ (n + 1) - 2 * H' * N')) : ℕ) : ℝ) /
        ((H * N' : ℕ) : ℝ) := by
    have hs := aux_eq_lem_1831 hH hN (fun u : ℤ => u < ((2 * H' * N' : ℕ) : ℤ) ∨
      ((H * N' / p ^ (n + 1) * p ^ (n + 1) - 2 * H' * N' : ℕ) : ℤ) ≤ u)
    refine le_trans (AuxNs325.aux_le_lem_3747 ?_) (hs.trans_le
      (aux_le_lem_2884 hH hN (2 * H' * N') (H * N' / p ^ (n + 1) * p ^ (n + 1) - 2 * H' * N')))
    intro o ho
    rw [aux_eq_lem_14223 hH hN o, aux_eq_lem_10440 (H := H) hN o]
    have e : aux_sym_2083 (v + p) (aux_sym_9859 (finsetDef_292 H N') o) = (auxDef_5674 (aux_sym_9859 (finsetDef_292 H N') o) +
        H * auxDef_6355 (aux_sym_9859 (finsetDef_292 H N') o)) + (v + p - H) * auxDef_6355 (aux_sym_9859 (finsetDef_292 H N') o) := by
      unfold aux_sym_2083
      ring
    rw [e] at ho
    have hw := abs_le.mp (aux_le_lem_9663 hN aux_sym_3543 (aux_sym_9859 (finsetDef_292 H N') o))
    have hU := aux_le_lem_5591 (aux_sym_9859 (finsetDef_292 H N') o)
    generalize (v + p - H) * auxDef_6355 (aux_sym_9859 (finsetDef_292 H N') o) = w at ho hw
    generalize auxDef_5674 (aux_sym_9859 (finsetDef_292 H N') o) + H * auxDef_6355 (aux_sym_9859 (finsetDef_292 H N') o) = U at ho hw hU ⊢
    generalize 2 * H' * N' = K at ho hw ⊢
    generalize H * N' / p ^ (n + 1) * p ^ (n + 1) = C at ho hw ⊢
    omega
  refine le_trans (AuxNs325.aux_le_lem_2945 ?_) ((add_le_add aux_sym_8407 aux_sym_6691).trans ?_)
  · intro o h1 h2 h3
    exact h3 ⟨(not_not.mp h1).1, (not_not.mp h1).2, (not_not.mp h2).1, (not_not.mp h2).2⟩
  have aux_sym_6804 : (0 : ℝ) < ((H * N' : ℕ) : ℝ) := by
    exact_mod_cast Nat.mul_pos (by omega) (by omega)
  have ha : (H' * N' + (H * N' - (H * N' / p ^ (n + 1) * p ^ (n + 1) - H' * N'))) +
      (2 * H' * N' + (H * N' - (H * N' / p ^ (n + 1) * p ^ (n + 1) - 2 * H' * N'))) ≤
      6 * (H' * N') + 2 * p ^ (n + 1) := by
    rw [show 2 * H' * N' = 2 * (H' * N') by ring]
    generalize H' * N' = K
    generalize H * N' / p ^ (n + 1) * p ^ (n + 1) = C at h_step_3798 ⊢
    generalize H * N' = N at h_step_3798 ⊢
    generalize p ^ (n + 1) = Q at h_step_3798 ⊢
    omega
  have h_step_8519 : (H : ℝ) ≠ 0 := by exact_mod_cast (show H ≠ 0 by omega)
  have h_step_45803 : (N' : ℝ) ≠ 0 := by exact_mod_cast (show N' ≠ 0 by omega)
  calc _ = (((H' * N' + (H * N' - (H * N' / p ^ (n + 1) * p ^ (n + 1) - H' * N'))) +
      (2 * H' * N' + (H * N' - (H * N' / p ^ (n + 1) * p ^ (n + 1) - 2 * H' * N'))) : ℕ) : ℝ) /
        ((H * N' : ℕ) : ℝ) := by rw [← add_div, ← Nat.cast_add]
    _ ≤ ((6 * (H' * N') + 2 * p ^ (n + 1) : ℕ) : ℝ) / ((H * N' : ℕ) : ℝ) :=
        div_le_div_of_nonneg_right (by exact_mod_cast ha) aux_sym_6804.le
    _ = 6 * (H' : ℝ) / H + 2 * (p : ℝ) ^ (n + 1) / (H * N') := by
        push_cast
        field_simp

end aux_sym_9833
