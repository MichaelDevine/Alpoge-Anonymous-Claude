module
public import Proofs.CoreArithmetic.CombinatoricsGraphNs618ZmodZmod124
public import Proofs.CombinatoricsGraph.CombinatoricsGraphNs618CombinatoricsGraphLePart2
public import Proofs.ConvexMeasure.ConvexMeasureNs72ConvexMeasureLePart2

namespace PlacedTensorLiouville.CombinatoricsGraphNs618
end PlacedTensorLiouville.CombinatoricsGraphNs618
open PlacedTensorLiouville.CombinatoricsGraphNs618

@[expose] public section

noncomputable section
namespace AnalyticZeroFree
open PlacedTensorLiouville PlacedTensorLiouville.MatrixLinearNs370

variable {p n H N' : ℕ} {v : ℤ}

theorem core_arithmetic_le_lem_2798 (x : CoreArithmeticStruct342 H N') : 0 ≤ coreArithmeticDef_1178 x := by
  unfold coreArithmeticDef_1178 coreArithmeticDef_962 coreArithmeticDef_1524
  positivity

theorem core_arithmetic_le_lem_3658 (x : CoreArithmeticStruct342 H N') : 0 ≤ coreArithmeticDef_1178 x + H * coreArithmeticDef_1340 x := by
  have e : coreArithmeticDef_1178 x + H * coreArithmeticDef_1340 x = coreArithmeticDef_962 x + H * coreArithmeticDef_1716 x := by unfold coreArithmeticDef_1178 coreArithmeticDef_1340; ring
  rw [e]
  unfold coreArithmeticDef_962 coreArithmeticDef_1716
  positivity

theorem abs_le_lem_2234 (hN : 2 ≤ N') {w : ℤ} {K : ℕ} (hw : |w| ≤ K) (x : CoreArithmeticStruct342 H N') :
    |w * coreArithmeticDef_1340 x| ≤ ((K * N' : ℕ) : ℤ) := by
  obtain ⟨a0, a1⟩ := core_arithmetic_le_lem_1134 (H := H) hN x
  obtain ⟨matrix_linear_eq_lem_4104, mvpoly_poly_eq_lem_1986⟩ := core_arithmetic_le_lem_2276 (H := H) hN x
  have hY : |coreArithmeticDef_1340 x| ≤ N' := by
    unfold coreArithmeticDef_1340
    rw [abs_le]
    constructor <;> omega
  rw [abs_mul]
  push_cast
  exact mul_le_mul hw hY (abs_nonneg _) (by positivity)

theorem core_arithmetic_le_lem_1934 (hH : 2 ≤ H) (hN : 2 ≤ N') (K M : ℕ) :
    card_abs_prod_le_lem (fun o => coreArithmeticDef_852 H N' o < K ∨ (M : ℤ) ≤ coreArithmeticDef_852 H N' o) ≤
      ((K + (H * N' - M) : ℕ) : ℝ) / ((H * N' : ℕ) : ℝ) := by
  classical
  have : NeZero (H * N') := ⟨Nat.pos_iff_ne_zero.mp (Nat.mul_pos (by omega) (by omega))⟩
  obtain ⟨X, hX, h_le_hyp_10292⟩ := zmod_eq_lem_950 hH hN
  have e : (fun o => coreArithmeticDef_852 H N' o < K ∨ (M : ℤ) ≤ coreArithmeticDef_852 H N' o) =
      fun o => (fun x : ZMod (H * N') => x.val < K ∨ M ≤ x.val) (X o) := by
    funext o
    rw [← h_le_hyp_10292]
    simp only [core_arithmetic_iff_lem_206]
    apply propext
    omega
  rw [e, CombinatoricsGraphNs104.convex_measure_eq_lem_1192 hX (fun x : ZMod (H * N') => x.val < K ∨ M ≤ x.val)]
  unfold ComplexAnalyticNs196.card_abs_prod_le_lem
  rw [ZMod.card]
  apply div_le_div_of_nonneg_right _ (by positivity)
  exact_mod_cast (by convert card_zmod_le_lem_60 (N := H * N') K M)

theorem core_arithmetic_eq_lem_2636 (hH : 2 ≤ H) (hN : 2 ≤ N') (P : ℤ → Prop) :
    card_abs_prod_le_lem (fun o => P (coreArithmeticDef_852 H N' o + H * coreArithmeticDef_2252 N' o)) = card_abs_prod_le_lem (fun o => P (coreArithmeticDef_852 H N' o)) := by
  have : NeZero (H * N') := ⟨Nat.pos_iff_ne_zero.mp (Nat.mul_pos (by omega) (by omega))⟩
  obtain ⟨g, hg, -⟩ := combinatorics_graph_eq_lem_3894 hH hN
  obtain ⟨X, hX, h_le_hyp_10292⟩ := zmod_eq_lem_950 hH hN
  have hloc : Loc (fun o => P (coreArithmeticDef_852 H N' o)) := by
    rw [← h_le_hyp_10292]
    exact hX.1.comp (fun x : ZMod (H * N') => P ((x.val : ℕ) : ℤ))
  rw [← convex_measure_eq_lem_3330 g hloc]
  have e : ∀ o, coreArithmeticDef_852 H N' o + H * coreArithmeticDef_2252 N' o = coreArithmeticDef_852 H N' (g.1.symm o) := fun o => (congrFun hg o).symm
  simp only [e]
  rfl

theorem core_arithmetic_le_of_abs_lem_46 [NeZero p] (hH : 2 ≤ H) (hN : 2 ≤ N') {H' : ℕ} (core_arithmetic_eq_lem_15176 : |v| ≤ H')
    (hv' : |v + p - H| ≤ 2 * H') :
    card_abs_prod_le_lem (fun o => ¬ IsCoreArithmeticLePred356 p n H N' v (IsPrimeLePred116 (coreArithmeticDef_1906 H N') o)) ≤
      6 * (H' : ℝ) / H + 2 * (p : ℝ) ^ (n + 1) / (H * N') := by
  have hQ : 0 < p ^ (n + 1) := pow_pos (Nat.pos_of_ne_zero (NeZero.ne p)) _
  have h_ne_zero_hyp_118 : H * N' < H * N' / p ^ (n + 1) * p ^ (n + 1) + p ^ (n + 1) := Nat.lt_div_mul_add hQ
  have matrix_linear_eq_lem_4296 : |v + p - H| ≤ ((2 * H' : ℕ) : ℤ) := by push_cast; exact hv'
  have mvpoly_poly_eq_lem_1986 : card_abs_prod_le_lem (fun o => ¬ (0 ≤ IsCoreArithmeticLePred80 v (IsPrimeLePred116 (coreArithmeticDef_1906 H N') o) ∧
      IsCoreArithmeticLePred80 v (IsPrimeLePred116 (coreArithmeticDef_1906 H N') o) < ((H * N' / p ^ (n + 1) * p ^ (n + 1) : ℕ) : ℤ))) ≤
      ((H' * N' + (H * N' - (H * N' / p ^ (n + 1) * p ^ (n + 1) - H' * N')) : ℕ) : ℝ) /
        ((H * N' : ℕ) : ℝ) := by
    refine le_trans (ConvexMeasureNs72.convex_measure_iff_lem_124 ?_)
      (core_arithmetic_le_lem_1934 hH hN (H' * N') (H * N' / p ^ (n + 1) * p ^ (n + 1) - H' * N'))
    intro o ho
    rw [core_arithmetic_le_lem_5830 hH hN o]
    have hw := abs_le.mp (abs_le_lem_2234 hN core_arithmetic_eq_lem_15176 (IsPrimeLePred116 (coreArithmeticDef_1906 H N') o))
    have hU := core_arithmetic_le_lem_2798 (IsPrimeLePred116 (coreArithmeticDef_1906 H N') o)
    unfold IsCoreArithmeticLePred80 at ho
    generalize v * coreArithmeticDef_1340 (IsPrimeLePred116 (coreArithmeticDef_1906 H N') o) = w at ho hw
    generalize coreArithmeticDef_1178 (IsPrimeLePred116 (coreArithmeticDef_1906 H N') o) = U at ho hw hU ⊢
    generalize H' * N' = K at ho hw ⊢
    generalize H * N' / p ^ (n + 1) * p ^ (n + 1) = C at ho hw ⊢
    omega
  have polynomial_rings_eq_lem_4406 : card_abs_prod_le_lem (fun o => ¬ (0 ≤ IsCoreArithmeticLePred80 (v + p) (IsPrimeLePred116 (coreArithmeticDef_1906 H N') o) ∧
      IsCoreArithmeticLePred80 (v + p) (IsPrimeLePred116 (coreArithmeticDef_1906 H N') o) < ((H * N' / p ^ (n + 1) * p ^ (n + 1) : ℕ) : ℤ))) ≤
      ((2 * H' * N' + (H * N' - (H * N' / p ^ (n + 1) * p ^ (n + 1) - 2 * H' * N')) : ℕ) : ℝ) /
        ((H * N' : ℕ) : ℝ) := by
    have hs := core_arithmetic_eq_lem_2636 hH hN (fun u : ℤ => u < ((2 * H' * N' : ℕ) : ℤ) ∨
      ((H * N' / p ^ (n + 1) * p ^ (n + 1) - 2 * H' * N' : ℕ) : ℤ) ≤ u)
    refine le_trans (ConvexMeasureNs72.convex_measure_iff_lem_124 ?_) (hs.trans_le
      (core_arithmetic_le_lem_1934 hH hN (2 * H' * N') (H * N' / p ^ (n + 1) * p ^ (n + 1) - 2 * H' * N')))
    intro o ho
    rw [core_arithmetic_le_lem_5830 hH hN o, core_arithmetic_eq_lem_16154 (H := H) hN o]
    have e : IsCoreArithmeticLePred80 (v + p) (IsPrimeLePred116 (coreArithmeticDef_1906 H N') o) = (coreArithmeticDef_1178 (IsPrimeLePred116 (coreArithmeticDef_1906 H N') o) +
        H * coreArithmeticDef_1340 (IsPrimeLePred116 (coreArithmeticDef_1906 H N') o)) + (v + p - H) * coreArithmeticDef_1340 (IsPrimeLePred116 (coreArithmeticDef_1906 H N') o) := by
      unfold IsCoreArithmeticLePred80
      ring
    rw [e] at ho
    have hw := abs_le.mp (abs_le_lem_2234 hN matrix_linear_eq_lem_4296 (IsPrimeLePred116 (coreArithmeticDef_1906 H N') o))
    have hU := core_arithmetic_le_lem_3658 (IsPrimeLePred116 (coreArithmeticDef_1906 H N') o)
    generalize (v + p - H) * coreArithmeticDef_1340 (IsPrimeLePred116 (coreArithmeticDef_1906 H N') o) = w at ho hw
    generalize coreArithmeticDef_1178 (IsPrimeLePred116 (coreArithmeticDef_1906 H N') o) + H * coreArithmeticDef_1340 (IsPrimeLePred116 (coreArithmeticDef_1906 H N') o) = U at ho hw hU ⊢
    generalize 2 * H' * N' = K at ho hw ⊢
    generalize H * N' / p ^ (n + 1) * p ^ (n + 1) = C at ho hw ⊢
    omega
  refine le_trans (ConvexMeasureNs72.convex_measure_le_lem_1206 ?_) ((add_le_add mvpoly_poly_eq_lem_1986 polynomial_rings_eq_lem_4406).trans ?_)
  · intro o h1 h2 h3
    exact h3 ⟨(not_not.mp h1).1, (not_not.mp h1).2, (not_not.mp h2).1, (not_not.mp h2).2⟩
  have val_fld_4070 : (0 : ℝ) < ((H * N' : ℕ) : ℝ) := by
    exact_mod_cast Nat.mul_pos (by omega) (by omega)
  have ha : (H' * N' + (H * N' - (H * N' / p ^ (n + 1) * p ^ (n + 1) - H' * N'))) +
      (2 * H' * N' + (H * N' - (H * N' / p ^ (n + 1) * p ^ (n + 1) - 2 * H' * N'))) ≤
      6 * (H' * N') + 2 * p ^ (n + 1) := by
    rw [show 2 * H' * N' = 2 * (H' * N') by ring]
    generalize H' * N' = K
    generalize H * N' / p ^ (n + 1) * p ^ (n + 1) = C at h_ne_zero_hyp_118 ⊢
    generalize H * N' = N at h_ne_zero_hyp_118 ⊢
    generalize p ^ (n + 1) = Q at h_ne_zero_hyp_118 ⊢
    omega
  have h_ne_zero_hyp_280 : (H : ℝ) ≠ 0 := by exact_mod_cast (show H ≠ 0 by omega)
  have h_ne_zero_hyp_1684 : (N' : ℝ) ≠ 0 := by exact_mod_cast (show N' ≠ 0 by omega)
  calc _ = (((H' * N' + (H * N' - (H * N' / p ^ (n + 1) * p ^ (n + 1) - H' * N'))) +
      (2 * H' * N' + (H * N' - (H * N' / p ^ (n + 1) * p ^ (n + 1) - 2 * H' * N'))) : ℕ) : ℝ) /
        ((H * N' : ℕ) : ℝ) := by rw [← add_div, ← Nat.cast_add]
    _ ≤ ((6 * (H' * N') + 2 * p ^ (n + 1) : ℕ) : ℝ) / ((H * N' : ℕ) : ℝ) :=
        div_le_div_of_nonneg_right (by exact_mod_cast ha) val_fld_4070.le
    _ = 6 * (H' : ℝ) / H + 2 * (p : ℝ) ^ (n + 1) / (H * N') := by
        push_cast
        field_simp

end AnalyticZeroFree
