import Proofs.Metric.CoprimeDistLog2
import Proofs.Measure.MeasureFilterDist8
import Proofs.Measure.MeasureIntegralFilter2
import Proofs.Measure.MeasureIntegralMatrixEq4
import Proofs.Measure.MeasureFilterDistEqZero2

open scoped NNReal
noncomputable section
namespace aux_sym_4781.AuxNs4466
open aux_sym_4249 aux_sym_4249.aux_sym_279 aux_sym_10020

private theorem finset_sum_eq_lem_36 (f : ℤ → ℝ) {m n k : ℤ} (hmn : m ≤ n) (hnk : n ≤ k) :
    ∑ i ∈ Finset.Ioc m k, f i = ∑ i ∈ Finset.Ioc m n, f i + ∑ i ∈ Finset.Ioc n k, f i := by
  rw [← Finset.sum_union (Finset.Ioc_disjoint_Ioc_of_le le_rfl),
    Finset.Ioc_union_Ioc_eq_Ioc hmn hnk]

private theorem finset_sum_eq_lem_113 (f : ℤ → ℝ) (m n c : ℤ) :
    ∑ i ∈ Finset.Ioc m n, f (i + c) = ∑ j ∈ Finset.Ioc (m + c) (n + c), f j := by
  rw [← Finset.map_add_right_Ioc, Finset.sum_map]
  rfl

private theorem nnreal_le_lem_40 {A : aux_sym_279} (y : A.M.F) (a i : ℤ) (L : ℕ) :
    (AuxNs1028.AuxNs6111.aux_sym_5108 (a : ℝ) (L : ℝ≥0) y).step (i : ℝ) =
      if i ≤ a then y.step (i : ℝ) else y.step ((i + L : ℤ) : ℝ) := by
  rw [AuxNs1028.AuxNs6111.aux_le_lem_1785]
  simp only [Int.cast_le, NNReal.coe_natCast, Int.cast_add, Int.cast_natCast]

private theorem integral_nnreal_eq_lem {A : aux_sym_279} {y : A.M.F} {R : ℕ}
    (hy : aux_sym_10033.AuxNs2652 y R) (a : ℤ) (L : ℕ) (χ : A.M.Sub Unit → ℝ) (h₀ : χ ⊥ = 0) (h₁ : χ ⊤ = 0) :
    ∫ c, χ (y.step c) = (∫ c, χ ((AuxNs1028.AuxNs6111.aux_sym_5108 (a : ℝ) (L : ℝ≥0) y).step c)) +
      ∑ i ∈ Finset.Ioc a (a + L), χ (y.step (i : ℝ)) := by
  set z := AuxNs1028.AuxNs6111.aux_sym_5108 (a : ℝ) (L : ℝ≥0) y
  set N := R + L + a.natAbs
  have hN : (N : ℤ) = R + L + |a| := by simp only [N, Nat.cast_add, Int.natCast_natAbs]
  have ha := abs_nonneg a
  have aux_sym_8854 := neg_abs_le a
  have hau := le_abs_self a
  rw [(hy.aux_sym_224 (by omega : R ≤ N)).integral_lem_8 χ h₀ h₁,
    ((AuxNs1028.AuxNs6111.aux_lem_33046 a L hy).aux_sym_224 (by omega : R + L ≤ N)).integral_lem_8 χ h₀ h₁, hN]
  set M : ℤ := R + L + |a|
  have high : ∑ j ∈ Finset.Ioc M (M + L), χ (y.step (j : ℝ)) = 0 :=
    Finset.sum_eq_zero fun j hj => by
      have hj : (R : ℝ) < j := by exact_mod_cast (show (R : ℤ) < j by grind)
      rw [hy.aux_sym_7862.high _ hj, h₀]
  have below : ∑ i ∈ Finset.Ioc (-M) a, χ (z.step (i : ℝ)) =
      ∑ i ∈ Finset.Ioc (-M) a, χ (y.step (i : ℝ)) :=
    Finset.sum_congr rfl fun i hi => by simp [z, nnreal_le_lem_40, (Finset.mem_Ioc.1 hi).2]
  have above : ∑ i ∈ Finset.Ioc a M, χ (z.step (i : ℝ)) =
      ∑ i ∈ Finset.Ioc a M, χ (y.step ((i + (L : ℤ) : ℤ) : ℝ)) :=
    Finset.sum_congr rfl fun i hi => by
      simp [z, nnreal_le_lem_40, not_le.2 (Finset.mem_Ioc.1 hi).1]
  have := finset_sum_eq_lem_113 (fun j => χ (y.step (j : ℝ))) a M L
  have := finset_sum_eq_lem_36 (fun i => χ (y.step (i : ℝ))) (by omega : -M ≤ a) (by omega : a ≤ M)
  have := finset_sum_eq_lem_36 (fun i => χ (y.step (i : ℝ))) (by omega : a ≤ a + L)
    (by omega : a + L ≤ M)
  have := finset_sum_eq_lem_36 (fun i => χ (y.step (i : ℝ))) (by omega : a + L ≤ M)
    (by omega : M ≤ M + L)
  have := finset_sum_eq_lem_36 (fun i => χ (z.step (i : ℝ))) (by omega : -M ≤ a) (by omega : a ≤ M)
  linarith

private theorem eq_of_nnreal_lem_34 {A : aux_sym_279} (a c : ℝ) (k : ℝ≥0) :
    AuxNs1028.AuxNs6111.aux_sym_5108 a k (aux_sym_6440.const c : A.M.F) = aux_sym_6440.const (max (min c a) (c - k)) := by
  ext1
  funext t
  simp only [AuxNs1028.AuxNs6111.aux_le_lem_1785, aux_sym_6440.aux_sym_7735]
  have hk : (0 : ℝ) ≤ k := k.coe_nonneg
  split_ifs <;> grind

theorem aux_sym_3612 : nnrealDef_147 := by
  intro A d q n y R L a hn hfin aux_sym_9320 hL
  have h_step_44314 := integral_nnreal_eq_lem aux_sym_9320 a L d.deg d.aux_lem_32774 d.aux_eq_zero_lem_858
  have aux_sym_9873 := integral_nnreal_eq_lem aux_sym_9320 a L (fun S => A.aux_sym_7820 q S n)
    (aux_eq_zero_lem_1641 q n) (aux_eq_zero_lem_800 q hn)
  set z := AuxNs1028.AuxNs6111.aux_sym_5108 (a : ℝ) (L : ℝ≥0) y
  have hz : A.AuxNs1526 z := hfin.aux_lem_14873 AuxNs1028.AuxNs6111.aux_lem_9453
  have hm : aux_sym_4249.aux_sym_127 (A.M.Sub Unit) = 1 := A.mass
  have aux_sym_6851 : ∑ i ∈ Finset.Ioc a (a + L), d.deg (y.step (i : ℝ)) ≤ 0 :=
    Finset.sum_nonpos fun i _ => d.nonpos _ (hfin.2 _)
  refine ⟨hz, AuxNs1028.AuxNs6111.aux_lem_33046 a L aux_sym_9320, ?_, ?_, fun P => ?_, ?_⟩
  · simp only [AuxNs273.D]
    linarith
  · have center : dist y (aux_sym_6440.const (aux_sym_6440.aux_sym_181 y)) = aux_sym_2804 y.aux_sym_2728 := by
      have e := aux_sym_6440.dist_eq_lem_107 hm y (aux_sym_6440.aux_sym_181 y)
      rw [sub_self, zero_pow two_ne_zero, add_zero] at e
      exact (pow_left_inj₀ dist_nonneg (aux_sym_6881 _) two_ne_zero).1 e
    calc aux_sym_2804 z.aux_sym_2728
        ≤ dist z (aux_sym_6440.const (max (min (aux_sym_6440.aux_sym_181 y) (a : ℝ)) (aux_sym_6440.aux_sym_181 y - (L : ℝ≥0)))) :=
          aux_sym_6440.dist_le_lem_18 hm _ _
      _ = dist z (AuxNs1028.AuxNs6111.aux_sym_5108 (a : ℝ) (L : ℝ≥0) (aux_sym_6440.const (aux_sym_6440.aux_sym_181 y) : A.M.F)) := by
          rw [eq_of_nnreal_lem_34]
      _ ≤ dist y (aux_sym_6440.const (aux_sym_6440.aux_sym_181 y)) := AuxNs1028.AuxNs6111.dist_le_lem_243 _ _
      _ = aux_sym_2804 y.aux_sym_2728 := center
  · ext1
    funext c
    rw [aux_sym_279.aux_sym_4084, AuxNs1028.AuxNs6111.aux_le_lem_1785, AuxNs1028.AuxNs6111.aux_le_lem_1785]
    split_ifs <;> rfl
  · obtain ⟨c, hc, aux_sym_9131⟩ := (Finset.Ioc a (a + L)).exists_max_image
      (fun j : ℤ => auxDef_9464 d q n (y.step (j : ℝ))) ⟨a + L, by simp [hL]⟩
    refine ⟨c, (Finset.mem_Ioc.1 hc).1, (Finset.mem_Ioc.1 hc).2, ?_⟩
    have total := Finset.sum_le_card_nsmul _ _ _ aux_sym_9131
    rw [Int.card_Ioc, add_sub_cancel_left, Int.toNat_natCast, nsmul_eq_mul] at total
    simp only [auxDef_9464, Finset.sum_add_distrib, ← Finset.mul_sum] at total
    simp only [logDef_98, auxDef_9464, AuxNs273.D]
    rw [integral_eq_lem_46 q hz.1 hn, integral_eq_lem_46 q hfin.1 hn, aux_sym_9873, mul_add]
    linarith

end aux_sym_4781.AuxNs4466
