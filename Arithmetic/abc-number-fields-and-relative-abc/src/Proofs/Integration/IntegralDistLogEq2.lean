import Proofs.Metric.CoprimeDistLog3
import Proofs.Measure.MeasureFilterDist8
import Proofs.Measure.MeasureIntegralFilter2
import Proofs.Measure.MeasureIntegralMatrixEq4
import Proofs.Measure.MeasureFilterDistEqZero2

open scoped NNReal BigOperators
noncomputable section
namespace aux_sym_5167.E.AuxNs124
open aux_sym_4249 aux_sym_4249.aux_sym_279 aux_sym_10020

theorem finset_sum_eq_lem_36 (f : ℤ → ℝ) {m n k : ℤ} (hmn : m ≤ n) (hnk : n ≤ k) :
    ∑ i ∈ Finset.Ioc m k, f i = ∑ i ∈ Finset.Ioc m n, f i + ∑ i ∈ Finset.Ioc n k, f i := by
  rw [← Finset.sum_union (Finset.Ioc_disjoint_Ioc_of_le le_rfl),
      Finset.Ioc_union_Ioc_eq_Ioc hmn hnk]

theorem finset_sum_eq_lem_113 (f : ℤ → ℝ) (m n c : ℤ) :
    ∑ i ∈ Finset.Ioc m n, f (i + c) = ∑ j ∈ Finset.Ioc (m + c) (n + c), f j := by
  rw [← Finset.map_add_right_Ioc, Finset.sum_map]
  rfl

theorem nnreal_le_lem_40 {A : aux_sym_279} (y : A.M.F) (a i : ℤ) (L : ℕ) :
    (AuxNs1028.AuxNs6111.aux_sym_5108 (a : ℝ) (L : ℝ≥0) y).step (i : ℝ) =
      if i ≤ a then y.step (i : ℝ) else y.step ((i + L : ℤ) : ℝ) := by
  rw [AuxNs1028.AuxNs6111.aux_le_lem_1785]
  simp only [Int.cast_le, NNReal.coe_natCast, Int.cast_add, Int.cast_natCast]

theorem integral_nnreal_eq_lem {A : aux_sym_279} {y : A.M.F} {R : ℕ} (hy : aux_sym_10033.AuxNs2652 y R)
    (a : ℤ) (L : ℕ)
    (χ : A.M.Sub Unit → ℝ) (h₀ : χ ⊥ = 0) (h₁ : χ ⊤ = 0) :
    ∫ c, χ (y.step c) = (∫ c, χ ((AuxNs1028.AuxNs6111.aux_sym_5108 (a : ℝ) (L : ℝ≥0) y).step c)) +
      ∑ i ∈ Finset.Ioc a (a + L), χ (y.step (i : ℝ)) := by
  have h_step_9341 : aux_sym_10033.AuxNs2652 y (R + L + a.natAbs) := hy.aux_sym_224 (by omega)
  have hrM : aux_sym_10033.AuxNs2652 (AuxNs1028.AuxNs6111.aux_sym_5108 (a : ℝ) (L : ℝ≥0) y) (R + L + a.natAbs) :=
    (AuxNs1028.AuxNs6111.aux_lem_33046 a L hy).aux_sym_224 (by omega)
  have hyI := h_step_9341.integral_lem_8 χ h₀ h₁
  have h_step_3302 : ∫ c, χ ((AuxNs1028.AuxNs6111.aux_sym_5108 (a : ℝ) (L : ℝ≥0) y).step c) =
      ∑ i ∈ Finset.Ioc (-((R + L + a.natAbs : ℕ) : ℤ)) ((R + L + a.natAbs : ℕ) : ℤ),
        χ ((AuxNs1028.AuxNs6111.aux_sym_5108 (a : ℝ) (L : ℝ≥0) y).step (i : ℝ)) := hrM.integral_lem_8 χ h₀ h₁
  have hM : ((R + L + a.natAbs : ℕ) : ℤ) = R + L + |a| := by
    simp only [Nat.cast_add, Int.natCast_natAbs]
  rw [hM] at hyI h_step_3302
  have h_step_12408 : (0 : ℤ) ≤ R := Nat.cast_nonneg R
  have h_step_14704 : (0 : ℤ) ≤ L := Nat.cast_nonneg L
  have key : ∀ M : ℤ, -M ≤ a → a + L ≤ M → (R : ℤ) ≤ M →
      ∑ i ∈ Finset.Ioc (-M) M, χ (y.step (i : ℝ)) =
        ∑ i ∈ Finset.Ioc (-M) M, χ ((AuxNs1028.AuxNs6111.aux_sym_5108 (a : ℝ) (L : ℝ≥0) y).step (i : ℝ)) +
          ∑ i ∈ Finset.Ioc a (a + L), χ (y.step (i : ℝ)) := by
    intro M low high h_step_14193
    have zero : ∑ j ∈ Finset.Ioc M (M + L), χ (y.step (j : ℝ)) = 0 :=
        Finset.sum_eq_zero fun j hj => by
      have hj : (R : ℤ) < j := by have := (Finset.mem_Ioc.1 hj).1; omega
      have hj' : (R : ℝ) < (j : ℝ) := by exact_mod_cast hj
      rw [hy.aux_sym_7862.high _ hj', h₀]
    have hyS := finset_sum_eq_lem_36 (fun i => χ (y.step (i : ℝ))) low (show a ≤ M by omega)
    have h_step_38462 := finset_sum_eq_lem_36 (fun i => χ (y.step (i : ℝ))) (show a ≤ a + L by omega) high
    have h_step_6738 := finset_sum_eq_lem_36 (fun j => χ (y.step (j : ℝ))) high (show M ≤ M + L by omega)
    have hrS := finset_sum_eq_lem_36 (fun i =>
        χ ((AuxNs1028.AuxNs6111.aux_sym_5108 (a : ℝ) (L : ℝ≥0) y).step (i : ℝ))) low
      (show a ≤ M by omega)
    have h_step_45126 := finset_sum_eq_lem_113 (fun j => χ (y.step (j : ℝ))) a M L
    have below : ∑ i ∈ Finset.Ioc (-M) a, χ ((AuxNs1028.AuxNs6111.aux_sym_5108 (a : ℝ) (L : ℝ≥0) y).step (i : ℝ)) =
        ∑ i ∈ Finset.Ioc (-M) a, χ (y.step (i : ℝ)) :=
      Finset.sum_congr rfl fun i hi => by rw [nnreal_le_lem_40, if_pos (Finset.mem_Ioc.1 hi).2]
    have above : ∑ i ∈ Finset.Ioc a M, χ ((AuxNs1028.AuxNs6111.aux_sym_5108 (a : ℝ) (L : ℝ≥0) y).step (i : ℝ)) =
        ∑ i ∈ Finset.Ioc a M, χ (y.step ((i + (L : ℤ) : ℤ) : ℝ)) :=
      Finset.sum_congr rfl fun i hi => by
        rw [nnreal_le_lem_40, if_neg (not_le.2 (Finset.mem_Ioc.1 hi).1)]
    linarith
  calc ∫ c, χ (y.step c) = ∑ i ∈ Finset.Ioc (-((R : ℤ) + L + |a|)) ((R : ℤ) + L + |a|),
        χ (y.step (i : ℝ)) := hyI
    _ = ∑ i ∈ Finset.Ioc (-((R : ℤ) + L + |a|)) ((R : ℤ) + L + |a|),
          χ ((AuxNs1028.AuxNs6111.aux_sym_5108 (a : ℝ) (L : ℝ≥0) y).step (i : ℝ)) +
          ∑ i ∈ Finset.Ioc a (a + L), χ (y.step (i : ℝ)) :=
        key _ (by linarith [neg_abs_le a]) (by linarith [le_abs_self a])
            (by linarith [abs_nonneg a])
    _ = (∫ c, χ ((AuxNs1028.AuxNs6111.aux_sym_5108 (a : ℝ) (L : ℝ≥0) y).step c)) + ∑ i ∈ Finset.Ioc a (a + L),
        χ (y.step (i : ℝ)) :=
        (congrArg (fun t => t + ∑ i ∈ Finset.Ioc a (a + L), χ (y.step (i : ℝ))) h_step_3302).symm

theorem eq_of_nnreal_lem_34 {A : aux_sym_279} (a c : ℝ) (k : ℝ≥0) :
    AuxNs1028.AuxNs6111.aux_sym_5108 a k (aux_sym_6440.const c : A.M.F) = aux_sym_6440.const (max (min c a) (c + -(k : ℝ))) := by
  ext1
  funext t
  rw [AuxNs1028.AuxNs6111.aux_le_lem_1785, aux_sym_6440.aux_sym_7735, aux_sym_6440.aux_sym_7735, aux_sym_6440.aux_sym_7735]
  have hk : (0 : ℝ) ≤ k := NNReal.coe_nonneg _
  rcases le_or_gt t a with ht | ht
  · rw [if_pos ht]
    refine if_congr ⟨fun h => le_max_of_le_left (le_min h ht), fun h => ?_⟩ rfl rfl
    rcases le_max_iff.1 h with h | h
    · exact h.trans (min_le_left _ _)
    · linarith
  · rw [if_neg (not_le.2 ht)]
    refine if_congr ⟨fun h => le_max_of_le_right (by linarith), fun h => ?_⟩ rfl rfl
    rcases le_max_iff.1 h with h | h
    · linarith [min_le_right c a]
    · linarith

theorem aux_lem_8416 : AuxNs81 := by
  intro A d q n y R L a hn hfin aux_sym_9320 hL
  have aux_sym_818 : A.AuxNs1526 (AuxNs1028.AuxNs6111.aux_sym_5108 (a : ℝ) (L : ℝ≥0) y) :=
      hfin.aux_lem_14873 AuxNs1028.AuxNs6111.aux_lem_9453
  have hm : aux_sym_4249.aux_sym_127 (A.M.Sub Unit) = 1 := A.mass
  have h_step_44314 := integral_nnreal_eq_lem aux_sym_9320 a L (fun S => d.deg S) d.aux_lem_32774 d.aux_eq_zero_lem_858
  have aux_sym_9873 := integral_nnreal_eq_lem aux_sym_9320 a L (fun S => A.aux_sym_7820 q S n) (aux_eq_zero_lem_1641 q n)
      (aux_eq_zero_lem_800 q hn)
  have h_step_49389 : ∑ i ∈ Finset.Ioc a (a + L), d.deg (y.step (i : ℝ)) ≤ 0 :=
    Finset.sum_nonpos fun i _ => d.nonpos _ (hfin.2 _)
  refine ⟨aux_sym_818, AuxNs1028.AuxNs6111.aux_lem_33046 a L aux_sym_9320, ?_, ?_, ?_, ?_⟩
  · simp only [AuxNs273.D]
    linarith
  · have center : dist y (aux_sym_6440.const (aux_sym_6440.aux_sym_181 y)) = aux_sym_2804 y.aux_sym_2728 := by
      have e := aux_sym_6440.dist_eq_lem_107 hm y (aux_sym_6440.aux_sym_181 y)
      rw [sub_self, zero_pow two_ne_zero, add_zero] at e
      exact (pow_left_inj₀ dist_nonneg (aux_sym_6881 _) two_ne_zero).1 e
    calc aux_sym_2804 (AuxNs1028.AuxNs6111.aux_sym_5108 (a : ℝ) (L : ℝ≥0) y).aux_sym_2728
        ≤ dist (AuxNs1028.AuxNs6111.aux_sym_5108 (a : ℝ) (L : ℝ≥0) y)
            (aux_sym_6440.const (max (min (aux_sym_6440.aux_sym_181 y) (a : ℝ)) (aux_sym_6440.aux_sym_181 y + -((L : ℝ≥0) : ℝ)))) :=
          aux_sym_6440.dist_le_lem_18 hm _ _
      _ = dist (AuxNs1028.AuxNs6111.aux_sym_5108 (a : ℝ) (L : ℝ≥0) y)
            (AuxNs1028.AuxNs6111.aux_sym_5108 (a : ℝ) (L : ℝ≥0) (aux_sym_6440.const (aux_sym_6440.aux_sym_181 y) : A.M.F)) := by
              rw [eq_of_nnreal_lem_34]
      _ ≤ dist y (aux_sym_6440.const (aux_sym_6440.aux_sym_181 y)) := AuxNs1028.AuxNs6111.dist_le_lem_243 _ _
      _ = aux_sym_2804 y.aux_sym_2728 := center
  · intro P
    ext1
    funext c
    rw [aux_sym_279.aux_sym_4084, AuxNs1028.AuxNs6111.aux_le_lem_1785, AuxNs1028.AuxNs6111.aux_le_lem_1785]
    split_ifs <;> rfl
  · obtain ⟨c, hc, aux_sym_9131⟩ := (Finset.Ioc a (a + L)).exists_max_image
        (fun j : ℤ => AuxNs3026 d q n (y.step (j : ℝ)))
      ⟨a + L, Finset.mem_Ioc.2 ⟨by omega, le_rfl⟩⟩
    refine ⟨c, (Finset.mem_Ioc.1 hc).1, (Finset.mem_Ioc.1 hc).2, ?_⟩
    have h_step_39857 := Finset.sum_le_card_nsmul (Finset.Ioc a (a + L))
        (fun j : ℤ => AuxNs3026 d q n (y.step (j : ℝ))) _ aux_sym_9131
    rw [Int.card_Ioc, add_sub_cancel_left, Int.toNat_natCast, nsmul_eq_mul] at h_step_39857
    have expand : ∑ i ∈ Finset.Ioc a (a + L), AuxNs3026 d q n (y.step (i : ℝ)) =
        ∑ i ∈ Finset.Ioc a (a + L), d.deg (y.step (i : ℝ)) +
          Real.log q * ∑ i ∈ Finset.Ioc a (a + L), A.aux_sym_7820 q (y.step (i : ℝ)) n := by
      simp only [AuxNs3026, Finset.sum_add_distrib, Finset.mul_sum]
    have hb : Real.log q * (∫ c, A.aux_sym_7820 q (y.step c) n) =
        Real.log q * (∫ c, A.aux_sym_7820 q ((AuxNs1028.AuxNs6111.aux_sym_5108 (a : ℝ) (L : ℝ≥0) y).step c) n) +
          Real.log q * ∑ i ∈ Finset.Ioc a (a + L), A.aux_sym_7820 q (y.step (i : ℝ)) n := by
      rw [aux_sym_9873, mul_add]
    simp only [logDef_120, AuxNs273.D]
    rw [integral_eq_lem_46 q aux_sym_818.1 hn, integral_eq_lem_46 q hfin.1 hn]
    linarith

end aux_sym_5167.E.AuxNs124
