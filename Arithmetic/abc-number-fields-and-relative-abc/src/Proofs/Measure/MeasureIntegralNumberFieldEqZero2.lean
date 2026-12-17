import Proofs.Measure.MeasureIntegralNumberField10
import Proofs.Measure.MeasureFilterDist8
import Proofs.Measure.MeasureFilterDistEqZero2

open MeasureTheory
open scoped NNReal BigOperators
noncomputable section
namespace aux_sym_5167.aux_sym_10058.AuxNs263
open aux_sym_4249 aux_sym_4249.AuxNs1028 aux_sym_10020 NumberField aux_sym_349 aux_sym_5167.aux_sym_10058 aux_sym_5167.aux_sym_10058.AuxNs4887

namespace AuxNs6059

theorem aux_eq_zero_lem_1641 (A : AuxStruct6) (q : Nat.Primes) (n : A.X q) : A.B.aux_sym_7820 q (⊥ : A.M.Sub Unit) n = 0 := by
  rw [AuxNs4244.aux_sym_7820, A.B.fld_2772, (A.aux_sym_68 q).aux_eq_lem_7196, aux_sym_223.aux_eq_zero_lem_1671 n.pt.2]

theorem aux_eq_zero_lem_800 (A : AuxStruct6) (q : Nat.Primes) {n : A.X q} (hn : (A.aux_sym_68 q).aux_sym_10069 n = 0) :
    A.B.aux_sym_7820 q (⊤ : A.M.Sub Unit) n = 0 := by
  have top := aux_sym_223.card_eq_lem_13 (ι := Unit) n.pt.2
  rw [aux_sym_223.aux_eq_lem_16223] at top
  rw [AuxNs4244.aux_sym_7820, A.B.fld_2772, (A.aux_sym_68 q).aux_eq_lem_9487, top]
  exact mul_eq_zero_of_right _ hn

theorem integral_eq_lem_46 (A : AuxStruct6) (q : Nat.Primes) {y : A.M.F} (hy : (Set.range y.step).Finite)
    {n : A.X q}
    (hn : (A.aux_sym_68 q).aux_sym_10069 n = 0) : (A.aux_sym_68 q).b y n = ∫ c, A.B.aux_sym_7820 q (y.step c) n := by
  simp only [(A.aux_sym_68 q).integral_eq_lem_105 y hy n hn, AuxNs4244.aux_sym_7820, A.B.fld_2772]

theorem eq_of_nnreal_lem_34 (A : AuxStruct6) (a c : ℝ) (k : ℝ≥0) :
    AuxNs1028.AuxNs6111.aux_sym_5108 a k (aux_sym_6440.const c : A.M.F) = aux_sym_6440.const (max (min c a) (c + -(k : ℝ))) := by
  ext1
  funext t
  rw [AuxNs1028.AuxNs6111.aux_le_lem_1785, aux_sym_6440.aux_sym_7735, aux_sym_6440.aux_sym_7735, aux_sym_6440.aux_sym_7735]
  have hk : (0 : ℝ) ≤ k := NNReal.coe_nonneg _
  rcases le_or_gt t a with ht | ht
  · rw [ite_eq_left ht]
    refine if_congr ⟨fun h => le_max_of_le_left (le_min h ht), fun h => ?_⟩ rfl rfl
    rcases le_max_iff.1 h with h | h
    · exact h.trans (min_le_left _ _)
    · linarith
  · rw [ite_eq_right (not_le.2 ht)]
    refine if_congr ⟨fun h => le_max_of_le_right (by linarith), fun h => ?_⟩ rfl rfl
    rcases le_max_iff.1 h with h | h
    · linarith [min_le_right c a]
    · linarith

theorem le_of_nnreal_lem_107 (A : AuxStruct6) (a : ℝ) (k : ℝ≥0) (y : A.M.F) :
    aux_sym_2804 (AuxNs1028.AuxNs6111.aux_sym_5108 a k y).aux_sym_2728 ≤ aux_sym_2804 y.aux_sym_2728 := by
  have hm : aux_sym_4249.aux_sym_127 (A.M.Sub Unit) = 1 := A.aux_sym_127
  have center : dist y (aux_sym_6440.const (aux_sym_6440.aux_sym_181 y)) = aux_sym_2804 y.aux_sym_2728 := by
    have e := aux_sym_6440.dist_eq_lem_107 hm y (aux_sym_6440.aux_sym_181 y)
    rw [sub_self, zero_pow two_ne_zero, add_zero] at e
    exact (pow_left_inj₀ dist_nonneg (aux_sym_6881 _) two_ne_zero).1 e
  calc aux_sym_2804 (AuxNs1028.AuxNs6111.aux_sym_5108 a k y).aux_sym_2728
      ≤ dist (AuxNs1028.AuxNs6111.aux_sym_5108 a k y) (aux_sym_6440.const
          (max (min (aux_sym_6440.aux_sym_181 y) a) (aux_sym_6440.aux_sym_181 y + -(k : ℝ)))) :=
        aux_sym_6440.dist_le_lem_18 hm _ _
    _ = dist (AuxNs1028.AuxNs6111.aux_sym_5108 a k y) (AuxNs1028.AuxNs6111.aux_sym_5108 a k (aux_sym_6440.const (aux_sym_6440.aux_sym_181 y) : A.M.F)) := by
        rw [eq_of_nnreal_lem_34]
    _ ≤ dist y (aux_sym_6440.const (aux_sym_6440.aux_sym_181 y)) := AuxNs1028.AuxNs6111.dist_le_lem_243 _ _
    _ = aux_sym_2804 y.aux_sym_2728 := center

end AuxNs6059

open AuxNs6059 in
theorem aux_lem_9188 (split : AuxNs3510.integralNnrealFinsetDef_4) : nnrealDef_82 := by
  intro A q n y R L a hn hfin aux_sym_9320 hL
  have aux_sym_818 : A.AuxNs1526 (AuxNs1028.AuxNs6111.aux_sym_5108 (a : ℝ) (L : ℝ≥0) y) :=
      hfin.aux_lem_14873 AuxNs1028.AuxNs6111.aux_lem_9453
  have h_step_44314 := split A y R aux_sym_9320 a L (fun S => A.aux_sym_377 S) A.aux_lem_32774 A.aux_eq_zero_lem_858
  have aux_sym_9873 := split A y R aux_sym_9320 a L (fun S => A.B.aux_sym_7820 q S n) (aux_eq_zero_lem_1641 A q n) (aux_eq_zero_lem_800 A q hn)
  have h_step_49389 : ∑ i ∈ Finset.Ioc a (a + L), A.aux_sym_377 (y.step (i : ℝ)) ≤ 0 :=
    Finset.sum_nonpos fun i _ => A.aux_le_lem_1636 (hfin.2 _)
  refine ⟨⟨aux_sym_818, AuxNs1028.AuxNs6111.aux_lem_33046 a L aux_sym_9320, ?_⟩, le_of_nnreal_lem_107 A _ _ y, ?_, ?_⟩
  · simp only [AuxStruct6.D]
    linarith
  · intro P
    ext1
    funext c
    rw [AuxStruct6.aux_sym_4084, AuxNs1028.AuxNs6111.aux_le_lem_1785, AuxNs1028.AuxNs6111.aux_le_lem_1785]
    split_ifs <;> rfl
  · obtain ⟨l, hl, aux_sym_9131⟩ := (Finset.Ioc a (a + L)).exists_max_image
        (fun j : ℤ => A.AuxNs3026 q n (y.step (j : ℝ)))
      ⟨a + L, Finset.mem_Ioc.2 ⟨by omega, le_rfl⟩⟩
    refine ⟨l, (Finset.mem_Ioc.1 hl).1, (Finset.mem_Ioc.1 hl).2, ?_⟩
    have h_step_39857 := Finset.sum_le_card_nsmul (Finset.Ioc a (a + L))
        (fun j : ℤ => A.AuxNs3026 q n (y.step (j : ℝ))) _ aux_sym_9131
    rw [Int.card_Ioc, add_sub_cancel_left, Int.toNat_natCast, nsmul_eq_mul] at h_step_39857
    have expand : ∑ i ∈ Finset.Ioc a (a + L), A.AuxNs3026 q n (y.step (i : ℝ)) =
        ∑ i ∈ Finset.Ioc a (a + L), A.aux_sym_377 (y.step (i : ℝ)) +
          Real.log q * ∑ i ∈ Finset.Ioc a (a + L), A.B.aux_sym_7820 q (y.step (i : ℝ)) n := by
      simp only [AuxStruct6.AuxNs3026, Finset.sum_add_distrib, Finset.mul_sum]
    have hb : Real.log q * (∫ c, A.B.aux_sym_7820 q (y.step c) n) =
        Real.log q * (∫ c, A.B.aux_sym_7820 q ((AuxNs1028.AuxNs6111.aux_sym_5108 (a : ℝ) (L : ℝ≥0) y).step c) n) +
          Real.log q * ∑ i ∈ Finset.Ioc a (a + L), A.B.aux_sym_7820 q (y.step (i : ℝ)) n := by
      rw [aux_sym_9873, mul_add]
    simp only [AuxStruct6.logDef_120, AuxStruct6.D]
    rw [integral_eq_lem_46 A q aux_sym_818.1 hn, integral_eq_lem_46 A q hfin.1 hn]
    linarith

end aux_sym_5167.aux_sym_10058.AuxNs263
