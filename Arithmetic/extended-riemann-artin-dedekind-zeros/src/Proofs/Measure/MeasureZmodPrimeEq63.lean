module

public import Proofs.Measure.MeasureZmodDistDefs2
public import Proofs.Measure.MeasurableMeasureZmod34
public import Proofs.ZMod.ZmodExpLogLe
public import Proofs.Finset.NnrealFinsetEq4
public import Proofs.Measure.MeasureZmodExp11
public import Proofs.Measure.MeasurableExpNnrealLe

@[expose] public section

open MeasureTheory
open scoped NNReal BigOperators

noncomputable section

namespace aux_sym_10207.AuxNs204.MeasureZmodNs135

open aux_sym_9833 aux_sym_4249 aux_sym_4249.aux_sym_1256 aux_sym_10020

theorem aux_eq_lem_10942 {g : aux_sym_6503} {i j : ℕ} {μ : ℝ} (hi : μ ∈ g.aux_sym_2084 i) (hj : μ ∈ g.aux_sym_2084 j) : i = j := by
  by_contra aux_sym_8036
  have key : ∀ {a b : ℕ}, a < b → μ ∈ g.aux_sym_2084 a → μ ∈ g.aux_sym_2084 b → False := by
    intro a b hab ha hb
    have h1 : ((a : ℝ) + 1) * g.η ≤ (b : ℝ) * g.η :=
      mul_le_mul_of_nonneg_right (by exact_mod_cast hab) g.fld_2681.le
    have h2 := mul_le_mul_of_nonneg_left (Real.exp_le_exp.mpr h1) g.fld_2271.le
    simp only [aux_sym_6503.aux_sym_2084, Set.mem_Ioc] at ha hb
    linarith [ha.2, hb.1]
  rcases Nat.lt_or_gt_of_ne aux_sym_8036 with h | h
  · exact key h hi hj
  · exact key h hj hi

def auxDef_10284 (g : aux_sym_6503) (l L m : ℕ) (hK : l + L ≤ g.K) : AuxStruct14 g L where
  aux_sym_8806 := fun i => if i < l + L then m else 0
  anti := by
    intro i j hij
    show (if j < l + L then m else 0) ≤ (if i < l + L then m else 0)
    by_cases h1 : i < l + L
    · rw [if_pos h1]
      split_ifs <;> omega
    · rw [if_neg h1, if_neg (by omega)]
  flat := by
    intro i hi
    show (if i < l + L then m else 0) = (if 0 < l + L then m else 0)
    rw [if_pos (by omega), if_pos (by omega)]
  zero := by
    intro i hi
    show (if i < l + L then m else 0) = 0
    rw [if_neg (by omega)]

theorem aux_le_lem_1526 (g : aux_sym_6503) (l L m : ℕ) (hK : l + L ≤ g.K) : (auxDef_10284 g l L m hK).n ≤ m := by
  show (if 0 < l + L then m else 0) ≤ m
  split_ifs <;> omega

theorem finset_eq_lem_118 (g : aux_sym_6503) (l L m : ℕ) (hK : l + L ≤ g.K) (i : ℕ) :
    (auxDef_10284 g l L m hK).aux_sym_8131 i = if i ∈ Finset.Ico l (l + L) then m else 0 := by
  show (if i < l + L then m else 0) - (if i + L < l + L then m else 0) = _
  by_cases h1 : i < l + L
  · by_cases h2 : l ≤ i
    · rw [if_pos h1, if_neg (by omega), if_pos (Finset.mem_Ico.mpr ⟨h2, h1⟩), Nat.sub_zero]
    · rw [if_pos h1, if_pos (by omega), Nat.sub_self,
        if_neg (fun h => by rw [Finset.mem_Ico] at h; omega)]
  · rw [if_neg h1, if_neg (by omega), if_neg (fun h => by rw [Finset.mem_Ico] at h; omega)]

theorem aux_lt_lem_1021 {g : aux_sym_6503} {L : ℕ} (t : AuxStruct14 g L) {n i₀ d : ℕ} {μ : ℝ} (hmem : μ ∈ g.aux_sym_2084 i₀)
    (hi : i₀ < n) : t.nnrealFinsetIndicatorDef n d μ = if d < t.aux_sym_8131 i₀ then 1 else 0 := by
  unfold AuxStruct14.nnrealFinsetIndicatorDef
  rw [Finset.sum_eq_single_of_mem i₀ (Finset.mem_range.mpr hi)]
  · split_ifs
    · exact Set.indicator_of_mem hmem _
    · rfl
  · intro j _ hj
    split_ifs
    · exact Set.indicator_of_notMem (fun h' => hj (aux_eq_lem_10942 h' hmem)) _
    · rfl

theorem aux_eq_zero_lem_1711 {g : aux_sym_6503} {L : ℕ} (t : AuxStruct14 g L) {n d : ℕ} {μ : ℝ}
    (h' : ∀ i < n, μ ∉ g.aux_sym_2084 i) : t.nnrealFinsetIndicatorDef n d μ = 0 := by
  unfold AuxStruct14.nnrealFinsetIndicatorDef
  refine Finset.sum_eq_zero fun i hi => ?_
  split_ifs
  · exact Set.indicator_of_notMem (h' i (Finset.mem_range.mp hi)) _
  · rfl

theorem zmod_prime_ne_zero_lem_2 (hS : expNnrealDef_4) : ∃ cF : ℕ, ∀ (w : aux_sym_9833.AuxNs1686) (sc : AuxStruct286) (g : aux_sym_6503), AuxNs1240 cF sc g →
    ∀ (q₀ : ℕ) [NeZero q₀], q₀.Prime → (q₀ : ℝ) ≤ sc.T →
    ∀ l L : ℕ, l + L ≤ g.K → Real.exp (L * g.η) ≤ q₀ * (1 - 1 / sc.T) →
    ∀ (a : ℕ → ℝ → ℝ≥0) (m : ℕ), m ≤ sc.n → AuxNs5949 m a → (∀ j μ, a j μ ≤ 1) → g.AuxNs4445 a →
      (∀ j μ, a j μ ≠ 0 → ∃ i ∈ Finset.Ico l (l + L), μ ∈ g.aux_sym_2084 i) →
    ∀ k : ℕ, m ≤ k → sc.Y ^ sc.n * (g.β * sc.T) ^ (cF * (sc.n + 1)) ≤ (q₀ : ℝ) ^ k →
      (q₀ : ℝ) ^ k ≤ Real.exp sc.T →
    (∀ η : ℕ → ℝ → ℝ≥0, AuxNs5949 sc.n η → g.AuxNs4445 η → (∀ j μ, η j μ ≤ 1) →
      Nonempty (w.AuxNs3805 sc (q₀ ^ k) η)) →
    ∃ (η : ℕ → ℝ → ℝ≥0) (J' : w.AuxNs3805 sc (q₀ ^ k) η), (∀ j μ, a j μ ≤ η j μ) ∧
      ∀ X : aux_sym_1797 → ZMod (q₀ ^ k), AuxNs2909 X →
        aux_sym_6129 (J'.Y X) (aux_sym_9505 w.A.toAuxStruct53 fun o => (X o).val / q₀ ^ m) ≤ 1 / sc.T := by
  obtain ⟨c, hc⟩ := aux_sym_9833.aux_sym_84 hS (aux_lem_5388 hS)
  refine ⟨c, ?_⟩
  intro w sc g h_step_4520 q₀ _ hq h_step_38262 l L h_step_40477 h_step_3053 a m hm ha aux_sym_4153 _ haw k aux_sym_1068 aux_sym_8976 aux_sym_10764 h_step_20624
  have aux_sym_1982 : (auxDef_10284 g l L m h_step_40477).n ≤ m := aux_le_lem_1526 g l L m h_step_40477
  have h_step_13428 : ((auxDef_10284 g l L m h_step_40477).trunc (auxDef_10284 g l L m h_step_40477).n).aux_sym_3831 =
      (auxDef_10284 g l L m h_step_40477).nnrealFinsetIndicatorDef g.K := AuxStruct14.aux_eq_lem_4346 _
  have hIs : AuxNs5949 sc.n ((auxDef_10284 g l L m h_step_40477).trunc (auxDef_10284 g l L m h_step_40477).n).aux_sym_3831 :=
    AuxStruct14.aux_lem_10630 _ (aux_sym_1982.trans hm)
  have h_step_23016 : g.AuxNs4445 ((auxDef_10284 g l L m h_step_40477).trunc (auxDef_10284 g l L m h_step_40477).n).aux_sym_3831 := by
    rw [h_step_13428]
    refine ⟨fun d i hi μ hμ μ' hμ' => ?_, fun d μ hμ => aux_eq_zero_lem_1711 _ hμ⟩
    rw [aux_lt_lem_1021 _ hμ hi, aux_lt_lem_1021 _ hμ' hi]
  have hle : ∀ j μ, ((auxDef_10284 g l L m h_step_40477).trunc (auxDef_10284 g l L m h_step_40477).n).aux_sym_3831 j μ ≤ 1 := by
    intro j μ
    rw [h_step_13428]
    by_cases hμ : ∃ i < g.K, μ ∈ g.aux_sym_2084 i
    · obtain ⟨i, hi, h_step_27829⟩ := hμ
      rw [aux_lt_lem_1021 _ h_step_27829 hi]
      split_ifs
      · exact le_rfl
      · exact zero_le_one
    · push_neg at hμ
      rw [aux_eq_zero_lem_1711 _ hμ]
      exact zero_le_one
  have aux_sym_1561 : ∀ j μ, a j μ ≤ ((auxDef_10284 g l L m h_step_40477).trunc (auxDef_10284 g l L m h_step_40477).n).aux_sym_3831 j μ := by
    intro j μ
    by_cases h0 : a j μ = 0
    · rw [h0]; exact zero_le
    · obtain ⟨i, h_step_35240, h_step_27829⟩ := haw j μ h0
      have hjm : j < m := by
        by_contra hj
        exact h0 (by rw [ha.2.2.2 j (not_lt.mp hj)]; rfl)
      have h_step_47289 : i < g.K := by
        have := (Finset.mem_Ico.mp h_step_35240).2
        omega
      rw [h_step_13428, aux_lt_lem_1021 _ h_step_27829 h_step_47289, finset_eq_lem_118, if_pos h_step_35240, if_pos hjm]
      exact aux_sym_4153 j μ
  obtain ⟨J⟩ := h_step_20624 _ hIs h_step_23016 hle
  refine ⟨_, J, aux_sym_1561, fun X hX => ?_⟩
  exact hc w sc g h_step_4520 ⟨q₀, hq⟩ h_step_38262 L (auxDef_10284 g l L m h_step_40477) (aux_sym_1982.trans hm) h_step_3053 k m aux_sym_1982 aux_sym_1068 aux_sym_8976 aux_sym_10764 J X hX

end aux_sym_10207.AuxNs204.MeasureZmodNs135
