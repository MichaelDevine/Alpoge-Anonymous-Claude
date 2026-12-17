module

public import Proofs.Polynomial.PolyMatrixFinset11
public import Proofs.Polynomial.PolyMatrixLogLe
public import Proofs.Polynomial.PolyMatrixSubmodule8
public import Proofs.Measure.MeasureMatrixTendsto14

@[expose] public section

noncomputable section

namespace aux_sym_10207.aux_sym_4778

open aux_sym_4249 aux_sym_4249.aux_sym_279 aux_sym_4249.aux_sym_10033 Matrix Polynomial aux_sym_10020

namespace AuxNs6776

private def aux_sym_3793 (a x : ℝ) : ℝ := (max 0 (min x |a|)) ^ 2

private theorem aux_le_lem_7425 (a : ℝ) {x y : ℝ} (h : x ≤ y) : aux_sym_3793 a x ≤ aux_sym_3793 a y := by
  unfold aux_sym_3793
  exact pow_le_pow_left₀ (le_max_left _ _) (max_le_max le_rfl (min_le_min h le_rfl)) 2

private theorem aux_le_lem_8132 (a x : ℝ) : aux_sym_3793 a x ≤ a ^ 2 := by
  unfold aux_sym_3793
  rw [← sq_abs a]
  exact pow_le_pow_left₀ (le_max_left _ _) (max_le (abs_nonneg a) (min_le_right _ _)) 2

private theorem aux_eq_zero_lem_1059 (a : ℝ) : aux_sym_3793 a 0 = 0 := by
  unfold aux_sym_3793
  rw [min_eq_left (abs_nonneg a)]
  simp

private theorem aux_lem_13978 (a : ℝ) (t i : ℕ) (hi : 2 ^ t < i) :
    (2 : ℝ) ^ t * ((Set.Ici (i : ℝ)).indicator (1 : ℝ → ℝ) a + (Set.Iio (1 - (i : ℝ))).indicator 1 a) ≤
      aux_sym_3793 a ((i : ℝ) - 1) - aux_sym_3793 a ((i : ℝ) - 2) := by
  have h1t : (1 : ℝ) ≤ 2 ^ t := one_le_pow₀ (by norm_num)
  have h2t : (2 : ℝ) ^ t + 1 ≤ i := by exact_mod_cast Nat.succ_le_of_lt hi
  have hmono := aux_le_lem_7425 a (show (i : ℝ) - 2 ≤ (i : ℝ) - 1 by linarith)
  have aux_sym_7269 : (i : ℝ) - 1 ≤ |a| → (2 : ℝ) ^ t ≤ aux_sym_3793 a ((i : ℝ) - 1) - aux_sym_3793 a ((i : ℝ) - 2) := by
    intro ha
    unfold aux_sym_3793
    rw [min_eq_left ha, min_eq_left (by linarith), max_eq_right (by linarith), max_eq_right (by linarith)]
    nlinarith
  simp only [Set.indicator, Set.mem_Ici, Set.mem_Iio, Pi.one_apply]
  split_ifs with ha hb hb
  · linarith
  · have := aux_sym_7269 (by rw [abs_of_pos (by linarith)]; linarith)
    linarith
  · have := aux_sym_7269 (by rw [abs_of_neg (by linarith)]; linarith)
    linarith
  · linarith

private theorem finset_sum_eq_lem_90 (f : ℝ → ℝ) (m n : ℕ) (h : m ≤ n) :
    ∑ i ∈ Finset.Ioc m n, (f ((i : ℝ) - 1) - f ((i : ℝ) - 2)) = f ((n : ℝ) - 1) - f ((m : ℝ) - 1) := by
  induction n, h using Nat.le_induction with
  | base => simp
  | succ n hmn ih =>
    rw [Finset.sum_Ioc_succ_top hmn, ih]
    push_cast
    ring_nf

private theorem aux_sym_3047 (a : ℝ) (ν : ℕ) :
    ∑ t ∈ Finset.range ν, (2 : ℝ) ^ t * ∑ i ∈ Finset.Ioc (2 ^ t : ℕ) (2 ^ (t + 1)),
      ((Set.Ici (i : ℝ)).indicator (1 : ℝ → ℝ) a + (Set.Iio (1 - (i : ℝ))).indicator 1 a) ≤ a ^ 2 := by
  calc _ ≤ ∑ t ∈ Finset.range ν, ∑ i ∈ Finset.Ioc (2 ^ t : ℕ) (2 ^ (t + 1)),
          (aux_sym_3793 a ((i : ℝ) - 1) - aux_sym_3793 a ((i : ℝ) - 2)) := by
        refine Finset.sum_le_sum fun t _ => ?_
        rw [Finset.mul_sum]
        exact Finset.sum_le_sum fun i hi => aux_lem_13978 a t i (Finset.mem_Ioc.1 hi).1
    _ = ∑ t ∈ Finset.range ν, (aux_sym_3793 a ((2 : ℝ) ^ (t + 1) - 1) - aux_sym_3793 a ((2 : ℝ) ^ t - 1)) := by
        refine Finset.sum_congr rfl fun t _ => ?_
        rw [finset_sum_eq_lem_90 _ _ _ (Nat.pow_le_pow_right (by norm_num) (Nat.le_succ t))]
        push_cast
        rfl
    _ = aux_sym_3793 a ((2 : ℝ) ^ ν - 1) - aux_sym_3793 a ((2 : ℝ) ^ 0 - 1) :=
        Finset.sum_range_sub (fun t => aux_sym_3793 a ((2 : ℝ) ^ t - 1)) ν
    _ ≤ a ^ 2 := by
        rw [pow_zero, sub_self, aux_eq_zero_lem_1059, sub_zero]
        exact aux_le_lem_8132 a _

private theorem sum_lem_220 (F : ℝ → ℝ) (b : ℕ) :
    ∑ m : Fin (2 * (2 * b)), (if (m : ℕ) < b then F (2 * (b : ℝ) - m) else
      if (m : ℕ) < 3 * b then 0 else 1 - F (2 * (b : ℝ) - m)) =
      ∑ i ∈ Finset.Ioc b (2 * b), (F i + 1 - F (1 - i)) := by
  have hfin := Fin.sum_univ_eq_sum_range (fun m : ℕ => if m < b then F (2 * (b : ℝ) - m) else
      if m < 3 * b then 0 else 1 - F (2 * (b : ℝ) - m)) (2 * (2 * b))
  rw [hfin, ← Finset.sum_range_add_sum_Ico _ (show b ≤ 2 * (2 * b) by omega),
    ← Finset.sum_Ico_consecutive _ (show b ≤ 3 * b by omega) (show 3 * b ≤ 2 * (2 * b) by omega)]
  have h1 : ∑ m ∈ Finset.range b, (if m < b then F (2 * (b : ℝ) - m) else
      if m < 3 * b then 0 else 1 - F (2 * (b : ℝ) - m)) = ∑ m ∈ Finset.range b, F (2 * (b : ℝ) - m) :=
    Finset.sum_congr rfl fun m hm => by simp only [Finset.mem_range.1 hm, ↓reduceIte]
  have h2 : ∑ m ∈ Finset.Ico b (3 * b), (if m < b then F (2 * (b : ℝ) - m) else
      if m < 3 * b then 0 else 1 - F (2 * (b : ℝ) - m)) = 0 :=
    Finset.sum_eq_zero fun m hm => by
      obtain ⟨h, h'⟩ := Finset.mem_Ico.1 hm
      simp only [show ¬ m < b by omega, h', ↓reduceIte]
  have h3 : ∑ m ∈ Finset.Ico (3 * b) (2 * (2 * b)), (if m < b then F (2 * (b : ℝ) - m) else
      if m < 3 * b then 0 else 1 - F (2 * (b : ℝ) - m)) =
      ∑ m ∈ Finset.Ico (3 * b) (2 * (2 * b)), (1 - F (2 * (b : ℝ) - m)) :=
    Finset.sum_congr rfl fun m hm => by
      obtain ⟨h, h'⟩ := Finset.mem_Ico.1 hm
      simp only [show ¬ m < b by omega, show ¬ m < 3 * b by omega, ↓reduceIte]
  rw [h1, h2, h3, zero_add]
  have hsplit : ∑ i ∈ Finset.Ioc b (2 * b), (F i + 1 - F (1 - i)) =
      ∑ i ∈ Finset.Ioc b (2 * b), F i + ∑ i ∈ Finset.Ioc b (2 * b), (1 - F (1 - i)) := by
    rw [← Finset.sum_add_distrib]
    exact Finset.sum_congr rfl fun i _ => by ring
  rw [hsplit]
  congr 1
  · refine Finset.sum_nbij' (fun m => 2 * b - m) (fun i => 2 * b - i) ?_ ?_ ?_ ?_ ?_
    · intro a ha
      simp only [Finset.mem_range, Finset.mem_Ioc] at ha ⊢
      omega
    · intro a ha
      simp only [Finset.mem_range, Finset.mem_Ioc] at ha ⊢
      omega
    · intro a ha
      simp only [Finset.mem_range] at ha
      omega
    · intro a ha
      simp only [Finset.mem_Ioc] at ha
      omega
    · intro a ha
      simp only [Finset.mem_range] at ha
      rw [Nat.cast_sub (by omega : a ≤ 2 * b)]
      push_cast
      ring_nf
  · refine Finset.sum_nbij' (fun m => m + 1 - 2 * b) (fun i => i + 2 * b - 1) ?_ ?_ ?_ ?_ ?_
    · intro a ha
      simp only [Finset.mem_Ico, Finset.mem_Ioc] at ha ⊢
      omega
    · intro a ha
      simp only [Finset.mem_Ico, Finset.mem_Ioc] at ha ⊢
      omega
    · intro a ha
      simp only [Finset.mem_Ico] at ha
      omega
    · intro a ha
      simp only [Finset.mem_Ioc] at ha
      omega
    · intro a ha
      simp only [Finset.mem_Ico] at ha
      rw [Nat.cast_sub (by omega : 2 * b ≤ a + 1)]
      push_cast
      ring_nf

theorem log_finset_le_lem_34 : ∃ C : ℝ, 0 ≤ C ∧ ∀ (A : aux_sym_279) (d : AuxNs273 A) (k : ℕ) (node : Fin k → ℤ) (H b : ℕ)
    (z : Fin k → A.M.F),
    Function.Injective node → 1 ≤ H → (∀ v, |node v| ≤ H) → 1 ≤ b → (∀ v, A.AuxNs1526 (z v)) →
      AuxNs5395 node d (2 * b) (aux_sym_2956 z (2 * b)) ≤ AuxNs5395 node d b (aux_sym_2956 z b) +
        C * k * b * Real.log (2 * H) * ∑ v, ∑ i ∈ Finset.Ioc b (2 * b),
          (aux_sym_3844.aux_sym_6360 ((z v).step (i : ℝ)) + 1 - aux_sym_3844.aux_sym_6360 ((z v).step (1 - (i : ℝ)))) +
        C * aux_sym_9945 (12 * k * b) := by
  classical
  obtain ⟨C, hC⟩ := aux_le_lem_7074
  refine ⟨2 * |C|, by positivity, ?_⟩
  intro A d k node H b z hinj hH aux_sym_10268 hb hz
  let aux_sym_9513 : Fin k → Fin (2 * (2 * b)) → A.M.Sub Unit := fun v m => (z v).step (2 * (b : ℝ) - m)
  let aux_sym_4540 : Fin k → Fin (2 * (2 * b)) → A.M.Sub Unit := fun v m =>
    if (m : ℕ) < b then ⊥ else if (m : ℕ) < 3 * b then (z v).step (2 * (b : ℝ) - m) else ⊤
  let aux_sym_7338 : Fin k → Fin (2 * (2 * b)) → A.M.Sub Unit := fun v m => aux_sym_9513 v m ⊓ aux_sym_4540 v m
  have e2 : aux_sym_2956 z (2 * b) = auxDef_7028 aux_sym_9513 := by
    simp only [aux_sym_2956, auxDef_7028, aux_sym_9513, Nat.cast_mul, Nat.cast_ofNat]
  have e1 : auxDef_7908 z b = auxDef_7028 aux_sym_4540 := rfl
  have aux_sym_3668 : ∀ v, Monotone (aux_sym_9513 v) := fun v m m' h => (z v).anti (by
    have : ((m : ℕ) : ℝ) ≤ ((m' : ℕ) : ℝ) := Nat.cast_le.mpr h
    linarith)
  have hm1 : ∀ v, Monotone (aux_sym_4540 v) := by
    intro v m m' h
    have h' : (m : ℕ) ≤ m' := h
    have hr : ((m : ℕ) : ℝ) ≤ ((m' : ℕ) : ℝ) := Nat.cast_le.mpr h'
    simp only [aux_sym_4540]
    split_ifs <;> first | exact bot_le | exact le_top | exact le_rfl | exact (z v).anti (by linarith) | omega
  have hm0 : ∀ v, Monotone (aux_sym_7338 v) := fun v => (aux_sym_3668 v).inf (hm1 v)
  have aux_sym_5848 : ∀ v m, A.AuxNs457 (aux_sym_9513 v m) := fun v m => (hz v).2 _
  have hw1 : ∀ v m, A.AuxNs457 (aux_sym_4540 v m) := by
    intro v m
    simp only [aux_sym_4540]
    split_ifs
    exacts [aux_sym_9692, (hz v).2 _, aux_sym_5968]
  have hw0 : ∀ v m, A.AuxNs457 (aux_sym_7338 v m) := fun v m => aux_lem_2807 (aux_sym_5848 v m) (hw1 v m)
  have hb2 : 1 ≤ 2 * b := by omega
  have l1 := hC A d k node H (2 * b) aux_sym_9513 aux_sym_7338 hinj hH aux_sym_10268 hb2 aux_sym_3668 hm0 (fun v m => inf_le_left) aux_sym_5848 hw0
  have aux_sym_1247 := hC A d k node H (2 * b) aux_sym_4540 aux_sym_7338 hinj hH aux_sym_10268 hb2 hm1 hm0 (fun v m => inf_le_right) hw1 hw0
  obtain ⟨h_step_39089, aux_sym_10206⟩ := aux_eq_lem_10073 node d hinj hb hz
  have h_step_38387 : AuxNs5395 node d (2 * b) (auxDef_7028 aux_sym_4540) = AuxNs5395 node d b (aux_sym_2956 z b) := by
    rw [← e1]
    unfold AuxNs5395
    rw [h_step_39089, aux_sym_10206]
  have hlg : ∀ U : Fin k → Fin (2 * (2 * b)) → A.M.Sub Unit,
      aux_sym_3844.aux_sym_6360 (auxDef_7028 U) = ∑ v, ∑ m, aux_sym_3844.aux_sym_6360 (U v m) := by
    intro U
    unfold auxDef_7028
    rw [aux_sym_3844.sum_eq_lem_443]
    simp only [aux_sym_10033.sum_eq_lem_866]
  have h_step_55649 : ∀ v, ∑ m, aux_sym_3844.aux_sym_6360 (aux_sym_9513 v m) - ∑ m, aux_sym_3844.aux_sym_6360 (aux_sym_7338 v m) +
      (∑ m, aux_sym_3844.aux_sym_6360 (aux_sym_4540 v m) - ∑ m, aux_sym_3844.aux_sym_6360 (aux_sym_7338 v m)) = ∑ i ∈ Finset.Ioc b (2 * b),
        (aux_sym_3844.aux_sym_6360 ((z v).step (i : ℝ)) + 1 - aux_sym_3844.aux_sym_6360 ((z v).step (1 - (i : ℝ)))) := by
    intro v
    rw [← sum_lem_220 (fun x => aux_sym_3844.aux_sym_6360 ((z v).step x)) b, ← Finset.sum_sub_distrib,
      ← Finset.sum_sub_distrib, ← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl fun m _ => ?_
    simp only [aux_sym_7338, aux_sym_4540, aux_sym_9513]
    split_ifs
    · rw [inf_bot_eq, aux_sym_3844.aux_eq_zero_lem_1398]
      ring
    · rw [inf_idem]
      ring
    · rw [inf_top_eq, AuxNs1252.aux_eq_lem_930 A Unit]
      simp
  have hS : aux_sym_3844.aux_sym_6360 (auxDef_7028 aux_sym_9513) - aux_sym_3844.aux_sym_6360 (auxDef_7028 aux_sym_7338) + (aux_sym_3844.aux_sym_6360 (auxDef_7028 aux_sym_4540) - aux_sym_3844.aux_sym_6360 (auxDef_7028 aux_sym_7338)) =
      ∑ v, ∑ i ∈ Finset.Ioc b (2 * b),
        (aux_sym_3844.aux_sym_6360 ((z v).step (i : ℝ)) + 1 - aux_sym_3844.aux_sym_6360 ((z v).step (1 - (i : ℝ)))) := by
    rw [hlg, hlg, hlg, ← Finset.sum_sub_distrib, ← Finset.sum_sub_distrib, ← Finset.sum_add_distrib]
    exact Finset.sum_congr rfl fun v _ => h_step_55649 v
  have hS0 : 0 ≤ ∑ v, ∑ i ∈ Finset.Ioc b (2 * b),
      (aux_sym_3844.aux_sym_6360 ((z v).step (i : ℝ)) + 1 - aux_sym_3844.aux_sym_6360 ((z v).step (1 - (i : ℝ)))) := by
    refine Finset.sum_nonneg fun v _ => Finset.sum_nonneg fun i _ => ?_
    have h0 := aux_sym_3844.aux_le_lem_9167 ((z v).step (i : ℝ))
    have h1 : aux_sym_3844.aux_sym_6360 ((z v).step (1 - (i : ℝ))) ≤ 1 := by
      have := aux_sym_3844.aux_le_lem_1915 (le_top : (z v).step (1 - (i : ℝ)) ≤ ⊤)
      rw [AuxNs1252.aux_eq_lem_930 A Unit] at this
      simpa using this
    linarith
  rw [e2, ← h_step_38387]
  rw [show 6 * k * (2 * b) = 12 * k * b by ring] at l1 aux_sym_1247
  push_cast at l1 aux_sym_1247
  set S := ∑ v, ∑ i ∈ Finset.Ioc b (2 * b),
      (aux_sym_3844.aux_sym_6360 ((z v).step (i : ℝ)) + 1 - aux_sym_3844.aux_sym_6360 ((z v).step (1 - (i : ℝ)))) with h_step_38171
  have aux_sym_5417 : 0 ≤ Real.log (2 * (H : ℝ)) := Real.log_nonneg (by
    have : (1 : ℝ) ≤ H := by exact_mod_cast hH
    linarith)
  have hL : 0 ≤ (k : ℝ) * b * Real.log (2 * (H : ℝ)) * S := by positivity
  have aux_sym_6613 : 0 ≤ aux_sym_9945 (12 * k * b) := aux_le_lem_949 _
  have h_step_43722 := le_abs_self C
  have a1 := le_trans (le_abs_self _) l1
  have a2 := le_trans (neg_le_abs _) aux_sym_1247
  have p1 : 0 ≤ (|C| - C) * ((k : ℝ) * b * Real.log (2 * (H : ℝ)) * S) := mul_nonneg (by linarith) hL
  have p2 : 0 ≤ (|C| - C) * aux_sym_9945 (12 * k * b) := mul_nonneg (by linarith) aux_sym_6613
  have key : (aux_sym_3844.aux_sym_6360 (auxDef_7028 aux_sym_9513) - aux_sym_3844.aux_sym_6360 (auxDef_7028 aux_sym_7338)) * (C * k * (2 * b) * Real.log (2 * H)) +
      (aux_sym_3844.aux_sym_6360 (auxDef_7028 aux_sym_4540) - aux_sym_3844.aux_sym_6360 (auxDef_7028 aux_sym_7338)) * (C * k * (2 * b) * Real.log (2 * H)) =
      2 * C * k * b * Real.log (2 * H) * S := by
    rw [← hS]
    ring
  nlinarith

theorem finset_sum_le_lem_140 {A : aux_sym_279} {z : A.M.F} {R : ℕ} (hz : AuxNs2652 z R) (ν : ℕ) :
    ∑ t ∈ Finset.range ν, (2 : ℝ) ^ t * ∑ i ∈ Finset.Ioc (2 ^ t : ℕ) (2 ^ (t + 1)),
      (aux_sym_3844.aux_sym_6360 (z.step (i : ℝ)) + 1 - aux_sym_3844.aux_sym_6360 (z.step (1 - (i : ℝ)))) ≤ aux_sym_2804 z ^ 2 := by
  classical
  have aux_sym_1515 : ∀ S : A.M.Sub Unit, aux_sym_4249.val S = aux_sym_3844.aux_sym_6360 S := fun S => aux_sym_3844.aux_eq_lem_4150 S
  have h_step_42243 : aux_sym_4249.aux_sym_127 (A.M.Sub Unit) = 1 := by
    rw [aux_sym_4249.aux_sym_127, aux_sym_1515, AuxNs1252.aux_eq_lem_930 A Unit]
    simp
  have hT : ∀ i : ℕ, aux_sym_3844.aux_sym_6360 (z.step (i : ℝ)) + 1 - aux_sym_3844.aux_sym_6360 (z.step (1 - (i : ℝ))) =
      ∫ a, ((Set.Ici (i : ℝ)).indicator (1 : ℝ → ℝ) a + (Set.Iio (1 - (i : ℝ))).indicator 1 a) ∂z.aux_decl_3 := by
    intro i
    have hI1 : MeasureTheory.Integrable ((Set.Ici (i : ℝ)).indicator (1 : ℝ → ℝ)) z.aux_decl_3 :=
      (MeasureTheory.integrable_const (1 : ℝ)).indicator measurableSet_Ici
    have hI2 : MeasureTheory.Integrable ((Set.Iio (1 - (i : ℝ))).indicator (1 : ℝ → ℝ)) z.aux_decl_3 :=
      (MeasureTheory.integrable_const (1 : ℝ)).indicator measurableSet_Iio
    rw [MeasureTheory.integral_add hI1 hI2, MeasureTheory.integral_indicator_one measurableSet_Ici,
      MeasureTheory.integral_indicator_one measurableSet_Iio, aux_sym_6440.aux_eq_lem_3850, aux_sym_6440.aux_eq_lem_10225, h_step_42243, aux_sym_1515, aux_sym_1515]
    ring
  have hint : ∀ t i : ℕ, MeasureTheory.Integrable
      (fun a => (Set.Ici (i : ℝ)).indicator (1 : ℝ → ℝ) a + (Set.Iio (1 - (i : ℝ))).indicator 1 a) z.aux_decl_3 :=
    fun t i => ((MeasureTheory.integrable_const (1 : ℝ)).indicator measurableSet_Ici).add
      ((MeasureTheory.integrable_const (1 : ℝ)).indicator measurableSet_Iio)
  have hsq : MeasureTheory.Integrable (fun a : ℝ => a ^ 2) z.aux_decl_3 := (aux_sym_6440.aux_lem_10232 z).integrable_sq
  rw [aux_sym_6440.integral_eq_lem_94]
  calc _ = ∫ a, ∑ t ∈ Finset.range ν, (2 : ℝ) ^ t * ∑ i ∈ Finset.Ioc (2 ^ t : ℕ) (2 ^ (t + 1)),
          ((Set.Ici (i : ℝ)).indicator (1 : ℝ → ℝ) a + (Set.Iio (1 - (i : ℝ))).indicator 1 a) ∂z.aux_decl_3 := by
        rw [MeasureTheory.integral_finsetSum _ fun t _ =>
          (MeasureTheory.integrable_finsetSum _ fun i _ => hint t i).const_mul _]
        refine Finset.sum_congr rfl fun t _ => ?_
        rw [MeasureTheory.integral_const_mul, MeasureTheory.integral_finsetSum _ fun i _ => hint t i]
        exact congrArg _ (Finset.sum_congr rfl fun i _ => hT i)
    _ ≤ ∫ a, a ^ 2 ∂z.aux_decl_3 :=
        MeasureTheory.integral_mono (MeasureTheory.integrable_finsetSum _ fun t _ =>
          (MeasureTheory.integrable_finsetSum _ fun i _ => hint t i).const_mul _) hsq fun a => aux_sym_3047 a ν

end AuxNs6776

end aux_sym_10207.aux_sym_4778
