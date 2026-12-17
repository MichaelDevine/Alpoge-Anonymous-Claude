import Proofs.NumberField.NumberFieldMatrixLog4
import Proofs.Measure.MeasureIntegrableIntegralIff
import Proofs.NumberField.NumberFieldNnreal4
import Proofs.Prime.PrimeLogFinsetLe16
import Proofs.Measure.MeasureIntegralFilterIff2

open scoped NNReal ENNReal BigOperators
noncomputable section
namespace aux_sym_5167.aux_sym_10058.AuxNs263
open aux_sym_4249 aux_sym_4249.AuxNs1028 aux_sym_10020 NumberField aux_sym_349 aux_sym_5167.aux_sym_10058 aux_sym_5167.aux_sym_10058.AuxNs4887

namespace AuxNs1955
variable {A : AuxStruct6} {k R H : ℕ} {N : Fin k → ℤ} {z : Fin k → A.M.F}

theorem aux_eq_lem_2870 (C : A.AuxStruct209 k R H N z) (u : ℕ) (v : Fin k) :
    AuxNs2064.auxDef_8944 C.E v ((u : ℤ), 1) = u - N v := by
  simp [AuxNs2064.auxDef_8944, C.aux_sym_9587 v, AuxNs2799.aux_sym_118, sub_eq_add_neg]

theorem aux_sym_9458 {y : A.M.F} {R : ℕ} (hy : aux_sym_10033.AuxNs2652 y R) : aux_sym_2804 y ≤ R :=
  (aux_iff_lem_984.2 hy).aux_sym_7862.aux_sym_9458 R.cast_nonneg A.aux_sym_127.le

theorem aux_le_lem_2853 {y : A.M.F} {R : ℕ} (hy : aux_sym_10033.AuxNs2652 y R) : aux_sym_2804 y.aux_sym_2728 ≤ R :=
  (aux_sym_6440.aux_le_lem_2853 (L := A.M.Sub Unit) A.aux_sym_127 y).trans (aux_sym_9458 hy)

theorem aux_le_lem_5372 {y : A.M.F} {R : ℕ} (hy : aux_sym_10033.AuxNs2652 y R) : |y.aux_sym_181| ≤ R :=
  (aux_sym_6440.aux_le_lem_4862 (L := A.M.Sub Unit) A.aux_sym_127 y).trans (aux_sym_9458 hy)

theorem log_nnreal_le_lem_32 (ℓ : Nat.Primes) (m : ℕ) (y x : A.M.F) :
    Real.log ℓ * (A.aux_sym_68 ℓ).b y ((A.aux_sym_68 ℓ).aux_sym_344 ((m : ℝ≥0) • x)) ≤ m * Real.log ℓ * (aux_sym_2804 x.aux_sym_2728 * aux_sym_2804 y.aux_sym_2728) := by
  have h := (A.aux_sym_68 ℓ).dist_le_lem_175 y ((A.aux_sym_68 ℓ).aux_sym_344 ((m : ℝ≥0) • x))
  rw [aux_sym_9762.dist_eq_lem_21, aux_sym_6440.eq_of_nnreal_lem_268, aux_eq_lem_14871, NNReal.coe_natCast] at h
  calc Real.log ℓ * (A.aux_sym_68 ℓ).b y ((A.aux_sym_68 ℓ).aux_sym_344 ((m : ℝ≥0) • x))
      ≤ Real.log ℓ * (aux_sym_2804 y.aux_sym_2728 * (m * aux_sym_2804 x.aux_sym_2728)) :=
        mul_le_mul_of_nonneg_left ((le_abs_self _).trans h) (Real.log_natCast_nonneg _)
    _ = m * Real.log ℓ * (aux_sym_2804 x.aux_sym_2728 * aux_sym_2804 y.aux_sym_2728) := by ring

theorem sum_le_lem_413 {E : A.B.AuxNs3693 k} {q : A.F × A.F} (hp : E.aux_sym_10349 q) (hR : ∀ v, E.R v = R) (t : ℝ)
    {ln δ : Fin k → ℝ} (hδ : ∀ v, 0 ≤ δ v) (h : ∀ v, t - δ v ≤ ln v) :
    t * aux_sym_2804 (E.aux_sym_347 q).aux_sym_2728 ^ 2 - 4 * k * R ^ 2 * ∑ v, δ v ≤ t * (aux_sym_2804 (E.aux_sym_347 q) ^ 2 - E.aux_sym_5734 ^ 2) +
      (E.aux_sym_5734 + (E.aux_sym_347 q).aux_sym_181) * ∑ v, (E.R v - (E.z v).aux_sym_181) * ln v := by
  have aux_sym_5734 : (E.aux_sym_5734 : ℝ) = k * R := by simp [aux_sym_10033.AuxStruct29.aux_sym_5734, hR]
  have aux_sym_9320 : aux_sym_10033.AuxNs2652 (E.aux_sym_347 q) E.aux_sym_5734 := E.aux_eq_lem_13012 hp ▸ E.aux_lem_3719 hp.1
  have h_step_47938 : (E.aux_sym_347 q).aux_sym_181 = ∑ v, (E.z v).aux_sym_181 := E.aux_eq_lem_13012 hp ▸ E.sum_eq_lem_765 hp.1
  have inner : t * (E.aux_sym_5734 - (E.aux_sym_347 q).aux_sym_181) - 2 * R * ∑ v, δ v ≤ ∑ v, (E.R v - (E.z v).aux_sym_181) * ln v := by
    rw [h_step_47938, aux_sym_10033.AuxStruct29.aux_sym_5734, Nat.cast_sum, ← Finset.sum_sub_distrib, Finset.mul_sum, Finset.mul_sum,
      ← Finset.sum_sub_distrib]
    refine Finset.sum_le_sum fun v _ => ?_
    obtain ⟨low, high⟩ := abs_le.1 (aux_le_lem_5372 (E.int v))
    have := mul_le_mul_of_nonneg_left (h v) (sub_nonneg.2 high)
    have := mul_le_mul_of_nonneg_right low (hδ v)
    rw [← hR v]
    linarith
  obtain ⟨low, high⟩ := abs_le.1 (aux_le_lem_5372 aux_sym_9320)
  have aux_sym_6262 := mul_le_mul_of_nonneg_left inner (neg_le_iff_add_nonneg'.1 low)
  have range := mul_le_mul_of_nonneg_right high
    (mul_nonneg R.cast_nonneg (Finset.sum_nonneg fun v (_ : v ∈ Finset.univ) => hδ v))
  rw [aux_sym_6440.aux_eq_lem_10909 (show aux_sym_127 (A.M.Sub Unit) = 1 from A.aux_sym_127)]
  rw [aux_sym_5734] at aux_sym_6262 range ⊢
  linarith

theorem sum_lem_126 (hN : Function.Injective N) (hH : ∀ v, |N v| ≤ H) {u : ℤ} (hu : ∀ v, u - N v ≠ 0) :
    ∃ 𝔓 : Fin k → Finset Nat.Primes, (Pairwise fun v w => Disjoint (𝔓 v) (𝔓 w)) ∧ ∀ v,
      Real.log |((u - N v : ℤ) : ℝ)| - k * Real.log (2 * H) ≤
        ∑ ℓ ∈ 𝔓 v, padicValInt ℓ (u - N v) * Real.log ℓ := by
  classical
  have det : Pairwise fun v w => ∃ D : ℤ, D ≠ 0 ∧ Real.log |(D : ℝ)| ≤ Real.log (2 * H) ∧
      ∀ m, m ∣ u - N v → m ∣ u - N w → m ∣ D := fun v w hvw => by
    have ne : N w - N v ≠ 0 := sub_ne_zero.2 fun e => hvw (hN e.symm)
    have le : |N w - N v| ≤ 2 * H := by
      have := abs_le.1 (hH v)
      have := abs_le.1 (hH w)
      exact abs_le.2 ⟨by omega, by omega⟩
    refine ⟨N w - N v, ne, Real.log_le_log (abs_pos.2 (Int.cast_ne_zero.2 ne)) ?_, fun m h h' => ?_⟩
    · rw [← Int.cast_abs]
      exact_mod_cast le
    · have := dvd_sub h h'
      rwa [show u - N v - (u - N w) = N w - N v by ring] at this
  obtain ⟨𝔓, 𝔔, hd, h⟩ :=
    AuxNs4796.sum_lem_126 hu (Real.log_natCast_nonneg (2 * H) |>.trans_eq (by push_cast; rfl)) det
  refine ⟨𝔓, hd, fun v => ?_⟩
  obtain ⟨aux_sym_9193, mem, aux_sym_5341⟩ := h v
  have all : ∀ ℓ : Nat.Primes, ((ℓ : ℕ) : ℤ) ∣ u - N v → ℓ ∈ 𝔓 v ∪ 𝔔 v := fun ℓ hℓ =>
    Finset.mem_union.2 ((mem ℓ).1 hℓ)
  rw [← AuxNs4796.log_sum_eq_of_finset_lem_7 all, Finset.sum_union aux_sym_9193]
  linarith

theorem log_le_lem_549 {u : ℕ} {n : ℤ} (hu : 0 < u) (hH : 1 ≤ H) (hn : n < 0) (h_step_15408 : |n| ≤ H) :
    Real.log |((u - n : ℤ) : ℝ)| ≤ Real.log u + Real.log (2 * H) := by
  have hu' : (1 : ℝ) ≤ u := by exact_mod_cast hu
  have h_step_47210 : (1 : ℝ) ≤ H := by exact_mod_cast hH
  have hn' : (-n : ℝ) ≤ H := by have := (abs_le.1 h_step_15408).1; exact_mod_cast (by omega : -n ≤ (H : ℤ))
  have pos : (0 : ℝ) < ((u - n : ℤ) : ℝ) := by exact_mod_cast (by omega : (0 : ℤ) < u - n)
  rw [abs_of_pos pos, ← Real.log_mul (by positivity) (by positivity)]
  refine Real.log_le_log pos ?_
  push_cast
  nlinarith

theorem log_le_lem_336 {u : ℕ} {n : ℤ} (hu : 0 < u) (hn : n < 0) : Real.log u ≤ Real.log |((u - n : ℤ) : ℝ)| := by
  have pos : (0 : ℝ) < u := by exact_mod_cast hu
  refine Real.log_le_log pos ?_
  rw [← Int.cast_abs, abs_of_pos (by omega : (0 : ℤ) < u - n)]
  exact_mod_cast (by omega : (u : ℤ) ≤ u - n)

theorem aux_sym_8026 {u : ℕ} (hu : 0 < u) : ht ((u : ℤ), 1) = Real.log u := by
  simp [ht, Nat.max_eq_left hu]

end AuxNs1955

open AuxNs1955 in
theorem aux_lem_30389 (h_step_26073 : AuxNs2064.AuxNs3377) (h_step_6888 : AuxNs2064.AuxNs6256) : logSumDef_8 := by
  intro A k R H N z C u hu hneg
  set E := C.E
  set p : ℤ × ℤ := ((u : ℤ), 1)
  have hs : ∀ v, (u : A.AuxStruct4) ≠ N v := fun v h => by
    have h' := congrArg (fun x : A.AuxStruct4 => (x : A.F)) h
    simp only [map_natCast, map_intCast] at h'
    have : (u : ℤ) = N v := by exact_mod_cast h'
    have := hneg v
    omega
  have aux_sym_2202 : ((p.1 : A.F), (p.2 : A.F)) = (((u : A.AuxStruct4) : A.F), 1) := by simp [p]
  have hp : E.aux_sym_10349 ((p.1 : A.F), (p.2 : A.F)) := aux_sym_2202 ▸ AuxNs3802.AuxNs1164.aux_sym_90 C hs
  have h_step_23817 : C.aux_sym_347 u = E.aux_sym_347 ((p.1 : A.F), (p.2 : A.F)) := by rw [aux_sym_2202]; rfl
  have h_step_10213 : (E.aux_sym_5734 : ℝ) = k * R := by simp [E, aux_sym_10033.AuxStruct29.aux_sym_5734, C.range]
  have aux_sym_9320 : aux_sym_10033.AuxNs2652 (E.aux_sym_347 ((p.1 : A.F), (p.2 : A.F))) E.aux_sym_5734 := E.aux_eq_lem_13012 hp ▸ E.aux_lem_3719 hp.1
  have hz : 0 ≤ ∑ v, A.D (z v) := Finset.sum_nonneg fun v _ => A.aux_sym_3481 (C.aux_sym_5829 v ▸ C.E.fin v)
  have hL : 0 ≤ Real.log (2 * (H : ℝ)) := by exact_mod_cast Real.log_natCast_nonneg (2 * H)
  have hM : 0 ≤ Real.log (2 * (k : ℝ) * R) := by exact_mod_cast Real.log_natCast_nonneg (2 * k * R)
  have h_step_1806 : 0 ≤ logDef_7 2000 k R H := by unfold logDef_7; positivity
  have h_step_26559 : logDef_7 2000 k R H ≤ (k + 1) * logDef_7 2000 k R H := by
    nlinarith [mul_nonneg (Nat.cast_nonneg k : (0 : ℝ) ≤ k) h_step_1806]
  have hny := aux_le_lem_2853 aux_sym_9320
  have h_step_4695 := aux_sym_6881 (E.aux_sym_347 ((p.1 : A.F), (p.2 : A.F))).aux_sym_2728
  rw [h_step_23817]
  rcases Nat.eq_zero_or_pos E.aux_sym_5734 with h0 | hR1
  · have hD := AuxNs2064.aux_lem_17574 A _ E.aux_sym_5734 (h_step_23817 ▸ AuxNs3802.AuxNs1164.fin C hs) aux_sym_9320
    rw [h0] at hD hny
    simp only [CharP.cast_eq_zero, neg_zero, Finset.Ioc_self, Finset.sum_empty] at hD hny
    have : aux_sym_2804 (E.aux_sym_347 ((p.1 : A.F), (p.2 : A.F))).aux_sym_2728 = 0 := le_antisymm hny h_step_4695
    rw [hD, this]
    nlinarith
  have hk : 1 ≤ k := by
    rcases Nat.eq_zero_or_pos k with h | h
    · have : E.aux_sym_5734 = 0 := by simp [E, aux_sym_10033.AuxStruct29.aux_sym_5734, h]
      omega
    · exact h
  have hH : 1 ≤ H := by
    have := C.le ⟨0, hk⟩
    have := hneg ⟨0, hk⟩
    have : (1 : ℤ) ≤ H := by rw [abs_of_neg (by assumption)] at *; omega
    exact_mod_cast this
  have hk' : (1 : ℝ) ≤ k := by exact_mod_cast hk
  have hR' : (1 : ℝ) ≤ k * R := by rw [← h_step_10213]; exact_mod_cast hR1
  have hnz : ∀ v, aux_sym_2804 (E.z v).aux_sym_2728 ≤ R := fun v => (aux_le_lem_2853 (E.int v)).trans_eq (by rw [C.range])
  obtain ⟨𝔓, hd, share⟩ := sum_lem_126 (u := (u : ℤ)) C.inj C.le fun v => by have := hneg v; omega
  have aux_sym_8261 : ∀ v, AuxNs2064.auxDef_8944 E v p = u - N v := aux_eq_lem_2870 C u
  have main := h_step_26073 A E p 𝔓 isCoprime_one_right hp hd
  have sec := h_step_6888 A E (2 * E.aux_sym_5734) (by omega) hR1
  simp only [aux_sym_8261] at main
  rw [aux_sym_8026 hu] at main
  set y := E.aux_sym_347 ((p.1 : A.F), (p.2 : A.F)) with hy
  set t := Real.log u
  set L := Real.log (2 * (H : ℝ))
  have mid := sum_le_lem_413 hp C.range t (ln := fun v => ∑ ℓ ∈ 𝔓 v, padicValInt ℓ (u - N v) * Real.log ℓ)
    (δ := fun _ => k * L) (fun _ => by positivity) fun v => by
      have := share v
      have := log_le_lem_336 hu (hneg v)
      linarith
  simp only [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul] at mid
  have aux_sym_6923 : ∑ v, ∑ ℓ ∈ 𝔓 v, Real.log ℓ * (A.aux_sym_68 ℓ).b y ((A.aux_sym_68 ℓ).aux_sym_344 ((padicValInt ℓ (u - N v) : ℝ≥0) • E.z v)) ≤
      t * (aux_sym_2804 y.aux_sym_2728 * ∑ v, aux_sym_2804 (E.z v).aux_sym_2728) + L * (aux_sym_2804 y.aux_sym_2728 * ∑ v, aux_sym_2804 (E.z v).aux_sym_2728) := by
    have one : ∀ v, ∑ ℓ ∈ 𝔓 v, Real.log ℓ * (A.aux_sym_68 ℓ).b y ((A.aux_sym_68 ℓ).aux_sym_344 ((padicValInt ℓ (u - N v) : ℝ≥0) • E.z v)) ≤
        (t + L) * (aux_sym_2804 (E.z v).aux_sym_2728 * aux_sym_2804 y.aux_sym_2728) := fun v => by
      refine (Finset.sum_le_sum fun ℓ _ => log_nnreal_le_lem_32 ℓ _ y (E.z v)).trans ?_
      rw [← Finset.sum_mul]
      refine mul_le_mul_of_nonneg_right ?_ (mul_nonneg (aux_sym_6881 _) h_step_4695)
      exact (AuxNs4796.log_sum_le_lem_75 _ _).trans (log_le_lem_549 hu hH (hneg v) (C.le v))
    refine (Finset.sum_le_sum fun v _ => one v).trans_eq ?_
    rw [← Finset.mul_sum, ← Finset.sum_mul]
    ring
  have hS : ∑ v, aux_sym_2804 (E.z v).aux_sym_2728 ≤ k * R := by
    have := Finset.sum_le_card_nsmul Finset.univ (fun v => aux_sym_2804 (E.z v).aux_sym_2728) R fun v _ => hnz v
    simpa using this
  have hS0 : 0 ≤ ∑ v, aux_sym_2804 (E.z v).aux_sym_2728 := Finset.sum_nonneg fun v _ => aux_sym_6881 _
  have prod : L * (aux_sym_2804 y.aux_sym_2728 * ∑ v, aux_sym_2804 (E.z v).aux_sym_2728) ≤ L * ((k * R) * (k * R)) :=
    mul_le_mul_of_nonneg_left (mul_le_mul (hny.trans_eq h_step_10213) hS hS0 (by positivity)) hL
  have h_step_40884 : Real.log (2 * E.H * E.aux_sym_5734) ≤ L + Real.log (2 * (k : ℝ) * R) := by
    rw [C.aux_sym_7207, h_step_10213, show (2 : ℝ) * H * (k * R) = (2 * H) * (k * R) by ring,
      Real.log_mul (by positivity) (by positivity)]
    have : Real.log ((k : ℝ) * R) ≤ Real.log (2 * (k : ℝ) * R) := Real.log_le_log (by positivity) (by linarith)
    linarith
  have h_step_23853 : Real.log (2 * (E.aux_sym_5734 : ℝ)) = Real.log (2 * (k : ℝ) * R) := by rw [h_step_10213, mul_assoc]
  rw [h_step_23853, h_step_10213] at main
  rw [h_step_10213] at mid sec h_step_40884
  simp only [← hy] at mid
  have aux_sym_5829 : ∀ v, A.D (E.z v) = A.D (z v) := fun v => by rw [C.aux_sym_5829]
  have h_step_29066 : ∀ v, aux_sym_2804 (E.z v).aux_sym_2728 = aux_sym_2804 (z v).aux_sym_2728 := fun v => by rw [C.aux_sym_5829]
  simp only [Finset.sum_neg_distrib, aux_sym_5829] at sec
  simp only [h_step_29066] at aux_sym_6923 prod hS0 ⊢
  have aux_sym_8728 : (k : ℝ) ^ 2 * R ^ 2 * L ≤ k ^ 3 * R ^ 2 * L := by
    have : (k : ℝ) ^ 2 ≤ k ^ 3 := by nlinarith
    have := mul_le_mul_of_nonneg_right this (mul_nonneg (sq_nonneg (R : ℝ)) hL)
    linarith
  have h_step_15570 : 0 ≤ ((k : ℝ) * R) ^ 2 * Real.log (2 * (k : ℝ) * R) := by positivity
  have h_step_54349 := mul_le_mul_of_nonneg_right h_step_40884 (sq_nonneg ((k : ℝ) * R))
  have h_step_42924 : logDef_7 2000 k R H =
      2000 * (k ^ 3 * R ^ 2 * L) + 2000 * (((k : ℝ) * R) ^ 2 * Real.log (2 * (k : ℝ) * R)) := by
    unfold logDef_7; ring
  have aux_sym_5106 : 0 ≤ (k : ℝ) ^ 3 * R ^ 2 * L := by positivity
  linarith
end aux_sym_5167.aux_sym_10058.AuxNs263
