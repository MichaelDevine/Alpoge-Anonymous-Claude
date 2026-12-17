module
public import Proofs.NumberField.NumberFieldPlacePoly28
public import Proofs.NumberField.NumberFieldExpComputable

@[expose] public section

noncomputable section
namespace aux_sym_5167.AuxNs191.AuxNs380
open NumberField

private theorem aux_le_lem_9684 {b a : ℕ} {X k : ℝ} (hb : b ≤ a) (hX : 0 ≤ X)
    (hk : (a : ℝ) * X ≤ k) : (b : ℝ) * X ≤ k :=
  le_trans (mul_le_mul_of_nonneg_right (by exact_mod_cast hb) hX) hk

theorem aux_lem_1239 {A R : ℕ → ℕ → ℕ → ℕ} {aux_sym_9065 : ℕ → ℕ} (hS : auxDef_9189 A)
    (hR : auxDef_13679 R) (hL : numberFieldFinrankDef_6 aux_sym_9065) (hP : numberFieldPlaceFinrankDef_66) (hSub : numberFieldPolyFinrankDef_39)
    (hH : numberFieldPlacePolyDef_4) (hC : logDef_114) : auxDef_4331 (auxDef_11447 A R aux_sym_9065) := by
  intro n e d t hn K _ _ hd α P hnd aux_sym_8921 k hk w i hi
  obtain ⟨h_step_37854, hAD⟩ := aux_lem_30803.1 K n α
  have hD0 : 0 ≤ Real.log |(discr K : ℝ)| := by simp only [logDef_125] at hAD; linarith
  have h_step_3180 : 0 ≤ aux_sym_6448 e α P := by
    simp only [aux_sym_6448]; exact add_nonneg h_step_37854 (Finset.sum_nonneg fun l _ => (aux_lem_30803.1 K _ _).1)
  set X : ℝ := 1 + aux_sym_6448 e α P + Real.log |(discr K : ℝ)| with hX
  have hX1 : 1 ≤ X := by linarith
  have aux_sym_1538 : 1 ≤ d := by rw [← hd]; exact Module.finrank_pos
  have h_step_52766 : ((aux_sym_8627 R n e d : ℝ) + 1) * X ≤ k := by
    have h := aux_le_lem_9684 (b := aux_sym_8627 R n e d + 1) (by simp only [auxDef_11447]; omega) (by linarith) hk
    push_cast at h; exact h
  obtain ⟨m, ι, hinj, h_step_55941, hsupp, hsum, hy0, hu0, h_step_48919⟩ := hSub R hR K n e d hd α P hnd aux_sym_8921 k h_step_52766 ⟨i, hi⟩
  obtain ⟨aux_sym_7933, rfl⟩ := hsupp i hi
  obtain ⟨h_step_46259, hhy, h_step_1474, ⟨T, hT, h_step_38920⟩, h_step_35783, -, h_step_4308, h_step_37732⟩ :=
    hH aux_sym_9065 hL K n e d hd hn α P hnd aux_sym_8921 k m ι hinj h_step_55941
  set y := polyEvalDef_30 α P ι k with hy
  set E := numberFieldPolyLogDef_3 e α P k with hE
  have hm1 : 1 ≤ m := aux_sym_7933.pos
  have hmn : m ≤ n := by simpa using Fintype.card_le_of_injective ι hinj
  have ha0 : 0 ≤ aux_decl_372 α := by
    by_contra h; push_neg at h; nlinarith [show (0 : ℝ) ≤ aux_sym_9065 d from Nat.cast_nonneg _]
  have aux_sym_6142 : (0 : ℝ) ≤ k := Nat.cast_nonneg _
  have h_step_20283 : auxDef_5379 (finsetDef_217 A n d t) (aux_sym_9065 d) n e d t ≤ auxDef_11447 A R aux_sym_9065 n e d t := by
    simp only [auxDef_11447]; omega
  have h_step_9963 : (d : ℝ) * E ≤ 1 / ((t : ℝ) + 1) * k * aux_decl_372 α := by
    have h := (hC _ _ (aux_sym_9065 d) n e d t 1 k X E 0 (aux_decl_372 α) 0 0 h_step_20283 hk aux_sym_1538 le_rfl (by omega) hX1 h_step_4308 le_rfl
      (by linarith) h_step_46259 (by push_cast; nlinarith) (fun h => absurd h (by norm_num))
      (mul_nonneg (by positivity) (by linarith))).2
    simp only [mul_zero, zero_div, add_zero] at h; exact h
  rw [hsum]
  have hu : 0 < w (∑ l, y l) := InfinitePlace.pos_iff.mpr hu0
  have aux_sym_4173 : 0 < w (y aux_sym_7933) := InfinitePlace.pos_iff.mpr (hy0 aux_sym_7933)
  have h_step_13391 : w (y aux_sym_7933) ≤ placeISupDef_2 w y := le_ciSup (f := fun j => w (y j)) (Set.finite_range _).bddAbove aux_sym_7933
  have h_step_7190 : 0 < placeISupDef_2 w y := lt_of_lt_of_le aux_sym_4173 h_step_13391
  set Λ := Real.log (placeISupDef_2 w y / w (∑ l, y l)) with hΛ
  have hfin : (d : ℝ) * E + Λ ≤ 1 / ((t : ℝ) + 1) * k * aux_decl_372 α := by
    rcases le_or_gt Λ 0 with h_step_24673 | h_step_24673
    · linarith
    have aux_sym_3668 : 2 ≤ m := by
      by_contra hm
      obtain rfl : m = 1 := by omega
      have h1 : placeISupDef_2 w y = w (∑ l, y l) := by
        simp only [placeISupDef_2, Fin.sum_univ_one]; exact ciSup_unique
      rw [hΛ, h1, div_self (ne_of_gt hu), Real.log_one] at h_step_24673
      exact lt_irrefl _ h_step_24673
    set x : Fin (m + 1) → K := Fin.cons (-(∑ l, y l)) y with hx
    have hxs : (fun j : Fin m => x j.succ) = y := funext fun j => by simp [hx]
    have hx0 : ∑ j, x j = 0 := by simp [hx, Fin.sum_cons]
    have h_step_50466 := hC _ _ (aux_sym_9065 d) n e d t m k X E 0 (aux_decl_372 α) (aux_decl_372 y) (Real.log (placeIdealFinsetDef T)) h_step_20283 hk aux_sym_1538 hm1 hmn
      hX1 h_step_4308 le_rfl (by linarith) h_step_46259 hhy h_step_1474 (by linarith)
    have hAs : (A m d (4 * d * (t + 1)) : ℝ) * aux_sym_8602 (auxDef_12414 (K := K) m) <
        aux_decl_372 (fun j : Fin m => x j.succ) := by
      rw [hxs, aux_lem_22149 K m]
      have hle : A m d (4 * d * (t + 1)) ≤ finsetDef_217 A n d t :=
        Finset.le_sup (f := fun m => A m d (4 * d * (t + 1))) (Finset.mem_range.mpr (by omega))
      have hle' : (A m d (4 * d * (t + 1)) : ℝ) ≤ finsetDef_217 A n d t := by exact_mod_cast hle
      calc (A m d (4 * d * (t + 1)) : ℝ) * (1 + Real.log |(discr K : ℝ)|)
          ≤ (finsetDef_217 A n d t : ℝ) * X := mul_le_mul hle' (by linarith) (by linarith) (Nat.cast_nonneg _)
        _ < aux_decl_372 y := h_step_50466.1 aux_sym_3668
    obtain ⟨h_step_14247, aux_sym_5389, h_step_34781, h_step_30614⟩ := hP K m aux_sym_3668 y hy0 hu0 T hT w
    have hs1 := hS m d (4 * d * (t + 1)) aux_sym_3668 K hd x hx0 h_step_48919 hAs T h_step_14247 aux_sym_5389 h_step_34781
    rw [hxs] at hs1
    have h_step_2288 : (Module.finrank ℚ K : ℝ) = d := by rw [hd]
    rw [h_step_2288] at h_step_30614 hs1
    have aux_sym_6653 : (0 : ℝ) < d := by exact_mod_cast aux_sym_1538
    have h_step_20583 : (d : ℝ) ≠ 0 := aux_sym_6653.ne'
    set q : ℝ := ((4 * d * (t + 1) : ℕ) : ℝ) + 1 with hq
    have aux_sym_2439 : q ≠ 0 := by rw [hq]; positivity
    have h1 : (w.mult : ℝ) / d * Λ ≤ aux_decl_372 y / q + (m.choose 2 : ℝ) * (Real.log (placeIdealFinsetDef T) / d) := by
      have e1 : ((m : ℝ) + 1 / q) * aux_decl_372 y = m * aux_decl_372 y + aux_decl_372 y / q := by ring
      linarith
    have h2 : (w.mult : ℝ) * Λ ≤ d * aux_decl_372 y / q + (m.choose 2 : ℝ) * Real.log (placeIdealFinsetDef T) := by
      have h3 := mul_le_mul_of_nonneg_left h1 aux_sym_6653.le
      have e2 : (d : ℝ) * ((w.mult : ℝ) / d * Λ) = w.mult * Λ := by field_simp
      have aux_sym_7858 : (d : ℝ) * (aux_decl_372 y / q + (m.choose 2 : ℝ) * (Real.log (placeIdealFinsetDef T) / d)) =
          d * aux_decl_372 y / q + (m.choose 2 : ℝ) * Real.log (placeIdealFinsetDef T) := by field_simp
      linarith
    have h4 : Λ ≤ (w.mult : ℝ) * Λ := le_mul_of_one_le_left h_step_24673.le InfinitePlace.one_le_mult
    linarith [h_step_50466.2]
  have key : w (α (ι aux_sym_7933)) ^ k * Real.exp (-(d * E)) ≤ placeISupDef_2 w y := by
    have h1 : w (y aux_sym_7933) = w ((P (ι aux_sym_7933)).eval (k : K)) * w (α (ι aux_sym_7933)) ^ k := by
      simp only [hy, polyEvalDef_30, map_mul, map_pow]
    calc w (α (ι aux_sym_7933)) ^ k * Real.exp (-(d * E)) ≤ w (α (ι aux_sym_7933)) ^ k * w ((P (ι aux_sym_7933)).eval (k : K)) :=
          mul_le_mul_of_nonneg_left (h_step_35783 w aux_sym_7933) (pow_nonneg (apply_nonneg _ _) _)
      _ = w (y aux_sym_7933) := by rw [h1]; ring
      _ ≤ placeISupDef_2 w y := h_step_13391
  have hwu : w (∑ l, y l) = placeISupDef_2 w y * Real.exp (-Λ) := by
    rw [Real.exp_neg, hΛ, Real.exp_log (div_pos h_step_7190 hu)]; field_simp
  rw [hwu]
  calc w (α (ι aux_sym_7933)) ^ k * Real.exp (-(1 / ((t : ℝ) + 1)) * k * aux_decl_372 α)
      ≤ w (α (ι aux_sym_7933)) ^ k * Real.exp (-(d * E)) * Real.exp (-Λ) := by
        rw [mul_assoc (w (α (ι aux_sym_7933)) ^ k), ← Real.exp_add]
        exact mul_le_mul_of_nonneg_left (Real.exp_le_exp.mpr (by linarith)) (pow_nonneg (apply_nonneg _ _) _)
    _ ≤ placeISupDef_2 w y * Real.exp (-Λ) := mul_le_mul_of_nonneg_right key (Real.exp_pos _).le


open Classical in
theorem aux_lem_10721 {A R : ℕ → ℕ → ℕ → ℕ} {aux_sym_9065 : ℕ → ℕ} (hS : auxDef_9189 A)
    (hR : auxDef_13679 R) (hL : numberFieldFinrankDef_6 aux_sym_9065) (hP : numberFieldPlaceFinrankDef_82) (hSub : numberFieldPolyFinrankDef_39)
    (hH : numberFieldPlacePolyDef_4) (hC : logDef_114) : auxDef_2389 (auxDef_11447 A R aux_sym_9065) := by
  intro n e d t hn K _ _ hd α P hnd aux_sym_8921 v k hk i hi
  obtain ⟨h_step_37854, hAD⟩ := aux_lem_30803.1 K n α
  have hD0 : 0 ≤ Real.log |(discr K : ℝ)| := by simp only [logDef_125] at hAD; linarith
  have h_step_3180 : 0 ≤ aux_sym_6448 e α P := by
    simp only [aux_sym_6448]; exact add_nonneg h_step_37854 (Finset.sum_nonneg fun l _ => (aux_lem_30803.1 K _ _).1)
  set Y : ℝ := Real.log (Ideal.absNorm v.maximalIdeal.asIdeal : ℝ) with h_step_53363
  have h_step_33655 : 0 ≤ Y := Real.log_nonneg (by
    exact_mod_cast Nat.one_le_iff_ne_zero.mpr fun h => v.maximalIdeal.ne_bot (Ideal.absNorm_eq_zero_iff.mp h))
  set X : ℝ := 1 + aux_sym_6448 e α P + Real.log |(discr K : ℝ)| + Y with hX
  have hX1 : 1 ≤ X := by linarith
  have aux_sym_1538 : 1 ≤ d := by rw [← hd]; exact Module.finrank_pos
  have h_step_52766 : ((aux_sym_8627 R n e d : ℝ) + 1) * (1 + aux_sym_6448 e α P + Real.log |(discr K : ℝ)|) ≤ k := by
    have h := aux_le_lem_9684 (b := aux_sym_8627 R n e d + 1) (by simp only [auxDef_11447]; omega) (by linarith) hk
    push_cast at h
    have h' : ((aux_sym_8627 R n e d : ℝ) + 1) * (1 + aux_sym_6448 e α P + Real.log |(discr K : ℝ)|) ≤
        ((aux_sym_8627 R n e d : ℝ) + 1) * X := mul_le_mul_of_nonneg_left (by linarith) (by positivity)
    linarith
  obtain ⟨m, ι, hinj, h_step_55941, hsupp, hsum, hy0, hu0, h_step_48919⟩ := hSub R hR K n e d hd α P hnd aux_sym_8921 k h_step_52766 ⟨i, hi⟩
  obtain ⟨aux_sym_7933, rfl⟩ := hsupp i hi
  obtain ⟨h_step_46259, hhy, h_step_1474, ⟨T, hT, h_step_38920⟩, -, h_step_55136, h_step_4308, h_step_37732⟩ :=
    hH aux_sym_9065 hL K n e d hd hn α P hnd aux_sym_8921 k m ι hinj h_step_55941
  set y := polyEvalDef_30 α P ι k with hy
  set E := numberFieldPolyLogDef_3 e α P k with hE
  have hm1 : 1 ≤ m := aux_sym_7933.pos
  have hmn : m ≤ n := by simpa using Fintype.card_le_of_injective ι hinj
  have ha0 : 0 ≤ aux_decl_372 α := by
    by_contra h; push_neg at h; nlinarith [show (0 : ℝ) ≤ aux_sym_9065 d from Nat.cast_nonneg _]
  have aux_sym_6142 : (0 : ℝ) ≤ k := Nat.cast_nonneg _
  have he0 : (0 : ℝ) ≤ e := Nat.cast_nonneg _
  have h_step_42119 : E ≤ (1 + e) * X + e * Real.log ((k : ℝ) + 1) := by
    have : (1 + (e : ℝ)) * X = (1 + e) * (1 + aux_sym_6448 e α P + Real.log |(discr K : ℝ)|) + (1 + e) * Y := by
      rw [hX]; ring
    nlinarith [mul_nonneg he0 h_step_33655]
  have h_step_38122 : E + Y ≤ (1 + e) * X + e * Real.log ((k : ℝ) + 1) := by
    have : (1 + (e : ℝ)) * X = (1 + e) * (1 + aux_sym_6448 e α P + Real.log |(discr K : ℝ)|) + Y + e * Y := by
      rw [hX]; ring
    nlinarith [mul_nonneg he0 h_step_33655]
  have h_step_20283 : auxDef_5379 (finsetDef_217 A n d t) (aux_sym_9065 d) n e d t ≤ auxDef_11447 A R aux_sym_9065 n e d t := by
    simp only [auxDef_11447]; omega
  have h_step_9963 : (d : ℝ) * E ≤ 1 / ((t : ℝ) + 1) * k * aux_decl_372 α := by
    have h := (hC _ _ (aux_sym_9065 d) n e d t 1 k X E 0 (aux_decl_372 α) 0 0 h_step_20283 hk aux_sym_1538 le_rfl (by omega) hX1 h_step_4308 le_rfl
      (by linarith) h_step_46259 (by push_cast; nlinarith) (fun h => absurd h (by norm_num))
      (mul_nonneg (by positivity) (by linarith))).2
    simp only [mul_zero, zero_div, add_zero] at h; exact h
  rw [hsum]
  have hu : 0 < v (∑ l, y l) := FinitePlace.pos_iff.mpr hu0
  have aux_sym_4173 : 0 < v (y aux_sym_7933) := FinitePlace.pos_iff.mpr (hy0 aux_sym_7933)
  have h_step_13391 : v (y aux_sym_7933) ≤ placeISupDef v y := le_ciSup (f := fun j => v (y j)) (Set.finite_range _).bddAbove aux_sym_7933
  have h_step_7190 : 0 < placeISupDef v y := lt_of_lt_of_le aux_sym_4173 h_step_13391
  set Λ := Real.log (placeISupDef v y / v (∑ l, y l)) with hΛ
  have hfin : (d : ℝ) * E + Λ ≤ 1 / ((t : ℝ) + 1) * k * aux_decl_372 α := by
    rcases le_or_gt Λ 0 with h_step_24673 | h_step_24673
    · linarith
    have aux_sym_3668 : 2 ≤ m := by
      by_contra hm
      obtain rfl : m = 1 := by omega
      have h1 : placeISupDef v y = v (∑ l, y l) := by
        simp only [placeISupDef, Fin.sum_univ_one]; exact ciSup_unique
      rw [hΛ, h1, div_self (ne_of_gt hu), Real.log_one] at h_step_24673
      exact lt_irrefl _ h_step_24673
    set x : Fin (m + 1) → K := Fin.cons (-(∑ l, y l)) y with hx
    have hxs : (fun j : Fin m => x j.succ) = y := funext fun j => by simp [hx]
    have hx0 : ∑ j, x j = 0 := by simp [hx, Fin.sum_cons]
    obtain ⟨h_step_14247, aux_sym_5389, h_step_34781, h_step_30614, hnorm⟩ := hP K m aux_sym_3668 y hy0 hu0 T hT v
    have aux_sym_6653 : (0 : ℝ) < d := by exact_mod_cast aux_sym_1538
    have h_step_20583 : (d : ℝ) ≠ 0 := aux_sym_6653.ne'
    have hm0 : (1 : ℝ) ≤ m := by exact_mod_cast hm1
    have h_step_36684 : Y ≤ 4 * d * m * Y := by
      have h_step_47959 : (1 : ℝ) ≤ d := by exact_mod_cast aux_sym_1538
      have h_step_22870 : (1 : ℝ) ≤ 4 * d * m := by
        calc (1 : ℝ) ≤ 4 * 1 * 1 := by norm_num
          _ ≤ 4 * d * m := by gcongr
      exact le_mul_of_one_le_left h_step_33655 h_step_22870
    have h_step_50466 := hC _ _ (aux_sym_9065 d) n e d t m k X E Y (aux_decl_372 α) (aux_decl_372 y) (Real.log (placeIdealFinsetDef (insert v T))) h_step_20283 hk
      aux_sym_1538 hm1 hmn hX1 h_step_4308 h_step_33655 h_step_38122 h_step_46259 hhy h_step_1474 (by linarith)
    have hAs : (A m d (4 * d * (t + 1)) : ℝ) * aux_sym_8602 (auxDef_12414 (K := K) m) <
        aux_decl_372 (fun j : Fin m => x j.succ) := by
      rw [hxs, aux_lem_22149 K m]
      have hle : A m d (4 * d * (t + 1)) ≤ finsetDef_217 A n d t :=
        Finset.le_sup (f := fun m => A m d (4 * d * (t + 1))) (Finset.mem_range.mpr (by omega))
      have hle' : (A m d (4 * d * (t + 1)) : ℝ) ≤ finsetDef_217 A n d t := by exact_mod_cast hle
      calc (A m d (4 * d * (t + 1)) : ℝ) * (1 + Real.log |(discr K : ℝ)|)
          ≤ (finsetDef_217 A n d t : ℝ) * X := mul_le_mul hle' (by linarith) (by linarith) (Nat.cast_nonneg _)
        _ < aux_decl_372 y := h_step_50466.1 aux_sym_3668
    have hs1 := hS m d (4 * d * (t + 1)) aux_sym_3668 K hd x hx0 h_step_48919 hAs _ h_step_14247 aux_sym_5389 h_step_34781
    rw [hxs] at hs1
    have h_step_2288 : (Module.finrank ℚ K : ℝ) = d := by rw [hd]
    rw [h_step_2288] at h_step_30614 hs1
    set q : ℝ := ((4 * d * (t + 1) : ℕ) : ℝ) + 1 with hq
    have aux_sym_2439 : q ≠ 0 := by rw [hq]; positivity
    have h1 : Λ / d ≤ aux_decl_372 y / q + (m.choose 2 : ℝ) * (Real.log (placeIdealFinsetDef (insert v T)) / d) := by
      have e1 : ((m : ℝ) + 1 / q) * aux_decl_372 y = m * aux_decl_372 y + aux_decl_372 y / q := by ring
      linarith
    have h2 : Λ ≤ d * aux_decl_372 y / q + (m.choose 2 : ℝ) * Real.log (placeIdealFinsetDef (insert v T)) := by
      have h3 := mul_le_mul_of_nonneg_left h1 aux_sym_6653.le
      have e2 : (d : ℝ) * (Λ / d) = Λ := by field_simp
      have aux_sym_7858 : (d : ℝ) * (aux_decl_372 y / q + (m.choose 2 : ℝ) * (Real.log (placeIdealFinsetDef (insert v T)) / d)) =
          d * aux_decl_372 y / q + (m.choose 2 : ℝ) * Real.log (placeIdealFinsetDef (insert v T)) := by field_simp
      linarith
    linarith [h_step_50466.2]
  have key : v (α (ι aux_sym_7933)) ^ k * Real.exp (-(d * E)) ≤ placeISupDef v y := by
    have h1 : v (y aux_sym_7933) = v ((P (ι aux_sym_7933)).eval (k : K)) * v (α (ι aux_sym_7933)) ^ k := by
      simp only [hy, polyEvalDef_30, map_mul, map_pow]
    calc v (α (ι aux_sym_7933)) ^ k * Real.exp (-(d * E)) ≤ v (α (ι aux_sym_7933)) ^ k * v ((P (ι aux_sym_7933)).eval (k : K)) :=
          mul_le_mul_of_nonneg_left (h_step_55136 v aux_sym_7933) (pow_nonneg (apply_nonneg _ _) _)
      _ = v (y aux_sym_7933) := by rw [h1]; ring
      _ ≤ placeISupDef v y := h_step_13391
  have hvu : v (∑ l, y l) = placeISupDef v y * Real.exp (-Λ) := by
    rw [Real.exp_neg, hΛ, Real.exp_log (div_pos h_step_7190 hu)]; field_simp
  rw [hvu]
  calc v (α (ι aux_sym_7933)) ^ k * Real.exp (-(1 / ((t : ℝ) + 1)) * k * aux_decl_372 α)
      ≤ v (α (ι aux_sym_7933)) ^ k * Real.exp (-(d * E)) * Real.exp (-Λ) := by
        rw [mul_assoc (v (α (ι aux_sym_7933)) ^ k), ← Real.exp_add]
        exact mul_le_mul_of_nonneg_left (Real.exp_le_exp.mpr (by linarith)) (pow_nonneg (apply_nonneg _ _) _)
    _ ≤ placeISupDef v y * Real.exp (-Λ) := mul_le_mul_of_nonneg_right key (Real.exp_pos _).le


theorem aux_lem_794 {A : ℕ → ℕ → ℕ → ℕ} (hS : auxDef_9189 A) (hP : numberFieldPlaceFinrankDef_66)
    (hSub : numberFieldPolyFinrankDef_39) (hH : numberFieldPlacePolyDef_4) (hC : logDef_114) : auxDef_757 :=
  fun n e d t hn => ⟨_, aux_lem_1239 hS (aux_lem_31923 hS)
    aux_lem_966 hP hSub hH hC n e d t hn⟩

theorem aux_lem_13233 {A : ℕ → ℕ → ℕ → ℕ} (hS : auxDef_9189 A) (hP : numberFieldPlaceFinrankDef_82)
    (hSub : numberFieldPolyFinrankDef_39) (hH : numberFieldPlacePolyDef_4) (hC : logDef_114) : auxDef_13869 :=
  fun n e d t hn => ⟨_, aux_lem_10721 hS (aux_lem_31923 hS)
    aux_lem_966 hP hSub hH hC n e d t hn⟩

private theorem computable_finset_lem {σ : Type} [Primcodable σ] {F : σ × ℕ → ℕ} (hF : Computable F)
    {g : σ → ℕ} (hg : Computable g) :
    Computable fun a : σ => (Finset.range (g a + 1)).sup fun m => F (a, m) := by
  have aux_sym_5024 : Computable fun x : σ × ℕ × ℕ => max (F (x.1, x.2.1)) x.2.2 :=
    Primrec.nat_max.to_comp.comp (hF.comp (Computable.fst.pair (Computable.fst.comp Computable.snd)))
      (Computable.snd.comp Computable.snd)
  exact (Computable.nat_rec (σ := ℕ) (Primrec.succ.to_comp.comp hg) (aux_sym_435 0) aux_sym_5024.to₂).of_eq fun a =>
    (finset_eq_lem_157 (fun m => F (a, m)) (g a + 1)).symm

theorem computable_lem_75 {A R : ℕ × ℕ × ℕ → ℕ} {aux_sym_9065 : ℕ → ℕ} (hA : Computable A) (hR : Computable R)
    (hc : Computable aux_sym_9065) : Computable fun p : ℕ × ℕ × ℕ × ℕ =>
      auxDef_11447 (fun n d t => A (n, d, t)) (fun n e d => R (n, e, d)) aux_sym_9065 p.1 p.2.1 p.2.2.1 p.2.2.2 := by
  have hn : Computable fun p : ℕ × ℕ × ℕ × ℕ => p.1 := Computable.fst
  have he : Computable fun p : ℕ × ℕ × ℕ × ℕ => p.2.1 := Computable.fst.comp Computable.snd
  have hd : Computable fun p : ℕ × ℕ × ℕ × ℕ => p.2.2.1 :=
    Computable.fst.comp (Computable.snd.comp Computable.snd)
  have ht : Computable fun p : ℕ × ℕ × ℕ × ℕ => p.2.2.2 :=
    Computable.snd.comp (Computable.snd.comp Computable.snd)
  have h_step_49295 : Computable fun x : (ℕ × ℕ × ℕ × ℕ) × ℕ =>
      A (x.2, x.1.2.2.1, 4 * x.1.2.2.1 * (x.1.2.2.2 + 1)) :=
    hA.comp (Computable.snd.pair ((hd.comp Computable.fst).pair
      (aux_sym_828 (aux_sym_828 (aux_sym_435 4) (hd.comp Computable.fst)) (aux_sym_10502 (ht.comp Computable.fst) (aux_sym_435 1)))))
  have hS : Computable fun p : ℕ × ℕ × ℕ × ℕ => finsetDef_217 (fun n d t => A (n, d, t)) p.1 p.2.2.1 p.2.2.2 :=
    (computable_finset_lem h_step_49295 hn).of_eq fun p => rfl
  have h_step_41516 : Computable fun x : (ℕ × ℕ × ℕ × ℕ) × ℕ => R (x.2, x.1.2.1, x.1.2.2.1) :=
    hR.comp (Computable.snd.pair ((he.comp Computable.fst).pair (hd.comp Computable.fst)))
  have hM : Computable fun p : ℕ × ℕ × ℕ × ℕ => aux_sym_8627 (fun n e d => R (n, e, d)) p.1 p.2.1 p.2.2.1 :=
    (computable_finset_lem h_step_41516 hn).of_eq fun p => rfl
  have hc' : Computable fun p : ℕ × ℕ × ℕ × ℕ => aux_sym_9065 p.2.2.1 := hc.comp hd
  have aux_sym_10106 : Computable fun p : ℕ × ℕ × ℕ × ℕ => 6 * aux_sym_9065 p.2.2.1 * (p.2.2.2 + 1) * p.2.2.1 * p.1 ^ 3 :=
    aux_sym_828 (aux_sym_828 (aux_sym_828 (aux_sym_828 (aux_sym_435 6) hc') (aux_sym_10502 ht (aux_sym_435 1))) hd) (aux_lem_67 hn (aux_sym_435 3))
  have hB1 := aux_sym_828 aux_sym_10106 (aux_sym_10502 (aux_sym_435 1) he)
  have aux_sym_4104 := aux_sym_828 aux_sym_10106 he
  have hp1 := aux_sym_10502 (aux_sym_10502 (aux_sym_828 (aux_sym_435 2) hB1) (aux_lem_67 aux_sym_4104 (aux_sym_435 2))) (aux_sym_435 1)
  have h_step_46224 := aux_sym_10502 (aux_sym_828 hc' hS) (aux_sym_828 (aux_sym_828 (aux_sym_435 2) hc') (aux_sym_10502 (aux_sym_435 1) he))
  have h_step_50471 := aux_sym_828 (aux_sym_828 (aux_sym_435 2) hc') he
  have hp2 := aux_sym_10502 (aux_sym_10502 (aux_sym_828 (aux_sym_435 2) h_step_46224) (aux_lem_67 h_step_50471 (aux_sym_435 2))) (aux_sym_435 1)
  exact (aux_sym_10502 (aux_sym_10502 (aux_sym_10502 hp1 hp2) hM) (aux_sym_435 1)).of_eq fun p => rfl

theorem aux_lem_26137 (hS : computableDef_32) (hP : numberFieldPlaceFinrankDef_66) (hSub : numberFieldPolyFinrankDef_39)
    (hH : numberFieldPlacePolyDef_4) (hC : logDef_114) : computableDef_159 := by
  obtain ⟨A, hA, hW⟩ := hS
  have h_step_44942 := aux_lem_2698 _ auxDef_4992 (aux_lem_18893 A hA) computable_lem_352
  exact ⟨_, computable_lem_75 hA h_step_44942 computable_lem_352,
    aux_lem_1239 hW (aux_lem_31923 hW) aux_lem_966 hP hSub hH hC⟩

theorem aux_lem_24151 (hS : computableDef_32) (hP : numberFieldPlaceFinrankDef_82) (hSub : numberFieldPolyFinrankDef_39)
    (hH : numberFieldPlacePolyDef_4) (hC : logDef_114) : computableDef_82 := by
  obtain ⟨A, hA, hW⟩ := hS
  have h_step_44942 := aux_lem_2698 _ auxDef_4992 (aux_lem_18893 A hA) computable_lem_352
  exact ⟨_, computable_lem_75 hA h_step_44942 computable_lem_352,
    aux_lem_10721 hW (aux_lem_31923 hW) aux_lem_966 hP hSub
      hH hC⟩

end aux_sym_5167.AuxNs191.AuxNs380
