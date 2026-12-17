import Mathlib
import Proofs.NumberField.NumberFieldPlacePoly

set_option autoImplicit false
set_option maxSynthPendingDepth 3

namespace AuxNs604

open NumberField

variable {L : Type} [Field L] [NumberField L]

namespace P

theorem le_of_place_lem (w : FinitePlace L) (x y : L) : w (x - y) ≤ max (w x) (w y) := by
  rw [sub_eq_add_neg]
  simpa [map_neg_eq_map] using w.add_le x (-y)

theorem eq_of_place_lem_2 (w : FinitePlace L) {x y : L} (h : w y < w x) : w (x + y) = w x := by
  apply le_antisymm
  · exact (w.add_le x y).trans (max_le le_rfl h.le)
  · have h2 := w.add_le (x + y) (-y)
    rw [add_neg_cancel_right, map_neg_eq_map] at h2
    rcases le_max_iff.mp h2 with h' | h'
    · exact h'
    · exact absurd h' (not_le.mpr h)

theorem aux_sym_10893 (w : FinitePlace L) (n : ℕ) : w (n : L) ≤ 1 := by
  induction n with
  | zero => simp
  | succ k ih =>
    push_cast
    exact (w.add_le _ _).trans (max_le ih (map_one w).le)

theorem aux_le_lem_6229 (w : FinitePlace L) (n : ℤ) : w (n : L) ≤ 1 := by
  rcases Int.eq_nat_or_neg n with ⟨k, rfl | rfl⟩
  · simpa using aux_sym_10893 w k
  · simpa [map_neg_eq_map] using aux_sym_10893 w k

theorem eq_of_place_coprime_lem (w : FinitePlace L) {p : ℕ} (hwp : w (p : L) < 1) {n : ℕ}
    (h : Nat.Coprime n p) : w (n : L) = 1 := by
  obtain ⟨a, b, hab⟩ := Nat.isCoprime_iff_coprime.mpr h
  have h1 : (a : L) * n + (b : L) * p = 1 := by exact_mod_cast congrArg (Int.cast : ℤ → L) hab
  have key : (1 : ℝ) ≤ max (w (n : L)) (w (p : L)) := by
    calc (1 : ℝ) = w ((a : L) * n + (b : L) * p) := by rw [h1, map_one]
      _ ≤ max (w ((a : L) * n)) (w ((b : L) * p)) := w.add_le _ _
      _ ≤ max (w (n : L)) (w (p : L)) := by
        rw [map_mul, map_mul]
        exact max_le_max (mul_le_of_le_one_left (apply_nonneg w _) (aux_le_lem_6229 w a))
          (mul_le_of_le_one_left (apply_nonneg w _) (aux_le_lem_6229 w b))
  have h2 := aux_sym_10893 w n
  rcases le_max_iff.mp key with h3 | h3
  · linarith
  · linarith

theorem aux_eq_lem_152 (w : FinitePlace L) {p : ℕ} (hp : p.Prime) (hwp : w (p : L) < 1)
    {n : ℕ} (h1 : 1 ≤ n) (hn : n < p) : w (n : L) = 1 :=
  eq_of_place_coprime_lem w hwp
    ((Nat.Prime.coprime_iff_not_dvd hp).mpr (Nat.not_dvd_of_pos_of_lt h1 hn)).symm

theorem eq_of_place_prime_lem_4 (w : FinitePlace L) {p : ℕ} (hp : p.Prime) (hwp : w (p : L) < 1)
    (e m : ℕ) (hm : ¬ p ∣ m) : w (((p ^ e * m : ℕ)) : L) = w (p : L) ^ e := by
  have hc : Nat.Coprime m p := ((Nat.Prime.coprime_iff_not_dvd hp).mpr hm).symm
  push_cast
  rw [map_mul, map_pow, eq_of_place_coprime_lem w hwp hc, mul_one]

theorem le_of_place_prime_lem (w : FinitePlace L) {p : ℕ} (hp : p.Prime) (hwp : w (p : L) < 1) (q : ℚ)
    (hq : w (q : L) < 1) : w (q : L) ≤ w (p : L) := by
  have hp0 : (p : L) ≠ 0 := Nat.cast_ne_zero.mpr hp.ne_zero
  have h_step_19082 : 0 < w (p : L) := FinitePlace.pos_iff.mpr hp0
  by_cases aux_sym_2439 : q = 0
  · rw [aux_sym_2439, Rat.cast_zero, map_zero]; exact h_step_19082.le
  have hnum : q.num.natAbs ≠ 0 := Int.natAbs_ne_zero.mpr (Rat.num_ne_zero.mpr aux_sym_2439)
  obtain ⟨e, m, hm, hnm⟩ := Nat.exists_eq_pow_mul_and_not_dvd hnum p hp.ne_one
  obtain ⟨f, m', hm', hdm⟩ := Nat.exists_eq_pow_mul_and_not_dvd q.den_nz p hp.ne_one
  have habs : w (q.num : L) = w (q.num.natAbs : L) := by
    rcases Int.natAbs_eq q.num with h | h
    · conv_lhs => rw [h]
      simp
    · conv_lhs => rw [h]
      simp [map_neg_eq_map]
  have hwq : w (q : L) = w (p : L) ^ e / w (p : L) ^ f := by
    rw [Rat.cast_def, map_div₀, habs, hnm, hdm, eq_of_place_prime_lem_4 w hp hwp e m hm,
      eq_of_place_prime_lem_4 w hp hwp f m' hm']
  rcases Nat.eq_zero_or_pos f with hf | hf
  · rw [hwq, hf, pow_zero, div_one] at hq ⊢
    have he : e ≠ 0 := by rintro rfl; simp at hq
    exact pow_le_of_le_one h_step_19082.le hwp.le he
  · have hpd : p ∣ q.den := by rw [hdm]; exact Dvd.dvd.mul_right (dvd_pow_self p hf.ne') m'
    have he : e = 0 := by
      by_contra he
      have hpn : p ∣ q.num.natAbs := by rw [hnm]; exact Dvd.dvd.mul_right (dvd_pow_self p he) m
      have h3 := Nat.dvd_gcd hpn hpd
      rw [Nat.Coprime.gcd_eq_one q.reduced] at h3
      exact hp.ne_one (Nat.dvd_one.mp h3)
    exfalso
    rw [hwq, he, pow_zero] at hq
    have h4 : w (p : L) ^ f ≤ 1 := pow_le_one₀ h_step_19082.le hwp.le
    have hpos : 0 < w (p : L) ^ f := pow_pos h_step_19082 f
    rw [div_lt_one hpos] at hq
    linarith

theorem sum_lt_lem_25 (w : FinitePlace L) {ι : Type} (s : Finset ι) (T : ι → L) {M : ℝ} (hM : 0 < M)
    (h : ∀ i ∈ s, w (T i) < M) : w (∑ i ∈ s, T i) < M := by
  classical
  revert h
  refine Finset.induction_on s ?_ ?_
  · intro _; simpa using hM
  · intro a s ha ih h
    rw [Finset.sum_insert ha]
    exact lt_of_le_of_lt (w.add_le _ _)
      (max_lt (h a (Finset.mem_insert_self a s)) (ih fun i hi => h i (Finset.mem_insert_of_mem hi)))

theorem of_finset_sum_lem_8 (w : FinitePlace L) (s : Finset ℕ) (T : ℕ → L) (hs : ∑ i ∈ s, T i = 0)
    {i₀ : ℕ} (hi₀ : i₀ ∈ s) (hpos : 0 < w (T i₀)) :
    ∃ i ∈ s, ∃ j ∈ s, i < j ∧ w (T i) = w (T j) ∧ ∀ l ∈ s, w (T l) ≤ w (T i) := by
  classical
  obtain ⟨m, hm, hmax⟩ := s.exists_max_image (fun i => w (T i)) ⟨i₀, hi₀⟩
  have h_step_8699 : 0 < w (T m) := lt_of_lt_of_le hpos (hmax i₀ hi₀)
  by_cases hex : ∃ j ∈ s, j ≠ m ∧ w (T j) = w (T m)
  · obtain ⟨j, hj, hjm, h_step_48016⟩ := hex
    rcases lt_or_gt_of_ne hjm with h | h
    · exact ⟨j, hj, m, hm, h, h_step_48016, fun l hl => (hmax l hl).trans h_step_48016.ge⟩
    · exact ⟨m, hm, j, hj, h, h_step_48016.symm, hmax⟩
  · push Not at hex
    have hlt : ∀ j ∈ s.erase m, w (T j) < w (T m) := fun j hj =>
      lt_of_le_of_ne (hmax j (Finset.mem_of_mem_erase hj))
        (hex j (Finset.mem_of_mem_erase hj) (Finset.ne_of_mem_erase hj))
    have hR := sum_lt_lem_25 w (s.erase m) T h_step_8699 hlt
    have h5 := eq_of_place_lem_2 w hR
    rw [Finset.add_sum_erase s T hm, hs, map_zero] at h5
    linarith

theorem le_of_place_poly_lem (w : FinitePlace L) {p : ℕ} (hp : p.Prime)
    (hwp : w (p : L) < 1) {D : ℕ} {u : L} (aux_sym_8921 : (minpoly ℚ u).natDegree ≤ D)
    (hwu : w u < 1) : w u ^ D ≤ w (p : L) := by
  have hint : IsIntegral ℚ u := Algebra.IsIntegral.isIntegral u
  have h_step_17142 : 0 < (minpoly ℚ u).natDegree := minpoly.natDegree_pos hint
  have hw0 : 0 ≤ w u := apply_nonneg w u
  by_cases hu0 : u = 0
  · rw [hu0, map_zero, zero_pow (by omega)]; exact apply_nonneg w _
  have h_step_33778 : 0 < w u := FinitePlace.pos_iff.mpr hu0
  have h_step_16576 : (minpoly ℚ u).Monic := minpoly.monic hint
  have hsum : ∑ i ∈ Finset.range ((minpoly ℚ u).natDegree + 1),
      (((minpoly ℚ u).coeff i : ℚ) : L) * u ^ i = 0 := by
    have h := minpoly.aeval ℚ u
    rw [Polynomial.aeval_eq_sum_range] at h
    simpa [Algebra.smul_def, eq_ratCast] using h
  have htop : 0 < w ((((minpoly ℚ u).coeff (minpoly ℚ u).natDegree : ℚ) : L) *
      u ^ (minpoly ℚ u).natDegree) := by
    rw [h_step_16576.coeff_natDegree, Rat.cast_one, one_mul, map_pow]; exact pow_pos h_step_33778 _
  obtain ⟨i, hi, j, hj, hij, heq, hmax⟩ :=
    of_finset_sum_lem_8 w _ (fun i => (((minpoly ℚ u).coeff i : ℚ) : L) * u ^ i) hsum
      (Finset.self_mem_range_succ _) htop
  rw [Finset.mem_range] at hi hj
  have h1 := lt_of_lt_of_le htop (hmax _ (Finset.self_mem_range_succ _))
  simp only [map_mul, map_pow] at heq h1
  have h_step_32107 : 0 < w ((((minpoly ℚ u).coeff j : ℚ) : L)) := by
    by_contra hc
    have hz : w ((((minpoly ℚ u).coeff j : ℚ) : L)) = 0 :=
      le_antisymm (not_lt.mp hc) (apply_nonneg w _)
    rw [heq, hz, zero_mul] at h1
    exact lt_irrefl _ h1
  have aux_sym_5406 : w u ^ j = w u ^ i * w u ^ (j - i) := by rw [← pow_add]; congr 1; omega
  rw [aux_sym_5406] at heq
  have key : w u ^ (j - i) =
      w ((((minpoly ℚ u).coeff i / (minpoly ℚ u).coeff j : ℚ)) : L) := by
    rw [Rat.cast_div, map_div₀, eq_div_iff h_step_32107.ne']
    refine mul_right_cancel₀ (pow_pos h_step_33778 i).ne' ?_
    rw [heq]; ring
  have hlt : w u ^ (j - i) < 1 := pow_lt_one₀ hw0 hwu (by omega)
  calc w u ^ D ≤ w u ^ (j - i) := pow_le_pow_of_le_one hw0 hwu.le (by omega)
    _ ≤ w (p : L) := by rw [key] at hlt ⊢; exact le_of_place_prime_lem w hp hwp _ hlt

theorem le_of_intermediate_field_place_lem (w : FinitePlace L) {p : ℕ} (hp : p.Prime) (hwp : w (p : L) < 1)
    {D : ℕ} (K : IntermediateField ℚ L) (hK : Module.finrank ℚ K ≤ D) {u : L} (hu : u ∈ K)
    (hwu : w u < 1) : w u ^ D ≤ w (p : L) := by
  have h2 : (minpoly ℚ u).natDegree ≤ Module.finrank ℚ K := by
    have h1 := minpoly.natDegree_le (A := ℚ) (⟨u, hu⟩ : K)
    convert h1 using 2
    exact (IntermediateField.minpoly_eq (⟨u, hu⟩ : K)).symm
  exact le_of_place_poly_lem w hp hwp (h2.trans hK) hwu

theorem aux_sym_6740 (w : FinitePlace L) (u : Fin 2 → L) : 0 ≤ placeDef_35 w u :=
  le_max_of_le_left (apply_nonneg w _)

theorem le_of_place_lem_8 (w : FinitePlace L) (u : Fin 2 → L) (k : Fin 2) : w (u k) ≤ placeDef_35 w u := by
  unfold placeDef_35
  fin_cases k
  · exact le_max_left _ _
  · exact le_max_right _ _

theorem le_of_place_lem_33 (w : FinitePlace L) (u u' : Fin 2 → L) : 0 ≤ aux_sym_78 w u u' :=
  div_nonneg (apply_nonneg w _) (mul_nonneg (aux_sym_6740 w u) (aux_sym_6740 w u'))

theorem le_of_place_lem_43 (w : FinitePlace L) (u u' : Fin 2 → L) :
    w (aux_sym_245 u u') ≤ placeDef_35 w u * placeDef_35 w u' := by
  unfold aux_sym_245
  refine (le_of_place_lem w _ _).trans (max_le ?_ ?_)
  · rw [map_mul]
    exact mul_le_mul (le_of_place_lem_8 w u 0) (le_of_place_lem_8 w u' 1) (apply_nonneg w _) (aux_sym_6740 w u)
  · rw [map_mul]
    exact mul_le_mul (le_of_place_lem_8 w u 1) (le_of_place_lem_8 w u' 0) (apply_nonneg w _) (aux_sym_6740 w u)

theorem le_of_place_lem_18 (w : FinitePlace L) (u u' : Fin 2 → L) : aux_sym_78 w u u' ≤ 1 :=
  div_le_one_of_le₀ (le_of_place_lem_43 w u u') (mul_nonneg (aux_sym_6740 w u) (aux_sym_6740 w u'))

theorem eq_of_place_lem_57 (w : FinitePlace L) (u u' : Fin 2 → L) : aux_sym_78 w u u' = aux_sym_78 w u' u := by
  unfold aux_sym_78
  rw [show aux_sym_245 u' u = -aux_sym_245 u u' by unfold aux_sym_245; ring, map_neg_eq_map, mul_comm (placeDef_35 w u')]

omit [NumberField L] in
theorem aux_eq_lem_5334 (u u' u'' : Fin 2 → L) (k : Fin 2) :
    aux_sym_245 u u'' * u' k = aux_sym_245 u u' * u'' k + aux_sym_245 u' u'' * u k := by
  unfold aux_sym_245
  fin_cases k <;> simp <;> ring

theorem le_of_place_lem_60 (w : FinitePlace L) (u u' u'' : Fin 2 → L) (hu' : u' ≠ 0) :
    aux_sym_78 w u u'' ≤ max (aux_sym_78 w u u') (aux_sym_78 w u' u'') := by
  obtain ⟨k, hk⟩ : ∃ k : Fin 2, w (u' k) = placeDef_35 w u' := by
    unfold placeDef_35
    rcases le_total (w (u' 0)) (w (u' 1)) with h | h
    · exact ⟨1, (max_eq_right h).symm⟩
    · exact ⟨0, (max_eq_left h).symm⟩
  have hN' : 0 < placeDef_35 w u' := by
    obtain ⟨i, hi⟩ := Function.ne_iff.mp hu'
    exact lt_of_lt_of_le (FinitePlace.pos_iff.mpr (by simpa using hi)) (le_of_place_lem_8 w u' i)
  rcases eq_or_lt_of_le (aux_sym_6740 w u) with h0 | hN
  · have hz : aux_sym_78 w u u'' = 0 := by unfold aux_sym_78; rw [← h0, zero_mul, div_zero]
    rw [hz]; exact le_max_of_le_left     (le_of_place_lem_33 w u u')
  rcases eq_or_lt_of_le (aux_sym_6740 w u'') with h0 | h_step_48616
  · have hz : aux_sym_78 w u u'' = 0 := by unfold aux_sym_78; rw [← h0, mul_zero, div_zero]
    rw [hz]; exact le_max_of_le_left     (le_of_place_lem_33 w u u')
  have aux_sym_8526 : w (aux_sym_245 u u'') * placeDef_35 w u' ≤
      max (w (aux_sym_245 u u') * placeDef_35 w u'') (w (aux_sym_245 u' u'') * placeDef_35 w u) := by
    rw [← hk, ← map_mul, aux_eq_lem_5334 u u' u'' k]
    refine (w.add_le _ _).trans (max_le_max ?_ ?_)
    · rw [map_mul]
      exact mul_le_mul_of_nonneg_left (le_of_place_lem_8 w u'' k) (apply_nonneg w _)
    · rw [map_mul]
      exact mul_le_mul_of_nonneg_left (le_of_place_lem_8 w u k) (apply_nonneg w _)
  unfold aux_sym_78
  rcases le_max_iff.mp aux_sym_8526 with h | h
  · refine le_max_of_le_left ?_
    rw [div_le_div_iff₀ (mul_pos hN h_step_48616) (mul_pos hN hN')]
    nlinarith
  · refine le_max_of_le_right ?_
    rw [div_le_div_iff₀ (mul_pos hN h_step_48616) (mul_pos hN' h_step_48616)]
    nlinarith

theorem le_of_place_lem_41 (D : ℕ) (w : FinitePlace L) (p : ℕ) (u u' : Fin 2 → L) :
    0 ≤ aux_sym_2567 D w p u u' :=
  Real.log_nonneg (le_max_left _ _)

theorem log_le_of_place_lem_14 (D : ℕ) (w : FinitePlace L) (p : ℕ) (u u' : Fin 2 → L) :
    aux_sym_2567 D w p u u' ≤ -Real.log (w (p : L)) := by
  unfold aux_sym_2567
  rcases eq_or_lt_of_le (apply_nonneg w (p : L)) with hz | hpos
  · rw [← hz, div_zero, max_eq_left zero_le_one, Real.log_one, Real.log_zero, neg_zero]
  rw [← Real.log_inv]
  apply Real.log_le_log (lt_of_lt_of_le one_pos (le_max_left _ _)) (max_le ?_ ?_)
  · exact (one_le_inv₀ hpos).mpr (aux_sym_10893 w p)
  · rw [div_eq_mul_inv]
    exact mul_le_of_le_one_left (inv_nonneg.mpr hpos.le)
      (pow_le_one₀ (le_of_place_lem_33 w u u') (le_of_place_lem_18 w u u'))

theorem le_of_place_lem_54 (D : ℕ) (w : FinitePlace L) (p : ℕ) (u u' u'' : Fin 2 → L) (hu' : u' ≠ 0) :
    aux_sym_2567 D w p u u'' ≤ aux_sym_2567 D w p u u' + aux_sym_2567 D w p u' u'' := by
  have hmono : ∀ x y : ℝ, 0 ≤ x → x ≤ y →
      Real.log (max 1 (x ^ D / w (p : L))) ≤ Real.log (max 1 (y ^ D / w (p : L))) :=
    fun x y hx hxy => Real.log_le_log (lt_of_lt_of_le one_pos (le_max_left _ _))
      (max_le_max le_rfl (div_le_div_of_nonneg_right (pow_le_pow_left₀ hx hxy D)
        (apply_nonneg w _)))
  have h := le_of_place_lem_60 w u u' u'' hu'
  have h1 := le_of_place_lem_41 D w p u u'
  have h2 := le_of_place_lem_41 D w p u' u''
  unfold aux_sym_2567 at h1 h2 ⊢
  rcases le_total (aux_sym_78 w u u') (aux_sym_78 w u' u'') with h3 | h3
  · rw [max_eq_right h3] at h
    have := hmono _ _ (le_of_place_lem_33 w u u'') h
    linarith
  · rw [max_eq_left h3] at h
    have := hmono _ _ (le_of_place_lem_33 w u u'') h
    linarith

theorem log_eq_of_place_lem_3 (D : ℕ) (w : FinitePlace L) (p : ℕ) (u u' : Fin 2 → L)
    (h : aux_sym_78 w u u' = 1) : aux_sym_2567 D w p u u' = -Real.log (w (p : L)) := by
  unfold aux_sym_2567
  rw [h, one_pow]
  rcases eq_or_lt_of_le (apply_nonneg w (p : L)) with hz | hpos
  · rw [← hz, div_zero, max_eq_left zero_le_one, Real.log_one, Real.log_zero, neg_zero]
  rw [max_eq_right (by rw [one_div]; exact (one_le_inv₀ hpos).mpr (aux_sym_10893 w p)),
    one_div, Real.log_inv]

theorem aux_eq_lem_15070 (w : FinitePlace L) (x x' : L) :
    aux_sym_78 w ![x, 1] ![x', 1] = w (x - x') / (max 1 (w x) * max 1 (w x')) := by
  unfold aux_sym_78 aux_sym_245 placeDef_35
  simp [max_comm]

theorem eq_of_place_lem_10 (w : FinitePlace L) {x x' : L} (hx : w x ≤ 1) (hx' : 1 < w x') :
    w (x - x') = w x' := by
  rw [sub_eq_add_neg, add_comm, eq_of_place_lem_2 w (x := -x') (y := x)
    (by rw [map_neg_eq_map]; linarith), map_neg_eq_map]

theorem eq_of_place_lem_15 (w : FinitePlace L) {x x' : L} (hx : w x ≤ 1) (hx' : 1 < w x') :
    aux_sym_78 w ![x, 1] ![x', 1] = 1 := by
  rw [aux_eq_lem_15070, max_eq_left hx, max_eq_right hx'.le, one_mul, eq_of_place_lem_10 w hx hx',
    div_self (by linarith)]

theorem iff_of_place_lem_24 (w : FinitePlace L) {x x' : L} (hx : w x ≤ 1) :
    aux_sym_78 w ![x, 1] ![x', 1] < 1 ↔ w (x - x') < 1 := by
  rcases le_or_gt (w x') 1 with h | h
  · rw [aux_eq_lem_15070, max_eq_left hx, max_eq_left h, mul_one, div_one]
  · rw [eq_of_place_lem_15 w hx h, eq_of_place_lem_10 w hx h]
    exact ⟨fun h' => absurd h' (lt_irrefl 1), fun h' => absurd h' (not_lt.mpr h.le)⟩

theorem eq_of_place_lem_19 (w : FinitePlace L) {x y γ γ' : L} (hγ : w γ = 1) (hγ' : w γ' = 1)
    (hd : w (γ - γ') = 1) :
    w (x + γ * y) = max (w x) (w y) ∨ w (x + γ' * y) = max (w x) (w y) := by
  by_contra h
  push Not at h
  obtain ⟨h1, h2⟩ := h
  have hb1 : w (x + γ * y) < max (w x) (w y) :=
    lt_of_le_of_ne ((w.add_le _ _).trans (le_of_eq (by rw [map_mul, hγ, one_mul]))) h1
  have hb2 : w (x + γ' * y) < max (w x) (w y) :=
    lt_of_le_of_ne ((w.add_le _ _).trans (le_of_eq (by rw [map_mul, hγ', one_mul]))) h2
  have hy : w y < max (w x) (w y) := by
    have h3 : w y = w ((x + γ * y) - (x + γ' * y)) := by
      rw [show (x + γ * y) - (x + γ' * y) = (γ - γ') * y by ring, map_mul, hd, one_mul]
    have h5 : w ((x + γ * y) - (x + γ' * y)) < max (w x) (w y) :=
      lt_of_le_of_lt (le_of_place_lem w _ _) (max_lt hb1 hb2)
    rwa [← h3] at h5
  have hyx : w y < w x := by
    rcases le_total (w x) (w y) with h | h
    · rw [max_eq_right h] at hy; exact absurd hy (lt_irrefl _)
    · rw [max_eq_left h] at hy; exact hy
  have h4 := eq_of_place_lem_2 w (x := x) (y := γ * y) (by rw [map_mul, hγ, one_mul]; exact hyx)
  rw [max_eq_left hyx.le] at h1
  exact h1 h4

end P

theorem aux_sym_918 (w : FinitePlace L) {p : ℕ} (hp : p.Prime) (hwp : w (p : L) < 1) (D : ℕ)
    (K : IntermediateField ℚ L) (hK : Module.finrank ℚ K ≤ D) :
    (∀ u ∈ K, w u < 1 → w u ^ D ≤ w (p : L)) ∧
      (∀ n : ℕ, 1 ≤ n → n < p → w (n : L) = 1) :=
  ⟨fun _ hu hwu => P.le_of_intermediate_field_place_lem w hp hwp K hK hu hwu,
    fun _ h1 hn => P.aux_eq_lem_152 w hp hwp h1 hn⟩

theorem aux_sym_3199 (w : FinitePlace L) {p : ℕ} (hp : p.Prime) (hwp : w (p : L) < 1) {ι : Type}
    (s : Finset ι) (hs : s.card + 1 < p) (a b : ι → L) :
    ∃ c : ℕ, 1 ≤ c ∧ c ≤ s.card + 1 ∧
      ∀ i ∈ s, w (a i + (c : L) * b i) = max (w (a i)) (w (b i)) := by
  classical
  set C := Finset.Icc 1 (s.card + 1) with hC
  set aux_sym_8494 : ι → Finset ℕ := fun i =>
    C.filter (fun c => w (a i + (c : L) * b i) ≠ max (w (a i)) (w (b i))) with h_step_21078
  have h_step_23993 : ∀ i, (aux_sym_8494 i).card ≤ 1 := by
    intro i
    refine Finset.card_le_one.mpr ?_
    intro c hc c' hc'
    simp only [h_step_21078, hC, Finset.mem_filter, Finset.mem_Icc] at hc hc'
    by_contra aux_sym_8036
    have key : ∀ c c' : ℕ, 1 ≤ c' → c' < c → c ≤ s.card + 1 →
        w (a i + (c : L) * b i) = max (w (a i)) (w (b i)) ∨
          w (a i + (c' : L) * b i) = max (w (a i)) (w (b i)) := by
      intro c c' h1 hlt hle
      refine P.eq_of_place_lem_19 w (P.aux_eq_lem_152 w hp hwp (by omega) (by omega))
        (P.aux_eq_lem_152 w hp hwp h1 (by omega)) ?_
      rw [← Nat.cast_sub hlt.le]
      exact P.aux_eq_lem_152 w hp hwp (by omega) (by omega)
    rcases lt_or_gt_of_ne aux_sym_8036 with h | h
    · rcases key c' c hc.1.1 h hc'.1.2 with h' | h'
      · exact hc'.2 h'
      · exact hc.2 h'
    · rcases key c c' hc'.1.1 h hc.1.2 with h' | h'
      · exact hc.2 h'
      · exact hc'.2 h'
  have hU : (s.biUnion aux_sym_8494).card < C.card := by
    have h1 : (s.biUnion aux_sym_8494).card ≤ s.card := by
      refine (Finset.card_biUnion_le).trans ?_
      simpa using Finset.sum_le_card_nsmul s (fun i => (aux_sym_8494 i).card) 1 (fun i _ => h_step_23993 i)
    have h2 : C.card = s.card + 1 := by simp [hC]
    omega
  obtain ⟨c, hc, hcU⟩ := Finset.exists_mem_notMem_of_card_lt_card hU
  rw [hC, Finset.mem_Icc] at hc
  refine ⟨c, hc.1, hc.2, fun i hi => ?_⟩
  by_contra aux_sym_8036
  exact hcU (Finset.mem_biUnion.mpr ⟨i, hi, by
    simp only [h_step_21078, hC, Finset.mem_filter, Finset.mem_Icc]; exact ⟨hc, aux_sym_8036⟩⟩)

theorem aux_sym_7320 (D : ℕ) (w : FinitePlace L) (p : ℕ) :
    (∀ u u' : Fin 2 → L, aux_sym_78 w u u' ≤ 1) ∧
    (∀ u u' : Fin 2 → L, aux_sym_78 w u u' = aux_sym_78 w u' u) ∧
    (∀ u u' u'' : Fin 2 → L, u' ≠ 0 → aux_sym_78 w u u'' ≤ max (aux_sym_78 w u u') (aux_sym_78 w u' u'')) ∧
    (∀ u u' u'' : Fin 2 → L, u' ≠ 0 → aux_sym_2567 D w p u u'' ≤ aux_sym_2567 D w p u u' + aux_sym_2567 D w p u' u'') ∧
    (∀ u u' : Fin 2 → L, aux_sym_78 w u u' = 1 → aux_sym_2567 D w p u u' = -Real.log (w (p : L))) ∧
    (∀ x x' : L, w x ≤ 1 → (aux_sym_78 w ![x, 1] ![x', 1] < 1 ↔ w (x - x') < 1)) :=
  ⟨P.le_of_place_lem_18 w, P.eq_of_place_lem_57 w, fun u u' u'' h => P.le_of_place_lem_60 w u u' u'' h,
    fun u u' u'' h => P.le_of_place_lem_54 D w p u u' u'' h, fun u u' h => P.log_eq_of_place_lem_3 D w p u u' h,
    fun _ _ hx => P.iff_of_place_lem_24 w hx⟩

end AuxNs604
