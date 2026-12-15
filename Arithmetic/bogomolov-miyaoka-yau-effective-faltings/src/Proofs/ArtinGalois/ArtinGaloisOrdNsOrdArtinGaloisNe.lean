import Proofs.MatrixLinear.CoreArithmeticNs48OneArtinGaloisLt
import Proofs.MatrixLinear.CoreArithmeticNs3662ArtinGaloisEq

noncomputable section

namespace Arithmetic2.Parshin.CoreArithmeticNs48.ArtinGaloisOrdNs

open CoreArithmeticNs3662 Polynomial IntermediateField

variable {k K : Type} [Field k] [Field K] [Algebra k K]

section Ord

variable [MatrixLinearNs232 k K]

theorem artin_galois_ne_zero_lem_848 (hL : LinearRecurrenceNs64) (Q : Place k K) {f : K} {a : k} (ha : a ≠ 0)
    (h : Q.suppSumProdDef 1 (f - algebraMap k K a)) : f ≠ 0 ∧ Q.nat_deg_exists_lem f = 0 := by
  have core_arithmetic_eq_zero_lem_46 : Q.suppSumProdDef 0 f := by
    have h2 : f = (f - algebraMap k K a) + algebraMap k K a := by ring
    rw [h2]
    exact hL.artinGaloisDef_482 k K Q 0 _ _ (Q.sum_mem_lem_1812 (by norm_num) h) (Q.artin_galois_eq_lem_1500 hL.val_fld_270 a)
  have coeff_ne_zero_of_val_lem : f ≠ 0 := by
    intro hf
    rw [hf, zero_sub] at h
    have h3 := Q.matrix_linear_eq_lem_9004 hL.val_eq_lem_308 h
    rw [neg_neg] at h3
    exact ha (Q.abs_eq_zero_lem_240 hL.val_fld_270 h3)
  refine ⟨coeff_ne_zero_of_val_lem, ?_⟩
  have h0 : 0 ≤ Q.nat_deg_exists_lem f := (Q.matrix_linear_iff_lem_570 coeff_ne_zero_of_val_lem).mp core_arithmetic_eq_zero_lem_46
  by_contra h1
  have h_eq_hyp_8490 : Q.suppSumProdDef 1 f := (Q.matrix_linear_iff_lem_570 coeff_ne_zero_of_val_lem).mpr (by omega)
  have h3 := Q.matrix_linear_eq_lem_4472 hL.val_eq_lem_308 hL.artinGaloisDef_482 h_eq_hyp_8490 h
  rw [sub_sub_cancel] at h3
  exact ha (Q.abs_eq_zero_lem_240 hL.val_fld_270 h3)

theorem mvpoly_poly_abs_eq_lem_64 (hL : LinearRecurrenceNs64) (Q : Place k K) {x : K} (hx : Q.suppSumProdDef 0 x) (p : k[X]) :
    Q.suppSumProdDef 0 (aeval x p) := by
  induction p using Polynomial.induction_on with
  | C a => simpa [aeval_C] using Q.artin_galois_eq_lem_1500 hL.val_fld_270 a
  | add p q hp hq => rw [map_add]; exact hL.artinGaloisDef_482 k K Q 0 _ _ hp hq
  | monomial n a ih =>
    rw [pow_succ, ← mul_assoc, map_mul, aeval_X]
    simpa using Q.matrix_linear_le_lem_176 hL.val_eq_lem_308 ih hx

theorem mvpoly_poly_prop_lem_372 (hL : LinearRecurrenceNs64) (Q : Place k K) {x : K} {c : k} (hx : Q.suppSumProdDef 0 x)
    (ht : Q.suppSumProdDef 1 (x - algebraMap k K c)) (q : k[X]) :
    Q.suppSumProdDef 1 (aeval x q - algebraMap k K (q.eval c)) := by
  obtain ⟨s, hs⟩ := X_sub_C_dvd_sub_C_eval (p := q) (a := c)
  have h2 : aeval x q - algebraMap k K (q.eval c) = (x - algebraMap k K c) * aeval x s := by
    have h3 := congrArg (aeval x) hs
    simpa [map_sub, aeval_C, aeval_X, map_mul] using h3
  rw [h2]
  simpa using Q.matrix_linear_le_lem_176 hL.val_eq_lem_308 ht (mvpoly_poly_abs_eq_lem_64 hL Q hx s)

end Ord

def IsValExistsPred52 (x : K) (c : k) (r : K) : Prop :=
  ∃ p q : k[X], q.eval c ≠ 0 ∧ r = aeval x p / aeval x q

section MatrixLinearNs2330

variable {x : K} {c : k}

theorem artin_galois_ne_zero_lem_804 (p : k[X]) : IsValExistsPred52 x c (aeval x p) :=
  ⟨p, 1, by simp, by simp⟩

theorem artin_galois_eq_lem_2672 (hU : ∀ q : k[X], q.eval c ≠ 0 → aeval x q ≠ 0) {r s : K} (hr : IsValExistsPred52 x c r) (hs : IsValExistsPred52 x c s) : IsValExistsPred52 x c (r + s) := by
  obtain ⟨p, q, hq, rfl⟩ := hr
  obtain ⟨p', q', hq', rfl⟩ := hs
  refine ⟨p * q' + p' * q, q * q', by simp [eval_mul, hq, hq'], ?_⟩
  rw [div_add_div _ _ (hU q hq) (hU q' hq')]
  simp only [map_add, map_mul]
  ring

theorem artin_galois_eq_lem_9836 {r s : K} (hr : IsValExistsPred52 x c r) (hs : IsValExistsPred52 x c s) : IsValExistsPred52 x c (r * s) := by
  obtain ⟨p, q, hq, rfl⟩ := hr
  obtain ⟨p', q', hq', rfl⟩ := hs
  refine ⟨p * p', q * q', by simp [eval_mul, hq, hq'], ?_⟩
  rw [div_mul_div_comm]
  simp [map_mul]

theorem sum_mem_lem_472 (hU : ∀ q : k[X], q.eval c ≠ 0 → aeval x q ≠ 0) {ι : Type} (s : Finset ι) (f : ι → K) (h : ∀ i ∈ s, IsValExistsPred52 x c (f i)) :
    IsValExistsPred52 x c (∑ i ∈ s, f i) := by
  classical
  induction s using Finset.induction_on with
  | empty => simpa using artin_galois_ne_zero_lem_804 (x := x) (c := c) 0
  | insert j s hj ih =>
    rw [Finset.sum_insert hj]
    exact artin_galois_eq_lem_2672 hU (h j (Finset.mem_insert_self j s))
      (ih fun i hi => h i (Finset.mem_insert_of_mem hi))

theorem artin_galois_prop_lem_798 (hU : ∀ q : k[X], q.eval c ≠ 0 → aeval x q ≠ 0) (D : Derivation k K K) (hD : D x = 1) {r : K} (hr : IsValExistsPred52 x c r) :
    IsValExistsPred52 x c (D r) := by
  obtain ⟨p, q, hq, rfl⟩ := hr
  refine ⟨q * derivative p - p * derivative q, q ^ 2, by simp [eval_pow, hq], ?_⟩
  have h0 := hU q hq
  rw [Derivation.leibniz_div, D.map_aeval, D.map_aeval, hD]
  simp only [smul_eq_mul, mul_one, map_sub, map_mul, map_pow]
  field_simp

theorem mvpolyPolyDef_6 (x : K) (c : k) {q : k[X]} (hq : q ≠ 0) :
    ∃ (m : ℕ) (q₁ : k[X]), q₁.eval c ≠ 0 ∧ aeval x q = (x - algebraMap k K c) ^ m * aeval x q₁ := by
  obtain ⟨q₁, h, hn⟩ := exists_eq_pow_rootMultiplicity_mul_and_not_dvd q hq c
  refine ⟨q.rootMultiplicity c, q₁, fun h0 => hn (dvd_iff_isRoot.mpr h0), ?_⟩
  conv_lhs => rw [h]
  simp [map_mul, map_pow, map_sub, aeval_X, aeval_C]

theorem schemes_curves_exists_of_mvpoly_poly_lem_16 (hU : ∀ q : k[X], q.eval c ≠ 0 → aeval x q ≠ 0)
    (matrix_linear_exists_lem_1318 : x - algebraMap k K c ≠ 0) {r : K} (hr : r ∈ k⟮x⟯) :
    ∃ m : ℕ, IsValExistsPred52 x c ((x - algebraMap k K c) ^ m * r) := by
  obtain ⟨p, q, rfl⟩ := (mem_adjoin_simple_iff k r).mp hr
  by_cases hq : aeval x q = 0
  · exact ⟨0, by simpa [hq] using artin_galois_ne_zero_lem_804 (x := x) (c := c) 0⟩
  have polynomial_rings_eq_lem_1442 : q ≠ 0 := by rintro rfl; simp at hq
  obtain ⟨m, q₁, hq₁, he⟩ := mvpolyPolyDef_6 x c polynomial_rings_eq_lem_1442
  refine ⟨m, p, q₁, hq₁, ?_⟩
  rw [he]
  have h1 := hU q₁ hq₁
  field_simp

end MatrixLinearNs2330

section h_step_hyp_61244

variable [MatrixLinearNs232 k K] {x : K} {c : k}

theorem artin_galois_ne_zero_lem_102 (hL : LinearRecurrenceNs64) (Q : Place k K) (hx : Q.suppSumProdDef 0 x)
    (ht : Q.suppSumProdDef 1 (x - algebraMap k K c)) {q : k[X]} (hq : q.eval c ≠ 0) :
    aeval x q ≠ 0 ∧ Q.nat_deg_exists_lem (aeval x q) = 0 :=
  artin_galois_ne_zero_lem_848 hL Q hq (mvpoly_poly_prop_lem_372 hL Q hx ht q)

theorem artin_galois_prop_lem_2598 (hL : LinearRecurrenceNs64) (Q : Place k K) (hx : Q.suppSumProdDef 0 x)
    (ht : Q.suppSumProdDef 1 (x - algebraMap k K c)) {r : K} (hr : IsValExistsPred52 x c r) : Q.suppSumProdDef 0 r := by
  obtain ⟨p, q, hq, rfl⟩ := hr
  obtain ⟨h0, h_step_hyp_30152⟩ := artin_galois_ne_zero_lem_102 hL Q hx ht hq
  rw [div_eq_mul_inv]
  have hi : Q.suppSumProdDef 0 (aeval x q)⁻¹ := Or.inr (by rw [Q.artin_galois_eq_lem_9850 hL.val_eq_lem_308 h0, h_step_hyp_30152]; simp)
  simpa using Q.matrix_linear_le_lem_176 hL.val_eq_lem_308 (mvpoly_poly_abs_eq_lem_64 hL Q hx p) hi

theorem artin_galois_prop_lem_1090 (hL : LinearRecurrenceNs64) (Q : Place k K) (hx : Q.suppSumProdDef 0 x)
    (ht : Q.suppSumProdDef 1 (x - algebraMap k K c)) (matrix_linear_exists_lem_1318 : x - algebraMap k K c ≠ 0) {r : K}
    (hr : r ∈ k⟮x⟯) (hr0 : Q.suppSumProdDef 0 r) : IsValExistsPred52 x c r := by
  have he : 1 ≤ Q.nat_deg_exists_lem (x - algebraMap k K c) := (Q.matrix_linear_iff_lem_570 matrix_linear_exists_lem_1318).mp ht
  obtain ⟨p, q, rfl⟩ := (mem_adjoin_simple_iff k r).mp hr
  by_cases hq : aeval x q = 0
  · simpa [hq] using artin_galois_ne_zero_lem_804 (x := x) (c := c) 0
  by_cases hp : aeval x p = 0
  · simpa [hp] using artin_galois_ne_zero_lem_804 (x := x) (c := c) 0
  have polynomial_rings_eq_lem_1442 : q ≠ 0 := by rintro rfl; simp at hq
  have hp0 : p ≠ 0 := by rintro rfl; simp at hp
  obtain ⟨m, q₁, hq₁, h_step_hyp_14030⟩ := mvpolyPolyDef_6 x c polynomial_rings_eq_lem_1442
  obtain ⟨m', p₁, hp₁, hpe⟩ := mvpolyPolyDef_6 x c hp0
  obtain ⟨h_ne_zero_hyp_1600, h_ne_hyp_4⟩ := artin_galois_ne_zero_lem_102 hL Q hx ht hq₁
  obtain ⟨h_coeff_hyp_42, hp₁o⟩ := artin_galois_ne_zero_lem_102 hL Q hx ht hp₁
  by_cases hmm : m ≤ m'
  · refine ⟨(X - C c) ^ (m' - m) * p₁, q₁, hq₁, ?_⟩
    rw [h_step_hyp_14030, hpe, map_mul, map_pow, map_sub, aeval_X, aeval_C]
    have deriv_coeff_nat_deg_le_lem_6 : (x - algebraMap k K c) ^ m' =
        (x - algebraMap k K c) ^ m * (x - algebraMap k K c) ^ (m' - m) := by
      rw [← pow_add]; congr 1; omega
    rw [deriv_coeff_nat_deg_le_lem_6]
    field_simp
  · exfalso
    have coeff_ne_zero_of_val_lem : aeval x p / aeval x q ≠ 0 := div_ne_zero hp hq
    have h1 := (Q.matrix_linear_iff_lem_570 coeff_ne_zero_of_val_lem).mp hr0
    rw [Q.sum_prod_ne_zero_lem_10 hL.val_eq_lem_308 hp hq, hpe, h_step_hyp_14030, hL.val_eq_lem_308 k K Q _ _ (pow_ne_zero _ matrix_linear_exists_lem_1318) h_coeff_hyp_42,
      hL.val_eq_lem_308 k K Q _ _ (pow_ne_zero _ matrix_linear_exists_lem_1318) h_ne_zero_hyp_1600, Q.artin_galois_eq_lem_18 hL.val_eq_lem_308 matrix_linear_exists_lem_1318,
      Q.artin_galois_eq_lem_18 hL.val_eq_lem_308 matrix_linear_exists_lem_1318, hp₁o, h_ne_hyp_4] at h1
    have h2 : (m' : ℤ) + 1 ≤ m := by omega
    nlinarith

end h_step_hyp_61244

theorem polynomial_rings_ne_zero_lem_440 [MatrixLinearNs232 k K] (hL : LinearRecurrenceNs64) (X : Frame k K) (Q : Place k K) {h : K}
    (hh : h ≠ 0) {m : ℕ} (hm : Q.nat_deg_exists_lem h = m + 1) : X.D h ≠ 0 ∧ Q.nat_deg_exists_lem (X.D h) = m - X.K Q := by
  have : CharZero k := MatrixLinearNs232.val_fld_5046 (F := K)
  set z := Q.polynomial_rings_exists_lem_18 with h_step_hyp_5108
  have hz : Q.nat_deg_exists_lem z = 1 := Q.matrix_linear_exists_lem_1188 hL.val_fld_3306
  have h_step_hyp_21172 : z ≠ 0 := Q.matrix_linear_ne_zero_lem_230 hL.val_fld_3306
  have hnc : ∀ c : k, z ≠ algebraMap k K c := by
    intro c hc
    by_cases h0 : c = 0
    · rw [hc, h0, map_zero, Q.artin_galois_eq_zero_lem_4] at hz; exact absurd hz (by norm_num)
    · rw [hc, hL.val_fld_270 k K Q c h0] at hz; exact absurd hz (by norm_num)
  obtain ⟨CombinatoricsGraphNs140, hDz⟩ := hL.val_fld_2444 k K z hnc
  have prop_fld_2140 := hL.val_fld_2134 k K CombinatoricsGraphNs140 X.D z hDz
  obtain ⟨h_step_hyp_36230, h_val_ne_zero_hyp_18⟩ := X.matrix_linear_ne_zero_lem_864 hL.val_fld_270 hL.val_fld_2444 hL.val_fld_2134 hL.val_fld_2682 Q hz
  have h_witt_le_hyp : ∀ f ∈ Q.R, CombinatoricsGraphNs140 f ∈ Q.R := by
    have hE := hL.val_fld_568 k K Q z (CombinatoricsGraphNs140.restrictScalars ℤ) 0 hz (by intro c; simp)
    have h1 : (CombinatoricsGraphNs140.restrictScalars ℤ) z ∈ Q.R := by
      rw [Derivation.restrictScalars_apply, hDz]; exact Q.R.one_mem
    intro f hf
    exact hE.1.mpr h1 f hf
  set w := h / z ^ (m + 1) with h_step_hyp_24272
  have h_norm_lt_hyp_2 : z ^ (m + 1) ≠ 0 := pow_ne_zero _ h_step_hyp_21172
  have hw0 : w ≠ 0 := div_ne_zero hh h_norm_lt_hyp_2
  have hwo : Q.nat_deg_exists_lem w = 0 := by
    rw [h_step_hyp_24272, Q.sum_prod_ne_zero_lem_10 hL.val_eq_lem_308 hh h_norm_lt_hyp_2, Q.artin_galois_eq_lem_18 hL.val_eq_lem_308 h_step_hyp_21172, hm, hz]; push_cast; ring
  have h_step_hyp_28538 : w ∈ Q.R := (hL.val_fld_892 k K Q w).mpr (Or.inr hwo.ge)
  have h_le_hyp_2874 : Q.suppSumProdDef 0 (CombinatoricsGraphNs140 w) := (hL.val_fld_892 k K Q _).mp (h_witt_le_hyp w h_step_hyp_28538)
  have h_weighted_homog_hyp_4 : h = z ^ (m + 1) * w := by rw [h_step_hyp_24272]; field_simp
  set v := Q.val w with h_step_hyp_52626
  have hv1 : Q.suppSumProdDef 1 (w - algebraMap k K v) := Q.matrix_linear_prop_lem_254 hL.val_fld_4816 (Or.inr hwo.ge)
  have abs_sum_le_lem_246 : v ≠ 0 := by
    intro core_arithmetic_eq_lem_15176
    rw [core_arithmetic_eq_lem_15176, map_zero, sub_zero] at hv1
    have h2 := (Q.matrix_linear_iff_lem_570 hw0).mp hv1
    omega
  set u := ((m + 1 : ℕ) : K) * w + z * CombinatoricsGraphNs140 w with h_step_hyp_42056
  have h_step_hyp_45296 : CombinatoricsGraphNs140 h = z ^ m * u := by
    rw [h_weighted_homog_hyp_4, Derivation.leibniz, Derivation.leibniz_pow, hDz, h_step_hyp_42056]
    simp only [smul_eq_mul, nsmul_eq_mul, Nat.add_sub_cancel, mul_one]
    push_cast
    ring
  have hu : Q.suppSumProdDef 1 (u - algebraMap k K (((m + 1 : ℕ) : k) * v)) := by
    have h2 : u - algebraMap k K (((m + 1 : ℕ) : k) * v) =
        algebraMap k K ((m + 1 : ℕ) : k) * (w - algebraMap k K v) + z * CombinatoricsGraphNs140 w := by
      rw [h_step_hyp_42056, map_mul, map_natCast]; ring
    rw [h2]
    refine hL.artinGaloisDef_482 k K Q 1 _ _ ?_ ?_
    · simpa using Q.matrix_linear_le_lem_176 hL.val_eq_lem_308 (Q.artin_galois_eq_lem_1500 hL.val_fld_270 ((m + 1 : ℕ) : k)) hv1
    · simpa using Q.matrix_linear_le_lem_176 hL.val_eq_lem_308 (Or.inr hz.ge : Q.suppSumProdDef 1 z) h_le_hyp_2874
  obtain ⟨hu0, huo⟩ := artin_galois_ne_zero_lem_848 hL Q
    (mul_ne_zero (Nat.cast_ne_zero.mpr (Nat.succ_ne_zero m)) abs_sum_le_lem_246) hu
  have h_step_hyp_25070 : X.D h = X.D z * (z ^ m * u) := by
    have h3 := congrArg (fun D' : Derivation k K K => D' h) prop_fld_2140
    simp only [Derivation.smul_apply, smul_eq_mul] at h3
    rw [h3, h_step_hyp_45296]
  have h_norm_sum_le_hyp_2 : z ^ m ≠ 0 := pow_ne_zero _ h_step_hyp_21172
  refine ⟨?_, ?_⟩
  · rw [h_step_hyp_25070]; exact mul_ne_zero h_step_hyp_36230 (mul_ne_zero h_norm_sum_le_hyp_2 hu0)
  · rw [h_step_hyp_25070, hL.val_eq_lem_308 k K Q _ _ h_step_hyp_36230 (mul_ne_zero h_norm_sum_le_hyp_2 hu0), hL.val_eq_lem_308 k K Q _ _ h_norm_sum_le_hyp_2 hu0,
      Q.artin_galois_eq_lem_18 hL.val_eq_lem_308 h_step_hyp_21172, hz, huo, h_val_ne_zero_hyp_18]
    ring

end Arithmetic2.Parshin.CoreArithmeticNs48.ArtinGaloisOrdNs

namespace Arithmetic2.Parshin.CoreArithmeticNs48

open CoreArithmeticNs3662 Polynomial IntermediateField ArtinGaloisOrdNs

theorem artin_galois_eq_lem_390 : IsMatrixLinearEqPred894 := by
  intro hL h_coeff_ne_zero_hyp_14 k K _ _ _ _ X Q n e a hx h_mem_hyp_2074 hreg
  obtain ⟨hnc, -, hK⟩ := h_coeff_ne_zero_hyp_14 k K X Q
  set c := Q.val X.x with hc
  set t := X.x - algebraMap k K c with h_step_hyp_45322
  have core_arithmetic_eq_lem_1284 : Q.suppSumProdDef 1 t := Q.matrix_linear_prop_lem_254 hL.val_fld_4816 hx
  have matrix_linear_exists_lem_1318 : t ≠ 0 := sub_ne_zero.mpr (hnc c)
  have he1 : 1 ≤ Q.nat_deg_exists_lem t := (Q.matrix_linear_iff_lem_570 matrix_linear_exists_lem_1318).mp core_arithmetic_eq_lem_1284
  have h_step_hyp_35326 : X.K Q = Q.nat_deg_exists_lem t - 1 := by
    have h1 : (1 : k) • X.x + algebraMap k K (-c) = t := by
      rw [one_smul, map_neg, ← sub_eq_add_neg]
    have h2 := hK 1 (-c) one_ne_zero (by rw [h1]; omega)
    rwa [h1] at h2
  obtain ⟨E, hE⟩ : ∃ E : ℕ, Q.nat_deg_exists_lem t = E := ⟨(Q.nat_deg_exists_lem t).toNat, by omega⟩
  suffices val_fld_2826 : E = 1 by rw [h_step_hyp_35326, hE, val_fld_2826]; norm_num
  by_contra val_fld_2826
  have hU : ∀ q : k[X], q.eval c ≠ 0 → aeval X.x q ≠ 0 := fun q hq =>
    (artin_galois_ne_zero_lem_102 hL Q hx core_arithmetic_eq_lem_1284 hq).1
  let M : K → Prop := fun h => ∃ r : Fin n → K, (∀ j, IsValExistsPred52 X.x c (r j)) ∧ h = ∑ j, r j * e j
  have h_lt_hyp_276 : ∀ h, M h → Q.suppSumProdDef 0 h := by
    rintro h ⟨r, hr, rfl⟩
    refine Q.sum_mem_lem_1008 hL.artinGaloisDef_482 _ 0 _ fun j _ => ?_
    simpa using Q.matrix_linear_le_lem_176 hL.val_eq_lem_308 (artin_galois_prop_lem_2598 hL Q hx core_arithmetic_eq_lem_1284 (hr j)) (hreg j).1
  have ha : ∀ j l, IsValExistsPred52 X.x c (a j l : K) := fun j l =>
    artin_galois_prop_lem_1090 hL Q hx core_arithmetic_eq_lem_1284 matrix_linear_exists_lem_1318 (a j l).2 ((hreg j).2.2 l)
  have h_step_hyp_43588 : ∀ h, M h → M (X.D h) := by
    rintro h ⟨r, hr, rfl⟩
    refine ⟨fun l => X.D (r l) + ∑ j, r j * (a j l : K), fun l => artin_galois_eq_lem_2672 hU
      (artin_galois_prop_lem_798 hU X.D X.hD (hr l)) (sum_mem_lem_472 hU _ _ fun j _ => artin_galois_eq_lem_9836 (hr j) (ha j l)), ?_⟩
    rw [map_sum]
    simp only [Derivation.leibniz, smul_eq_mul, (hreg _).2.1, IntermediateField.smul_def,
      Finset.mul_sum, add_mul, Finset.sum_add_distrib, Finset.sum_mul]
    rw [add_comm, Finset.sum_comm (f := fun x i => r i * (a i x : K) * e x)]
    congr 1
    · exact Finset.sum_congr rfl fun j _ => mul_comm _ _
    · exact Finset.sum_congr rfl fun j _ => Finset.sum_congr rfl fun l _ => by ring
  have hz := Q.matrix_linear_exists_lem_1188 hL.val_fld_3306
  have h_step_hyp_21172 := Q.matrix_linear_ne_zero_lem_230 hL.val_fld_3306
  obtain ⟨b, hb⟩ := (Submodule.mem_span_range_iff_exists_fun _).mp
    (h_mem_hyp_2074 ▸ Submodule.mem_top (x := Q.polynomial_rings_exists_lem_18))
  choose m hm using fun j => schemes_curves_exists_of_mvpoly_poly_lem_16 hU matrix_linear_exists_lem_1318 (b j).2
  let N := ∑ j, m j
  have hmN : ∀ j, m j ≤ N := fun j =>
    Finset.single_le_sum (fun _ _ => Nat.zero_le _) (Finset.mem_univ j)
  have prop_fld_1538 : M (t ^ N * Q.polynomial_rings_exists_lem_18) := by
    refine ⟨fun j => t ^ N * (b j : K), fun j => ?_, ?_⟩
    · have h1 : t ^ N * (b j : K) = t ^ (N - m j) * (t ^ m j * b j) := by
        rw [← mul_assoc, ← pow_add, Nat.sub_add_cancel (hmN j)]
      show IsValExistsPred52 X.x c (t ^ N * (b j : K))
      rw [h1]
      refine artin_galois_eq_lem_9836 ?_ (hm j)
      have h2 := artin_galois_ne_zero_lem_804 (x := X.x) (c := c) ((Polynomial.X - C c) ^ (N - m j))
      rwa [map_pow, map_sub, aeval_X, aeval_C] at h2
    · rw [← hb, Finset.mul_sum]
      simp only [IntermediateField.smul_def, smul_eq_mul, mul_assoc]
  have hdesc : ∀ j : ℕ, ∀ h, M h → h ≠ 0 → Q.nat_deg_exists_lem h = 1 + j * E → False := by
    intro j
    induction j with
    | zero =>
      intro h hM hh ho
      obtain ⟨hD0, h_step_hyp_48892⟩ := polynomial_rings_ne_zero_lem_440 hL X Q hh (m := 0) (by rw [ho]; simp)
      have h1 := (Q.matrix_linear_iff_lem_570 hD0).mp (h_lt_hyp_276 _ (h_step_hyp_43588 h hM))
      rw [h_step_hyp_48892, h_step_hyp_35326, hE] at h1
      push_cast at h1
      omega
    | succ j ih =>
      intro h hM hh ho
      obtain ⟨hD0, h_step_hyp_48892⟩ := polynomial_rings_ne_zero_lem_440 hL X Q hh (m := (j + 1) * E) (by rw [ho]; push_cast; ring)
      exact ih _ (h_step_hyp_43588 h hM) hD0 (by rw [h_step_hyp_48892, h_step_hyp_35326, hE]; push_cast; ring)
  have infPlaceFinPlaceDiscrDef : t ^ N * Q.polynomial_rings_exists_lem_18 ≠ 0 := mul_ne_zero (pow_ne_zero _ matrix_linear_exists_lem_1318) h_step_hyp_21172
  exact hdesc N _ prop_fld_1538 infPlaceFinPlaceDiscrDef (by
    rw [hL.val_eq_lem_308 k K Q _ _ (pow_ne_zero _ matrix_linear_exists_lem_1318) h_step_hyp_21172, Q.artin_galois_eq_lem_18 hL.val_eq_lem_308 matrix_linear_exists_lem_1318, hE, hz]; ring)

end Arithmetic2.Parshin.CoreArithmeticNs48
