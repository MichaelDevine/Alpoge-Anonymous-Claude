module

public import Proofs.Measure.MeasureZmodLog4
public import Proofs.Measure.MeasureZmodDistLe46
public import Proofs.Measure.MeasureDistSqrt2
public import Proofs.ZMod.ZmodNnrealFinsetEqZero

@[expose] public section

open MeasureTheory
open scoped NNReal BigOperators

noncomputable section

namespace aux_sym_10207.aux_sym_7357.MeasurableMeasureNs120

open aux_sym_9833 aux_sym_4249 aux_sym_4249.aux_sym_1256 aux_sym_10020

variable {w : aux_sym_9833.AuxNs1686}

section Box

theorem eq_of_nnreal_list_lem_5 (c : ℝ≥0) (l : List w.A.M.F) :
    c • l.foldr (· ⊞₂ ·) 0 = (l.map (c • ·)).foldr (· ⊞₂ ·) 0 := by
  induction l with
  | nil => simp
  | cons x l ih => simp only [List.foldr_cons, List.map_cons, aux_sym_7451, ih]

theorem aux_sym_670 {σ : Type} (s : Finset σ) (u : σ → w.A.M.F) (c : ℝ≥0) :
    c • aux_sym_4518 s u = aux_sym_4518 s fun α => c • u α := by
  unfold aux_sym_4518
  rw [eq_of_nnreal_list_lem_5, List.map_map]
  rfl

theorem dist_le_lem_190 {σ : Type} (l : List σ) (u v : σ → w.A.M.F) {d : ℝ}
    (hd : ∀ i, dist (u i) (v i) ≤ d) :
    dist ((l.map u).foldr (· ⊞₂ ·) 0) ((l.map v).foldr (· ⊞₂ ·) 0) ≤ l.length * d := by
  induction l with
  | nil => simp
  | cons x l ih =>
    simp only [List.map_cons, List.foldr_cons, List.length_cons]
    push_cast
    linarith [dist_lem_19 (u x) ((l.map u).foldr (· ⊞₂ ·) 0) (v x) ((l.map v).foldr (· ⊞₂ ·) 0), hd x]

theorem dist_le_lem_145 {σ : Type} (s : Finset σ) (u v : σ → w.A.M.F) {d : ℝ}
    (hd : ∀ i, dist (u i) (v i) ≤ d) : dist (aux_sym_4518 s u) (aux_sym_4518 s v) ≤ s.card * d := by
  unfold aux_sym_4518
  rw [← Finset.length_toList]
  exact dist_le_lem_190 _ u v hd

end Box

section DistNnrealNs4

theorem eq_of_nnreal_lem_107 (n : ℕ) (c : ℝ≥0) (a b : ℕ → ℝ → ℝ≥0) :
    integralNnrealFinsetDef n (c • a) b = c * integralNnrealFinsetDef n a b := by
  unfold integralNnrealFinsetDef
  rw [Finset.mul_sum]
  refine Finset.sum_congr rfl fun m _ => ?_
  rw [← integral_const_mul]
  congr 1
  funext μ
  simp only [Pi.smul_apply, smul_eq_mul, NNReal.coe_mul]
  ring

theorem eq_of_nnreal_lem_241 (n : ℕ) (a b : ℕ → ℝ → ℝ≥0) : integralNnrealFinsetDef n a b = integralNnrealFinsetDef n b a := by
  unfold integralNnrealFinsetDef
  refine Finset.sum_congr rfl fun m _ => ?_
  congr 1
  funext μ
  ring

theorem eq_of_nnreal_lem_511 (n : ℕ) (c : ℝ≥0) (a b : ℕ → ℝ → ℝ≥0) :
    integralNnrealFinsetDef n a (c • b) = c * integralNnrealFinsetDef n a b := by
  rw [eq_of_nnreal_lem_241, eq_of_nnreal_lem_107, eq_of_nnreal_lem_241]

theorem integrable_of_measurable_nnreal_lem_6 {a b : ℕ → ℝ → ℝ≥0} {lo : ℝ} (ha : ∀ m, Measurable (a m))
    (hb : ∀ m, Measurable (b m)) (aux_sym_4153 : ∀ m μ, a m μ ≤ 1) (hb1 : ∀ m μ, b m μ ≤ 1)
    (hs : ∀ m μ, a m μ ≠ 0 → 1 < μ ∧ μ < lo) (m : ℕ) :
    IntegrableOn (fun μ => (a m μ : ℝ) * b m μ / μ) (Set.Ioi 0) := by
  have hf : Measurable fun μ : ℝ => (a m μ : ℝ) * b m μ / μ :=
    (((ha m).coe_nnreal_real).mul (hb m).coe_nnreal_real).div measurable_id
  have h1 : IntegrableOn (fun μ => (a m μ : ℝ) * b m μ / μ) (Set.Ioo 1 lo) := by
    refine Measure.integrableOn_of_bounded (M := 1) measure_Ioo_lt_top.ne hf.aestronglyMeasurable ?_
    refine (ae_restrict_iff' measurableSet_Ioo).2 (Filter.Eventually.of_forall fun μ hμ => ?_)
    have hμ1 : (1 : ℝ) < μ := hμ.1
    have h0 : 0 ≤ (a m μ : ℝ) * b m μ := mul_nonneg (NNReal.coe_nonneg _) (NNReal.coe_nonneg _)
    rw [Real.norm_eq_abs, abs_of_nonneg (div_nonneg h0 (by linarith)), div_le_one (by linarith)]
    have h2 : (a m μ : ℝ) * b m μ ≤ 1 * 1 :=
      mul_le_mul (by exact_mod_cast aux_sym_4153 m μ) (by exact_mod_cast hb1 m μ) (NNReal.coe_nonneg _) zero_le_one
    linarith
  refine h1.of_forall_sdiff_eq_zero measurableSet_Ioi fun μ hμ => ?_
  have h0 : a m μ = 0 := by
    by_contra h
    exact hμ.2 (hs m μ h)
  simp [h0]

theorem eq_of_integrable_nnreal_lem_3 (n : ℕ) (a a' b : ℕ → ℝ → ℝ≥0)
    (ha : ∀ m, IntegrableOn (fun μ => (a m μ : ℝ) * b m μ / μ) (Set.Ioi 0))
    (ha' : ∀ m, IntegrableOn (fun μ => (a' m μ : ℝ) * b m μ / μ) (Set.Ioi 0)) :
    integralNnrealFinsetDef n (a + a') b = integralNnrealFinsetDef n a b + integralNnrealFinsetDef n a' b := by
  unfold integralNnrealFinsetDef
  rw [← Finset.sum_add_distrib]
  refine Finset.sum_congr rfl fun m _ => ?_
  rw [← integral_add (ha m) (ha' m)]
  congr 1
  funext μ
  simp only [Pi.add_apply, NNReal.coe_add]
  ring

end DistNnrealNs4

section AuxNs1114

variable {sc : AuxStruct286}

theorem dist_le_of_zmod_nnreal_lem_11 {q : ℕ} [NeZero q] {a : ℕ → ℝ → ℝ≥0} (c : ℝ≥0) (J : w.AuxNs3805 sc q a)
    (J' : w.AuxNs3805 sc q (c • a)) {X : aux_sym_1797 → ZMod q} (hX : AuxNs2909 X) :
    dist (c • J.Y X) (J'.Y X) ≤ (1 + c) * (10 * √(sc.e * sc.T)) := by
  have h1 := abs_le.1 (AuxNs1686.AuxNs3805.le_of_nnreal_lem_24 w J hX)
  have h2 := abs_le.1 (AuxNs1686.AuxNs3805.le_of_nnreal_lem_24 w J' hX)
  have h3 := abs_le.1 (AuxNs1686.AuxNs3805.aux_le_lem_3977 w J J' hX)
  rw [eq_of_nnreal_lem_107, eq_of_nnreal_lem_511] at h2
  rw [eq_of_nnreal_lem_511] at h3
  have he : 0 < sc.e := sc.aux_sym_1729
  have hT : (100 : ℝ) ≤ sc.T := sc.aux_sym_5686
  have hc : (0 : ℝ) ≤ c := c.2
  have hs : (√(sc.e * sc.T)) ^ 2 = sc.e * sc.T := Real.sq_sqrt (by positivity)
  have hR : 0 ≤ (1 + (c : ℝ)) * (10 * √(sc.e * sc.T)) := by positivity
  refine (pow_le_pow_iff_left₀ dist_nonneg hR two_ne_zero).1 ?_
  rw [dist_lem, aux_eq_lem_14871, aux_sym_1725, mul_pow, mul_pow, mul_pow, hs]
  set G := integralNnrealFinsetDef sc.n a a
  set n1 := aux_sym_2804 (J.Y X) ^ 2
  set aux_sym_6544 := aux_sym_2804 (J'.Y X) ^ 2
  set i := aux_sym_6129 (J.Y X) (J'.Y X)
  have aux_sym_5336 : (c : ℝ) ^ 2 * n1 ≤ (c : ℝ) ^ 2 * (G + 100 * sc.e * sc.T) :=
    mul_le_mul_of_nonneg_left (by linarith [h1.2]) (sq_nonneg _)
  have aux_sym_3657 : (c : ℝ) * ((c : ℝ) * G - 100 * sc.e * sc.T) ≤ (c : ℝ) * i :=
    mul_le_mul_of_nonneg_left (by linarith [h3.1]) hc
  nlinarith [aux_sym_5336, aux_sym_3657, h2.2]

theorem eq_of_integrable_nnreal_lem_2 (n : ℕ) (a b b' : ℕ → ℝ → ℝ≥0)
    (hb : ∀ m, IntegrableOn (fun μ => (b m μ : ℝ) * a m μ / μ) (Set.Ioi 0))
    (hb' : ∀ m, IntegrableOn (fun μ => (b' m μ : ℝ) * a m μ / μ) (Set.Ioi 0)) :
    integralNnrealFinsetDef n a (b + b') = integralNnrealFinsetDef n a b + integralNnrealFinsetDef n a b' := by
  rw [eq_of_nnreal_lem_241, eq_of_integrable_nnreal_lem_3 n b b' a hb hb', eq_of_nnreal_lem_241 n b a, eq_of_nnreal_lem_241 n b' a]

theorem dist_le_of_zmod_nnreal_lem_26 {q : ℕ} [NeZero q] {a b : ℕ → ℝ → ℝ≥0} (aux_sym_2264 : w.AuxNs3805 sc q a) (aux_sym_10635 : w.AuxNs3805 sc q b)
    (J : w.AuxNs3805 sc q (a + b)) {X : aux_sym_1797 → ZMod q} (hX : AuxNs2909 X) :
    dist (aux_sym_2264.Y X ⊞₂ aux_sym_10635.Y X) (J.Y X) ≤ 30 * √(sc.e * sc.T) := by
  have ia := fun (c : ℕ → ℝ → ℝ≥0) (hc : ∀ m, Measurable (c m)) (hc1 : ∀ m μ, c m μ ≤ 1) =>
    integrable_of_measurable_nnreal_lem_6 (a := a) (b := c) aux_sym_2264.aux_sym_3831.1 hc aux_sym_2264.le_one hc1 aux_sym_2264.supp
  have ib := fun (c : ℕ → ℝ → ℝ≥0) (hc : ∀ m, Measurable (c m)) (hc1 : ∀ m μ, c m μ ≤ 1) =>
    integrable_of_measurable_nnreal_lem_6 (a := b) (b := c) aux_sym_10635.aux_sym_3831.1 hc aux_sym_10635.le_one hc1 aux_sym_10635.supp
  have aux_sym_6563 : integralNnrealFinsetDef sc.n (a + b) (a + b) =
      integralNnrealFinsetDef sc.n a a + integralNnrealFinsetDef sc.n a b + (integralNnrealFinsetDef sc.n b a + integralNnrealFinsetDef sc.n b b) := by
    rw [eq_of_integrable_nnreal_lem_3 _ _ _ _ (ia _ J.aux_sym_3831.1 J.le_one) (ib _ J.aux_sym_3831.1 J.le_one),
      eq_of_integrable_nnreal_lem_2 _ _ _ _ (ia _ aux_sym_2264.aux_sym_3831.1 aux_sym_2264.le_one) (ib _ aux_sym_2264.aux_sym_3831.1 aux_sym_2264.le_one),
      eq_of_integrable_nnreal_lem_2 _ _ _ _ (ia _ aux_sym_10635.aux_sym_3831.1 aux_sym_10635.le_one) (ib _ aux_sym_10635.aux_sym_3831.1 aux_sym_10635.le_one)]
  have h_step_28466 : integralNnrealFinsetDef sc.n (a + b) a = integralNnrealFinsetDef sc.n a a + integralNnrealFinsetDef sc.n b a :=
    eq_of_integrable_nnreal_lem_3 _ _ _ _ (ia _ aux_sym_2264.aux_sym_3831.1 aux_sym_2264.le_one) (ib _ aux_sym_2264.aux_sym_3831.1 aux_sym_2264.le_one)
  have h_step_40264 : integralNnrealFinsetDef sc.n (a + b) b = integralNnrealFinsetDef sc.n a b + integralNnrealFinsetDef sc.n b b :=
    eq_of_integrable_nnreal_lem_3 _ _ _ _ (ia _ aux_sym_10635.aux_sym_3831.1 aux_sym_10635.le_one) (ib _ aux_sym_10635.aux_sym_3831.1 aux_sym_10635.le_one)
  have aux_sym_6483 := eq_of_nnreal_lem_241 sc.n a b
  have n1 := abs_le.1 (AuxNs1686.AuxNs3805.le_of_nnreal_lem_24 w aux_sym_2264 hX)
  have aux_sym_6544 := abs_le.1 (AuxNs1686.AuxNs3805.le_of_nnreal_lem_24 w aux_sym_10635 hX)
  have aux_sym_1186 := abs_le.1 (AuxNs1686.AuxNs3805.le_of_nnreal_lem_24 w J hX)
  have aux_sym_8488 := abs_le.1 (AuxNs1686.AuxNs3805.aux_le_lem_3977 w aux_sym_2264 aux_sym_10635 hX)
  have h_step_32118 := abs_le.1 (AuxNs1686.AuxNs3805.aux_le_lem_3977 w J aux_sym_2264 hX)
  have h_step_50587 := abs_le.1 (AuxNs1686.AuxNs3805.aux_le_lem_3977 w J aux_sym_10635 hX)
  have aux_sym_903 := aux_lem_27896 (J.Y X) (aux_sym_2264.Y X) (aux_sym_10635.Y X)
  have he : 0 < sc.e := sc.aux_sym_1729
  have hT : (100 : ℝ) ≤ sc.T := sc.aux_sym_5686
  have hs : (√(sc.e * sc.T)) ^ 2 = sc.e * sc.T := Real.sq_sqrt (by positivity)
  have hR : 0 ≤ 30 * √(sc.e * sc.T) := by positivity
  refine (pow_le_pow_iff_left₀ dist_nonneg hR two_ne_zero).1 ?_
  rw [dist_lem, aux_eq_lem_15214, aux_sym_876 (aux_sym_2264.Y X ⊞₂ aux_sym_10635.Y X), mul_pow, hs]
  linarith [n1.2, aux_sym_6544.2, aux_sym_1186.2, aux_sym_8488.2, h_step_32118.1, h_step_50587.1]

theorem aux_le_lem_1971 (hT : auxDef_12108 sc) {n : ℝ} (aux_sym_1930 : 0 ≤ n) (hn : n ≤ sc.T ^ (1 / 1000 : ℝ)) :
    60 * n * √(sc.e * sc.T) ≤ aux_decl_302 sc 1 * √n := by
  have aux_sym_9572 : (100 : ℝ) ≤ sc.T := sc.aux_sym_5686
  have h_step_41466 : 0 < sc.T := by linarith
  have he : 0 < sc.e := sc.aux_sym_1729
  have h_step_29166 : n ≤ sc.T := by
    refine hn.trans ?_
    calc sc.T ^ (1 / 1000 : ℝ) ≤ sc.T ^ (1 : ℝ) :=
          Real.rpow_le_rpow_of_exponent_le (by linarith) (by norm_num)
      _ = sc.T := Real.rpow_one _
  have h_step_50953 : sc.e * sc.T ^ 20 ≤ 1 := by
    have h := hT.2.2
    rw [Real.rpow_neg h_step_41466.le, show (20 : ℝ) = ((20 : ℕ) : ℝ) by norm_num, Real.rpow_natCast] at h
    have hp : 0 < sc.T ^ 20 := by positivity
    calc sc.e * sc.T ^ 20 ≤ (sc.T ^ 20)⁻¹ * sc.T ^ 20 := mul_le_mul_of_nonneg_right h hp.le
      _ = 1 := inv_mul_cancel₀ hp.ne'
  have aux_sym_8951 : sc.T ^ 5 ≤ sc.T ^ 20 := pow_le_pow_right₀ (by linarith) (by norm_num)
  have h_step_18935 : sc.e * sc.T ^ 5 ≤ 1 := (mul_le_mul_of_nonneg_left aux_sym_8951 he.le).trans h_step_50953
  have h_step_2030 : (60 * √n * √(sc.e * sc.T)) ^ 2 ≤ (32 / sc.T) ^ 2 := by
    rw [mul_pow, mul_pow, Real.sq_sqrt aux_sym_1930, Real.sq_sqrt (by positivity), div_pow]
    rw [le_div_iff₀ (by positivity)]
    have h1 : n * (sc.e * sc.T) * sc.T ^ 2 ≤ sc.e * sc.T ^ 4 := by
      have : n * (sc.e * sc.T) * sc.T ^ 2 = n * (sc.e * sc.T ^ 3) := by ring
      rw [this, show sc.e * sc.T ^ 4 = sc.T * (sc.e * sc.T ^ 3) by ring]
      exact mul_le_mul_of_nonneg_right h_step_29166 (by positivity)
    have h2 : sc.e * sc.T ^ 4 * 100 ≤ 1 := by
      have : sc.e * sc.T ^ 4 * 100 ≤ sc.e * sc.T ^ 4 * sc.T := mul_le_mul_of_nonneg_left aux_sym_9572 (by positivity)
      have e' : sc.e * sc.T ^ 4 * sc.T = sc.e * sc.T ^ 5 := by ring
      linarith
    nlinarith [h1, h2]
  have hle : 60 * √n * √(sc.e * sc.T) ≤ 32 / sc.T :=
    (pow_le_pow_iff_left₀ (by positivity) (by positivity) two_ne_zero).1 h_step_2030
  have h_step_1806 := MeasureZmodNs55.aux_le_lem_7064 hT
  have hsn : 0 ≤ √n := Real.sqrt_nonneg n
  calc 60 * n * √(sc.e * sc.T) = √n * (60 * √n * √(sc.e * sc.T)) := by
        linear_combination (-60 * √(sc.e * sc.T)) * Real.mul_self_sqrt aux_sym_1930
    _ ≤ √n * aux_decl_302 sc 1 := mul_le_mul_of_nonneg_left (hle.trans h_step_1806) hsn
    _ = aux_decl_302 sc 1 * √n := mul_comm _ _

end AuxNs1114

end aux_sym_10207.aux_sym_7357.MeasurableMeasureNs120
