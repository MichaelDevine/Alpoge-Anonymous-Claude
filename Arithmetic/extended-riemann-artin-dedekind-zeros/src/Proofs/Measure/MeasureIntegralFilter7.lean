module
public import Proofs.Polynomial.PolyMatrixDet56
public import Mathlib.MeasureTheory.Integral.Bochner.Set
public import Mathlib.MeasureTheory.Measure.Lebesgue.Basic
public import Proofs.Measure.MeasurableMeasureIntegral89

@[expose] public section

open MeasureTheory
open scoped BigOperators

noncomputable section

namespace aux_sym_10207.Filter

def auxDef_3533 (t : ℝ) : ℝ := Int.fract t * (1 - Int.fract t) / 2

private lemma aux_eq_lem_4259 : auxDef_3533 = MeasurableMeasureNs45.aux_sym_2220 := rfl

private lemma aux_eq_lem_16265 : A 0 = 2 / 5 ∧ A 1 = 2 / 5 ∧ A 2 = 1 / 5 := by
  simp [A]

private lemma aux_le_lem_8343 (u : Fin 3) : 0 < A u ∧ A u ≤ 2 / 5 := by
  obtain ⟨h0, h1, h2⟩ := aux_eq_lem_16265
  fin_cases u <;> simp [h0, h1, h2] <;> norm_num

private lemma aux_sym_4299 (x : ℝ) (v : Fin 3) : ev x v = 1 + (∑ u, ⌊A u / x⌋ - ⌊A v / x⌋) := by
  unfold ev
  rw [← Finset.add_sum_erase Finset.univ (fun u => ⌊A u / x⌋) (Finset.mem_univ v)]
  ring

private lemma aux_eq_lem_617 (x : ℝ) :
    ev x 0 = 1 + ⌊(2 / 5 : ℝ) / x⌋ + ⌊(1 / 5 : ℝ) / x⌋ ∧
      ev x 1 = 1 + ⌊(2 / 5 : ℝ) / x⌋ + ⌊(1 / 5 : ℝ) / x⌋ ∧
      ev x 2 = 1 + ⌊(2 / 5 : ℝ) / x⌋ + ⌊(2 / 5 : ℝ) / x⌋ := by
  obtain ⟨h0, h1, h2⟩ := aux_eq_lem_16265
  refine ⟨?_, ?_, ?_⟩ <;> rw [aux_sym_4299, Fin.sum_univ_three, h0, h1, h2] <;> simp <;> ring

theorem sum_eq_lem_868 (x : ℝ) : ∑ v, ev x v = 2 * ∑ v, ⌊A v / x⌋ + 3 := by
  simp only [aux_sym_4299, Fin.sum_univ_three]
  ring

theorem sum_lem_205 (x : ℝ) : Odd (∑ v, ev x v) := by
  rw [sum_eq_lem_868]
  exact ⟨∑ v, ⌊A v / x⌋ + 1, by ring⟩

theorem sum_lt_lem_6 {x : ℝ} (hx : 0 < x) {v v' : Fin 3} (h : v ≠ v') :
    ∑ u, ⌊A u / x⌋ + 1 < ev x v + ev x v' := by
  have hnn : ∀ u, 0 ≤ ⌊A u / x⌋ := fun u =>
    Int.floor_nonneg.mpr (div_nonneg (aux_le_lem_8343 u).1.le hx.le)
  have h_step_16059 : ⌊A v / x⌋ + ⌊A v' / x⌋ ≤ ∑ u, ⌊A u / x⌋ := by
    rw [← Finset.sum_pair (f := fun u => ⌊A u / x⌋) h]
    exact Finset.sum_le_sum_of_subset_of_nonneg (Finset.subset_univ _) (fun u _ _ => hnn u)
  rw [aux_sym_4299, aux_sym_4299]
  linarith

theorem aux_le_lem_5895 (x : ℝ) : 0 ≤ aux_sym_235 x := by
  unfold aux_sym_235
  exact div_nonneg (le_max_left _ _) (by norm_num)

theorem aux_le_lem_384 {x : ℝ} (hx : 0 ≤ x) : aux_sym_235 x ≤ x / 2 := by
  unfold aux_sym_235
  have hs : 0 ≤ ∑ v, |aux_decl_274 v - (ev x v : ℝ) * x| := Finset.sum_nonneg (fun _ _ => abs_nonneg _)
  have : max 0 (x - ∑ v, |aux_decl_274 v - (ev x v : ℝ) * x|) ≤ x := max_le hx (by linarith)
  linarith

private lemma aux_eq_zero_lem_8 {x : ℝ} (hx : 2 / 5 < x) (u : Fin 3) : ⌊A u / x⌋ = 0 := by
  obtain ⟨h0, h1⟩ := aux_le_lem_8343 u
  exact Int.floor_eq_zero_iff.mpr
    ⟨div_nonneg h0.le (by linarith), (div_lt_one (by linarith)).mpr (by linarith)⟩

theorem aux_eq_lem_15930 {x : ℝ} (hx : 2 / 5 < x) (v : Fin 3) : ev x v = 1 := by
  rw [aux_sym_4299]
  simp [aux_eq_zero_lem_8 hx]

private lemma aux_eq_lem_6277 {x : ℝ} (hx : 2 / 5 < x) :
    aux_sym_235 x = max 0 (x - (2 * |3 / 5 - x| + |4 / 5 - x|)) / 2 := by
  obtain ⟨h0, h1, h2⟩ := aux_eq_lem_16265
  unfold aux_sym_235
  simp only [Fin.sum_univ_three, aux_eq_lem_15930 hx, aux_decl_274, h0, h1, h2]
  norm_num
  ring_nf

theorem aux_eq_zero_lem_909 {x : ℝ} (hx : 1 ≤ x) : aux_sym_235 x = 0 := by
  rw [aux_eq_lem_6277 (by linarith), abs_of_nonpos (by linarith), abs_of_nonpos (by linarith),
    max_eq_left (by linarith)]
  simp

theorem aux_eq_zero_lem_905 {x : ℝ} (h₁ : 2 / 5 < x) (h₂ : x ≤ 1 / 2) : aux_sym_235 x = 0 := by
  rw [aux_eq_lem_6277 h₁, abs_of_nonneg (by linarith), abs_of_nonneg (by linarith),
    max_eq_left (by linarith)]
  simp

theorem aux_lt_lem_265 {x : ℝ} (hx : 2 / 5 < x) (h : 0 < aux_sym_235 x) : 1 / 2 < x ∧ x < 1 := by
  constructor
  · by_contra h'
    rw [aux_eq_zero_lem_905 hx (not_lt.mp h')] at h
    exact lt_irrefl _ h
  · by_contra h'
    rw [aux_eq_zero_lem_909 (not_lt.mp h')] at h
    exact lt_irrefl _ h

private lemma aux_eq_lem_8978 (y : ℝ) : ⌊y⌋ = ⌊2 * y⌋ / 2 := by
  have h1 := Int.floor_le (2 * y)
  have h2 := Int.lt_floor_add_one (2 * y)
  have aux_sym_1323 : 2 * (⌊2 * y⌋ / 2) ≤ ⌊2 * y⌋ := by omega
  have aux_sym_1492 : ⌊2 * y⌋ ≤ 2 * (⌊2 * y⌋ / 2) + 1 := by omega
  have r1 : ((2 * (⌊2 * y⌋ / 2) : ℤ) : ℝ) ≤ ⌊2 * y⌋ := by exact_mod_cast aux_sym_1323
  have r2 : ((⌊2 * y⌋ : ℤ) : ℝ) ≤ ((2 * (⌊2 * y⌋ / 2) + 1 : ℤ) : ℝ) := by exact_mod_cast aux_sym_1492
  push_cast at r1 r2
  rw [Int.floor_eq_iff]
  constructor <;> linarith

theorem aux_le_lem_2437 {ε : ℝ} (hε : 0 < ε) :
    ((fun x => ev x) '' Set.Ioc ε 1).Finite ∧
      ((((fun x => ev x) '' Set.Ioc ε 1).ncard : ℕ) : ℝ) ≤ 10 / ε := by
  set M : ℤ := ⌊(2 / 5 : ℝ) / ε⌋ with hM
  set g : ℤ → Fin 3 → ℤ := fun a => ![1 + a + a / 2, 1 + a + a / 2, 1 + a + a] with hg
  have hsub : (fun x => ev x) '' Set.Ioc ε 1 ⊆ (((Finset.Icc 0 M).image g : Finset _) : Set _) := by
    rintro _ ⟨x, hx, rfl⟩
    have hx0 : 0 < x := hε.trans hx.1
    rw [Finset.coe_image]
    refine ⟨⌊(2 / 5 : ℝ) / x⌋, Finset.mem_coe.mpr (Finset.mem_Icc.mpr ⟨?_, ?_⟩), ?_⟩
    · exact Int.floor_nonneg.mpr (by positivity)
    · exact Int.floor_mono (div_le_div_of_nonneg_left (by norm_num) hε hx.1.le)
    · obtain ⟨e0, e1, e2⟩ := aux_eq_lem_617 x
      have hb : ⌊(1 / 5 : ℝ) / x⌋ = ⌊(2 / 5 : ℝ) / x⌋ / 2 := by
        rw [aux_eq_lem_8978 ((1 / 5 : ℝ) / x), show 2 * ((1 / 5 : ℝ) / x) = (2 / 5) / x by ring]
      rw [hb] at e0 e1
      funext v
      fin_cases v <;> simp [hg, e0, e1, e2]
  have hfin := ((Finset.Icc 0 M).image g).finite_toSet
  refine ⟨hfin.subset hsub, ?_⟩
  rcases lt_or_ge ε 1 with h1 | h1
  · have hc := ((Set.ncard_le_ncard hsub hfin).trans (le_of_eq (Set.ncard_coe_finset _))).trans
      Finset.card_image_le
    rw [Int.card_Icc, sub_zero] at hc
    have aux_sym_7333 : 0 ≤ M := Int.floor_nonneg.mpr (by positivity)
    have h_step_35219 : (M : ℝ) ≤ (2 / 5) / ε := Int.floor_le _
    have hcast : (((M + 1).toNat : ℕ) : ℝ) = M + 1 := by
      have := Int.toNat_of_nonneg (show 0 ≤ M + 1 by omega)
      exact_mod_cast this
    have hc' : ((((fun x => ev x) '' Set.Ioc ε 1).ncard : ℕ) : ℝ) ≤ (((M + 1).toNat : ℕ) : ℝ) := by
      exact_mod_cast hc
    rw [hcast] at hc'
    have h_step_42554 : (2 / 5) / ε + 1 ≤ 10 / ε := by
      rw [div_add_one hε.ne', div_le_div_iff_of_pos_right hε]
      linarith
    linarith
  · rw [Set.Ioc_eq_empty (not_lt.mpr h1), Set.image_empty, Set.ncard_empty]
    simp only [Nat.cast_zero]
    positivity

theorem aux_eq_lem_2741 {x : ℝ} (hx : 0 < x) :
    aux_sym_235 x = x * (2 * auxDef_3533 (2 * (1 / (5 * x))) + auxDef_3533 (1 / (5 * x)) + auxDef_3533 (5 * (1 / (5 * x))) -
      2 * auxDef_3533 (3 * (1 / (5 * x))) - auxDef_3533 (4 * (1 / (5 * x)))) := by
  set y := 1 / (5 * x) with hy
  have ha : (2 / 5 : ℝ) / x = 2 * y := by rw [hy]; field_simp
  have hb : (1 / 5 : ℝ) / x = y := by rw [hy]; field_simp
  have key : ∀ c m : ℝ, |c - m * x| = x * |c * (5 * y) - m| := by
    intro c m
    rw [show c - m * x = x * (c * (5 * y) - m) by rw [hy]; field_simp, abs_mul,
      abs_of_pos hx]
  have fac : ∀ p q r : ℝ,
      max 0 (x - (x * p + x * q + x * r)) / 2 = x * (max 0 (1 - p - q - r) / 2) := by
    intro p q r
    have h := mul_max_of_nonneg (0 : ℝ) (1 - p - q - r) hx.le
    rw [mul_zero] at h
    rw [show x - (x * p + x * q + x * r) = x * (1 - p - q - r) by ring, ← h]
    ring
  obtain ⟨e0, e1, e2⟩ := aux_eq_lem_617 x
  obtain ⟨h0, h1, h2⟩ := aux_eq_lem_16265
  rw [aux_eq_lem_4259, ← MeasurableMeasureNs45.aux_lem_26438 y]
  unfold aux_sym_235
  simp only [Fin.sum_univ_three, e0, e1, e2, aux_decl_274, h0, h1, h2, ha, hb, key, fac]
  congr 3
  push_cast
  ring_nf

private def auxDef_6892 (x : ℝ) : ℝ :=
  2 * auxDef_3533 (2 * (1 / (5 * x))) + auxDef_3533 (1 / (5 * x)) + auxDef_3533 (5 * (1 / (5 * x))) -
    2 * auxDef_3533 (3 * (1 / (5 * x))) - auxDef_3533 (4 * (1 / (5 * x)))

private lemma aux_eq_zero_lem_618 : auxDef_3533 0 = 0 := by
  simp [auxDef_3533]

private lemma aux_eq_lem_788 {x : ℝ} (hx : 0 ≤ x) : aux_sym_235 x / x = auxDef_6892 x := by
  rcases hx.eq_or_lt with h | h
  · subst h
    simp [auxDef_6892, aux_eq_zero_lem_618]
  · rw [aux_eq_lem_2741 h, auxDef_6892]
    field_simp

private lemma aux_eq_lem_14961 : auxDef_6892 = fun x => 2 * MeasurableMeasureNs45.aux_sym_2220 (2 / 5 / x) + MeasurableMeasureNs45.aux_sym_2220 (1 / 5 / x) +
    MeasurableMeasureNs45.aux_sym_2220 (1 / x) - 2 * MeasurableMeasureNs45.aux_sym_2220 (3 / 5 / x) - MeasurableMeasureNs45.aux_sym_2220 (4 / 5 / x) := by
  funext x
  unfold auxDef_6892
  rw [aux_eq_lem_4259, show 2 * (1 / (5 * x)) = 2 / 5 / x by ring, show 5 * (1 / (5 * x)) = 1 / x by ring,
    show 3 * (1 / (5 * x)) = 3 / 5 / x by ring, show 4 * (1 / (5 * x)) = 4 / 5 / x by ring,
    show 1 / (5 * x) = 1 / 5 / x by ring]

private lemma measure_lem_17 (a b : ℝ) : IntervalIntegrable auxDef_6892 volume a b := by
  rw [aux_eq_lem_14961]
  exact (((((MeasurableMeasureNs45.measure_lem_2 _ a b).const_mul 2).add (MeasurableMeasureNs45.measure_lem_2 _ a b)).add (MeasurableMeasureNs45.measure_lem_2 _ a b)).sub
    ((MeasurableMeasureNs45.measure_lem_2 _ a b).const_mul 2)).sub (MeasurableMeasureNs45.measure_lem_2 _ a b)

private lemma integral_eq_lem_68 : ∫ x in (0 : ℝ)..1, auxDef_6892 x = aux_sym_9676 := by
  rw [aux_eq_lem_14961]
  simp only
  rw [intervalIntegral.integral_sub, intervalIntegral.integral_sub, intervalIntegral.integral_add,
    intervalIntegral.integral_add, intervalIntegral.integral_const_mul,
    intervalIntegral.integral_const_mul]
  · rw [MeasurableMeasureNs45.integral_log_lem (by norm_num : (0 : ℝ) < 2 / 5) (by norm_num),
      MeasurableMeasureNs45.integral_log_lem (by norm_num : (0 : ℝ) < 1 / 5) (by norm_num),
      MeasurableMeasureNs45.integral_log_lem (by norm_num : (0 : ℝ) < 1) le_rfl,
      MeasurableMeasureNs45.integral_log_lem (by norm_num : (0 : ℝ) < 3 / 5) (by norm_num),
      MeasurableMeasureNs45.integral_log_lem (by norm_num : (0 : ℝ) < 4 / 5) (by norm_num)]
    obtain ⟨h0, h1, h2⟩ := aux_eq_lem_16265
    simp only [aux_sym_9676, aux_decl_274, Fin.sum_univ_three, h0, h1, h2, Real.log_one]
    norm_num
    ring
  all_goals first
    | exact MeasurableMeasureNs45.measure_lem_2 _ _ _
    | exact (MeasurableMeasureNs45.measure_lem_2 _ _ _).const_mul 2
    | exact (((MeasurableMeasureNs45.measure_lem_2 _ _ _).const_mul 2).add (MeasurableMeasureNs45.measure_lem_2 _ _ _)).add (MeasurableMeasureNs45.measure_lem_2 _ _ _)
    | exact ((((MeasurableMeasureNs45.measure_lem_2 _ _ _).const_mul 2).add (MeasurableMeasureNs45.measure_lem_2 _ _ _)).add (MeasurableMeasureNs45.measure_lem_2 _ _ _)).sub
        ((MeasurableMeasureNs45.measure_lem_2 _ _ _).const_mul 2)
    | exact ((MeasurableMeasureNs45.measure_lem_2 _ _ _).const_mul 2).add (MeasurableMeasureNs45.measure_lem_2 _ _ _)

theorem integral_le_lem_46 {ε : ℝ} (hε : 0 < ε) : aux_sym_9676 - ε ≤ ∫ x in Set.Ioc ε 1, aux_sym_235 x / x := by
  have aux_sym_3145 : (0 : ℝ) ≤ 1 := zero_le_one
  have hfe : Set.EqOn (fun x => aux_sym_235 x / x) auxDef_6892 (Set.uIcc 0 1) := fun x hx => by
    rw [Set.uIcc_of_le aux_sym_3145] at hx
    exact aux_eq_lem_788 hx.1
  have hI : ∫ x in (0 : ℝ)..1, aux_sym_235 x / x = aux_sym_9676 := by
    rw [intervalIntegral.integral_congr hfe, integral_eq_lem_68]
  have hint : IntervalIntegrable (fun x => aux_sym_235 x / x) volume 0 1 := by
    rw [intervalIntegrable_iff_integrableOn_Ioc_of_le aux_sym_3145]
    exact ((intervalIntegrable_iff_integrableOn_Ioc_of_le aux_sym_3145).mp (measure_lem_17 0 1)).congr_fun
      (fun x hx => (aux_eq_lem_788 hx.1.le).symm) measurableSet_Ioc
  have aux_sym_7917 : ∀ x : ℝ, 0 ≤ x → aux_sym_235 x / x ≤ 1 / 2 := fun x hx => by
    rcases hx.eq_or_lt with h | h
    · subst h
      simp
    · rw [div_le_iff₀ h]
      linarith [aux_le_lem_384 h.le]
  have hnn : ∀ x : ℝ, 0 ≤ x → 0 ≤ aux_sym_235 x / x := fun x hx => div_nonneg (aux_le_lem_5895 x) hx
  rcases lt_or_ge ε 1 with h1 | h1
  · rw [← intervalIntegral.integral_of_le h1.le]
    have h_step_32829 : ε ∈ Set.uIcc (0 : ℝ) 1 := by
      rw [Set.uIcc_of_le aux_sym_3145]
      exact ⟨hε.le, h1.le⟩
    have aux_sym_8999 := hint.mono_set (Set.uIcc_subset_uIcc Set.left_mem_uIcc h_step_32829)
    have hi1 := hint.mono_set (Set.uIcc_subset_uIcc h_step_32829 Set.right_mem_uIcc)
    have aux_sym_1264 := intervalIntegral.integral_add_adjacent_intervals aux_sym_8999 hi1
    have htail : ∫ x in (0 : ℝ)..ε, aux_sym_235 x / x ≤ ε / 2 := by
      have := intervalIntegral.integral_mono_on hε.le aux_sym_8999 intervalIntegrable_const
        (fun x hx => aux_sym_7917 x hx.1)
      simp only [intervalIntegral.integral_const, smul_eq_mul] at this
      linarith
    linarith
  · have hz : 0 ≤ ∫ x in Set.Ioc ε 1, aux_sym_235 x / x :=
      setIntegral_nonneg measurableSet_Ioc (fun x hx => hnn x (by linarith [hx.1]))
    have hg : aux_sym_9676 ≤ 1 / 2 := by
      have := intervalIntegral.integral_mono_on aux_sym_3145 hint intervalIntegrable_const
        (fun x hx => aux_sym_7917 x hx.1)
      simp only [intervalIntegral.integral_const, smul_eq_mul] at this
      linarith
    linarith

end aux_sym_10207.Filter
