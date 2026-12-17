import Proofs.NumberField.NumberFieldMatrixFinrank3

open MeasureTheory
open scoped BigOperators
noncomputable section
namespace aux_sym_5167.aux_sym_10058.AuxNs4887.aux_sym_388
open aux_sym_4249 aux_sym_10020

namespace AuxNs2781

private theorem integral_indicator_eq_lem_5 {c c' : ℝ} (hc : 0 ≤ c) (hc' : 0 ≤ c') :
    ∫ t, (Set.Ioc 0 c).indicator (1 : ℝ → ℝ) t * (Set.Ioc 0 c').indicator 1 t = min c c' := by
  have h : (fun t => (Set.Ioc 0 c).indicator (1 : ℝ → ℝ) t * (Set.Ioc 0 c').indicator 1 t) =
      (Set.Ioc 0 c ∩ Set.Ioc 0 c').indicator 1 := by
    rw [Set.inter_indicator_one]; rfl
  rw [h, integral_indicator_one (measurableSet_Ioc.inter measurableSet_Ioc), Set.Ioc_inter_Ioc, measureReal_def,
    Real.volume_Ioc, max_self, sub_zero, ENNReal.toReal_ofReal (le_min hc hc')]

private theorem integrable_indicator_lem_7 (c c' : ℝ) :
    Integrable fun t => (Set.Ioc 0 c).indicator (1 : ℝ → ℝ) t * (Set.Ioc 0 c').indicator 1 t := by
  have h : (fun t => (Set.Ioc 0 c).indicator (1 : ℝ → ℝ) t * (Set.Ioc 0 c').indicator 1 t) =
      (Set.Ioc 0 c ∩ Set.Ioc 0 c').indicator 1 := by
    rw [Set.inter_indicator_one]; rfl
  rw [h, integrable_indicator_iff (measurableSet_Ioc.inter measurableSet_Ioc)]
  exact integrableOn_const (by rw [Set.Ioc_inter_Ioc, Real.volume_Ioc]; exact ENNReal.ofReal_ne_top)

private theorem sum_le_of_finset_lem_10 {α : Type*} (s : Finset α) (u c : α → ℝ) (hc : ∀ k, 0 ≤ c k) :
    0 ≤ ∑ k ∈ s, ∑ l ∈ s, u k * u l * min (c k) (c l) := by
  let f : α → ℝ → ℝ := fun k => (Set.Ioc 0 (c k)).indicator 1
  calc (0 : ℝ) ≤ ∫ t, (∑ k ∈ s, u k * f k t) * (∑ l ∈ s, u l * f l t) :=
        integral_nonneg fun t => mul_self_nonneg _
    _ = ∑ k ∈ s, ∑ l ∈ s, u k * u l * min (c k) (c l) := by
      simp_rw [Finset.sum_mul_sum]
      rw [integral_finsetSum _ fun k _ => integrable_finsetSum _ fun l _ =>
        ((integrable_indicator_lem_7 (c k) (c l)).const_mul (u k * u l)).congr (Filter.Eventually.of_forall fun t => by
          simp only [f]; ring)]
      refine Finset.sum_congr rfl fun k _ => ?_
      rw [integral_finsetSum _ fun l _ =>
        ((integrable_indicator_lem_7 (c k) (c l)).const_mul (u k * u l)).congr (Filter.Eventually.of_forall fun t => by
          simp only [f]; ring)]
      refine Finset.sum_congr rfl fun l _ => ?_
      rw [← integral_indicator_eq_lem_5 (hc k) (hc l), ← integral_const_mul]
      congr 1; ext t; simp only [f]; ring

private theorem option_lem_14 (a b : ℕ → ℝ) (n m : ℕ) (ha : ∀ j, a j ≤ 1) (hb : ∀ i, b i ≤ 1) (t : ℝ) :
    let u : Option (ℕ ⊕ ℕ) → ℝ := fun k => k.elim (-(∑ j ∈ Finset.range n, a j + t * ∑ i ∈ Finset.range m, b i))
      (Sum.elim (fun _ => 1) fun _ => t)
    let c : Option (ℕ ⊕ ℕ) → ℝ := fun k => k.elim 1 (Sum.elim a b)
    ∑ k ∈ ((Finset.range n).disjSum (Finset.range m)).insertNone,
      ∑ l ∈ ((Finset.range n).disjSum (Finset.range m)).insertNone, u k * u l * min (c k) (c l) =
    (∑ j ∈ Finset.range n, ∑ j' ∈ Finset.range n, min (a j) (a j') - (∑ j ∈ Finset.range n, a j) ^ 2) +
      2 * t * (∑ j ∈ Finset.range n, ∑ i ∈ Finset.range m, min (a j) (b i) -
        (∑ j ∈ Finset.range n, a j) * ∑ i ∈ Finset.range m, b i) +
      t ^ 2 * (∑ i ∈ Finset.range m, ∑ i' ∈ Finset.range m, min (b i) (b i') - (∑ i ∈ Finset.range m, b i) ^ 2) := by
  intro u c
  have ha' : ∀ j, min 1 (a j) = a j := fun j => min_eq_right (ha j)
  have ha'' : ∀ j, min (a j) 1 = a j := fun j => min_eq_left (ha j)
  have hb' : ∀ j, min 1 (b j) = b j := fun j => min_eq_right (hb j)
  have h_step_30975 : ∀ j, min (b j) 1 = b j := fun j => min_eq_left (hb j)
  have comm : ∑ i ∈ Finset.range m, ∑ j ∈ Finset.range n, min (b i) (a j) =
      ∑ j ∈ Finset.range n, ∑ i ∈ Finset.range m, min (a j) (b i) := by
    rw [Finset.sum_comm]; simp_rw [min_comm]
  simp only [Finset.sum_insertNone, Finset.sum_disjSum, u, c, Option.elim, Sum.elim_inl, Sum.elim_inr, ha', ha'', hb',
    h_step_30975, min_self, mul_one, one_mul]
  simp only [← Finset.mul_sum, Finset.sum_add_distrib, comm]
  ring

private theorem finset_sum_le_lem_87 (a b : ℕ → ℝ) (n m : ℕ) (ha0 : ∀ j, 0 ≤ a j) (ha : ∀ j, a j ≤ 1) (aux_sym_989 : ∀ i, 0 ≤ b i)
    (hb : ∀ i, b i ≤ 1) {x y : ℝ} (hx : 0 ≤ x) (hy : 0 ≤ y)
    (hvx : x ^ 2 = ∑ j ∈ Finset.range n, ∑ j' ∈ Finset.range n, min (a j) (a j') - (∑ j ∈ Finset.range n, a j) ^ 2)
    (hvy : y ^ 2 = ∑ i ∈ Finset.range m, ∑ i' ∈ Finset.range m, min (b i) (b i') - (∑ i ∈ Finset.range m, b i) ^ 2) :
    ∑ j ∈ Finset.range n, ∑ i ∈ Finset.range m, min (a j) (b i) -
      (∑ j ∈ Finset.range n, a j) * ∑ i ∈ Finset.range m, b i ≤ x * y := by
  set C := ∑ j ∈ Finset.range n, ∑ i ∈ Finset.range m, min (a j) (b i) -
      (∑ j ∈ Finset.range n, a j) * ∑ i ∈ Finset.range m, b i
  have aux_sym_1413 : ∀ t : ℝ, 0 ≤ y ^ 2 * (t * t) + 2 * C * t + x ^ 2 := fun t => by
    have h := sum_le_of_finset_lem_10 ((Finset.range n).disjSum (Finset.range m)).insertNone
      (fun k => k.elim (-(∑ j ∈ Finset.range n, a j + t * ∑ i ∈ Finset.range m, b i))
        (Sum.elim (fun _ => 1) fun _ => t)) (fun k => k.elim 1 (Sum.elim a b))
      (fun k => by rcases k with _ | k | k <;> simp [ha0, aux_sym_989])
    rw [option_lem_14 a b n m ha hb t, ← hvx, ← hvy] at h
    linarith
  have d := discrim_le_zero aux_sym_1413
  rw [discrim] at d
  nlinarith [mul_nonneg hx hy]



private theorem finset_sum_mem_lem_12 {a : ℕ → ℝ} (ha : Monotone a) (n : ℕ) :
    ∑ j ∈ Finset.range n, ∑ j' ∈ Finset.range n, min (a j) (a j') =
      ∑ j ∈ Finset.range n, (2 * ((n : ℝ) - j) - 1) * a j := by
  induction n with
  | zero => simp
  | succ n ih =>
    have left : ∑ j ∈ Finset.range n, min (a j) (a n) = ∑ j ∈ Finset.range n, a j :=
      Finset.sum_congr rfl fun j hj => min_eq_left (ha (Finset.mem_range.1 hj).le)
    have right : ∑ j ∈ Finset.range n, min (a n) (a j) = ∑ j ∈ Finset.range n, a j :=
      Finset.sum_congr rfl fun j hj => min_eq_right (ha (Finset.mem_range.1 hj).le)
    have shift : ∑ j ∈ Finset.range n, (2 * (((n + 1 : ℕ) : ℝ) - j) - 1) * a j =
        ∑ j ∈ Finset.range n, (2 * ((n : ℝ) - j) - 1) * a j + 2 * ∑ j ∈ Finset.range n, a j := by
      rw [Finset.mul_sum, ← Finset.sum_add_distrib]
      refine Finset.sum_congr rfl fun j _ => ?_
      push_cast
      ring
    simp only [Finset.sum_range_succ, Finset.sum_add_distrib, left, right, ih, min_self, shift]
    push_cast
    ring

private theorem aux_eq_lem_6266 (p q : ℝ) : max (p - q) 0 = p - min p q := by
  rcases le_total p q with h | h
  · rw [max_eq_right (sub_nonpos.2 h), min_eq_left h, sub_self]
  · rw [max_eq_left (sub_nonneg.2 h), min_eq_right h]

variable {A : AuxStruct6}

private theorem aux_le_lem_5396 (y : A.M.F) (s : ℝ) : 0 ≤ aux_sym_3844.aux_sym_6360 (y.step s) ∧ aux_sym_3844.aux_sym_6360 (y.step s) ≤ 1 := by
  refine ⟨ENNReal.toReal_nonneg, (aux_sym_3844.aux_sym_4351.monotone le_top).trans_eq ?_⟩
  rw [aux_sym_3844.aux_eq_lem_930, A.aux_sym_127]
  simp

private theorem aux_mono_lem_139 (y : A.M.F) (R : ℕ) : Monotone fun j : ℕ => aux_sym_3844.aux_sym_6360 (y.step ((R : ℝ) - j)) :=
  fun _ _ h => aux_sym_3844.aux_sym_4351.monotone (y.anti (by gcongr))

private theorem finset_sum_eq_lem_11 {y : A.M.F} {R : ℕ} (hy : aux_sym_10033.AuxNs2652 y R) :
    aux_sym_2804 y.aux_sym_2728 ^ 2 = ∑ j ∈ Finset.range (2 * R), ∑ j' ∈ Finset.range (2 * R),
            min (aux_sym_3844.aux_sym_6360 (y.step ((R : ℝ) - j))) (aux_sym_3844.aux_sym_6360 (y.step ((R : ℝ) - j'))) -
      (∑ j ∈ Finset.range (2 * R), aux_sym_3844.aux_sym_6360 (y.step ((R : ℝ) - j))) ^ 2 := by
  have mean := hy.aux_sym_5814
  have norm := hy.aux_sym_9005
  rw [A.aux_sym_127] at mean norm
  have coeff : ∑ j ∈ Finset.range (2 * R), (2 * (((2 * R : ℕ) : ℝ) - j) - 1) * aux_sym_3844.aux_sym_6360 (y.step ((R : ℝ) - j)) =
      ∑ j ∈ Finset.range (2 * R), (2 * ((R : ℝ) - j) - 1) * aux_sym_3844.aux_sym_6360 (y.step ((R : ℝ) - j)) +
        2 * R * ∑ j ∈ Finset.range (2 * R), aux_sym_3844.aux_sym_6360 (y.step ((R : ℝ) - j)) := by
    rw [Finset.mul_sum, ← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl fun j _ => ?_
    push_cast
    ring
  rw [aux_sym_6440.aux_eq_lem_10909 (show aux_sym_4249.aux_sym_127 (A.M.Sub Unit) = 1 from A.aux_sym_127), finset_sum_mem_lem_12 (aux_mono_lem_139 y R),
    coeff, ← mean, norm]
  ring

end AuxNs2781

open AuxNs2781 in
theorem aux_lem_30175 : AuxNs2781 := by
  intro A y z R' R hy hz
  have my := hy.aux_sym_5814
  have aux_sym_7331 := hz.aux_sym_5814
  rw [A.aux_sym_127, mul_one] at my aux_sym_7331
  have aux_sym_5928 := finset_sum_le_lem_87 (fun j => aux_sym_3844.aux_sym_6360 (y.step ((R' : ℝ) - j))) (fun i => aux_sym_3844.aux_sym_6360 (z.step ((R : ℝ) - i)))
    (2 * R') (2 * R) (fun j => (aux_le_lem_5396 y _).1) (fun j => (aux_le_lem_5396 y _).2) (fun i => (aux_le_lem_5396 z _).1)
    (fun i => (aux_le_lem_5396 z _).2) (aux_sym_6881 y.aux_sym_2728) (aux_sym_6881 z.aux_sym_2728) (finset_sum_eq_lem_11 hy) (finset_sum_eq_lem_11 hz)
  simp only [aux_eq_lem_6266, Finset.sum_sub_distrib, Finset.sum_const, Finset.card_range, nsmul_eq_mul]
  rw [← my, ← aux_sym_7331] at aux_sym_5928
  rw [← Finset.mul_sum, ← my]
  push_cast
  linarith [aux_sym_5928]

end aux_sym_5167.aux_sym_10058.AuxNs4887.aux_sym_388
