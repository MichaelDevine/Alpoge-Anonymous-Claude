import Proofs.NumberField.NumberFieldPlaceMvpoly139
import Proofs.Measure.MeasureNumberFieldPlace12

noncomputable section
namespace aux_sym_5167.aux_sym_10058.aux_sym_5681
open NumberField Module aux_sym_5167.aux_sym_349 aux_sym_5167.AuxNs3002 aux_sym_5167.AuxNs3002.AuxNs85
open scoped nonZeroDivisors

namespace AuxNs1428

variable {F : Type} {ζ : Type} [Fintype ζ]

def aux_sym_5624 (f : F → ℝ) (z : ζ → F) : ℝ := ∏ i, max (f (z i)) 1

omit [Fintype ζ] in
theorem prod_le_of_finset_lem_6 (s : Finset ζ) (f : F → ℝ) (z : ζ → F) : 1 ≤ ∏ i ∈ s, max (f (z i)) 1 := by
  exact Finset.prod_induction _ (fun x : ℝ => 1 ≤ x)
      (fun _ _ ha hb => one_le_mul_of_one_le_of_one_le ha hb)
    le_rfl fun _ _ => le_max_right _ _

theorem aux_le_lem_4723 (f : F → ℝ) (z : ζ → F) : 1 ≤ aux_sym_5624 f z := prod_le_of_finset_lem_6 _ f z

theorem aux_lt_lem_542 (f : F → ℝ) (z : ζ → F) : 0 < aux_sym_5624 f z := one_pos.trans_le (aux_le_lem_4723 f z)

theorem aux_le_lem_3132 (f : F → ℝ) (z : ζ → F) (i : ζ) : f (z i) ≤ aux_sym_5624 f z := by
  classical
  rw [aux_sym_5624, ← Finset.mul_prod_erase _ _ (Finset.mem_univ i)]
  calc f (z i) ≤ max (f (z i)) 1 := le_max_left _ _
    _ ≤ max (f (z i)) 1 * ∏ j ∈ Finset.univ.erase i, max (f (z j)) 1 :=
      le_mul_of_one_le_right (zero_le_one.trans (le_max_right _ _)) (prod_le_of_finset_lem_6 _ f z)

theorem aux_eq_lem_13359 {f : F → ℝ} {z : ζ → F} (h : ∀ i, f (z i) ≤ 1) : aux_sym_5624 f z = 1 :=
  Finset.prod_eq_one fun i _ => max_eq_right (h i)

theorem log_sum_eq_lem_30 (f : F → ℝ) (z : ζ → F) : Real.log (aux_sym_5624 f z) = ∑ i,
    Real.log (max (f (z i)) 1) :=
  Real.log_prod fun _ _ => (one_pos.trans_le (le_max_right _ _)).ne'

theorem log_eq_lem_20 {y : ℝ} (hy : 0 ≤ y) : y.posLog = Real.log (max y 1) := by
  rcases le_or_gt y 1 with h | h
  · rw [max_eq_right h, Real.log_one, Real.posLog_apply, max_eq_left (Real.log_nonpos hy h)]
  · rw [max_eq_left h.le, Real.posLog_apply, max_eq_right (Real.log_nonneg h.le)]

variable [Field F] [NumberField F]

def aux_sym_203 (z : ζ → F) (v : FinitePlace F) : ℕ :=
  ∑ i, (-FractionalIdeal.count F v.maximalIdeal (FractionalIdeal.spanSingleton (𝓞 F)⁰ (z i))).toNat

theorem aux_eq_lem_7159 {N : ℝ} (hN : 1 < N) (k : ℤ) : N ^ k.toNat = max (N ^ k) 1 := by
  rcases le_or_gt 0 k with hk | hk
  · rw [← zpow_natCast, Int.toNat_of_nonneg hk, max_eq_left (one_le_zpow₀ hN.le hk)]
  · rw [Int.toNat_of_nonpos hk.le, pow_zero, max_eq_right (zpow_lt_one_of_neg₀ hN hk).le]

theorem eq_of_place_lem_75 (z : ζ → F) (v : FinitePlace F) :
    numberFieldPlaceIdealDef_4 v ^ aux_sym_203 z v = aux_sym_5624 v z := by
  rw [aux_sym_203, ← Finset.prod_pow_eq_pow_sum, aux_sym_5624]
  refine Finset.prod_congr rfl fun i _ => ?_
  by_cases hz : z i = 0
  · simp [hz, FractionalIdeal.spanSingleton_zero, FractionalIdeal.count_zero]
  · rw [aux_eq_lem_7159 (AuxNs4653.lt_of_place_lem_10 v), ← AuxNs4653.eq_of_place_lem_11 v hz]

theorem eq_zero_of_place_lem_6 {z : ζ → F} {v : FinitePlace F} (h : aux_sym_5624 v z = 1) :
    aux_sym_203 z v = 0 := by
  by_contra aux_sym_8036
  have := one_lt_pow₀ (AuxNs4653.lt_of_place_lem_10 v) aux_sym_8036
  rw [eq_of_place_lem_75, h] at this
  exact lt_irrefl _ this

theorem finset_lem_2 (z : ζ → F) : ∃ T : Finset (FinitePlace F), ∀ v ∉ T, ∀ i, v (z i) ≤ 1 := by
  have hfin : ∀ i, {v : FinitePlace F | 1 < v (z i)}.Finite := by
    intro i
    by_cases hz : z i = 0
    · refine Set.finite_empty.subset fun v aux_sym_6589 => ?_
      simp only [Set.mem_ofPred_eq, hz, map_zero] at aux_sym_6589
      linarith
    · exact (FinitePlace.hasFiniteMulSupport hz).subset fun v aux_sym_6589 => ne_of_gt aux_sym_6589
  refine ⟨(Set.finite_iUnion hfin).toFinset, fun v aux_sym_6589 i => ?_⟩
  by_contra h
  exact aux_sym_6589 ((Set.finite_iUnion hfin).mem_toFinset.2 (Set.mem_iUnion.2 ⟨i, lt_of_not_ge h⟩))

theorem aux_lem_14282 {x : F} (h : ∀ v : FinitePlace F, v x ≤ 1) : ∃ y : 𝓞 F, (y : F) = x := by
  rcases eq_or_ne x 0 with rfl | hx
  · exact ⟨0, by simp⟩
  have hmem : x ∈ (1 : FractionalIdeal (𝓞 F)⁰ F) := by
    rw [AuxNs4653.aux_iff_lem_277 one_ne_zero hx]
    intro v
    rw [FractionalIdeal.count_one]
    have aux_sym_6589 := h (FinitePlace.mk v)
    rw [AuxNs4653.eq_of_place_lem_11 _ hx, FinitePlace.maximalIdeal_mk] at aux_sym_6589
    by_contra hlt
    have := one_lt_zpow₀ (AuxNs4653.lt_of_place_lem_10 (FinitePlace.mk v))
        (neg_pos.2 (not_le.1 hlt))
    linarith
  obtain ⟨y, hy⟩ := (FractionalIdeal.mem_one_iff _).1 hmem
  exact ⟨y, hy⟩

theorem aux_sym_7599 {x : F} {B : ℝ} (hB : 0 ≤ B) (h : ∀ w : InfinitePlace F, w x ≤ B) :
    house x ≤ B := by
  rw [house, pi_norm_le_iff_of_nonneg hB]
  intro φ
  rw [canonicalEmbedding.apply_at, ← InfinitePlace.apply]
  exact h _

theorem aux_le_lem_238 {x : 𝓞 F} {ν : ℝ} (hν : 0 ≤ ν) (h : ∀ w : InfinitePlace F, w (x : F) ≤ Real.exp ν) :
    aux_sym_2211 x ≤ ν := by
  rw [aux_sym_2211, ← Real.log_exp ν]
  exact Real.log_le_log (lt_max_of_lt_left one_pos)
      (max_le (Real.one_le_exp hν) (aux_sym_7599 (Real.exp_pos ν).le h))

theorem aux_lem_3862 {I : FractionalIdeal (𝓞 F)⁰ F} {z : ζ → F}
    (hI : ∀ a ∈ I, ∀ v : FinitePlace F, v a * aux_sym_5624 v z ≤ 1) {u : F} (hu : u ∈ I)
    (hu0 : u ≠ 0) {ν : ℝ}
    (hν : 0 ≤ ν) (hw : ∀ w : InfinitePlace F, w u * aux_sym_5624 w z ≤ Real.exp ν) :
    ∃ (n : 𝓞 F) (m : ζ → 𝓞 F), n ≠ 0 ∧ (n : F) = u ∧ aux_sym_2211 n ≤ ν ∧ ∀ i, (m i : F) = n * z i ∧
        aux_sym_2211 (m i) ≤ ν := by
  have hfin : ∀ v : FinitePlace F, v u ≤ 1 := fun v =>
    (le_mul_of_one_le_right (by positivity) (aux_le_lem_4723 v z)).trans (hI u hu v)
  obtain ⟨n, hn⟩ := aux_lem_14282 hfin
  have h_step_30417 : ∀ i, ∀ v : FinitePlace F, v (u * z i) ≤ 1 := fun i v => by
    rw [map_mul]
    exact (mul_le_mul_of_nonneg_left (aux_le_lem_3132 v z i) (by positivity)).trans (hI u hu v)
  choose m hm using fun i => aux_lem_14282 (h_step_30417 i)
  refine ⟨n, m, ?_, hn, aux_le_lem_238 hν fun w => ?_, fun i => ⟨by rw [hm, hn], aux_le_lem_238 hν fun w => ?_⟩⟩
  · rintro rfl
    exact hu0 (by simp [← hn])
  · rw [hn]
    exact (le_mul_of_one_le_right (by positivity) (aux_le_lem_4723 w z)).trans (hw w)
  · rw [hm, map_mul]
    exact (mul_le_mul_of_nonneg_left (aux_le_lem_3132 w z i) (by positivity)).trans (hw w)

theorem aux_lem_28653 (hB : numberFieldPlaceProdDef_3) (I : (FractionalIdeal (𝓞 F)⁰ F)ˣ)
    (L : InfinitePlace F → ℝ)
    (h : ((FractionalIdeal.absNorm (I : FractionalIdeal (𝓞 F)⁰ F) : ℚ) : ℝ) ≤
        Real.exp (∑ w, (w.mult : ℝ) * L w)) :
    ∃ u ∈ (I : FractionalIdeal (𝓞 F)⁰ F), ∀ w : InfinitePlace F,
      finrankExpDef F * Real.exp (L w) ≤ w u ∧ w u ≤ 3 * finrankExpDef F * Real.exp (L w) := by
  refine hB F I (fun w => Real.exp (L w)) (Units.ne_zero I) (fun w => Real.exp_pos _) ?_
  rw [Real.exp_sum] at h
  simpa only [← Real.exp_nat_mul] using h

theorem ne_zero_of_place_lem_3 {u : F} {N : InfinitePlace F → ℝ} (hN : ∀ w, 0 < N w)
    (h : ∀ w : InfinitePlace F, N w ≤ w u) :
    u ≠ 0 := by
  rintro rfl
  obtain ⟨w⟩ := (inferInstance : Nonempty (InfinitePlace F))
  have := h w
  rw [map_zero] at this
  linarith [hN w]

theorem place_finrank_lem_3 (z : ζ → F) (c : ℝ) :
    ∑ w : InfinitePlace F, (w.mult : ℝ) * (c - Real.log (aux_sym_5624 w z)) =
      finrank ℚ F * c - ∑ w : InfinitePlace F, (w.mult : ℝ) * Real.log (aux_sym_5624 w z) := by
  have h_step_5457 : ∑ w : InfinitePlace F, (w.mult : ℝ) = finrank ℚ F := by
    exact_mod_cast InfinitePlace.sum_mult_eq
  rw [← h_step_5457, Finset.sum_mul, ← Finset.sum_sub_distrib]
  exact Finset.sum_congr rfl fun w _ => by ring

omit [NumberField F] in
theorem exp_le_of_place_log_lem {z : ζ → F} {w : InfinitePlace F} {x c ν M : ℝ} (hM : 0 < M)
    (hx : x ≤ M * Real.exp (c - Real.log (aux_sym_5624 w z))) (hc : c ≤ ν - Real.log M) : x * aux_sym_5624 w z ≤
        Real.exp ν := by
  have he := aux_lt_lem_542 w z
  calc x * aux_sym_5624 w z ≤ M * Real.exp (c - Real.log (aux_sym_5624 w z)) * aux_sym_5624 w z :=
        mul_le_mul_of_nonneg_right hx he.le
    _ = Real.exp (Real.log M + c) := by
        rw [Real.exp_sub, Real.exp_log he, Real.exp_add, Real.exp_log hM]
        field_simp
    _ ≤ Real.exp ν := Real.exp_le_exp.2 (by linarith)

theorem aux_le_lem_9731 : 0 ≤ numberFieldFinrankLogDef_102 F := by
  rw [numberFieldFinrankLogDef_102]
  refine div_nonneg (Real.log_nonneg ?_) (Nat.cast_nonneg _)
  have := Int.one_le_abs (discr_ne_zero F)
  exact_mod_cast this

theorem log_le_lem_812 : Real.log 6 ≤ 2 := by
  rw [Real.log_le_iff_le_exp (by norm_num)]
  have h := Real.exp_one_gt_d9
  have : Real.exp 2 = Real.exp 1 * Real.exp 1 := by rw [← Real.exp_add]; norm_num
  nlinarith

theorem aux_lt_lem_762 : 0 < finrankExpDef F := by
  have hd : (0 : ℝ) < finrank ℚ F := by exact_mod_cast Module.finrank_pos
  rw [finrankExpDef]
  positivity

theorem log_le_lem_521 : Real.log (3 * finrankExpDef F) ≤ 2 * aux_sym_7889 F := by
  have hd : (1 : ℝ) ≤ finrank ℚ F := by exact_mod_cast Module.finrank_pos (R := ℚ) (M := F)
  have hl := Real.log_nonneg hd
  have hr := aux_le_lem_9731 (F := F)
  have aux_sym_6653 : (finrank ℚ F : ℝ) ≠ 0 := by linarith
  have : Real.log (3 * finrankExpDef F) = Real.log 6 + 2 * Real.log
      (finrank ℚ F) + numberFieldFinrankLogDef_102 F := by
    rw [finrankExpDef, show (3 : ℝ) * (2 * (finrank ℚ F : ℝ) ^ 2 * Real.exp (numberFieldFinrankLogDef_102 F)) =
      6 * (finrank ℚ F : ℝ) ^ 2 * Real.exp (numberFieldFinrankLogDef_102 F) by ring,
      Real.log_mul (by positivity) (Real.exp_pos _).ne',
          Real.log_mul (by norm_num) (pow_ne_zero 2 aux_sym_6653),
      Real.log_pow, Real.log_exp]
    push_cast
    ring
  rw [this, aux_sym_7889]
  nlinarith [log_le_lem_812, mul_nonneg hl hr]

end AuxNs1428

open AuxNs1428 in
theorem aux_lem_3574 : AuxNs1428 := by
  intro hB F _ _ ζ _ z ν hν
  classical
  obtain ⟨T, hT⟩ := finset_lem_2 z
  have h_step_36500 : ∀ v ∉ T, aux_sym_5624 (⇑v) z = 1 := fun v aux_sym_6589 => aux_eq_lem_13359 (hT v aux_sym_6589)
  have hsupp : (Function.support fun v : FinitePlace F => (aux_sym_203 z v : ℤ)).Finite := by
    refine T.finite_toSet.subset fun v aux_sym_6589 => ?_
    by_contra h
    exact aux_sym_6589 (by simp [eq_zero_of_place_lem_6 (h_step_36500 v h)])
  obtain ⟨I, h_step_20378, h_step_52046⟩ := aux_lem_24380 F (fun v => (aux_sym_203 z v : ℤ)) hsupp
  have hmem : ∀ a ∈ (I : FractionalIdeal (𝓞 F)⁰ F), ∀ v : FinitePlace F, v a * aux_sym_5624 v z ≤ 1 := by
    intro a ha v
    have h : v a ≤ numberFieldPlaceIdealDef_4 v ^ (-(aux_sym_203 z v : ℤ)) := (h_step_20378 a).1 ha v
    rw [zpow_neg, zpow_natCast, eq_of_place_lem_75] at h
    calc v a * aux_sym_5624 v z ≤ (aux_sym_5624 v z)⁻¹ * aux_sym_5624 v z :=
          mul_le_mul_of_nonneg_right h (aux_lt_lem_542 _ _).le
      _ = 1 := inv_mul_cancel₀ (aux_lt_lem_542 _ _).ne'
  obtain ⟨A, hA⟩ : ∃ A : ℝ, A = ((FractionalIdeal.absNorm (I : FractionalIdeal (𝓞 F)⁰ F) : ℚ) :
      ℝ) := ⟨_, rfl⟩
  have h_step_37854 : 0 < A := by rw [hA, h_step_52046]; exact Real.exp_pos _
  have h_step_46586 : Real.log A = ∑ v ∈ T, Real.log (aux_sym_5624 v z) := by
    rw [hA, h_step_52046, Real.log_exp, finsum_eq_sum_of_support_subset _ (s := T) ?_]
    · refine Finset.sum_congr rfl fun v _ => ?_
      rw [Int.cast_natCast, ← Real.log_pow, eq_of_place_lem_75]
    · intro v aux_sym_6589
      by_contra h
      exact aux_sym_6589 (by simp [eq_zero_of_place_lem_6 (h_step_36500 v h)])
  obtain ⟨P, hP⟩ : ∃ P : ℝ, P = ∑ w : InfinitePlace F, (w.mult : ℝ) * Real.log (aux_sym_5624 w z) :=
      ⟨_, rfl⟩
  have h_step_13691 : ∑ i, Height.logHeight₁ (z i) = P + Real.log A := by
    rw [h_step_46586, hP]
    have hfin : ∀ i, ∑ᶠ v : FinitePlace F, (v (z i)).posLog = ∑ v ∈ T,
        Real.log (max (v (z i)) 1) := by
      intro i
      rw [finsum_eq_sum_of_support_subset _ (s := T) ?_]
      · exact Finset.sum_congr rfl fun v _ => log_eq_lem_20 (by positivity)
      · intro v aux_sym_6589
        by_contra h
        exact aux_sym_6589 (by
          show (v (z i)).posLog = 0
          rw [log_eq_lem_20 (by positivity), max_eq_right (hT v h i), Real.log_one])
    have hinf : ∀ i, ∑ w : InfinitePlace F, (w.mult : ℝ) * (w (z i)).posLog =
        ∑ w : InfinitePlace F, (w.mult : ℝ) * Real.log (max (w (z i)) 1) := fun i =>
      Finset.sum_congr rfl fun w _ => by rw [log_eq_lem_20 (by positivity)]
    simp only [logHeight₁_eq, hinf, hfin, Finset.sum_add_distrib, log_sum_eq_lem_30, Finset.mul_sum]
    congr 1 <;> exact Finset.sum_comm
  have hd : (0 : ℝ) < finrank ℚ F := by exact_mod_cast Module.finrank_pos
  have hμ0 : 0 < finrankExpDef F := aux_lt_lem_762
  have h3μ : 0 < 3 * finrankExpDef F := by positivity
  have hcov := log_le_lem_521 (F := F)
  have h_step_13420 : P + Real.log A ≤ finrank ℚ F * (ν - Real.log (3 * finrankExpDef F)) := by
    rw [← h_step_13691]
    have hsum : ∑ i, aux_sym_4157.ht (z i) = (∑ i, Height.logHeight₁ (z i)) / finrank ℚ F := by
      simp only [aux_sym_4157.ht, Finset.sum_div]
    rw [hsum] at hν
    have h2 : (∑ i, Height.logHeight₁ (z i)) / finrank ℚ F ≤ ν - Real.log (3 * finrankExpDef F) := by
      linarith
    rwa [div_le_iff₀ hd, mul_comm] at h2
  have h_step_12390 : 0 ≤ ν := by
    have hfe : 0 ≤ aux_sym_7889 F := by
      have hl := Real.log_nonneg (show (1 : ℝ) ≤
          finrank ℚ F by exact_mod_cast Module.finrank_pos (R := ℚ) (M := F))
      rw [aux_sym_7889]
      linarith [aux_le_lem_9731 (F := F)]
    have h_step_43670 : 0 ≤ ∑ i, aux_sym_4157.ht (z i) :=
      Finset.sum_nonneg fun i _ => div_nonneg (Height.zero_le_logHeight₁ _) (Nat.cast_nonneg _)
    linarith
  obtain ⟨c₀, hc₀⟩ : ∃ c : ℝ, c = (Real.log A + P) / finrank ℚ F := ⟨_, rfl⟩
  have h_step_30266 : c₀ ≤ ν - Real.log (3 * finrankExpDef F) := by rw [hc₀, div_le_iff₀ hd]; linarith
  have h_step_24555 : ∑ w : InfinitePlace F, (w.mult : ℝ) * (c₀ - Real.log (aux_sym_5624 w z)) = Real.log A := by
    rw [place_finrank_lem_3, ← hP, hc₀, mul_div_cancel₀ _ hd.ne', add_sub_cancel_right]
  obtain ⟨u₀, h_step_44118, h_step_22970⟩ := aux_lem_28653 hB I (fun w => c₀ - Real.log (aux_sym_5624 w z))
    (by rw [← hA, h_step_24555, Real.exp_log h_step_37854])
  have h_step_46690 : u₀ ≠ 0 := ne_zero_of_place_lem_3 (fun w => mul_pos hμ0 (Real.exp_pos _)) fun w => (h_step_22970 w).1
  obtain ⟨n₀, m₀, h_step_53561, hn₀, hl₀, hm₀⟩ := aux_lem_3862 hmem h_step_44118 h_step_46690 h_step_12390 fun w =>
    exp_le_of_place_log_lem h3μ (h_step_22970 w).2 h_step_30266
  obtain ⟨u₁, h_step_21569, hu₁⟩ := aux_lem_28653 hB I
      (fun w => ν - Real.log (3 * finrankExpDef F) - Real.log (aux_sym_5624 w z))
    (by
      rw [← hA, place_finrank_lem_3, ← hP, ← Real.exp_log h_step_37854]
      exact Real.exp_le_exp.2 (by linarith))
  have h_step_15976 : u₁ ≠ 0 := ne_zero_of_place_lem_3 (fun w => mul_pos hμ0 (Real.exp_pos _)) fun w => (hu₁ w).1
  obtain ⟨n₁, m₁, h_step_4869, hn₁, hl₁, hm₁⟩ := aux_lem_3862 hmem h_step_21569 h_step_15976 h_step_12390 fun w =>
    exp_le_of_place_log_lem h3μ (hu₁ w).2 le_rfl
  refine ⟨fun s => bif s then n₁ else n₀, fun s => bif s then m₁ else m₀, ?_, ?_, ?_⟩
  · intro s
    cases s
    · exact ⟨h_step_53561, hl₀, hm₀⟩
    · exact ⟨h_step_4869, hl₁, hm₁⟩
  · intro v aux_sym_6589
    show ν - 2 ≤ Real.log (v (n₁ : F))
    rw [hn₁]
    have h := (hu₁ v).1
    rw [aux_eq_lem_13359 aux_sym_6589, Real.log_one, sub_zero] at h
    have hpos : 0 < finrankExpDef F * Real.exp (ν - Real.log (3 * finrankExpDef F)) :=
        mul_pos hμ0 (Real.exp_pos _)
    have aux_sym_5417 := Real.log_le_log hpos h
    rw [Real.log_mul hμ0.ne' (Real.exp_pos _).ne', Real.log_exp,
        Real.log_mul (by norm_num) hμ0.ne'] at aux_sym_5417
    have h3 : Real.log 3 ≤ 2 := (Real.log_le_log (by norm_num) (by norm_num : (3 : ℝ) ≤ 6)).trans
        log_le_lem_812
    linarith
  · intro S hS
    show ∑ v ∈ S, -Real.log (v (n₀ : F)) ≤ _
    rw [hn₀]
    have hpos : ∀ v : FinitePlace F, 0 < v u₀ := fun v => FinitePlace.pos_iff.mpr h_step_46690
    obtain ⟨U, hU⟩ : ∃ U : Finset (FinitePlace F), U =
        T ∪ S ∪ (FinitePlace.hasFiniteMulSupport h_step_46690).toFinset :=
      ⟨_, rfl⟩
    have hSU : S ⊆ U := by rw [hU]; intro v aux_sym_6589; simp [aux_sym_6589]
    have hTU : T ⊆ U := by rw [hU]; intro v aux_sym_6589; simp [aux_sym_6589]
    have aux_sym_8200 : ∑ v ∈ U, Real.log (v u₀) = -∑ w : InfinitePlace F,
        (w.mult : ℝ) * Real.log (w u₀) := by
      have h := prod_abs_eq_one h_step_46690
      rw [finprod_eq_prod_of_mulSupport_subset _ (s := U) fun v aux_sym_6589 => by
        rw [hU]; exact Finset.mem_union_right _ ((Set.Finite.mem_toFinset _).2 aux_sym_6589)] at h
      have hl := congrArg Real.log h
      rw [Real.log_one, Real.log_mul (Finset.prod_ne_zero_iff.2 fun w _ =>
          pow_ne_zero _ (InfinitePlace.pos_iff.mpr h_step_46690).ne')
              (Finset.prod_ne_zero_iff.2 fun v _ => (hpos v).ne'),
        Real.log_prod fun w _ => pow_ne_zero _ (InfinitePlace.pos_iff.mpr h_step_46690).ne',
        Real.log_prod fun v _ => (hpos v).ne'] at hl
      simp only [Real.log_pow] at hl
      linarith
    have h_step_28846 : ∑ v ∈ U, Real.log (aux_sym_5624 v z) = Real.log A := by
      rw [h_step_46586]
      refine (Finset.sum_subset hTU fun v _ aux_sym_6589 => ?_).symm
      rw [h_step_36500 v aux_sym_6589, Real.log_one]
    have hinf : ∑ w : InfinitePlace F, (w.mult : ℝ) * Real.log (w u₀) ≤
        finrank ℚ F * Real.log (3 * finrankExpDef F) + Real.log A := by
      calc ∑ w : InfinitePlace F, (w.mult : ℝ) * Real.log (w u₀)
          ≤ ∑ w : InfinitePlace F, (w.mult : ℝ) *
              ((Real.log (3 * finrankExpDef F) + c₀) - Real.log (aux_sym_5624 w z)) := by
            refine Finset.sum_le_sum fun w _ => mul_le_mul_of_nonneg_left ?_ (Nat.cast_nonneg _)
            have h := (h_step_22970 w).2
            have := Real.log_le_log (InfinitePlace.pos_iff.mpr h_step_46690) h
            rw [Real.log_mul h3μ.ne' (Real.exp_pos _).ne', Real.log_exp] at this
            linarith
        _ = finrank ℚ F * Real.log (3 * finrankExpDef F) + Real.log A := by
            rw [place_finrank_lem_3, ← hP, hc₀, mul_add, mul_div_cancel₀ _ hd.ne']
            ring
    calc ∑ v ∈ S, -Real.log (v u₀) = ∑ v ∈ S, -Real.log (v u₀ * aux_sym_5624 v z) := by
          refine Finset.sum_congr rfl fun v aux_sym_6589 => ?_
          rw [aux_eq_lem_13359 (hS v aux_sym_6589), mul_one]
      _ ≤ ∑ v ∈ U, -Real.log (v u₀ * aux_sym_5624 v z) := by
          refine Finset.sum_le_sum_of_subset_of_nonneg hSU fun v _ _ => ?_
          exact neg_nonneg.2 (Real.log_nonpos (mul_pos (hpos v) (aux_lt_lem_542 _ _)).le
              (hmem u₀ h_step_44118 v))
      _ = -∑ v ∈ U, Real.log (v u₀) - ∑ v ∈ U, Real.log (aux_sym_5624 v z) := by
          rw [← Finset.sum_neg_distrib, ← Finset.sum_sub_distrib]
          refine Finset.sum_congr rfl fun v _ => ?_
          rw [Real.log_mul (hpos v).ne' (aux_lt_lem_542 _ _).ne']
          ring
      _ ≤ finrank ℚ F * (2 * aux_sym_7889 F) := by
          rw [aux_sym_8200, h_step_28846, neg_neg]
          nlinarith [mul_le_mul_of_nonneg_left hcov hd.le]

end aux_sym_5167.aux_sym_10058.aux_sym_5681
