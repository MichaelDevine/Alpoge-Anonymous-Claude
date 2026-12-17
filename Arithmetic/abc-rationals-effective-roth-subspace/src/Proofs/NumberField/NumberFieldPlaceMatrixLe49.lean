import Proofs.NumberField.NumberFieldPlaceMatrixDefs5
section

noncomputable section
namespace aux_sym_4781.AuxNs4098
open aux_sym_5167 aux_sym_5167.AuxNs191.AuxNs380
open _root_.NumberField Matrix

variable {K : Type} [Field K] [NumberField K] {n : ℕ}

theorem le_of_place_lem_31 (v : FinitePlace K) : (2 : ℝ) ≤ placeIdealDef_2 v := by
  have h0 : Ideal.absNorm v.maximalIdeal.asIdeal ≠ 0 := by
    rw [Ne, Ideal.absNorm_eq_zero_iff]
    exact v.maximalIdeal.ne_bot
  have h1 : Ideal.absNorm v.maximalIdeal.asIdeal ≠ 1 := by
    rw [Ne, Ideal.absNorm_eq_one_iff]
    exact v.maximalIdeal.isPrime.ne_top
  have h2 : 2 ≤ Ideal.absNorm v.maximalIdeal.asIdeal := by omega
  unfold placeIdealDef_2
  exact_mod_cast h2

theorem le_of_place_lem_26 (v : FinitePlace K) {y : K} (hy : IsIntegral ℤ y) :
    v y ≤ 1 := by
  have h := FinitePlace.norm_le_one K v.maximalIdeal (⟨y, hy⟩ : 𝓞 K)
  rw [FinitePlace.norm_embedding_eq] at h
  exact h

omit [NumberField K] in
theorem aux_lem_24748 {l z : Fin n → K} (hl : ∀ j, IsIntegral ℤ (l j))
    (hz : ∀ j, IsIntegral ℤ (z j)) : IsIntegral ℤ (l ⬝ᵥ z) := by
  unfold dotProduct
  exact IsIntegral.sum _ fun j _ => (hl j).mul (hz j)

theorem le_of_place_lem_57 (w : InfinitePlace K) {l : Fin n → K} {h₁ : ℝ}
    (hl : ∀ j, house (l j) ≤ Real.exp h₁) (z : Fin n → K) :
    w (l ⬝ᵥ z) ≤ n * Real.exp h₁ * placeISupDef_2 w z := by
  have key : ∀ j, ‖w.embedding (l j * z j)‖ ≤ Real.exp h₁ * placeISupDef_2 w z := by
    intro j
    rw [map_mul, norm_mul, InfinitePlace.norm_embedding_eq w (z j)]
    exact mul_le_mul ((norm_embedding_le_house _ _).trans (hl j))
      (le_ciSup (Finite.bddAbove_range fun i => w (z i)) j) (apply_nonneg w _)
      (Real.exp_pos _).le
  rw [← InfinitePlace.norm_embedding_eq]
  unfold dotProduct
  rw [map_sum]
  calc ‖∑ j, w.embedding (l j * z j)‖ ≤ ∑ j, ‖w.embedding (l j * z j)‖ := norm_sum_le _ _
    _ ≤ ∑ _j : Fin n, Real.exp h₁ * placeISupDef_2 w z := Finset.sum_le_sum fun j _ => key j
    _ = n * Real.exp h₁ * placeISupDef_2 w z := by
      rw [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
      ring

def placeLogDef_2 (v : FinitePlace K) (y : K) : ℕ := ⌊-Real.log (v y) / Real.log (placeIdealDef_2 v)⌋₊

theorem log_le_of_place_lem_7 (v : FinitePlace K) {y : K} (hy : y ≠ 0) (hy1 : v y ≤ 1) :
    (placeLogDef_2 v y : ℝ) * Real.log (placeIdealDef_2 v) ≤ -Real.log (v y) := by
  have hN : 0 < Real.log (placeIdealDef_2 v) := Real.log_pos (by linarith [le_of_place_lem_31 v])
  have hr : 0 ≤ -Real.log (v y) / Real.log (placeIdealDef_2 v) :=
    div_nonneg (neg_nonneg.mpr (Real.log_nonpos (apply_nonneg v y) hy1)) hN.le
  have h := Nat.floor_le hr
  unfold placeLogDef_2
  calc (⌊-Real.log (v y) / Real.log (placeIdealDef_2 v)⌋₊ : ℝ) * Real.log (placeIdealDef_2 v)
      ≤ -Real.log (v y) / Real.log (placeIdealDef_2 v) * Real.log (placeIdealDef_2 v) :=
        mul_le_mul_of_nonneg_right h hN.le
    _ = -Real.log (v y) := div_mul_cancel₀ _ hN.ne'

theorem log_le_of_place_lem_24 (v : FinitePlace K) (y : K) :
    -Real.log (v y) - Real.log (placeIdealDef_2 v) ≤ (placeLogDef_2 v y : ℝ) * Real.log (placeIdealDef_2 v) := by
  have hN : 0 < Real.log (placeIdealDef_2 v) := Real.log_pos (by linarith [le_of_place_lem_31 v])
  have h := Nat.lt_floor_add_one (-Real.log (v y) / Real.log (placeIdealDef_2 v))
  unfold placeLogDef_2
  have h2 : (-Real.log (v y) / Real.log (placeIdealDef_2 v) - 1) * Real.log (placeIdealDef_2 v) ≤
      (⌊-Real.log (v y) / Real.log (placeIdealDef_2 v)⌋₊ : ℝ) * Real.log (placeIdealDef_2 v) :=
    mul_le_mul_of_nonneg_right (by linarith) hN.le
  rw [sub_mul, div_mul_cancel₀ _ hN.ne', one_mul] at h2
  exact h2

theorem le_of_place_lem_16 (v : FinitePlace K) {y : K} (hy : y ≠ 0) (hy1 : v y ≤ 1) :
    v y ≤ placeIdealDef_2 v ^ (-(placeLogDef_2 v y : ℤ)) := by
  have aux_sym_6804 : 0 < placeIdealDef_2 v := by linarith [le_of_place_lem_31 v]
  have aux_sym_6589 : 0 < v y := FinitePlace.pos_iff.mpr hy
  rw [← Real.log_le_log_iff aux_sym_6589 (zpow_pos aux_sym_6804 _), Real.log_zpow]
  have := log_le_of_place_lem_7 v hy hy1
  push_cast
  linarith

theorem eq_of_place_finset_lem_5 {R : ℕ} (L : Fin R → Fin n → K) (T : Finset (FinitePlace K))
    (h_step_14247 : InfinitePlace K → Fin n → Fin R) (aux_sym_5389 : FinitePlace K → Fin n → Fin R)
    (w : InfinitePlace K) (z : Fin n → K) (i : Fin n) :
    ((aux_sym_10109.placeMatrixFinsetDef_3 L T h_step_14247 aux_sym_5389).inf w *ᵥ z) i = L (h_step_14247 w i) ⬝ᵥ z := by
  simp [aux_sym_10109.placeMatrixFinsetDef_3, Matrix.mulVec, dotProduct]

theorem eq_of_place_finset_lem_6 {R : ℕ} (L : Fin R → Fin n → K) (T : Finset (FinitePlace K))
    (h_step_14247 : InfinitePlace K → Fin n → Fin R) (aux_sym_5389 : FinitePlace K → Fin n → Fin R)
    (v : FinitePlace K) (z : Fin n → K) (i : Fin n) :
    ((aux_sym_10109.placeMatrixFinsetDef_3 L T h_step_14247 aux_sym_5389).fin v *ᵥ z) i = L (aux_sym_5389 v i) ⬝ᵥ z := by
  simp [aux_sym_10109.placeMatrixFinsetDef_3, Matrix.mulVec, dotProduct]

theorem mem_of_place_finset_lem {R : ℕ} (L : Fin R → Fin n → K) (T : Finset (FinitePlace K))
    (h_step_14247 : InfinitePlace K → Fin n → Fin R) (aux_sym_5389 : FinitePlace K → Fin n → Fin R) {x : Fin n → K}
    (h_step_26368 : ∀ r j, IsIntegral ℤ (L r j)) (hxi : ∀ j, IsIntegral ℤ (x j))
    (hT : ∀ v ∈ T, ∀ i, L (aux_sym_5389 v i) ⬝ᵥ x ≠ 0) :
    x ∈ aux_sym_5846 (aux_sym_10109.placeMatrixFinsetDef_3 L T h_step_14247 aux_sym_5389) (fun v i => placeLogDef_2 v (L (aux_sym_5389 v i) ⬝ᵥ x)) := by
  refine ⟨hxi, fun v aux_sym_6589 i => ?_⟩
  rw [eq_of_place_finset_lem_6]
  exact le_of_place_lem_16 v (hT v aux_sym_6589 i)
    (le_of_place_lem_26 v (aux_lem_24748 (h_step_26368 _) hxi))

theorem place_log_eq_of_finset_lem_3 {R : ℕ} (L : Fin R → Fin n → K) (T : Finset (FinitePlace K))
    (h_step_14247 : InfinitePlace K → Fin n → Fin R) (aux_sym_5389 : FinitePlace K → Fin n → Fin R) {x : Fin n → K}
    (hn : 0 < n) (hI : ∀ w i, L (h_step_14247 w i) ⬝ᵥ x ≠ 0) :
    placeExpISupDef (aux_sym_10109.placeMatrixFinsetDef_3 L T h_step_14247 aux_sym_5389)
      (fun (w : InfinitePlace K) i => Real.log (w (L (h_step_14247 w i) ⬝ᵥ x))) x = 1 := by
  haveI : Nonempty (Fin n) := ⟨⟨0, hn⟩⟩
  have key : ∀ (w : InfinitePlace K) i, Real.exp (-Real.log (w (L (h_step_14247 w i) ⬝ᵥ x))) *
      w (((aux_sym_10109.placeMatrixFinsetDef_3 L T h_step_14247 aux_sym_5389).inf w *ᵥ x) i) = 1 := by
    intro w i
    have hp : 0 < w (L (h_step_14247 w i) ⬝ᵥ x) := InfinitePlace.pos_iff.mpr (hI w i)
    rw [eq_of_place_finset_lem_5, Real.exp_neg, Real.exp_log hp]
    exact inv_mul_cancel₀ hp.ne'
  unfold placeExpISupDef
  simp only [key, ciSup_const]

theorem sum_eq_lem_646 {R : ℕ} (f : Fin n → Fin R) (hf : Function.Injective f)
    (g : Fin R → ℝ) : ∑ i, g (f i) = ∑ r, if ∃ i, f i = r then g r else 0 := by
  classical
  rw [← Finset.sum_filter]
  have e : Finset.univ.filter (fun r => ∃ i, f i = r) = Finset.univ.image f := by
    ext r
    simp
  rw [e, Finset.sum_image fun i _ j _ h => hf h]

theorem place_finrank_le_of_finset_lem_7 {y : K} (hy : y ≠ 0) (hyi : IsIntegral ℤ y) {B : ℝ}
    (hB0 : 0 ≤ B) (hB : ∀ w : InfinitePlace K, Real.log (w y) ≤ B) (P : InfinitePlace K → Prop)
    [DecidablePred P] (Q : Finset (FinitePlace K)) :
    (∑ w : InfinitePlace K, if P w then (w.mult : ℝ) * -Real.log (w y) else 0) +
      ∑ v ∈ Q, -Real.log (v y) ≤
      (Module.finrank ℚ K : ℝ) * B := by
  classical
  have hwp : ∀ w : InfinitePlace K, 0 < w y := fun w => InfinitePlace.pos_iff.mpr hy
  have hvp : ∀ v : FinitePlace K, 0 < v y := fun v => FinitePlace.pos_iff.mpr hy
  have hsupp : (Function.mulSupport fun v : FinitePlace K => v y).Finite :=
    FinitePlace.hasFiniteMulSupport hy
  have hfin : ∏ᶠ v : FinitePlace K, v y ≤ ∏ v ∈ Q, v y := by
    have hsub : Function.mulSupport (fun v : FinitePlace K => v y) ⊆ ↑(hsupp.toFinset ∪ Q) :=
      fun v aux_sym_6589 => Finset.mem_coe.mpr (Finset.mem_union_left _ (hsupp.mem_toFinset.mpr aux_sym_6589))
    rw [finprod_eq_prod_of_mulSupport_subset _ hsub,
      ← Finset.prod_sdiff (Finset.subset_union_right (s₁ := hsupp.toFinset))]
    have hle : ∏ v ∈ (hsupp.toFinset ∪ Q) \ Q, v y ≤ 1 :=
      Finset.prod_le_one₀ (fun v _ => (hvp v).le) fun v _ => le_of_place_lem_26 v hyi
    calc (∏ v ∈ (hsupp.toFinset ∪ Q) \ Q, v y) * ∏ v ∈ Q, v y ≤ 1 * ∏ v ∈ Q, v y :=
          mul_le_mul_of_nonneg_right hle (Finset.prod_nonneg fun v _ => (hvp v).le)
      _ = ∏ v ∈ Q, v y := one_mul _
  have hI0 : 0 < ∏ w : InfinitePlace K, w y ^ w.mult :=
    Finset.prod_pos fun w _ => pow_pos (hwp w) _
  have h_step_17208 : 0 < ∏ v ∈ Q, v y := Finset.prod_pos fun v _ => hvp v
  have h1 : 1 ≤ (∏ w : InfinitePlace K, w y ^ w.mult) * ∏ v ∈ Q, v y := by
    rw [← prod_abs_eq_one hy]
    exact mul_le_mul_of_nonneg_left hfin hI0.le
  have h2 : 0 ≤ (∑ w : InfinitePlace K, (w.mult : ℝ) * Real.log (w y)) +
      ∑ v ∈ Q, Real.log (v y) := by
    have h3 := Real.log_nonneg h1
    rw [Real.log_mul hI0.ne' h_step_17208.ne', Real.log_prod (fun w _ => (pow_pos (hwp w) _).ne'),
      Real.log_prod (fun v _ => (hvp v).ne')] at h3
    simpa only [Real.log_pow] using h3
  have h4 : ∀ w : InfinitePlace K, (if P w then (w.mult : ℝ) * -Real.log (w y) else 0) +
      (w.mult : ℝ) * Real.log (w y) ≤ (w.mult : ℝ) * B := by
    intro w
    have hm : (0 : ℝ) ≤ w.mult := Nat.cast_nonneg _
    split_ifs
    · nlinarith
    · simpa using mul_le_mul_of_nonneg_left (hB w) hm
  have h5 : ∑ w : InfinitePlace K, (w.mult : ℝ) * B = (Module.finrank ℚ K : ℝ) * B := by
    rw [← Finset.sum_mul, ← Nat.cast_sum, InfinitePlace.sum_mult_eq]
  have aux_sym_10106 := Finset.sum_le_sum fun w (_ : w ∈ Finset.univ) => h4 w
  rw [Finset.sum_add_distrib, h5] at aux_sym_10106
  have h7 : ∑ v ∈ Q, -Real.log (v y) = -∑ v ∈ Q, Real.log (v y) :=
    Finset.sum_neg_distrib _
  linarith

theorem place_finrank_le_of_finset_lem_3 {R : ℕ} (L : Fin R → Fin n → K) (T : Finset (FinitePlace K))
    (h_step_14247 : InfinitePlace K → Fin n → Fin R) (aux_sym_5389 : FinitePlace K → Fin n → Fin R)
    (hF : AuxNs100 L T h_step_14247 aux_sym_5389) {x : Fin n → K} (h_step_26368 : ∀ r j, IsIntegral ℤ (L r j))
    (hxi : ∀ j, IsIntegral ℤ (x j)) (hT : ∀ v ∈ T, ∀ i, L (aux_sym_5389 v i) ⬝ᵥ x ≠ 0) {B : ℝ}
    (hB0 : 0 ≤ B) (hB : ∀ r (w : InfinitePlace K), Real.log (w (L r ⬝ᵥ x)) ≤ B) :
    -placeLogSumDef (aux_sym_10109.placeMatrixFinsetDef_3 L T h_step_14247 aux_sym_5389) (fun v i => placeLogDef_2 v (L (aux_sym_5389 v i) ⬝ᵥ x))
      (fun (w : InfinitePlace K) i => Real.log (w (L (h_step_14247 w i) ⬝ᵥ x))) ≤
        R * (Module.finrank ℚ K) * B := by
  classical
  have h_step_14833 : ∀ w, Function.Injective (h_step_14247 w) := fun w =>
    Function.Injective.of_comp (f := L) (g := h_step_14247 w) (hF.1 w).injective
  have h_step_53468 : ∀ v ∈ T, Function.Injective (aux_sym_5389 v) := fun v aux_sym_6589 =>
    Function.Injective.of_comp (f := L) (g := aux_sym_5389 v) (hF.2 v aux_sym_6589).injective
  have ha : ∀ v ∈ T, ∀ i, (placeLogDef_2 v (L (aux_sym_5389 v i) ⬝ᵥ x) : ℝ) * Real.log (placeIdealDef_2 v) ≤
      -Real.log (v (L (aux_sym_5389 v i) ⬝ᵥ x)) := fun v aux_sym_6589 i =>
    log_le_of_place_lem_7 v (hT v aux_sym_6589 i)
      (le_of_place_lem_26 v (aux_lem_24748 (h_step_26368 _) hxi))
  have aux_sym_6716 : -placeLogSumDef (aux_sym_10109.placeMatrixFinsetDef_3 L T h_step_14247 aux_sym_5389) (fun v i => placeLogDef_2 v (L (aux_sym_5389 v i) ⬝ᵥ x))
      (fun (w : InfinitePlace K) i => Real.log (w (L (h_step_14247 w i) ⬝ᵥ x))) ≤
      (∑ w : InfinitePlace K, ∑ i, (w.mult : ℝ) * -Real.log (w (L (h_step_14247 w i) ⬝ᵥ x))) +
        ∑ v ∈ T, ∑ i, -Real.log (v (L (aux_sym_5389 v i) ⬝ᵥ x)) := by
    have h1 : ∑ v ∈ T, ∑ i, (placeLogDef_2 v (L (aux_sym_5389 v i) ⬝ᵥ x) : ℝ) * Real.log (placeIdealDef_2 v) ≤
        ∑ v ∈ T, ∑ i, -Real.log (v (L (aux_sym_5389 v i) ⬝ᵥ x)) :=
      Finset.sum_le_sum fun v aux_sym_6589 => Finset.sum_le_sum fun i _ => ha v aux_sym_6589 i
    have h2 : ∑ w : InfinitePlace K, (w.mult : ℝ) * ∑ i, Real.log (w (L (h_step_14247 w i) ⬝ᵥ x)) =
        -∑ w : InfinitePlace K, ∑ i, (w.mult : ℝ) * -Real.log (w (L (h_step_14247 w i) ⬝ᵥ x)) := by
      simp only [Finset.mul_sum, mul_neg, Finset.sum_neg_distrib, neg_neg]
    simp only [placeLogSumDef, aux_sym_10109.placeMatrixFinsetDef_3]
    linarith
  have h_step_857 : ∀ w : InfinitePlace K, ∑ i, (w.mult : ℝ) * -Real.log (w (L (h_step_14247 w i) ⬝ᵥ x)) =
      ∑ r, if ∃ i, h_step_14247 w i = r then (w.mult : ℝ) * -Real.log (w (L r ⬝ᵥ x)) else 0 := fun w =>
    sum_eq_lem_646 (h_step_14247 w) (h_step_14833 w) fun r => (w.mult : ℝ) * -Real.log (w (L r ⬝ᵥ x))
  have aux_sym_10862 : ∀ v ∈ T, ∑ i, -Real.log (v (L (aux_sym_5389 v i) ⬝ᵥ x)) =
      ∑ r, if ∃ i, aux_sym_5389 v i = r then -Real.log (v (L r ⬝ᵥ x)) else 0 := fun v aux_sym_6589 =>
    sum_eq_lem_646 (aux_sym_5389 v) (h_step_53468 v aux_sym_6589) fun r => -Real.log (v (L r ⬝ᵥ x))
  rw [Finset.sum_congr rfl fun w _ => h_step_857 w, Finset.sum_congr rfl aux_sym_10862, Finset.sum_comm,
    Finset.sum_comm (s := T), ← Finset.sum_add_distrib] at aux_sym_6716
  have aux_sym_5201 : ∀ r, (∑ w : InfinitePlace K,
      if ∃ i, h_step_14247 w i = r then (w.mult : ℝ) * -Real.log (w (L r ⬝ᵥ x)) else 0) +
      ∑ v ∈ T, (if ∃ i, aux_sym_5389 v i = r then -Real.log (v (L r ⬝ᵥ x)) else 0) ≤
      (Module.finrank ℚ K : ℝ) * B := by
    intro r
    by_cases h0 : L r ⬝ᵥ x = 0
    · simp only [h0, map_zero, Real.log_zero, neg_zero, mul_zero, ite_self,
        Finset.sum_const_zero, add_zero]
      exact mul_nonneg (Nat.cast_nonneg _) hB0
    · rw [← Finset.sum_filter (s := T)]
      exact place_finrank_le_of_finset_lem_7 h0 (aux_lem_24748 (h_step_26368 r) hxi) hB0
        (fun w => hB r w) (fun w => ∃ i, h_step_14247 w i = r) _
  have h3 := Finset.sum_le_sum fun r (_ : r ∈ Finset.univ) => aux_sym_5201 r
  rw [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul] at h3
  linarith

omit [NumberField K] in
theorem lt_of_place_lem_5 (w : InfinitePlace K) {x : Fin n → K} (hx : x ≠ 0) :
    0 < placeISupDef_2 w x := by
  obtain ⟨j, hj⟩ := Function.ne_iff.mp hx
  exact lt_of_lt_of_le (InfinitePlace.pos_iff.mpr hj)
    (le_ciSup (f := fun i => w (x i)) (Finite.bddAbove_range _) j)

theorem lt_of_place_lem_16 (v : FinitePlace K) {x : Fin n → K} (hx : x ≠ 0) :
    0 < placeISupDef v x := by
  obtain ⟨j, hj⟩ := Function.ne_iff.mp hx
  exact lt_of_lt_of_le (FinitePlace.pos_iff.mpr hj)
    (le_ciSup (f := fun i => v (x i)) (Finite.bddAbove_range _) j)

theorem lt_of_place_finset_lem_2 {R : ℕ} (L : Fin R → Fin n → K) (T : Finset (FinitePlace K))
    (h_step_14247 : InfinitePlace K → Fin n → Fin R) (aux_sym_5389 : FinitePlace K → Fin n → Fin R) {x : Fin n → K}
    (hx : x ≠ 0) (hI : ∀ w i, L (h_step_14247 w i) ⬝ᵥ x ≠ 0) (hT : ∀ v ∈ T, ∀ i, L (aux_sym_5389 v i) ⬝ᵥ x ≠ 0) :
    0 < lhs L T h_step_14247 aux_sym_5389 x := by
  have h_step_27243 : ∀ v : FinitePlace K, 0 < placeISupDef v x := fun v => lt_of_place_lem_16 v hx
  unfold lhs
  exact mul_pos (Finset.prod_pos fun w _ => Finset.prod_pos fun i _ =>
      pow_pos (div_pos (InfinitePlace.pos_iff.mpr (hI w i)) (lt_of_place_lem_5 w hx)) _)
    (Finset.prod_pos fun v aux_sym_6589 => Finset.prod_pos fun i _ =>
      div_pos (FinitePlace.pos_iff.mpr (hT v aux_sym_6589 i)) (h_step_27243 v))

theorem place_log_mem_of_finset_lem {R : ℕ} (L : Fin R → Fin n → K) (T : Finset (FinitePlace K))
    (h_step_14247 : InfinitePlace K → Fin n → Fin R) (aux_sym_5389 : FinitePlace K → Fin n → Fin R) {x : Fin n → K}
    (hx : x ≠ 0) (hI : ∀ w i, L (h_step_14247 w i) ⬝ᵥ x ≠ 0) (hT : ∀ v ∈ T, ∀ i, L (aux_sym_5389 v i) ⬝ᵥ x ≠ 0) :
    Real.log (lhs L T h_step_14247 aux_sym_5389 x) =
      (∑ w : InfinitePlace K,
        (w.mult : ℝ) * ∑ i, (Real.log (w (L (h_step_14247 w i) ⬝ᵥ x)) - Real.log (placeISupDef_2 w x))) +
        ∑ v ∈ T, ∑ i, (Real.log (v (L (aux_sym_5389 v i) ⬝ᵥ x)) - Real.log (placeISupDef v x)) := by
  have hnI : ∀ w : InfinitePlace K, 0 < placeISupDef_2 w x := fun w => lt_of_place_lem_5 w hx
  have h_step_27243 : ∀ v : FinitePlace K, 0 < placeISupDef v x := fun v => lt_of_place_lem_16 v hx
  have aux_sym_6695 : ∀ w i, 0 < (w (L (h_step_14247 w i) ⬝ᵥ x) / placeISupDef_2 w x) ^ w.mult := fun w i =>
    pow_pos (div_pos (InfinitePlace.pos_iff.mpr (hI w i)) (hnI w)) _
  have aux_sym_6514 : ∀ v ∈ T, ∀ i, 0 < v (L (aux_sym_5389 v i) ⬝ᵥ x) / placeISupDef v x := fun v aux_sym_6589 i =>
    div_pos (FinitePlace.pos_iff.mpr (hT v aux_sym_6589 i)) (h_step_27243 v)
  unfold lhs
  rw [Real.log_mul (Finset.prod_pos fun w _ => Finset.prod_pos fun i _ => aux_sym_6695 w i).ne'
      (Finset.prod_pos fun v aux_sym_6589 => Finset.prod_pos fun i _ => aux_sym_6514 v aux_sym_6589 i).ne',
    Real.log_prod (fun w _ => (Finset.prod_pos fun i _ => aux_sym_6695 w i).ne'),
    Real.log_prod (fun v aux_sym_6589 => (Finset.prod_pos fun i _ => aux_sym_6514 v aux_sym_6589 i).ne')]
  congr 1
  · refine Finset.sum_congr rfl fun w _ => ?_
    rw [Real.log_prod (fun i _ => (aux_sym_6695 w i).ne'), Finset.mul_sum]
    refine Finset.sum_congr rfl fun i _ => ?_
    rw [Real.log_pow, Real.log_div (InfinitePlace.pos_iff.mpr (hI w i)).ne' (hnI w).ne']
  · refine Finset.sum_congr rfl fun v aux_sym_6589 => ?_
    rw [Real.log_prod (fun i _ => (aux_sym_6514 v aux_sym_6589 i).ne')]
    refine Finset.sum_congr rfl fun i _ => ?_
    rw [Real.log_div (FinitePlace.pos_iff.mpr (hT v aux_sym_6589 i)).ne' (h_step_27243 v).ne']

omit [NumberField K] in
theorem eq_of_place_lem_54 (w : InfinitePlace K) (m : ℕ) : w (m : K) = m := by
  rw [← InfinitePlace.norm_embedding_eq, map_natCast, Complex.norm_natCast]

omit [NumberField K] in
theorem aux_lem_16456 (m : ℕ) : IsIntegral ℤ (m : K) := by
  simpa using (isIntegral_algebraMap : IsIntegral ℤ (algebraMap ℤ K (m : ℤ)))

theorem place_finrank_le_of_finset_lem_4 {R : ℕ} (L L' : Fin R → Fin n → K) (m : Fin R → ℕ)
    (hL' : ∀ r j, L' r j = (m r : K) * L r j) (T : Finset (FinitePlace K))
    (h_step_14247 : InfinitePlace K → Fin n → Fin R) (aux_sym_5389 : FinitePlace K → Fin n → Fin R) {x : Fin n → K}
    (hx : x ≠ 0) (hxi : ∀ j, IsIntegral ℤ (x j)) (hm : ∀ r, 0 < m r) {c : ℝ}
    (hc : ∀ r, Real.log (m r) ≤ c) (hI : ∀ w i, L (h_step_14247 w i) ⬝ᵥ x ≠ 0)
    (hT : ∀ v ∈ T, ∀ i, L (aux_sym_5389 v i) ⬝ᵥ x ≠ 0) :
    placeLogSumDef (aux_sym_10109.placeMatrixFinsetDef_3 L' T h_step_14247 aux_sym_5389) (fun v i => placeLogDef_2 v (L' (aux_sym_5389 v i) ⬝ᵥ x))
        (fun (w : InfinitePlace K) i => Real.log (w (L' (h_step_14247 w i) ⬝ᵥ x))) ≤
      Real.log (lhs L T h_step_14247 aux_sym_5389 x) + n * ∑ w : InfinitePlace K, (w.mult : ℝ) * Real.log (placeISupDef_2 w x) +
        n * Real.log (placeIdealFinsetDef T) + n * Module.finrank ℚ K * c := by
  have hnI : ∀ w : InfinitePlace K, 0 < placeISupDef_2 w x := fun w => lt_of_place_lem_5 w hx
  have h_step_27243 : ∀ v : FinitePlace K, 0 < placeISupDef v x := fun v => lt_of_place_lem_16 v hx
  have h_step_18964 : ∀ v : FinitePlace K, placeISupDef v x ≤ 1 := fun v =>
    Real.iSup_le (fun j => le_of_place_lem_26 v (hxi j)) zero_le_one
  have h_step_16954 : ∀ r, L' r ⬝ᵥ x = (m r : K) * (L r ⬝ᵥ x) := by
    intro r
    simp only [dotProduct, hL', Finset.mul_sum, mul_assoc]
  have h_step_50450 : ∀ r, (m r : K) ≠ 0 := fun r => by exact_mod_cast (hm r).ne'
  have aux_sym_9569 : ∀ w : InfinitePlace K, (w.mult : ℝ) * ∑ i, Real.log (w (L' (h_step_14247 w i) ⬝ᵥ x)) ≤
      (w.mult : ℝ) * ∑ i, (Real.log (w (L (h_step_14247 w i) ⬝ᵥ x)) - Real.log (placeISupDef_2 w x)) +
        (w.mult : ℝ) * (n * (Real.log (placeISupDef_2 w x) + c)) := by
    intro w
    have h1 : ∑ i, Real.log (w (L' (h_step_14247 w i) ⬝ᵥ x)) ≤
        ∑ i, ((Real.log (w (L (h_step_14247 w i) ⬝ᵥ x)) - Real.log (placeISupDef_2 w x)) +
          (Real.log (placeISupDef_2 w x) + c)) := by
      refine Finset.sum_le_sum fun i _ => ?_
      have hm0 : (0 : ℝ) < m (h_step_14247 w i) := by exact_mod_cast hm _
      rw [h_step_16954, map_mul, eq_of_place_lem_54,
        Real.log_mul hm0.ne' (InfinitePlace.pos_iff.mpr (hI w i)).ne']
      linarith [hc (h_step_14247 w i)]
    rw [Finset.sum_add_distrib, Finset.sum_const, Finset.card_univ, Fintype.card_fin,
      nsmul_eq_mul] at h1
    rw [← mul_add]
    exact mul_le_mul_of_nonneg_left h1 (Nat.cast_nonneg _)
  have aux_sym_2167 : ∀ v ∈ T, -∑ i, (placeLogDef_2 v (L' (aux_sym_5389 v i) ⬝ᵥ x) : ℝ) * Real.log (placeIdealDef_2 v) ≤
      ∑ i, (Real.log (v (L (aux_sym_5389 v i) ⬝ᵥ x)) - Real.log (placeISupDef v x)) + n * Real.log (placeIdealDef_2 v) := by
    intro v aux_sym_6589
    have h1 : ∀ i, -((placeLogDef_2 v (L' (aux_sym_5389 v i) ⬝ᵥ x) : ℝ) * Real.log (placeIdealDef_2 v)) ≤
        (Real.log (v (L (aux_sym_5389 v i) ⬝ᵥ x)) - Real.log (placeISupDef v x)) + Real.log (placeIdealDef_2 v) := by
      intro i
      have hy : 0 < v (L (aux_sym_5389 v i) ⬝ᵥ x) := FinitePlace.pos_iff.mpr (hT v aux_sym_6589 i)
      have hy' : 0 < v (L' (aux_sym_5389 v i) ⬝ᵥ x) := by
        rw [h_step_16954]
        exact FinitePlace.pos_iff.mpr (mul_ne_zero (h_step_50450 _) (hT v aux_sym_6589 i))
      have hle : v (L' (aux_sym_5389 v i) ⬝ᵥ x) ≤ v (L (aux_sym_5389 v i) ⬝ᵥ x) := by
        rw [h_step_16954, map_mul]
        exact mul_le_of_le_one_left (apply_nonneg v _)
          (le_of_place_lem_26 v (aux_lem_16456 _))
      have h2 := log_le_of_place_lem_24 v (L' (aux_sym_5389 v i) ⬝ᵥ x)
      have h3 := Real.log_le_log hy' hle
      have h4 := Real.log_nonpos (h_step_27243 v).le (h_step_18964 v)
      linarith
    calc -∑ i, (placeLogDef_2 v (L' (aux_sym_5389 v i) ⬝ᵥ x) : ℝ) * Real.log (placeIdealDef_2 v)
        = ∑ i, -((placeLogDef_2 v (L' (aux_sym_5389 v i) ⬝ᵥ x) : ℝ) * Real.log (placeIdealDef_2 v)) :=
          (Finset.sum_neg_distrib _).symm
      _ ≤ ∑ i, ((Real.log (v (L (aux_sym_5389 v i) ⬝ᵥ x)) - Real.log (placeISupDef v x)) + Real.log (placeIdealDef_2 v)) :=
          Finset.sum_le_sum fun i _ => h1 i
      _ = ∑ i, (Real.log (v (L (aux_sym_5389 v i) ⬝ᵥ x)) - Real.log (placeISupDef v x)) + n * Real.log (placeIdealDef_2 v) := by
          rw [Finset.sum_add_distrib, Finset.sum_const, Finset.card_univ, Fintype.card_fin,
            nsmul_eq_mul]
  have aux_sym_2220 := Finset.sum_le_sum fun w (_ : w ∈ Finset.univ) => aux_sym_9569 w
  have aux_sym_8367 := Finset.sum_le_sum aux_sym_2167
  rw [Finset.sum_add_distrib] at aux_sym_2220 aux_sym_8367
  rw [Finset.sum_neg_distrib] at aux_sym_8367
  have e1 : ∑ w : InfinitePlace K, (w.mult : ℝ) * (n * (Real.log (placeISupDef_2 w x) + c)) =
      n * ∑ w : InfinitePlace K, (w.mult : ℝ) * Real.log (placeISupDef_2 w x) +
        n * Module.finrank ℚ K * c := by
    have e2 : ∀ w : InfinitePlace K, (w.mult : ℝ) * (n * (Real.log (placeISupDef_2 w x) + c)) =
        n * ((w.mult : ℝ) * Real.log (placeISupDef_2 w x)) + n * c * (w.mult : ℝ) := fun w => by ring
    rw [Finset.sum_congr rfl fun w _ => e2 w, Finset.sum_add_distrib, ← Finset.mul_sum,
      ← Finset.mul_sum, ← Nat.cast_sum, InfinitePlace.sum_mult_eq]
    ring
  have aux_sym_7858 : ∑ v ∈ T, (n : ℝ) * Real.log (placeIdealDef_2 v) = n * Real.log (placeIdealFinsetDef T) := by
    have aux_sym_6595 : placeIdealFinsetDef T = ∏ v ∈ T, placeIdealDef_2 v := rfl
    rw [← Finset.mul_sum, aux_sym_6595,
      Real.log_prod fun v _ => (lt_of_lt_of_le two_pos (le_of_place_lem_31 v)).ne']
  have aux_sym_755 := place_log_mem_of_finset_lem L T h_step_14247 aux_sym_5389 hx hI hT
  simp only [placeLogSumDef, aux_sym_10109.placeMatrixFinsetDef_3]
  rw [e1] at aux_sym_2220
  rw [aux_sym_7858] at aux_sym_8367
  linarith

end aux_sym_4781.AuxNs4098
