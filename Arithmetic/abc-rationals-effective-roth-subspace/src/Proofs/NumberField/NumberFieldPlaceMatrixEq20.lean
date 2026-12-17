import Proofs.NumberField.NumberFieldPlaceMatrixLe49
section

noncomputable section
namespace aux_sym_4781.AuxNs4098
open aux_sym_5167 aux_sym_5167.AuxNs191 aux_sym_5167.AuxNs191.AuxNs380
open _root_.NumberField Matrix

variable {K : Type} [Field K] [NumberField K] {n : ℕ}

theorem log_eq_of_place_lem (v : FinitePlace K) {y : K} (hy : y ≠ 0) (hyi : IsIntegral ℤ y) :
    (placeLogDef_2 v y : ℝ) * Real.log (placeIdealDef_2 v) = -Real.log (v y) := by
  have hx : (⟨y, hyi⟩ : 𝓞 K) ≠ 0 := fun h => hy (by
    have h1 : y = ((0 : 𝓞 K) : K) := congrArg (fun z : 𝓞 K => (z : K)) h
    simpa using h1)
  obtain ⟨m, he⟩ : ∃ m : ℕ, v y * placeIdealDef_2 v ^ m = 1 := ⟨_, by
    have h := FinitePlace.apply_mul_absNorm_pow_eq_one v hx
    push_cast at h
    exact h⟩
  have hN : 0 < Real.log (placeIdealDef_2 v) := Real.log_pos (by linarith [le_of_place_lem_31 v])
  have aux_sym_6804 : 0 < placeIdealDef_2 v := by linarith [le_of_place_lem_31 v]
  have h_step_33717 : 0 < v y := FinitePlace.pos_iff.mpr hy
  have aux_sym_6589 : Real.log (v y) = -((m : ℝ) * Real.log (placeIdealDef_2 v)) := by
    have h1 := congrArg Real.log he
    rw [Real.log_mul h_step_33717.ne' (pow_pos aux_sym_6804 m).ne', Real.log_pow, Real.log_one] at h1
    linarith
  have hk : placeLogDef_2 v y = m := by
    unfold placeLogDef_2
    rw [aux_sym_6589, neg_neg, mul_div_cancel_right₀ _ hN.ne']
    exact Nat.floor_natCast m
  rw [hk, aux_sym_6589, neg_neg]

theorem place_finrank_le_of_finset_lem_5 {R : ℕ} (L L' : Fin R → Fin n → K) (m : Fin R → ℕ)
    (hL' : ∀ r j, L' r j = (m r : K) * L r j) (h_step_3833 : ∀ r j, IsIntegral ℤ (L' r j))
    (T : Finset (FinitePlace K))
    (h_step_14247 : InfinitePlace K → Fin n → Fin R) (aux_sym_5389 : FinitePlace K → Fin n → Fin R) {x : Fin n → K}
    (hx : x ≠ 0) (hxi : ∀ j, IsIntegral ℤ (x j)) (hm : ∀ r, 0 < m r) {c : ℝ}
    (hc : ∀ r, Real.log (m r) ≤ c) (hI : ∀ w i, L (h_step_14247 w i) ⬝ᵥ x ≠ 0)
    (hT : ∀ v ∈ T, ∀ i, L (aux_sym_5389 v i) ⬝ᵥ x ≠ 0) :
    placeLogSumDef (aux_sym_10109.placeMatrixFinsetDef_3 L' T h_step_14247 aux_sym_5389) (fun v i => placeLogDef_2 v (L' (aux_sym_5389 v i) ⬝ᵥ x))
        (fun (w : InfinitePlace K) i => Real.log (w (L' (h_step_14247 w i) ⬝ᵥ x))) ≤
      Real.log (lhs L T h_step_14247 aux_sym_5389 x) + n * ∑ w : InfinitePlace K, (w.mult : ℝ) * Real.log (placeISupDef_2 w x) +
        n * Module.finrank ℚ K * c := by
  have h_step_27243 : ∀ v : FinitePlace K, 0 < placeISupDef v x := fun v => lt_of_place_lem_16 v hx
  have h_step_18964 : ∀ v : FinitePlace K, placeISupDef v x ≤ 1 := fun v =>
    Real.iSup_le (fun j => le_of_place_lem_26 v (hxi j)) zero_le_one
  have h_step_50450 : ∀ r, (m r : K) ≠ 0 := fun r => by exact_mod_cast (hm r).ne'
  have h_step_16954 : ∀ r, L' r ⬝ᵥ x = (m r : K) * (L r ⬝ᵥ x) := by
    intro r
    simp only [dotProduct, hL', Finset.mul_sum, mul_assoc]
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
      ∑ i, (Real.log (v (L (aux_sym_5389 v i) ⬝ᵥ x)) - Real.log (placeISupDef v x)) := by
    intro v aux_sym_6589
    rw [← Finset.sum_neg_distrib]
    refine Finset.sum_le_sum fun i _ => ?_
    have hy : 0 < v (L (aux_sym_5389 v i) ⬝ᵥ x) := FinitePlace.pos_iff.mpr (hT v aux_sym_6589 i)
    have hy0 : L' (aux_sym_5389 v i) ⬝ᵥ x ≠ 0 := by
      rw [h_step_16954]
      exact mul_ne_zero (h_step_50450 _) (hT v aux_sym_6589 i)
    have hy' : 0 < v (L' (aux_sym_5389 v i) ⬝ᵥ x) := FinitePlace.pos_iff.mpr hy0
    have hle : v (L' (aux_sym_5389 v i) ⬝ᵥ x) ≤ v (L (aux_sym_5389 v i) ⬝ᵥ x) := by
      rw [h_step_16954, map_mul]
      exact mul_le_of_le_one_left (apply_nonneg v _)
        (le_of_place_lem_26 v (aux_lem_16456 _))
    have h2 := log_eq_of_place_lem v hy0 (aux_lem_24748 (fun j => h_step_3833 _ j) hxi)
    have h3 := Real.log_le_log hy' hle
    have h4 := Real.log_nonpos (h_step_27243 v).le (h_step_18964 v)
    linarith
  have aux_sym_2220 := Finset.sum_le_sum fun w (_ : w ∈ Finset.univ) => aux_sym_9569 w
  have aux_sym_8367 := Finset.sum_le_sum aux_sym_2167
  rw [Finset.sum_add_distrib] at aux_sym_2220
  rw [Finset.sum_neg_distrib] at aux_sym_8367
  have e1 : ∑ w : InfinitePlace K, (w.mult : ℝ) * (n * (Real.log (placeISupDef_2 w x) + c)) =
      n * ∑ w : InfinitePlace K, (w.mult : ℝ) * Real.log (placeISupDef_2 w x) +
        n * Module.finrank ℚ K * c := by
    have e2 : ∀ w : InfinitePlace K, (w.mult : ℝ) * (n * (Real.log (placeISupDef_2 w x) + c)) =
        n * ((w.mult : ℝ) * Real.log (placeISupDef_2 w x)) + n * c * (w.mult : ℝ) := fun w => by ring
    rw [Finset.sum_congr rfl fun w _ => e2 w, Finset.sum_add_distrib, ← Finset.mul_sum,
      ← Finset.mul_sum, ← Nat.cast_sum, InfinitePlace.sum_mult_eq]
    ring
  have aux_sym_755 := place_log_mem_of_finset_lem L T h_step_14247 aux_sym_5389 hx hI hT
  simp only [placeLogSumDef, aux_sym_10109.placeMatrixFinsetDef_3]
  rw [e1] at aux_sym_2220
  linarith

end aux_sym_4781.AuxNs4098
