import Proofs.NumberField.NumberFieldPlaceMatrixLe45
import Proofs.NumberField.NumberFieldPlaceIdealLe15
section

noncomputable section
namespace aux_sym_4781.AuxNs4098
open aux_sym_5167 aux_sym_5167.AuxNs191 aux_sym_5167.AuxNs191.AuxNs380
open _root_.NumberField

def auxDef_11959 (n q : ℕ) : ℕ := 2 * (n + 1).factorial * q ^ (n + 2)

private theorem log_le_lem_689 {n q : ℕ} (hn : 1 ≤ n) (hnq : n ≤ q) {h : ℝ} (hh : 0 ≤ h) :
    ((n : ℝ) + ((q - n : ℕ) : ℝ) * ((n : ℝ) + 1)) * (q * h) +
      ((q - n : ℕ) : ℝ) * Real.log ((n : ℝ) * n.factorial) +
      ((q - n : ℕ) : ℝ) * ((q : ℝ) ^ n * (Real.log n.factorial + n * (q * h))) ≤
    (auxDef_11959 n q : ℝ) * (1 + h) := by
  have hm : ((q - n : ℕ) : ℝ) = q - n := Nat.cast_sub hnq
  have hn1 : (1 : ℝ) ≤ n := by exact_mod_cast hn
  have aux_sym_1386 : (1 : ℝ) ≤ q := by exact_mod_cast hn.trans hnq
  have h_step_41239 : (n : ℝ) ≤ q := by exact_mod_cast hnq
  have h_step_8187 : (1 : ℝ) ≤ (q : ℝ) ^ n := one_le_pow₀ aux_sym_1386
  have h_step_37172 : (1 : ℝ) ≤ n.factorial := by
      exact_mod_cast Nat.one_le_iff_ne_zero.mpr (Nat.factorial_ne_zero n)
  have hF : ((n + 1).factorial : ℝ) = ((n : ℝ) + 1) * n.factorial := by
    rw [Nat.factorial_succ]; push_cast; ring
  set F : ℝ := ((n + 1).factorial : ℝ) with h_step_29193
  set Q : ℝ := (q : ℝ) ^ n with h_step_49587
  have hC : (auxDef_11959 n q : ℝ) = 2 * F * (Q * (q : ℝ) ^ 2) := by
    simp only [auxDef_11959, h_step_29193, h_step_49587]
    push_cast
    ring
  have h_step_27243 : (n : ℝ) + 1 ≤ F := by rw [hF]; nlinarith
  have h_step_1937 : (n : ℝ) ≤ F := by linarith
  have h_step_20863 : (n.factorial : ℝ) ≤ F := by rw [hF]; nlinarith
  have h_step_21112 : (n : ℝ) * n.factorial ≤ F := by rw [hF]; nlinarith
  have hF0 : 0 ≤ F := by linarith
  have aux_sym_2961 : Real.log ((n : ℝ) * n.factorial) ≤ F := by
    have := Real.log_le_sub_one_of_pos (by positivity : (0 : ℝ) < (n : ℝ) * n.factorial)
    linarith
  have h_step_33329 : 0 ≤ Real.log ((n : ℝ) * n.factorial) := Real.log_nonneg
      (one_le_mul_of_one_le_of_one_le hn1 h_step_37172)
  have aux_sym_7560 : Real.log n.factorial ≤ F := by
    have := Real.log_le_sub_one_of_pos (by positivity : (0 : ℝ) < n.factorial)
    linarith
  have h_step_24669 : 0 ≤ Real.log n.factorial := Real.log_nonneg h_step_37172
  have hm0 : 0 ≤ ((q - n : ℕ) : ℝ) := Nat.cast_nonneg _
  have aux_sym_1714 : ((q - n : ℕ) : ℝ) ≤ q := by rw [hm]; linarith
  have h_step_55426 : (q : ℝ) ≤ (q : ℝ) ^ 2 := by nlinarith
  have h_step_19629 : 0 ≤ (q : ℝ) * h := mul_nonneg (by linarith) hh
  have hQq : (q : ℝ) ≤ Q * (q : ℝ) ^ 2 := by nlinarith
  have aux_sym_9572 : ((n : ℝ) + ((q - n : ℕ) : ℝ) * ((n : ℝ) + 1)) * (q * h) ≤ F * (Q * (q : ℝ) ^
      2) * h := by
    have ha : (n : ℝ) + ((q - n : ℕ) : ℝ) * ((n : ℝ) + 1) ≤ q * ((n : ℝ) + 1) := by
        rw [hm]; nlinarith
    have h_step_43176 : (n : ℝ) + 1 ≤ F * Q := by nlinarith
    calc _ ≤ (q * ((n : ℝ) + 1)) * (q * h) := mul_le_mul_of_nonneg_right ha h_step_19629
      _ = ((n : ℝ) + 1) * ((q : ℝ) ^ 2 * h) := by ring
      _ ≤ (F * Q) * ((q : ℝ) ^ 2 * h) := mul_le_mul_of_nonneg_right h_step_43176 (mul_nonneg (sq_nonneg _)
          hh)
      _ = F * (Q * (q : ℝ) ^ 2) * h := by ring
  have aux_sym_10464 : ((q - n : ℕ) : ℝ) * Real.log ((n : ℝ) * n.factorial) ≤ F * (Q * (q : ℝ) ^ 2) := by
    calc _ ≤ (q : ℝ) * F := mul_le_mul aux_sym_1714 aux_sym_2961 h_step_33329 (by linarith)
      _ = F * q := by ring
      _ ≤ F * (Q * (q : ℝ) ^ 2) := mul_le_mul_of_nonneg_left hQq hF0
  have aux_sym_9278 : ((q - n : ℕ) : ℝ) * ((q : ℝ) ^ n * (Real.log n.factorial + n * (q * h))) ≤
      F * (Q * (q : ℝ) ^ 2) + F * (Q * (q : ℝ) ^ 2) * h := by
    have aux_sym_7472 : Real.log n.factorial + n * (q * h) ≤ F + F * (q * h) :=
      add_le_add aux_sym_7560 (mul_le_mul_of_nonneg_right h_step_1937 h_step_19629)
    have h_step_5343 : 0 ≤ Real.log n.factorial + n * (q * h) := add_nonneg h_step_24669 (mul_nonneg (by
        linarith) h_step_19629)
    calc _ ≤ (q : ℝ) * (Q * (F + F * (q * h))) :=
          mul_le_mul aux_sym_1714 (mul_le_mul_of_nonneg_left aux_sym_7472 (by linarith)) (mul_nonneg (by linarith)
              h_step_5343) (by linarith)
      _ = F * (Q * q) + F * (Q * q ^ 2) * h := by ring
      _ ≤ F * (Q * (q : ℝ) ^ 2) + F * (Q * (q : ℝ) ^ 2) * h := by
          have : Q * q ≤ Q * (q : ℝ) ^ 2 := mul_le_mul_of_nonneg_left h_step_55426 (by linarith)
          nlinarith
  rw [hC]
  nlinarith

theorem aux_lem_17043 : numberFieldPlaceFinrankDef_56 auxDef_11959 := by
  classical
  intro K _ _ n q L hn hnq hgen x hx h_step_18414
  have aux_sym_6653 : (0 : ℝ) < (Module.finrank ℚ K : ℝ) := by exact_mod_cast Module.finrank_pos
  have h_step_55843 : n ≤ q := le_of_lt hnq
  have h_step_14704 : ∀ j, L j ≠ 0 := fun j h => h_step_18414 j (by rw [h, zero_dotProduct])
  have h_step_5457 : ∑ w : InfinitePlace K, (w.mult : ℝ) = (Module.finrank ℚ K : ℝ) := by
    exact_mod_cast InfinitePlace.sum_mult_eq
  have aux_sym_6395 : ∀ s : Fin n → Fin q, Function.Injective s → (Matrix.of fun i j => L (s i)
      j).det ≠ 0 := by
    intro s hs
    have h : IsUnit (Matrix.of fun i j => L (s i) j) :=
      Matrix.linearIndependent_rows_iff_isUnit.mp (hgen s hs)
    exact ((Matrix.isUnit_iff_isUnit_det _).mp h).ne_zero
  set E : Finset K := Finset.univ.image x ∪ Finset.univ.image (fun p : Fin q × Fin n => L p.1 p.2) ∪
    Finset.univ.image (fun j => L j ⬝ᵥ x) ∪
    Finset.univ.image (fun (s : Fin n → Fin q) => (Matrix.of fun i j => L (s i) j).det) with hE
  have h_step_21607 : (⋃ z ∈ ((E.filter (· ≠ 0) : Finset K) : Set K),
      Function.mulSupport fun v : FinitePlace K => v z).Finite :=
    Set.Finite.biUnion (Finset.finite_toSet _) fun z hz =>
      FinitePlace.hasFiniteMulSupport (Finset.mem_filter.mp (Finset.mem_coe.mp hz)).2
  set U : Finset (FinitePlace K) := h_step_21607.toFinset with hU
  have h_step_37940 : ∀ z ∈ E, z ≠ 0 → ∀ v, v ∉ U → v z = 1 := by
    intro z hz h_step_18726 v aux_sym_6589
    by_contra h
    exact aux_sym_6589 (h_step_21607.mem_toFinset.mpr
      (Set.mem_biUnion (Finset.mem_coe.mpr (Finset.mem_filter.mpr ⟨hz, h_step_18726⟩)) h))
  have hUx : ∀ i, x i ≠ 0 → ∀ v, v ∉ U → v (x i) = 1 := fun i =>
    h_step_37940 _ (by
            rw [hE]; exact Finset.mem_union_left _ (Finset.mem_union_left _ (Finset.mem_union_left _
      (Finset.mem_image_of_mem x (Finset.mem_univ i)))))
  have h_step_47652 : ∀ j i, L j i ≠ 0 → ∀ v, v ∉ U → v (L j i) = 1 := fun j i =>
    h_step_37940 _ (by
            rw [hE]; exact Finset.mem_union_left _ (Finset.mem_union_left _ (Finset.mem_union_right _
      (Finset.mem_image_of_mem (fun p : Fin q × Fin n => L p.1 p.2) (Finset.mem_univ (j, i))))))
  have h_step_55041 : ∀ j, ∀ v, v ∉ U → v (L j ⬝ᵥ x) = 1 := fun j =>
    h_step_37940 _ (by rw [hE]; exact Finset.mem_union_left _ (Finset.mem_union_right _
      (Finset.mem_image_of_mem (fun j => L j ⬝ᵥ x) (Finset.mem_univ j)))) (h_step_18414 j)
  have aux_sym_6465 : ∀ s : Fin n → Fin q, (Matrix.of fun i j => L (s i) j).det ≠ 0 → ∀ v, v ∉ U →
      v (Matrix.of fun i j => L (s i) j).det = 1 := fun s =>
    h_step_37940 _ (by
      rw [hE]
      exact Finset.mem_union_right _
        (Finset.mem_image_of_mem (fun (s : Fin n → Fin q) => (Matrix.of fun i j => L (s i) j).det)
          (Finset.mem_univ s)))
  have h_step_38699 : ∀ {m : ℕ} (y : Fin m → K), y ≠ 0 → ∀ w : InfinitePlace K, 0 < placeISupDef_2 w y := by
    intro m y hy w
    obtain ⟨i, hi⟩ := Function.ne_iff.mp hy
    exact (InfinitePlace.pos_iff.mpr hi).trans_le (le_ciSup (Finite.bddAbove_range (fun i => w (y
        i))) i)
  have h_step_971 : ∀ {m : ℕ} (y : Fin m → K), y ≠ 0 → ∀ v : FinitePlace K, 0 < placeISupDef v y := by
    intro m y hy v
    obtain ⟨i, hi⟩ := Function.ne_iff.mp hy
    exact (FinitePlace.pos_iff.mpr hi).trans_le (le_ciSup (Finite.bddAbove_range (fun i => v (y
        i))) i)
  have hxU : ∀ v, v ∉ U → placeISupDef v x = 1 := fun v aux_sym_6589 =>
    eq_of_place_lem_24 hx v fun i h => hUx i h v aux_sym_6589
  have hLU : ∀ v, v ∉ U → ∀ j, placeISupDef v (L j) = 1 := fun v aux_sym_6589 j =>
    eq_of_place_lem_24 (h_step_14704 j) v fun i h => h_step_47652 j i h v aux_sym_6589
  have aux_sym_989 : ∀ v : FinitePlace K,
      0 ≤ (n.choose 2 : ℝ) * Real.log (Ideal.absNorm v.maximalIdeal.asIdeal : ℝ) := fun v =>
    mul_nonneg (Nat.cast_nonneg _) (Real.log_nonneg (by
      exact_mod_cast Nat.one_le_iff_ne_zero.mpr (Ideal.absNorm_eq_zero_iff.not.mpr
          v.maximalIdeal.ne_bot)))
  have h_step_30519 : ∀ v, v ∉ U →
      ∑ j : Fin q, Real.log (placeISupDef v x * placeISupDef v (L j) / v (L j ⬝ᵥ x)) = 0 := by
    intro v aux_sym_6589
    refine Finset.sum_eq_zero fun j _ => ?_
    rw [hxU v aux_sym_6589, hLU v aux_sym_6589 j, h_step_55041 j v aux_sym_6589]
    norm_num
  set T : Finset (FinitePlace K) := U.filter fun v =>
    (n.choose 2 : ℝ) * Real.log (Ideal.absNorm v.maximalIdeal.asIdeal : ℝ) <
      ∑ j : Fin q, Real.log (placeISupDef v x * placeISupDef v (L j) / v (L j ⬝ᵥ x)) with hT
  have h_step_29166 : placeFinrankIdealDef L x * (Module.finrank ℚ K : ℝ) =
      ∑ v ∈ U, min ((n.choose 2 : ℝ) * Real.log (Ideal.absNorm v.maximalIdeal.asIdeal : ℝ))
        (∑ j : Fin q, Real.log (placeISupDef v x * placeISupDef v (L j) / v (L j ⬝ᵥ x))) := by
    unfold placeFinrankIdealDef
    rw [div_mul_cancel₀ _ aux_sym_6653.ne']
    refine finsum_eq_sum_of_support_subset _ fun v aux_sym_6589 => ?_
    by_contra h
    apply aux_sym_6589
    show min _ _ = 0
    rw [h_step_30519 v fun h' => h (Finset.mem_coe.mpr h'), min_eq_right (aux_sym_989 v)]
  have h_step_8625 : Real.log (placeIdealFinsetDef T) = ∑ v ∈ T, Real.log (Ideal.absNorm v.maximalIdeal.asIdeal :
      ℝ) := by
    unfold placeIdealFinsetDef
    exact Real.log_prod fun v _ => Nat.cast_ne_zero.mpr (Ideal.absNorm_eq_zero_iff.not.mpr
        v.maximalIdeal.ne_bot)
  have h_step_25294 : ∑ v ∈ U, ∑ j : Fin q, Real.log (placeISupDef v x * placeISupDef v (L j) / v (L j ⬝ᵥ x)) =
      ∑ v ∈ T, ∑ j : Fin q, Real.log (placeISupDef v x * placeISupDef v (L j) / v (L j ⬝ᵥ x)) +
        (placeFinrankIdealDef L x * (Module.finrank ℚ K : ℝ) - (n.choose 2 : ℝ) * Real.log (placeIdealFinsetDef T)) := by
    rw [h_step_29166, h_step_8625, Finset.mul_sum]
    have h1 := Finset.sum_filter_add_sum_filter_not U (fun v =>
      (n.choose 2 : ℝ) * Real.log (Ideal.absNorm v.maximalIdeal.asIdeal : ℝ) <
        ∑ j : Fin q, Real.log (placeISupDef v x * placeISupDef v (L j) / v (L j ⬝ᵥ x)))
      (fun v => ∑ j : Fin q, Real.log (placeISupDef v x * placeISupDef v (L j) / v (L j ⬝ᵥ x)))
    have h2 := Finset.sum_filter_add_sum_filter_not U (fun v =>
      (n.choose 2 : ℝ) * Real.log (Ideal.absNorm v.maximalIdeal.asIdeal : ℝ) <
        ∑ j : Fin q, Real.log (placeISupDef v x * placeISupDef v (L j) / v (L j ⬝ᵥ x)))
      (fun v => min ((n.choose 2 : ℝ) * Real.log (Ideal.absNorm v.maximalIdeal.asIdeal : ℝ))
        (∑ j : Fin q, Real.log (placeISupDef v x * placeISupDef v (L j) / v (L j ⬝ᵥ x))))
    rw [← hT] at h1 h2
    have h3 : ∑ v ∈ T, min ((n.choose 2 : ℝ) * Real.log (Ideal.absNorm v.maximalIdeal.asIdeal : ℝ))
        (∑ j : Fin q, Real.log (placeISupDef v x * placeISupDef v (L j) / v (L j ⬝ᵥ x))) =
        ∑ v ∈ T, (n.choose 2 : ℝ) * Real.log (Ideal.absNorm v.maximalIdeal.asIdeal : ℝ) :=
      Finset.sum_congr rfl fun v aux_sym_6589 => by
        rw [hT] at aux_sym_6589
        exact min_eq_left (le_of_lt (Finset.mem_filter.mp aux_sym_6589).2)
    have h4 : ∑ v ∈ U.filter (fun v => ¬ ((n.choose 2 : ℝ) * Real.log (Ideal.absNorm
        v.maximalIdeal.asIdeal : ℝ) <
        ∑ j : Fin q, Real.log (placeISupDef v x * placeISupDef v (L j) / v (L j ⬝ᵥ x)))),
        min ((n.choose 2 : ℝ) * Real.log (Ideal.absNorm v.maximalIdeal.asIdeal : ℝ))
          (∑ j : Fin q, Real.log (placeISupDef v x * placeISupDef v (L j) / v (L j ⬝ᵥ x))) =
        ∑ v ∈ U.filter (fun v => ¬ ((n.choose 2 : ℝ) * Real.log (Ideal.absNorm
            v.maximalIdeal.asIdeal : ℝ) <
        ∑ j : Fin q, Real.log (placeISupDef v x * placeISupDef v (L j) / v (L j ⬝ᵥ x)))),
          ∑ j : Fin q, Real.log (placeISupDef v x * placeISupDef v (L j) / v (L j ⬝ᵥ x)) :=
      Finset.sum_congr rfl fun v aux_sym_6589 => min_eq_right (not_lt.mp (Finset.mem_filter.mp aux_sym_6589).2)
    linarith
  have h_step_5025 : ∀ w : InfinitePlace K, ∃ fr : Fin n → Fin q, Function.Injective fr ∧
      ∀ j, j ∉ Set.range fr → ∀ i, w (L (fr i) ⬝ᵥ x) ≤ w (L j ⬝ᵥ x) := fun w =>
    aux_le_lem_5061 h_step_55843 (fun j => w (L j ⬝ᵥ x))
  have h_step_42847 : ∀ v : FinitePlace K, ∃ fr : Fin n → Fin q, Function.Injective fr ∧
      ∀ j, j ∉ Set.range fr → ∀ i, v (L (fr i) ⬝ᵥ x) ≤ v (L j ⬝ᵥ x) := fun v =>
    aux_le_lem_5061 h_step_55843 (fun j => v (L j ⬝ᵥ x))
  choose h_step_14247 h_step_13833 h_step_35919 using h_step_5025
  choose aux_sym_5389 h_step_49055 h_step_25267 using h_step_42847
  refine ⟨T, h_step_14247, aux_sym_5389, ⟨fun w => hgen _ (h_step_13833 w), fun v _ => hgen _ (h_step_49055 v)⟩, ?_⟩
  have h_step_43821 : ∀ w : InfinitePlace K,
      ∑ j, Real.log (placeISupDef_2 w x * placeISupDef_2 w (L j) / w (L j ⬝ᵥ x)) ≤
        ∑ i, Real.log (placeISupDef_2 w x / w (L (h_step_14247 w i) ⬝ᵥ x)) +
          ((n : ℝ) + ((q - n : ℕ) : ℝ) * ((n : ℝ) + 1)) * Real.log (max 1 (⨆ j, placeISupDef_2 w (L j))) +
          ((q - n : ℕ) : ℝ) * (Real.log ((n : ℝ) * n.factorial) -
            Real.log (w (Matrix.of fun i j => L (h_step_14247 w i) j).det)) := fun w =>
    matrix_det_le_of_finset_lem w.1 (fun m => (m : ℝ)) (fun m => Nat.cast_nonneg m)
      (fun t f B hB h => sum_le_of_place_finset_lem_10 w t f B hB h) hn L x hx h_step_18414 (h_step_14247 w) (h_step_13833 w) (h_step_35919 w)
      (InfinitePlace.pos_iff.mpr (aux_sym_6395 _ (h_step_13833 w)))
      (mul_pos (Nat.cast_pos.mpr hn) (Nat.cast_pos.mpr (Nat.factorial_pos n)))
  have h_step_36550 : ∀ v : FinitePlace K,
      ∑ j, Real.log (placeISupDef v x * placeISupDef v (L j) / v (L j ⬝ᵥ x)) ≤
        ∑ i, Real.log (placeISupDef v x / v (L (aux_sym_5389 v i) ⬝ᵥ x)) +
          ((n : ℝ) + ((q - n : ℕ) : ℝ) * ((n : ℝ) + 1)) * Real.log (max 1 (⨆ j, placeISupDef v (L j))) +
          ((q - n : ℕ) : ℝ) * (Real.log ((1 : ℝ) * 1) -
            Real.log (v (Matrix.of fun i j => L (aux_sym_5389 v i) j).det)) := fun v =>
    matrix_det_le_of_finset_lem v.1 (fun _ => (1 : ℝ)) (fun _ => zero_le_one)
      (fun t f B hB h => sum_le_of_place_finset_lem_3 v t f B hB h) hn L x hx h_step_18414 (aux_sym_5389 v) (h_step_49055 v) (h_step_25267 v)
      (FinitePlace.pos_iff.mpr (aux_sym_6395 _ (h_step_49055 v))) (mul_pos one_pos one_pos)
  have h_step_32783 : Real.log (auxDef_2074 x) = ∑ w : InfinitePlace K, (w.mult : ℝ) * Real.log (placeISupDef_2 w x) +
      ∑ v ∈ U, Real.log (placeISupDef v x) := place_log_eq_of_finset_lem x U (h_step_38699 x hx) (h_step_971 x hx) hxU
  have hG : ∀ j, Real.log (auxDef_2074 x) ≤
      ∑ w : InfinitePlace K, (w.mult : ℝ) * Real.log (placeISupDef_2 w x * placeISupDef_2 w (L j) / w (L j ⬝ᵥ x)) +
        ∑ v ∈ U, Real.log (placeISupDef v x * placeISupDef v (L j) / v (L j ⬝ᵥ x)) := by
    intro j
    have hpf := place_log_eq_zero_of_finset_lem_2 (h_step_18414 j) U (h_step_55041 j)
    have hnn := place_log_le_of_finset_lem_2 (h_step_14704 j) U (fun i h v aux_sym_6589 => h_step_47652 j i h v aux_sym_6589)
    have aux_sym_8859 : ∀ w : InfinitePlace K, Real.log (placeISupDef_2 w x * placeISupDef_2 w (L j) / w (L j ⬝ᵥ x)) =
        Real.log (placeISupDef_2 w x) + Real.log (placeISupDef_2 w (L j)) - Real.log (w (L j ⬝ᵥ x)) := fun w => by
      rw [Real.log_div (mul_pos (h_step_38699 x hx w) (h_step_38699 (L j) (h_step_14704 j) w)).ne'
        (InfinitePlace.pos_iff.mpr (h_step_18414 j)).ne', Real.log_mul (h_step_38699 x hx w).ne' (h_step_38699 (L j) (h_step_14704
            j) w).ne']
    have aux_sym_8653 : ∀ v : FinitePlace K, Real.log (placeISupDef v x * placeISupDef v (L j) / v (L j ⬝ᵥ x)) =
        Real.log (placeISupDef v x) + Real.log (placeISupDef v (L j)) - Real.log (v (L j ⬝ᵥ x)) := fun v => by
      rw [Real.log_div (mul_pos (h_step_971 x hx v) (h_step_971 (L j) (h_step_14704 j) v)).ne'
        (FinitePlace.pos_iff.mpr (h_step_18414 j)).ne', Real.log_mul (h_step_971 x hx v).ne' (h_step_971 (L j) (h_step_14704
            j) v).ne']
    rw [h_step_32783]
    simp only [aux_sym_8859, aux_sym_8653, mul_add, mul_sub, Finset.sum_add_distrib, Finset.sum_sub_distrib]
    linarith
  have hA : (q : ℝ) * Real.log (auxDef_2074 x) ≤
      ∑ w : InfinitePlace K, (w.mult : ℝ) * ∑ j, Real.log (placeISupDef_2 w x * placeISupDef_2 w (L j) / w (L j ⬝ᵥ x)) +
        ∑ v ∈ U, ∑ j : Fin q, Real.log (placeISupDef v x * placeISupDef v (L j) / v (L j ⬝ᵥ x)) := by
    calc (q : ℝ) * Real.log (auxDef_2074 x) = ∑ _j : Fin q, Real.log (auxDef_2074 x) := by
          rw [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
      _ ≤ ∑ j : Fin q, (∑ w : InfinitePlace K, (w.mult : ℝ) * Real.log (placeISupDef_2 w x * placeISupDef_2 w (L j) /
          w (L j ⬝ᵥ x)) +
          ∑ v ∈ U, Real.log (placeISupDef v x * placeISupDef v (L j) / v (L j ⬝ᵥ x))) := Finset.sum_le_sum fun j _
              => hG j
      _ = _ := by
          rw [Finset.sum_add_distrib]
          simp only [Finset.mul_sum]
          congr 1 <;> exact Finset.sum_comm
  have hI2 : ∑ w : InfinitePlace K, (w.mult : ℝ) * ∑ j, Real.log (placeISupDef_2 w x * placeISupDef_2 w (L j) / w (L j
      ⬝ᵥ x)) ≤
      ∑ w : InfinitePlace K, ∑ i, (w.mult : ℝ) * Real.log (placeISupDef_2 w x / w (L (h_step_14247 w i) ⬝ᵥ x)) +
        ∑ w : InfinitePlace K, (w.mult : ℝ) *
          (((n : ℝ) + ((q - n : ℕ) : ℝ) * ((n : ℝ) + 1)) * Real.log (max 1 (⨆ j, placeISupDef_2 w (L j))) +
            ((q - n : ℕ) : ℝ) * (Real.log ((n : ℝ) * n.factorial) -
              Real.log (w (Matrix.of fun i j => L (h_step_14247 w i) j).det))) := by
    calc _ ≤ ∑ w : InfinitePlace K, (w.mult : ℝ) * (∑ i, Real.log (placeISupDef_2 w x / w (L (h_step_14247 w i) ⬝ᵥ x)) +
          (((n : ℝ) + ((q - n : ℕ) : ℝ) * ((n : ℝ) + 1)) * Real.log (max 1 (⨆ j, placeISupDef_2 w (L j))) +
            ((q - n : ℕ) : ℝ) * (Real.log ((n : ℝ) * n.factorial) -
              Real.log (w (Matrix.of fun i j => L (h_step_14247 w i) j).det)))) :=
          Finset.sum_le_sum fun w _ => mul_le_mul_of_nonneg_left (by linarith [h_step_43821 w])
              (Nat.cast_nonneg _)
      _ = _ := by
          rw [← Finset.sum_add_distrib]
          refine Finset.sum_congr rfl fun w _ => ?_
          rw [mul_add, Finset.mul_sum]
  have aux_sym_4641 : ∑ v ∈ T, ∑ j : Fin q, Real.log (placeISupDef v x * placeISupDef v (L j) / v (L j ⬝ᵥ x)) ≤
      ∑ v ∈ T, ∑ i, Real.log (placeISupDef v x / v (L (aux_sym_5389 v i) ⬝ᵥ x)) +
        ∑ v ∈ T, (((n : ℝ) + ((q - n : ℕ) : ℝ) * ((n : ℝ) + 1)) * Real.log (max 1 (⨆ j, placeISupDef v (L
            j))) +
          ((q - n : ℕ) : ℝ) * (Real.log ((1 : ℝ) * 1) - Real.log (v (Matrix.of fun i j => L (aux_sym_5389 v
              i) j).det))) := by
    rw [← Finset.sum_add_distrib]
    exact Finset.sum_le_sum fun v _ => by linarith [h_step_36550 v]
  have ha0 : 0 ≤ (n : ℝ) + ((q - n : ℕ) : ℝ) * ((n : ℝ) + 1) := by positivity
  have h_step_33743 : 0 ≤ ((q - n : ℕ) : ℝ) := Nat.cast_nonneg _
  have h_step_26455 : ∀ w : InfinitePlace K, -Real.log (w (Matrix.of fun i j => L (h_step_14247 w i) j).det) ≤
      ∑ s : Fin n → Fin q, Real.posLog (w (Matrix.of fun i j => L (s i) j).det)⁻¹ := by
    intro w
    have h0 := Real.posLog_sub_posLog_inv (x := w (Matrix.of fun i j => L (h_step_14247 w i) j).det)
    have h1 := Real.posLog_nonneg (x := w (Matrix.of fun i j => L (h_step_14247 w i) j).det)
    have h2 : Real.posLog (w (Matrix.of fun i j => L (h_step_14247 w i) j).det)⁻¹ ≤
        ∑ s : Fin n → Fin q, Real.posLog (w (Matrix.of fun i j => L (s i) j).det)⁻¹ :=
      Finset.single_le_sum (f := fun (s : Fin n → Fin q) => Real.posLog (w (Matrix.of fun i j => L
          (s i) j).det)⁻¹)
        (fun s _ => Real.posLog_nonneg) (Finset.mem_univ (h_step_14247 w))
    linarith
  have hDF : ∀ v : FinitePlace K, -Real.log (v (Matrix.of fun i j => L (aux_sym_5389 v i) j).det) ≤
      ∑ s : Fin n → Fin q, Real.posLog (v (Matrix.of fun i j => L (s i) j).det)⁻¹ := by
    intro v
    have h0 := Real.posLog_sub_posLog_inv (x := v (Matrix.of fun i j => L (aux_sym_5389 v i) j).det)
    have h1 := Real.posLog_nonneg (x := v (Matrix.of fun i j => L (aux_sym_5389 v i) j).det)
    have h2 : Real.posLog (v (Matrix.of fun i j => L (aux_sym_5389 v i) j).det)⁻¹ ≤
        ∑ s : Fin n → Fin q, Real.posLog (v (Matrix.of fun i j => L (s i) j).det)⁻¹ :=
      Finset.single_le_sum (f := fun (s : Fin n → Fin q) => Real.posLog (v (Matrix.of fun i j => L
          (s i) j).det)⁻¹)
        (fun s _ => Real.posLog_nonneg) (Finset.mem_univ (aux_sym_5389 v))
    linarith
  have h_step_25246 : ∑ w : InfinitePlace K, (w.mult : ℝ) *
        (((n : ℝ) + ((q - n : ℕ) : ℝ) * ((n : ℝ) + 1)) * Real.log (max 1 (⨆ j, placeISupDef_2 w (L j))) +
          ((q - n : ℕ) : ℝ) * (Real.log ((n : ℝ) * n.factorial) -
            Real.log (w (Matrix.of fun i j => L (h_step_14247 w i) j).det))) ≤
      ((n : ℝ) + ((q - n : ℕ) : ℝ) * ((n : ℝ) + 1)) *
          ∑ w : InfinitePlace K, (w.mult : ℝ) * Real.log (max 1 (⨆ j, placeISupDef_2 w (L j))) +
        ((q - n : ℕ) : ℝ) * ((Module.finrank ℚ K : ℝ) * Real.log ((n : ℝ) * n.factorial)) +
        ((q - n : ℕ) : ℝ) * ∑ w : InfinitePlace K, (w.mult : ℝ) *
          ∑ s : Fin n → Fin q, Real.posLog (w (Matrix.of fun i j => L (s i) j).det)⁻¹ := by
    calc _ ≤ ∑ w : InfinitePlace K, (w.mult : ℝ) *
          (((n : ℝ) + ((q - n : ℕ) : ℝ) * ((n : ℝ) + 1)) * Real.log (max 1 (⨆ j, placeISupDef_2 w (L j))) +
            ((q - n : ℕ) : ℝ) * (Real.log ((n : ℝ) * n.factorial) +
              ∑ s : Fin n → Fin q, Real.posLog (w (Matrix.of fun i j => L (s i) j).det)⁻¹)) :=
          Finset.sum_le_sum fun w _ => mul_le_mul_of_nonneg_left
            (by linarith [mul_le_mul_of_nonneg_left (h_step_26455 w) h_step_33743]) (Nat.cast_nonneg _)
      _ = _ := by
          have e : ∀ w : InfinitePlace K, (w.mult : ℝ) *
              (((n : ℝ) + ((q - n : ℕ) : ℝ) * ((n : ℝ) + 1)) * Real.log (max 1 (⨆ j, placeISupDef_2 w (L
                  j))) +
                ((q - n : ℕ) : ℝ) * (Real.log ((n : ℝ) * n.factorial) +
                  ∑ s : Fin n → Fin q, Real.posLog (w (Matrix.of fun i j => L (s i) j).det)⁻¹)) =
              ((n : ℝ) + ((q - n : ℕ) : ℝ) * ((n : ℝ) + 1)) * ((w.mult : ℝ) * Real.log (max 1 (⨆
                  j, placeISupDef_2 w (L j)))) +
                ((q - n : ℕ) : ℝ) * Real.log ((n : ℝ) * n.factorial) * (w.mult : ℝ) +
                ((q - n : ℕ) : ℝ) * ((w.mult : ℝ) *
                  ∑ s : Fin n → Fin q, Real.posLog (w (Matrix.of fun i j => L (s i)
                      j).det)⁻¹) := fun w => by ring
          rw [Finset.sum_congr rfl fun w _ => e w, Finset.sum_add_distrib, Finset.sum_add_distrib,
            ← Finset.mul_sum, ← Finset.mul_sum, ← Finset.mul_sum, h_step_5457]
          ring
  have h_step_3538 : ∑ v ∈ T, (((n : ℝ) + ((q - n : ℕ) : ℝ) * ((n : ℝ) + 1)) * Real.log (max 1 (⨆ j,
      placeISupDef v (L j))) +
          ((q - n : ℕ) : ℝ) * (Real.log ((1 : ℝ) * 1) - Real.log (v (Matrix.of fun i j => L (aux_sym_5389 v
              i) j).det))) ≤
      ((n : ℝ) + ((q - n : ℕ) : ℝ) * ((n : ℝ) + 1)) * ∑ v ∈ U, Real.log (max 1 (⨆ j, placeISupDef v (L
          j))) +
        ((q - n : ℕ) : ℝ) * ∑ v ∈ U, ∑ s : Fin n → Fin q, Real.posLog (v (Matrix.of fun i j => L
            (s i) j).det)⁻¹ := by
    have h_step_47650 : Real.log ((1 : ℝ) * 1) = 0 := by norm_num
    calc _ ≤ ∑ v ∈ T, (((n : ℝ) + ((q - n : ℕ) : ℝ) * ((n : ℝ) + 1)) * Real.log (max 1 (⨆ j, placeISupDef
           v (L j))) +
          ((q - n : ℕ) : ℝ) * ∑ s : Fin n → Fin q, Real.posLog (v (Matrix.of fun i j => L (s i)
              j).det)⁻¹) :=
          Finset.sum_le_sum fun v _ => by
            rw [h_step_47650]; linarith [mul_le_mul_of_nonneg_left (hDF v) h_step_33743]
      _ ≤ ∑ v ∈ U, (((n : ℝ) + ((q - n : ℕ) : ℝ) * ((n : ℝ) + 1)) * Real.log (max 1 (⨆ j, placeISupDef v
          (L j))) +
          ((q - n : ℕ) : ℝ) * ∑ s : Fin n → Fin q, Real.posLog (v (Matrix.of fun i j => L (s i)
              j).det)⁻¹) := by
          refine Finset.sum_le_sum_of_subset_of_nonneg (by
              rw [hT]; exact Finset.filter_subset _ _) fun v _ _ => ?_
          exact add_nonneg (mul_nonneg ha0 (Real.log_nonneg (le_max_left _ _)))
            (mul_nonneg h_step_33743 (Finset.sum_nonneg fun s _ => Real.posLog_nonneg))
      _ = _ := by rw [Finset.sum_add_distrib, ← Finset.mul_sum, ← Finset.mul_sum]
  have hSM := place_finrank_le_of_finset_lem_6 hn L U h_step_47652
  have hP : ∑ w : InfinitePlace K, (w.mult : ℝ) *
        ∑ s : Fin n → Fin q, Real.posLog (w (Matrix.of fun i j => L (s i) j).det)⁻¹ +
      ∑ v ∈ U, ∑ s : Fin n → Fin q, Real.posLog (v (Matrix.of fun i j => L (s i) j).det)⁻¹ ≤
      (q : ℝ) ^ n * ((Module.finrank ℚ K : ℝ) * Real.log n.factorial +
        n * (∑ w : InfinitePlace K, (w.mult : ℝ) * Real.log (max 1 (⨆ j, placeISupDef_2 w (L j))) +
          ∑ v ∈ U, Real.log (max 1 (⨆ j, placeISupDef v (L j))))) := by
    have h_step_12413 : ∑ w : InfinitePlace K, (w.mult : ℝ) *
          ∑ s : Fin n → Fin q, Real.posLog (w (Matrix.of fun i j => L (s i) j).det)⁻¹ +
        ∑ v ∈ U, ∑ s : Fin n → Fin q, Real.posLog (v (Matrix.of fun i j => L (s i) j).det)⁻¹ =
        ∑ s : Fin n → Fin q, (∑ w : InfinitePlace K, (w.mult : ℝ) *
          Real.posLog (w (Matrix.of fun i j => L (s i) j).det)⁻¹ +
          ∑ v ∈ U, Real.posLog (v (Matrix.of fun i j => L (s i) j).det)⁻¹) := by
      rw [Finset.sum_add_distrib]
      simp only [Finset.mul_sum]
      congr 1 <;> exact Finset.sum_comm
    rw [h_step_12413]
    calc _ ≤ ∑ _s : Fin n → Fin q, ((Module.finrank ℚ K : ℝ) * Real.log n.factorial +
          n * (∑ w : InfinitePlace K, (w.mult : ℝ) * Real.log (max 1 (⨆ j, placeISupDef_2 w (L j))) +
            ∑ v ∈ U, Real.log (max 1 (⨆ j, placeISupDef v (L j))))) :=
          Finset.sum_le_sum fun s _ => place_matrix_le_of_finset_lem L s U (aux_sym_6465 s)
      _ = _ := by
          rw [Finset.sum_const, Finset.card_univ, Fintype.card_fun, Fintype.card_fin,
              Fintype.card_fin,
            nsmul_eq_mul, Nat.cast_pow]
  obtain ⟨h_step_46663, hD0, -, -⟩ := aux_lem_21997 K n q L ∅
  have h_step_1806 := log_le_lem_689 hn h_step_55843 h_step_46663
  have h_step_28323 : 1 + aux_sym_2782 L ≤ aux_sym_8602 L := by unfold aux_sym_8602; linarith
  have aux_sym_9176 : (0 : ℝ) ≤ auxDef_11959 n q := Nat.cast_nonneg _
  set aux_sym_6959 := ∑ w : InfinitePlace K, (w.mult : ℝ) * Real.log (max 1 (⨆ j, placeISupDef_2 w (L j))) with hSI
  set aux_sym_4033 := ∑ v ∈ U, Real.log (max 1 (⨆ j, placeISupDef v (L j))) with h_step_2522
  have h_step_14914 : 0 ≤ aux_sym_6959 + aux_sym_4033 := by
    rw [hSI, h_step_2522]
    exact add_nonneg (Finset.sum_nonneg fun w _ => mul_nonneg (Nat.cast_nonneg _) (Real.log_nonneg
        (le_max_left _ _)))
      (Finset.sum_nonneg fun v _ => Real.log_nonneg (le_max_left _ _))
  have aux_sym_1930 : (0 : ℝ) ≤ n := Nat.cast_nonneg _
  have h_step_17208 : (0 : ℝ) ≤ (q : ℝ) ^ n := by positivity
  have h1 : ((n : ℝ) + ((q - n : ℕ) : ℝ) * ((n : ℝ) + 1)) * (aux_sym_6959 + aux_sym_4033) ≤
      ((n : ℝ) + ((q - n : ℕ) : ℝ) * ((n : ℝ) + 1)) * (q * ((Module.finrank ℚ K : ℝ) * aux_sym_2782 L)) :=
    mul_le_mul_of_nonneg_left hSM ha0
  have h3 : ((q - n : ℕ) : ℝ) * ((q : ℝ) ^ n * ((Module.finrank ℚ K : ℝ) * Real.log n.factorial +
      n * (aux_sym_6959 + aux_sym_4033))) ≤
      ((q - n : ℕ) : ℝ) * ((q : ℝ) ^ n * ((Module.finrank ℚ K : ℝ) * Real.log n.factorial +
        n * (q * ((Module.finrank ℚ K : ℝ) * aux_sym_2782 L)))) :=
    mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left (add_le_add (le_refl _)
        (mul_le_mul_of_nonneg_left hSM aux_sym_1930)) h_step_17208) h_step_33743
  have h2 := mul_le_mul_of_nonneg_left hP h_step_33743
  have h4 := mul_le_mul_of_nonneg_left (h_step_1806.trans (mul_le_mul_of_nonneg_left h_step_28323 aux_sym_9176)) aux_sym_6653.le
  have h_step_2030 : (q : ℝ) * Real.log (auxDef_2074 x) ≤
      ((∑ w : InfinitePlace K, ∑ i, (w.mult : ℝ) * Real.log (placeISupDef_2 w x / w (L (h_step_14247 w i) ⬝ᵥ x))) +
        ∑ v ∈ T, ∑ i, Real.log (placeISupDef v x / v (L (aux_sym_5389 v i) ⬝ᵥ x))) +
      placeFinrankIdealDef L x * (Module.finrank ℚ K : ℝ) - (n.choose 2 : ℝ) * Real.log (placeIdealFinsetDef T) +
      (auxDef_11959 n q : ℝ) * aux_sym_8602 L * (Module.finrank ℚ K : ℝ) := by
    linarith [hA, h_step_25294, hI2, aux_sym_4641, h_step_25246, h_step_3538, h1, h2, h3, h4]
  have h_step_12493 : (Module.finrank ℚ K : ℝ) * (Module.finrank ℚ K : ℝ)⁻¹ = 1 := mul_inv_cancel₀ aux_sym_6653.ne'
  show (q : ℝ) * (Real.log (auxDef_2074 x) / (Module.finrank ℚ K : ℝ)) ≤
    ((∑ w : InfinitePlace K, ∑ i, (w.mult : ℝ) * Real.log (placeISupDef_2 w x / w (L (h_step_14247 w i) ⬝ᵥ x))) +
        ∑ v ∈ T, ∑ i, Real.log (placeISupDef v x / v (L (aux_sym_5389 v i) ⬝ᵥ x))) / (Module.finrank ℚ K : ℝ) +
      placeFinrankIdealDef L x - (n.choose 2 : ℝ) * (Real.log (placeIdealFinsetDef T) / (Module.finrank ℚ K : ℝ)) +
      (auxDef_11959 n q : ℝ) * aux_sym_8602 L
  calc (q : ℝ) * (Real.log (auxDef_2074 x) / (Module.finrank ℚ K : ℝ)) =
        (q : ℝ) * Real.log (auxDef_2074 x) * (Module.finrank ℚ K : ℝ)⁻¹ := by ring
    _ ≤ (((∑ w : InfinitePlace K, ∑ i, (w.mult : ℝ) * Real.log (placeISupDef_2 w x / w (L (h_step_14247 w i) ⬝ᵥ x))) +
        ∑ v ∈ T, ∑ i, Real.log (placeISupDef v x / v (L (aux_sym_5389 v i) ⬝ᵥ x))) +
      placeFinrankIdealDef L x * (Module.finrank ℚ K : ℝ) - (n.choose 2 : ℝ) * Real.log (placeIdealFinsetDef T) +
      (auxDef_11959 n q : ℝ) * aux_sym_8602 L * (Module.finrank ℚ K : ℝ)) * (Module.finrank ℚ K : ℝ)⁻¹ :=
        mul_le_mul_of_nonneg_right h_step_2030 (inv_nonneg.mpr aux_sym_6653.le)
    _ = _ := by
        rw [show ∀ a b c e : ℝ, (a + b * (Module.finrank ℚ K : ℝ) - c + e * (Module.finrank ℚ K :
            ℝ)) *
            (Module.finrank ℚ K : ℝ)⁻¹ = a * (Module.finrank ℚ K : ℝ)⁻¹ +
              b * ((Module.finrank ℚ K : ℝ) * (Module.finrank ℚ K : ℝ)⁻¹) - c * (Module.finrank ℚ
                  K : ℝ)⁻¹ +
              e * ((Module.finrank ℚ K : ℝ) * (Module.finrank ℚ K : ℝ)⁻¹) from fun a b c e => by
                  ring, h_step_12493]
        ring

end aux_sym_4781.AuxNs4098
