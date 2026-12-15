import Proofs.WittSubspace.WittSubspaceNs696SumLeInf
import Proofs.WittSubspace.WittSubspaceNs696WittSubspaceLe
section

noncomputable section
namespace ExplicitBounds.WittSubspaceNs696
open Arithmetic2 Arithmetic2.Roth Arithmetic2.Roth.Subspace2
open _root_.NumberField

def IsLogLePred78 (n q : ℕ) : ℕ := 2 * (n + 1).factorial * q ^ (n + 2)

private theorem log_le_lem_1282 {n q : ℕ} (hn : 1 ≤ n) (hnq : n ≤ q) {h : ℝ} (hh : 0 ≤ h) :
    ((n : ℝ) + ((q - n : ℕ) : ℝ) * ((n : ℝ) + 1)) * (q * h) +
      ((q - n : ℕ) : ℝ) * Real.log ((n : ℝ) * n.factorial) +
      ((q - n : ℕ) : ℝ) * ((q : ℝ) ^ n * (Real.log n.factorial + n * (q * h))) ≤
    (IsLogLePred78 n q : ℝ) * (1 + h) := by
  have hm : ((q - n : ℕ) : ℝ) = q - n := Nat.cast_sub hnq
  have hn1 : (1 : ℝ) ≤ n := by exact_mod_cast hn
  have polynomial_rings_eq_lem_774 : (1 : ℝ) ≤ q := by exact_mod_cast hn.trans hnq
  have h_le_hyp_11484 : (n : ℝ) ≤ q := by exact_mod_cast hnq
  have h_step_hyp_9322 : (1 : ℝ) ≤ (q : ℝ) ^ n := one_le_pow₀ polynomial_rings_eq_lem_774
  have h_step_hyp_42144 : (1 : ℝ) ≤ n.factorial := by
      exact_mod_cast Nat.one_le_iff_ne_zero.mpr (Nat.factorial_ne_zero n)
  have hF : ((n + 1).factorial : ℝ) = ((n : ℝ) + 1) * n.factorial := by
    rw [Nat.factorial_succ]; push_cast; ring
  set F : ℝ := ((n + 1).factorial : ℝ) with h_step_hyp_33128
  set Q : ℝ := (q : ℝ) ^ n with h_step_hyp_55996
  have hC : (IsLogLePred78 n q : ℝ) = 2 * F * (Q * (q : ℝ) ^ 2) := by
    simp only [IsLogLePred78, h_step_hyp_33128, h_step_hyp_55996]
    push_cast
    ring
  have h_ne_zero_hyp_980 : (n : ℝ) + 1 ≤ F := by rw [hF]; nlinarith
  have h_step_hyp_2256 : (n : ℝ) ≤ F := by linarith
  have h_mem_hyp_1680 : (n.factorial : ℝ) ≤ F := by rw [hF]; nlinarith
  have h_le_hyp_5878 : (n : ℝ) * n.factorial ≤ F := by rw [hF]; nlinarith
  have hF0 : 0 ≤ F := by linarith
  have val_fld_1682 : Real.log ((n : ℝ) * n.factorial) ≤ F := by
    have := Real.log_le_sub_one_of_pos (by positivity : (0 : ℝ) < (n : ℝ) * n.factorial)
    linarith
  have h_le_hyp_9356 : 0 ≤ Real.log ((n : ℝ) * n.factorial) := Real.log_nonneg
      (one_le_mul_of_one_le_of_one_le hn1 h_step_hyp_42144)
  have polynomial_rings_mem_of_mvpoly_poly_lem_170 : Real.log n.factorial ≤ F := by
    have := Real.log_le_sub_one_of_pos (by positivity : (0 : ℝ) < n.factorial)
    linarith
  have h_log_eq_hyp_10 : 0 ≤ Real.log n.factorial := Real.log_nonneg h_step_hyp_42144
  have hm0 : 0 ≤ ((q - n : ℕ) : ℝ) := Nat.cast_nonneg _
  have matrix_linear_iff_lem_194 : ((q - n : ℕ) : ℝ) ≤ q := by rw [hm]; linarith
  have h_step_hyp_62604 : (q : ℝ) ≤ (q : ℝ) ^ 2 := by nlinarith
  have h_le_hyp_5456 : 0 ≤ (q : ℝ) * h := mul_nonneg (by linarith) hh
  have hQq : (q : ℝ) ≤ Q * (q : ℝ) ^ 2 := by nlinarith
  have val_fld_5822 : ((n : ℝ) + ((q - n : ℕ) : ℝ) * ((n : ℝ) + 1)) * (q * h) ≤ F * (Q * (q : ℝ) ^
      2) * h := by
    have ha : (n : ℝ) + ((q - n : ℕ) : ℝ) * ((n : ℝ) + 1) ≤ q * ((n : ℝ) + 1) := by
        rw [hm]; nlinarith
    have h_le_hyp_12016 : (n : ℝ) + 1 ≤ F * Q := by nlinarith
    calc _ ≤ (q * ((n : ℝ) + 1)) * (q * h) := mul_le_mul_of_nonneg_right ha h_le_hyp_5456
      _ = ((n : ℝ) + 1) * ((q : ℝ) ^ 2 * h) := by ring
      _ ≤ (F * Q) * ((q : ℝ) ^ 2 * h) := mul_le_mul_of_nonneg_right h_le_hyp_12016 (mul_nonneg (sq_nonneg _)
          hh)
      _ = F * (Q * (q : ℝ) ^ 2) * h := by ring
  have val_fld_6406 : ((q - n : ℕ) : ℝ) * Real.log ((n : ℝ) * n.factorial) ≤ F * (Q * (q : ℝ) ^ 2) := by
    calc _ ≤ (q : ℝ) * F := mul_le_mul matrix_linear_iff_lem_194 val_fld_1682 h_le_hyp_9356 (by linarith)
      _ = F * q := by ring
      _ ≤ F * (Q * (q : ℝ) ^ 2) := mul_le_mul_of_nonneg_left hQq hF0
  have val_fld_5644 : ((q - n : ℕ) : ℝ) * ((q : ℝ) ^ n * (Real.log n.factorial + n * (q * h))) ≤
      F * (Q * (q : ℝ) ^ 2) + F * (Q * (q : ℝ) ^ 2) * h := by
    have core_arithmetic_prop_lem_2620 : Real.log n.factorial + n * (q * h) ≤ F + F * (q * h) :=
      add_le_add polynomial_rings_mem_of_mvpoly_poly_lem_170 (mul_le_mul_of_nonneg_right h_step_hyp_2256 h_le_hyp_5456)
    have h_eq_zero_hyp_18 : 0 ≤ Real.log n.factorial + n * (q * h) := add_nonneg h_log_eq_hyp_10 (mul_nonneg (by
        linarith) h_le_hyp_5456)
    calc _ ≤ (q : ℝ) * (Q * (F + F * (q * h))) :=
          mul_le_mul matrix_linear_iff_lem_194 (mul_le_mul_of_nonneg_left core_arithmetic_prop_lem_2620 (by linarith)) (mul_nonneg (by linarith)
              h_eq_zero_hyp_18) (by linarith)
      _ = F * (Q * q) + F * (Q * q ^ 2) * h := by ring
      _ ≤ F * (Q * (q : ℝ) ^ 2) + F * (Q * (q : ℝ) ^ 2) * h := by
          have : Q * q ≤ Q * (q : ℝ) ^ 2 := mul_le_mul_of_nonneg_left h_step_hyp_62604 (by linarith)
          nlinarith
  rw [hC]
  nlinarith

theorem finrank_lt_lem_60 : InfPlaceFinPlaceStruct6 IsLogLePred78 := by
  classical
  intro K _ _ n q L hn hnq hgen x hx h_le_hyp_5122
  have core_arithmetic_exists_lem_828 : (0 : ℝ) < (Module.finrank ℚ K : ℝ) := by exact_mod_cast Module.finrank_pos
  have h_le_hyp_15382 : n ≤ q := le_of_lt hnq
  have h_le_hyp_4022 : ∀ j, L j ≠ 0 := fun j h => h_le_hyp_5122 j (by rw [h, zero_dotProduct])
  have h_step_hyp_6248 : ∑ w : InfinitePlace K, (w.mult : ℝ) = (Module.finrank ℚ K : ℝ) := by
    exact_mod_cast InfinitePlace.sum_mult_eq
  have diff_det_eq_of_matrix_lem_6 : ∀ s : Fin n → Fin q, Function.Injective s → (Matrix.of fun i j => L (s i)
      j).det ≠ 0 := by
    intro s hs
    have h : IsUnit (Matrix.of fun i j => L (s i) j) :=
      Matrix.linearIndependent_rows_iff_isUnit.mp (hgen s hs)
    exact ((Matrix.isUnit_iff_isUnit_det _).mp h).ne_zero
  set E : Finset K := Finset.univ.image x ∪ Finset.univ.image (fun p : Fin q × Fin n => L p.1 p.2) ∪
    Finset.univ.image (fun j => L j ⬝ᵥ x) ∪
    Finset.univ.image (fun (s : Fin n → Fin q) => (Matrix.of fun i j => L (s i) j).det) with hE
  have h_mem_hyp_1732 : (⋃ z ∈ ((E.filter (· ≠ 0) : Finset K) : Set K),
      Function.mulSupport fun v : FinitePlace K => v z).Finite :=
    Set.Finite.biUnion (Finset.finite_toSet _) fun z hz =>
      FinitePlace.hasFiniteMulSupport (Finset.mem_filter.mp (Finset.mem_coe.mp hz)).2
  set U : Finset (FinitePlace K) := h_mem_hyp_1732.toFinset with hU
  have h_step_hyp_42946 : ∀ z ∈ E, z ≠ 0 → ∀ v, v ∉ U → v z = 1 := by
    intro z hz h_step_hyp_21172 v core_arithmetic_eq_lem_15176
    by_contra h
    exact core_arithmetic_eq_lem_15176 (h_mem_hyp_1732.mem_toFinset.mpr
      (Set.mem_biUnion (Finset.mem_coe.mpr (Finset.mem_filter.mpr ⟨hz, h_step_hyp_21172⟩)) h))
  have hUx : ∀ i, x i ≠ 0 → ∀ v, v ∉ U → v (x i) = 1 := fun i =>
    h_step_hyp_42946 _ (by
            rw [hE]; exact Finset.mem_union_left _ (Finset.mem_union_left _ (Finset.mem_union_left _
      (Finset.mem_image_of_mem x (Finset.mem_univ i)))))
  have h_step_hyp_53834 : ∀ j i, L j i ≠ 0 → ∀ v, v ∉ U → v (L j i) = 1 := fun j i =>
    h_step_hyp_42946 _ (by
            rw [hE]; exact Finset.mem_union_left _ (Finset.mem_union_left _ (Finset.mem_union_right _
      (Finset.mem_image_of_mem (fun p : Fin q × Fin n => L p.1 p.2) (Finset.mem_univ (j, i))))))
  have h_step_hyp_62174 : ∀ j, ∀ v, v ∉ U → v (L j ⬝ᵥ x) = 1 := fun j =>
    h_step_hyp_42946 _ (by rw [hE]; exact Finset.mem_union_left _ (Finset.mem_union_right _
      (Finset.mem_image_of_mem (fun j => L j ⬝ᵥ x) (Finset.mem_univ j)))) (h_le_hyp_5122 j)
  have prop_fld_1338 : ∀ s : Fin n → Fin q, (Matrix.of fun i j => L (s i) j).det ≠ 0 → ∀ v, v ∉ U →
      v (Matrix.of fun i j => L (s i) j).det = 1 := fun s =>
    h_step_hyp_42946 _ (by
      rw [hE]
      exact Finset.mem_union_right _
        (Finset.mem_image_of_mem (fun (s : Fin n → Fin q) => (Matrix.of fun i j => L (s i) j).det)
          (Finset.mem_univ s)))
  have h_step_hyp_43802 : ∀ {m : ℕ} (y : Fin m → K), y ≠ 0 → ∀ w : InfinitePlace K, 0 < infiniteNorm w y := by
    intro m y hy w
    obtain ⟨i, hi⟩ := Function.ne_iff.mp hy
    exact (InfinitePlace.pos_iff.mpr hi).trans_le (le_ciSup (Finite.bddAbove_range (fun i => w (y
        i))) i)
  have h_step_hyp_1156 : ∀ {m : ℕ} (y : Fin m → K), y ≠ 0 → ∀ v : FinitePlace K, 0 < finiteNorm v y := by
    intro m y hy v
    obtain ⟨i, hi⟩ := Function.ne_iff.mp hy
    exact (FinitePlace.pos_iff.mpr hi).trans_le (le_ciSup (Finite.bddAbove_range (fun i => v (y
        i))) i)
  have hxU : ∀ v, v ∉ U → finiteNorm v x = 1 := fun v core_arithmetic_eq_lem_15176 =>
    witt_subspace_eq_of_fin_place_lem_6 hx v fun i h => hUx i h v core_arithmetic_eq_lem_15176
  have hLU : ∀ v, v ∉ U → ∀ j, finiteNorm v (L j) = 1 := fun v core_arithmetic_eq_lem_15176 j =>
    witt_subspace_eq_of_fin_place_lem_6 (h_le_hyp_4022 j) v fun i h => h_step_hyp_53834 j i h v core_arithmetic_eq_lem_15176
  have polynomial_rings_eq_lem_496 : ∀ v : FinitePlace K,
      0 ≤ (n.choose 2 : ℝ) * Real.log (Ideal.absNorm v.maximalIdeal.asIdeal : ℝ) := fun v =>
    mul_nonneg (Nat.cast_nonneg _) (Real.log_nonneg (by
      exact_mod_cast Nat.one_le_iff_ne_zero.mpr (Ideal.absNorm_eq_zero_iff.not.mpr
          v.maximalIdeal.ne_bot)))
  have h_step_hyp_34630 : ∀ v, v ∉ U →
      ∑ j : Fin q, Real.log (finiteNorm v x * finiteNorm v (L j) / v (L j ⬝ᵥ x)) = 0 := by
    intro v core_arithmetic_eq_lem_15176
    refine Finset.sum_eq_zero fun j _ => ?_
    rw [hxU v core_arithmetic_eq_lem_15176, hLU v core_arithmetic_eq_lem_15176 j, h_step_hyp_62174 j v core_arithmetic_eq_lem_15176]
    norm_num
  set T : Finset (FinitePlace K) := U.filter fun v =>
    (n.choose 2 : ℝ) * Real.log (Ideal.absNorm v.maximalIdeal.asIdeal : ℝ) <
      ∑ j : Fin q, Real.log (finiteNorm v x * finiteNorm v (L j) / v (L j ⬝ᵥ x)) with hT
  have h_le_hyp_8126 : finPlaceIdealNormIdealDef_6 L x * (Module.finrank ℚ K : ℝ) =
      ∑ v ∈ U, min ((n.choose 2 : ℝ) * Real.log (Ideal.absNorm v.maximalIdeal.asIdeal : ℝ))
        (∑ j : Fin q, Real.log (finiteNorm v x * finiteNorm v (L j) / v (L j ⬝ᵥ x))) := by
    unfold finPlaceIdealNormIdealDef_6
    rw [div_mul_cancel₀ _ core_arithmetic_exists_lem_828.ne']
    refine finsum_eq_sum_of_support_subset _ fun v core_arithmetic_eq_lem_15176 => ?_
    by_contra h
    apply core_arithmetic_eq_lem_15176
    show min _ _ = 0
    rw [h_step_hyp_34630 v fun h' => h (Finset.mem_coe.mpr h'), min_eq_right (polynomial_rings_eq_lem_496 v)]
  have h_log_height_hyp_12 : Real.log (finPlaceIdealNormIdealDef_4 T) = ∑ v ∈ T, Real.log (Ideal.absNorm v.maximalIdeal.asIdeal :
      ℝ) := by
    unfold finPlaceIdealNormIdealDef_4
    exact Real.log_prod fun v _ => Nat.cast_ne_zero.mpr (Ideal.absNorm_eq_zero_iff.not.mpr
        v.maximalIdeal.ne_bot)
  have h_step_hyp_28626 : ∑ v ∈ U, ∑ j : Fin q, Real.log (finiteNorm v x * finiteNorm v (L j) / v (L j ⬝ᵥ x)) =
      ∑ v ∈ T, ∑ j : Fin q, Real.log (finiteNorm v x * finiteNorm v (L j) / v (L j ⬝ᵥ x)) +
        (finPlaceIdealNormIdealDef_6 L x * (Module.finrank ℚ K : ℝ) - (n.choose 2 : ℝ) * Real.log (finPlaceIdealNormIdealDef_4 T)) := by
    rw [h_le_hyp_8126, h_log_height_hyp_12, Finset.mul_sum]
    have h1 := Finset.sum_filter_add_sum_filter_not U (fun v =>
      (n.choose 2 : ℝ) * Real.log (Ideal.absNorm v.maximalIdeal.asIdeal : ℝ) <
        ∑ j : Fin q, Real.log (finiteNorm v x * finiteNorm v (L j) / v (L j ⬝ᵥ x)))
      (fun v => ∑ j : Fin q, Real.log (finiteNorm v x * finiteNorm v (L j) / v (L j ⬝ᵥ x)))
    have h2 := Finset.sum_filter_add_sum_filter_not U (fun v =>
      (n.choose 2 : ℝ) * Real.log (Ideal.absNorm v.maximalIdeal.asIdeal : ℝ) <
        ∑ j : Fin q, Real.log (finiteNorm v x * finiteNorm v (L j) / v (L j ⬝ᵥ x)))
      (fun v => min ((n.choose 2 : ℝ) * Real.log (Ideal.absNorm v.maximalIdeal.asIdeal : ℝ))
        (∑ j : Fin q, Real.log (finiteNorm v x * finiteNorm v (L j) / v (L j ⬝ᵥ x))))
    rw [← hT] at h1 h2
    have h3 : ∑ v ∈ T, min ((n.choose 2 : ℝ) * Real.log (Ideal.absNorm v.maximalIdeal.asIdeal : ℝ))
        (∑ j : Fin q, Real.log (finiteNorm v x * finiteNorm v (L j) / v (L j ⬝ᵥ x))) =
        ∑ v ∈ T, (n.choose 2 : ℝ) * Real.log (Ideal.absNorm v.maximalIdeal.asIdeal : ℝ) :=
      Finset.sum_congr rfl fun v core_arithmetic_eq_lem_15176 => by
        rw [hT] at core_arithmetic_eq_lem_15176
        exact min_eq_left (le_of_lt (Finset.mem_filter.mp core_arithmetic_eq_lem_15176).2)
    have h4 : ∑ v ∈ U.filter (fun v => ¬ ((n.choose 2 : ℝ) * Real.log (Ideal.absNorm
        v.maximalIdeal.asIdeal : ℝ) <
        ∑ j : Fin q, Real.log (finiteNorm v x * finiteNorm v (L j) / v (L j ⬝ᵥ x)))),
        min ((n.choose 2 : ℝ) * Real.log (Ideal.absNorm v.maximalIdeal.asIdeal : ℝ))
          (∑ j : Fin q, Real.log (finiteNorm v x * finiteNorm v (L j) / v (L j ⬝ᵥ x))) =
        ∑ v ∈ U.filter (fun v => ¬ ((n.choose 2 : ℝ) * Real.log (Ideal.absNorm
            v.maximalIdeal.asIdeal : ℝ) <
        ∑ j : Fin q, Real.log (finiteNorm v x * finiteNorm v (L j) / v (L j ⬝ᵥ x)))),
          ∑ j : Fin q, Real.log (finiteNorm v x * finiteNorm v (L j) / v (L j ⬝ᵥ x)) :=
      Finset.sum_congr rfl fun v core_arithmetic_eq_lem_15176 => min_eq_right (not_lt.mp (Finset.mem_filter.mp core_arithmetic_eq_lem_15176).2)
    linarith
  have h_step_hyp_5736 : ∀ w : InfinitePlace K, ∃ fr : Fin n → Fin q, Function.Injective fr ∧
      ∀ j, j ∉ Set.range fr → ∀ i, w (L (fr i) ⬝ᵥ x) ≤ w (L j ⬝ᵥ x) := fun w =>
    inj_le_lem_26 h_le_hyp_15382 (fun j => w (L j ⬝ᵥ x))
  have h_step_hyp_48430 : ∀ v : FinitePlace K, ∃ fr : Fin n → Fin q, Function.Injective fr ∧
      ∀ j, j ∉ Set.range fr → ∀ i, v (L (fr i) ⬝ᵥ x) ≤ v (L j ⬝ᵥ x) := fun v =>
    inj_le_lem_26 h_le_hyp_15382 (fun j => v (L j ⬝ᵥ x))
  choose h_eq_hyp_2504 h_step_hyp_15666 h_step_hyp_40652 using h_step_hyp_5736
  choose IsArtinGaloisExistsPred252 h_step_hyp_55396 h_step_hyp_28588 using h_step_hyp_48430
  refine ⟨T, h_eq_hyp_2504, IsArtinGaloisExistsPred252, ⟨fun w => hgen _ (h_step_hyp_15666 w), fun v _ => hgen _ (h_step_hyp_55396 v)⟩, ?_⟩
  have h_step_hyp_49502 : ∀ w : InfinitePlace K,
      ∑ j, Real.log (infiniteNorm w x * infiniteNorm w (L j) / w (L j ⬝ᵥ x)) ≤
        ∑ i, Real.log (infiniteNorm w x / w (L (h_eq_hyp_2504 w i) ⬝ᵥ x)) +
          ((n : ℝ) + ((q - n : ℕ) : ℝ) * ((n : ℝ) + 1)) * Real.log (max 1 (⨆ j, infiniteNorm w (L j))) +
          ((q - n : ℕ) : ℝ) * (Real.log ((n : ℝ) * n.factorial) -
            Real.log (w (Matrix.of fun i j => L (h_eq_hyp_2504 w i) j).det)) := fun w =>
    combinatorics_graph_prop_of_matrix_inj_lem w.1 (fun m => (m : ℝ)) (fun m => Nat.cast_nonneg m)
      (fun t f B hB h => sum_le_of_inf_place_lem_6 w t f B hB h) hn L x hx h_le_hyp_5122 (h_eq_hyp_2504 w) (h_step_hyp_15666 w) (h_step_hyp_40652 w)
      (InfinitePlace.pos_iff.mpr (diff_det_eq_of_matrix_lem_6 _ (h_step_hyp_15666 w)))
      (mul_pos (Nat.cast_pos.mpr hn) (Nat.cast_pos.mpr (Nat.factorial_pos n)))
  have h_step_hyp_41404 : ∀ v : FinitePlace K,
      ∑ j, Real.log (finiteNorm v x * finiteNorm v (L j) / v (L j ⬝ᵥ x)) ≤
        ∑ i, Real.log (finiteNorm v x / v (L (IsArtinGaloisExistsPred252 v i) ⬝ᵥ x)) +
          ((n : ℝ) + ((q - n : ℕ) : ℝ) * ((n : ℝ) + 1)) * Real.log (max 1 (⨆ j, finiteNorm v (L j))) +
          ((q - n : ℕ) : ℝ) * (Real.log ((1 : ℝ) * 1) -
            Real.log (v (Matrix.of fun i j => L (IsArtinGaloisExistsPred252 v i) j).det)) := fun v =>
    combinatorics_graph_prop_of_matrix_inj_lem v.1 (fun _ => (1 : ℝ)) (fun _ => zero_le_one)
      (fun t f B hB h => sum_le_of_fin_place_lem_8 v t f B hB h) hn L x hx h_le_hyp_5122 (IsArtinGaloisExistsPred252 v) (h_step_hyp_55396 v) (h_step_hyp_28588 v)
      (FinitePlace.pos_iff.mpr (diff_det_eq_of_matrix_lem_6 _ (h_step_hyp_55396 v))) (mul_pos one_pos one_pos)
  have h_sum_hyp_196 : Real.log (relativeLogHeight x) = ∑ w : InfinitePlace K, (w.mult : ℝ) * Real.log (infiniteNorm w x) +
      ∑ v ∈ U, Real.log (finiteNorm v x) := inf_place_log_mem_of_fin_place_lem_2 x U (h_step_hyp_43802 x hx) (h_step_hyp_1156 x hx) hxU
  have hG : ∀ j, Real.log (relativeLogHeight x) ≤
      ∑ w : InfinitePlace K, (w.mult : ℝ) * Real.log (infiniteNorm w x * infiniteNorm w (L j) / w (L j ⬝ᵥ x)) +
        ∑ v ∈ U, Real.log (finiteNorm v x * finiteNorm v (L j) / v (L j ⬝ᵥ x)) := by
    intro j
    have hpf := inf_place_log_eq_zero_of_fin_place_lem_2 (h_le_hyp_5122 j) U (h_step_hyp_62174 j)
    have hnn := inf_place_log_mem_of_fin_place_lem_4 (h_le_hyp_4022 j) U (fun i h v core_arithmetic_eq_lem_15176 => h_step_hyp_53834 j i h v core_arithmetic_eq_lem_15176)
    have combinatoricsGraphDef_556 : ∀ w : InfinitePlace K, Real.log (infiniteNorm w x * infiniteNorm w (L j) / w (L j ⬝ᵥ x)) =
        Real.log (infiniteNorm w x) + Real.log (infiniteNorm w (L j)) - Real.log (w (L j ⬝ᵥ x)) := fun w => by
      rw [Real.log_div (mul_pos (h_step_hyp_43802 x hx w) (h_step_hyp_43802 (L j) (h_le_hyp_4022 j) w)).ne'
        (InfinitePlace.pos_iff.mpr (h_le_hyp_5122 j)).ne', Real.log_mul (h_step_hyp_43802 x hx w).ne' (h_step_hyp_43802 (L j) (h_le_hyp_4022
            j) w).ne']
    have IsArtinGaloisLtPred82 : ∀ v : FinitePlace K, Real.log (finiteNorm v x * finiteNorm v (L j) / v (L j ⬝ᵥ x)) =
        Real.log (finiteNorm v x) + Real.log (finiteNorm v (L j)) - Real.log (v (L j ⬝ᵥ x)) := fun v => by
      rw [Real.log_div (mul_pos (h_step_hyp_1156 x hx v) (h_step_hyp_1156 (L j) (h_le_hyp_4022 j) v)).ne'
        (FinitePlace.pos_iff.mpr (h_le_hyp_5122 j)).ne', Real.log_mul (h_step_hyp_1156 x hx v).ne' (h_step_hyp_1156 (L j) (h_le_hyp_4022
            j) v).ne']
    rw [h_sum_hyp_196]
    simp only [combinatoricsGraphDef_556, IsArtinGaloisLtPred82, mul_add, mul_sub, Finset.sum_add_distrib, Finset.sum_sub_distrib]
    linarith
  have hA : (q : ℝ) * Real.log (relativeLogHeight x) ≤
      ∑ w : InfinitePlace K, (w.mult : ℝ) * ∑ j, Real.log (infiniteNorm w x * infiniteNorm w (L j) / w (L j ⬝ᵥ x)) +
        ∑ v ∈ U, ∑ j : Fin q, Real.log (finiteNorm v x * finiteNorm v (L j) / v (L j ⬝ᵥ x)) := by
    calc (q : ℝ) * Real.log (relativeLogHeight x) = ∑ _j : Fin q, Real.log (relativeLogHeight x) := by
          rw [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
      _ ≤ ∑ j : Fin q, (∑ w : InfinitePlace K, (w.mult : ℝ) * Real.log (infiniteNorm w x * infiniteNorm w (L j) /
          w (L j ⬝ᵥ x)) +
          ∑ v ∈ U, Real.log (finiteNorm v x * finiteNorm v (L j) / v (L j ⬝ᵥ x))) := Finset.sum_le_sum fun j _
              => hG j
      _ = _ := by
          rw [Finset.sum_add_distrib]
          simp only [Finset.mul_sum]
          congr 1 <;> exact Finset.sum_comm
  have hI2 : ∑ w : InfinitePlace K, (w.mult : ℝ) * ∑ j, Real.log (infiniteNorm w x * infiniteNorm w (L j) / w (L j
      ⬝ᵥ x)) ≤
      ∑ w : InfinitePlace K, ∑ i, (w.mult : ℝ) * Real.log (infiniteNorm w x / w (L (h_eq_hyp_2504 w i) ⬝ᵥ x)) +
        ∑ w : InfinitePlace K, (w.mult : ℝ) *
          (((n : ℝ) + ((q - n : ℕ) : ℝ) * ((n : ℝ) + 1)) * Real.log (max 1 (⨆ j, infiniteNorm w (L j))) +
            ((q - n : ℕ) : ℝ) * (Real.log ((n : ℝ) * n.factorial) -
              Real.log (w (Matrix.of fun i j => L (h_eq_hyp_2504 w i) j).det))) := by
    calc _ ≤ ∑ w : InfinitePlace K, (w.mult : ℝ) * (∑ i, Real.log (infiniteNorm w x / w (L (h_eq_hyp_2504 w i) ⬝ᵥ x)) +
          (((n : ℝ) + ((q - n : ℕ) : ℝ) * ((n : ℝ) + 1)) * Real.log (max 1 (⨆ j, infiniteNorm w (L j))) +
            ((q - n : ℕ) : ℝ) * (Real.log ((n : ℝ) * n.factorial) -
              Real.log (w (Matrix.of fun i j => L (h_eq_hyp_2504 w i) j).det)))) :=
          Finset.sum_le_sum fun w _ => mul_le_mul_of_nonneg_left (by linarith [h_step_hyp_49502 w])
              (Nat.cast_nonneg _)
      _ = _ := by
          rw [← Finset.sum_add_distrib]
          refine Finset.sum_congr rfl fun w _ => ?_
          rw [mul_add, Finset.mul_sum]
  have val_fld_2760 : ∑ v ∈ T, ∑ j : Fin q, Real.log (finiteNorm v x * finiteNorm v (L j) / v (L j ⬝ᵥ x)) ≤
      ∑ v ∈ T, ∑ i, Real.log (finiteNorm v x / v (L (IsArtinGaloisExistsPred252 v i) ⬝ᵥ x)) +
        ∑ v ∈ T, (((n : ℝ) + ((q - n : ℕ) : ℝ) * ((n : ℝ) + 1)) * Real.log (max 1 (⨆ j, finiteNorm v (L
            j))) +
          ((q - n : ℕ) : ℝ) * (Real.log ((1 : ℝ) * 1) - Real.log (v (Matrix.of fun i j => L (IsArtinGaloisExistsPred252 v
              i) j).det))) := by
    rw [← Finset.sum_add_distrib]
    exact Finset.sum_le_sum fun v _ => by linarith [h_step_hyp_41404 v]
  have ha0 : 0 ≤ (n : ℝ) + ((q - n : ℕ) : ℝ) * ((n : ℝ) + 1) := by positivity
  have h_le_hyp_9482 : 0 ≤ ((q - n : ℕ) : ℝ) := Nat.cast_nonneg _
  have h_eq_hyp_4562 : ∀ w : InfinitePlace K, -Real.log (w (Matrix.of fun i j => L (h_eq_hyp_2504 w i) j).det) ≤
      ∑ s : Fin n → Fin q, Real.posLog (w (Matrix.of fun i j => L (s i) j).det)⁻¹ := by
    intro w
    have h0 := Real.posLog_sub_posLog_inv (x := w (Matrix.of fun i j => L (h_eq_hyp_2504 w i) j).det)
    have h1 := Real.posLog_nonneg (x := w (Matrix.of fun i j => L (h_eq_hyp_2504 w i) j).det)
    have h2 : Real.posLog (w (Matrix.of fun i j => L (h_eq_hyp_2504 w i) j).det)⁻¹ ≤
        ∑ s : Fin n → Fin q, Real.posLog (w (Matrix.of fun i j => L (s i) j).det)⁻¹ :=
      Finset.single_le_sum (f := fun (s : Fin n → Fin q) => Real.posLog (w (Matrix.of fun i j => L
          (s i) j).det)⁻¹)
        (fun s _ => Real.posLog_nonneg) (Finset.mem_univ (h_eq_hyp_2504 w))
    linarith
  have hDF : ∀ v : FinitePlace K, -Real.log (v (Matrix.of fun i j => L (IsArtinGaloisExistsPred252 v i) j).det) ≤
      ∑ s : Fin n → Fin q, Real.posLog (v (Matrix.of fun i j => L (s i) j).det)⁻¹ := by
    intro v
    have h0 := Real.posLog_sub_posLog_inv (x := v (Matrix.of fun i j => L (IsArtinGaloisExistsPred252 v i) j).det)
    have h1 := Real.posLog_nonneg (x := v (Matrix.of fun i j => L (IsArtinGaloisExistsPred252 v i) j).det)
    have h2 : Real.posLog (v (Matrix.of fun i j => L (IsArtinGaloisExistsPred252 v i) j).det)⁻¹ ≤
        ∑ s : Fin n → Fin q, Real.posLog (v (Matrix.of fun i j => L (s i) j).det)⁻¹ :=
      Finset.single_le_sum (f := fun (s : Fin n → Fin q) => Real.posLog (v (Matrix.of fun i j => L
          (s i) j).det)⁻¹)
        (fun s _ => Real.posLog_nonneg) (Finset.mem_univ (IsArtinGaloisExistsPred252 v))
    linarith
  have h_sum_hyp_144 : ∑ w : InfinitePlace K, (w.mult : ℝ) *
        (((n : ℝ) + ((q - n : ℕ) : ℝ) * ((n : ℝ) + 1)) * Real.log (max 1 (⨆ j, infiniteNorm w (L j))) +
          ((q - n : ℕ) : ℝ) * (Real.log ((n : ℝ) * n.factorial) -
            Real.log (w (Matrix.of fun i j => L (h_eq_hyp_2504 w i) j).det))) ≤
      ((n : ℝ) + ((q - n : ℕ) : ℝ) * ((n : ℝ) + 1)) *
          ∑ w : InfinitePlace K, (w.mult : ℝ) * Real.log (max 1 (⨆ j, infiniteNorm w (L j))) +
        ((q - n : ℕ) : ℝ) * ((Module.finrank ℚ K : ℝ) * Real.log ((n : ℝ) * n.factorial)) +
        ((q - n : ℕ) : ℝ) * ∑ w : InfinitePlace K, (w.mult : ℝ) *
          ∑ s : Fin n → Fin q, Real.posLog (w (Matrix.of fun i j => L (s i) j).det)⁻¹ := by
    calc _ ≤ ∑ w : InfinitePlace K, (w.mult : ℝ) *
          (((n : ℝ) + ((q - n : ℕ) : ℝ) * ((n : ℝ) + 1)) * Real.log (max 1 (⨆ j, infiniteNorm w (L j))) +
            ((q - n : ℕ) : ℝ) * (Real.log ((n : ℝ) * n.factorial) +
              ∑ s : Fin n → Fin q, Real.posLog (w (Matrix.of fun i j => L (s i) j).det)⁻¹)) :=
          Finset.sum_le_sum fun w _ => mul_le_mul_of_nonneg_left
            (by linarith [mul_le_mul_of_nonneg_left (h_eq_hyp_4562 w) h_le_hyp_9482]) (Nat.cast_nonneg _)
      _ = _ := by
          have e : ∀ w : InfinitePlace K, (w.mult : ℝ) *
              (((n : ℝ) + ((q - n : ℕ) : ℝ) * ((n : ℝ) + 1)) * Real.log (max 1 (⨆ j, infiniteNorm w (L
                  j))) +
                ((q - n : ℕ) : ℝ) * (Real.log ((n : ℝ) * n.factorial) +
                  ∑ s : Fin n → Fin q, Real.posLog (w (Matrix.of fun i j => L (s i) j).det)⁻¹)) =
              ((n : ℝ) + ((q - n : ℕ) : ℝ) * ((n : ℝ) + 1)) * ((w.mult : ℝ) * Real.log (max 1 (⨆
                  j, infiniteNorm w (L j)))) +
                ((q - n : ℕ) : ℝ) * Real.log ((n : ℝ) * n.factorial) * (w.mult : ℝ) +
                ((q - n : ℕ) : ℝ) * ((w.mult : ℝ) *
                  ∑ s : Fin n → Fin q, Real.posLog (w (Matrix.of fun i j => L (s i)
                      j).det)⁻¹) := fun w => by ring
          rw [Finset.sum_congr rfl fun w _ => e w, Finset.sum_add_distrib, Finset.sum_add_distrib,
            ← Finset.mul_sum, ← Finset.mul_sum, ← Finset.mul_sum, h_step_hyp_6248]
          ring
  have h_sum_mem_hyp_6 : ∑ v ∈ T, (((n : ℝ) + ((q - n : ℕ) : ℝ) * ((n : ℝ) + 1)) * Real.log (max 1 (⨆ j,
      finiteNorm v (L j))) +
          ((q - n : ℕ) : ℝ) * (Real.log ((1 : ℝ) * 1) - Real.log (v (Matrix.of fun i j => L (IsArtinGaloisExistsPred252 v
              i) j).det))) ≤
      ((n : ℝ) + ((q - n : ℕ) : ℝ) * ((n : ℝ) + 1)) * ∑ v ∈ U, Real.log (max 1 (⨆ j, finiteNorm v (L
          j))) +
        ((q - n : ℕ) : ℝ) * ∑ v ∈ U, ∑ s : Fin n → Fin q, Real.posLog (v (Matrix.of fun i j => L
            (s i) j).det)⁻¹ := by
    have h_log_hyp_478 : Real.log ((1 : ℝ) * 1) = 0 := by norm_num
    calc _ ≤ ∑ v ∈ T, (((n : ℝ) + ((q - n : ℕ) : ℝ) * ((n : ℝ) + 1)) * Real.log (max 1 (⨆ j, finiteNorm
           v (L j))) +
          ((q - n : ℕ) : ℝ) * ∑ s : Fin n → Fin q, Real.posLog (v (Matrix.of fun i j => L (s i)
              j).det)⁻¹) :=
          Finset.sum_le_sum fun v _ => by
            rw [h_log_hyp_478]; linarith [mul_le_mul_of_nonneg_left (hDF v) h_le_hyp_9482]
      _ ≤ ∑ v ∈ U, (((n : ℝ) + ((q - n : ℕ) : ℝ) * ((n : ℝ) + 1)) * Real.log (max 1 (⨆ j, finiteNorm v
          (L j))) +
          ((q - n : ℕ) : ℝ) * ∑ s : Fin n → Fin q, Real.posLog (v (Matrix.of fun i j => L (s i)
              j).det)⁻¹) := by
          refine Finset.sum_le_sum_of_subset_of_nonneg (by
              rw [hT]; exact Finset.filter_subset _ _) fun v _ _ => ?_
          exact add_nonneg (mul_nonneg ha0 (Real.log_nonneg (le_max_left _ _)))
            (mul_nonneg h_le_hyp_9482 (Finset.sum_nonneg fun s _ => Real.posLog_nonneg))
      _ = _ := by rw [Finset.sum_add_distrib, ← Finset.mul_sum, ← Finset.mul_sum]
  have hSM := inf_place_finrank_le_of_fin_place_sum_lem hn L U h_step_hyp_53834
  have hP : ∑ w : InfinitePlace K, (w.mult : ℝ) *
        ∑ s : Fin n → Fin q, Real.posLog (w (Matrix.of fun i j => L (s i) j).det)⁻¹ +
      ∑ v ∈ U, ∑ s : Fin n → Fin q, Real.posLog (v (Matrix.of fun i j => L (s i) j).det)⁻¹ ≤
      (q : ℝ) ^ n * ((Module.finrank ℚ K : ℝ) * Real.log n.factorial +
        n * (∑ w : InfinitePlace K, (w.mult : ℝ) * Real.log (max 1 (⨆ j, infiniteNorm w (L j))) +
          ∑ v ∈ U, Real.log (max 1 (⨆ j, finiteNorm v (L j))))) := by
    have h_step_hyp_14074 : ∑ w : InfinitePlace K, (w.mult : ℝ) *
          ∑ s : Fin n → Fin q, Real.posLog (w (Matrix.of fun i j => L (s i) j).det)⁻¹ +
        ∑ v ∈ U, ∑ s : Fin n → Fin q, Real.posLog (v (Matrix.of fun i j => L (s i) j).det)⁻¹ =
        ∑ s : Fin n → Fin q, (∑ w : InfinitePlace K, (w.mult : ℝ) *
          Real.posLog (w (Matrix.of fun i j => L (s i) j).det)⁻¹ +
          ∑ v ∈ U, Real.posLog (v (Matrix.of fun i j => L (s i) j).det)⁻¹) := by
      rw [Finset.sum_add_distrib]
      simp only [Finset.mul_sum]
      congr 1 <;> exact Finset.sum_comm
    rw [h_step_hyp_14074]
    calc _ ≤ ∑ _s : Fin n → Fin q, ((Module.finrank ℚ K : ℝ) * Real.log n.factorial +
          n * (∑ w : InfinitePlace K, (w.mult : ℝ) * Real.log (max 1 (⨆ j, infiniteNorm w (L j))) +
            ∑ v ∈ U, Real.log (max 1 (⨆ j, finiteNorm v (L j))))) :=
          Finset.sum_le_sum fun s _ => inf_place_finrank_le_of_fin_place_lem_4 L s U (prop_fld_1338 s)
      _ = _ := by
          rw [Finset.sum_const, Finset.card_univ, Fintype.card_fun, Fintype.card_fin,
              Fintype.card_fin,
            nsmul_eq_mul, Nat.cast_pow]
  obtain ⟨h_step_hyp_52706, hD0, -, -⟩ := discr_log_eq_lem K n q L ∅
  have h_sum_hyp_8 := log_le_lem_1282 hn h_le_hyp_15382 h_step_hyp_52706
  have h_step_hyp_32114 : 1 + listHeight L ≤ infPlaceFinPlaceDiscrDef L := by unfold infPlaceFinPlaceDiscrDef; linarith
  have val_fld_5594 : (0 : ℝ) ≤ IsLogLePred78 n q := Nat.cast_nonneg _
  set complexAnalyticDef_106 := ∑ w : InfinitePlace K, (w.mult : ℝ) * Real.log (max 1 (⨆ j, infiniteNorm w (L j))) with hSI
  set SmoothHypersurfaces := ∑ v ∈ U, Real.log (max 1 (⨆ j, finiteNorm v (L j))) with h_mem_hyp_232
  have h_le_hyp_4078 : 0 ≤ complexAnalyticDef_106 + SmoothHypersurfaces := by
    rw [hSI, h_mem_hyp_232]
    exact add_nonneg (Finset.sum_nonneg fun w _ => mul_nonneg (Nat.cast_nonneg _) (Real.log_nonneg
        (le_max_left _ _)))
      (Finset.sum_nonneg fun v _ => Real.log_nonneg (le_max_left _ _))
  have core_arithmetic_le_lem_1142 : (0 : ℝ) ≤ n := Nat.cast_nonneg _
  have h_ne_zero_hyp_604 : (0 : ℝ) ≤ (q : ℝ) ^ n := by positivity
  have h1 : ((n : ℝ) + ((q - n : ℕ) : ℝ) * ((n : ℝ) + 1)) * (complexAnalyticDef_106 + SmoothHypersurfaces) ≤
      ((n : ℝ) + ((q - n : ℕ) : ℝ) * ((n : ℝ) + 1)) * (q * ((Module.finrank ℚ K : ℝ) * listHeight L)) :=
    mul_le_mul_of_nonneg_left hSM ha0
  have h3 : ((q - n : ℕ) : ℝ) * ((q : ℝ) ^ n * ((Module.finrank ℚ K : ℝ) * Real.log n.factorial +
      n * (complexAnalyticDef_106 + SmoothHypersurfaces))) ≤
      ((q - n : ℕ) : ℝ) * ((q : ℝ) ^ n * ((Module.finrank ℚ K : ℝ) * Real.log n.factorial +
        n * (q * ((Module.finrank ℚ K : ℝ) * listHeight L)))) :=
    mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left (add_le_add (le_refl _)
        (mul_le_mul_of_nonneg_left hSM core_arithmetic_le_lem_1142)) h_ne_zero_hyp_604) h_le_hyp_9482
  have h2 := mul_le_mul_of_nonneg_left hP h_le_hyp_9482
  have h4 := mul_le_mul_of_nonneg_left (h_sum_hyp_8.trans (mul_le_mul_of_nonneg_left h_step_hyp_32114 val_fld_5594)) core_arithmetic_exists_lem_828.le
  have h_eq_hyp_322 : (q : ℝ) * Real.log (relativeLogHeight x) ≤
      ((∑ w : InfinitePlace K, ∑ i, (w.mult : ℝ) * Real.log (infiniteNorm w x / w (L (h_eq_hyp_2504 w i) ⬝ᵥ x))) +
        ∑ v ∈ T, ∑ i, Real.log (finiteNorm v x / v (L (IsArtinGaloisExistsPred252 v i) ⬝ᵥ x))) +
      finPlaceIdealNormIdealDef_6 L x * (Module.finrank ℚ K : ℝ) - (n.choose 2 : ℝ) * Real.log (finPlaceIdealNormIdealDef_4 T) +
      (IsLogLePred78 n q : ℝ) * infPlaceFinPlaceDiscrDef L * (Module.finrank ℚ K : ℝ) := by
    linarith [hA, h_step_hyp_28626, hI2, val_fld_2760, h_sum_hyp_144, h_sum_mem_hyp_6, h1, h2, h3, h4]
  have h_diff_on_diff_hyp_6 : (Module.finrank ℚ K : ℝ) * (Module.finrank ℚ K : ℝ)⁻¹ = 1 := mul_inv_cancel₀ core_arithmetic_exists_lem_828.ne'
  show (q : ℝ) * (Real.log (relativeLogHeight x) / (Module.finrank ℚ K : ℝ)) ≤
    ((∑ w : InfinitePlace K, ∑ i, (w.mult : ℝ) * Real.log (infiniteNorm w x / w (L (h_eq_hyp_2504 w i) ⬝ᵥ x))) +
        ∑ v ∈ T, ∑ i, Real.log (finiteNorm v x / v (L (IsArtinGaloisExistsPred252 v i) ⬝ᵥ x))) / (Module.finrank ℚ K : ℝ) +
      finPlaceIdealNormIdealDef_6 L x - (n.choose 2 : ℝ) * (Real.log (finPlaceIdealNormIdealDef_4 T) / (Module.finrank ℚ K : ℝ)) +
      (IsLogLePred78 n q : ℝ) * infPlaceFinPlaceDiscrDef L
  calc (q : ℝ) * (Real.log (relativeLogHeight x) / (Module.finrank ℚ K : ℝ)) =
        (q : ℝ) * Real.log (relativeLogHeight x) * (Module.finrank ℚ K : ℝ)⁻¹ := by ring
    _ ≤ (((∑ w : InfinitePlace K, ∑ i, (w.mult : ℝ) * Real.log (infiniteNorm w x / w (L (h_eq_hyp_2504 w i) ⬝ᵥ x))) +
        ∑ v ∈ T, ∑ i, Real.log (finiteNorm v x / v (L (IsArtinGaloisExistsPred252 v i) ⬝ᵥ x))) +
      finPlaceIdealNormIdealDef_6 L x * (Module.finrank ℚ K : ℝ) - (n.choose 2 : ℝ) * Real.log (finPlaceIdealNormIdealDef_4 T) +
      (IsLogLePred78 n q : ℝ) * infPlaceFinPlaceDiscrDef L * (Module.finrank ℚ K : ℝ)) * (Module.finrank ℚ K : ℝ)⁻¹ :=
        mul_le_mul_of_nonneg_right h_eq_hyp_322 (inv_nonneg.mpr core_arithmetic_exists_lem_828.le)
    _ = _ := by
        rw [show ∀ a b c e : ℝ, (a + b * (Module.finrank ℚ K : ℝ) - c + e * (Module.finrank ℚ K :
            ℝ)) *
            (Module.finrank ℚ K : ℝ)⁻¹ = a * (Module.finrank ℚ K : ℝ)⁻¹ +
              b * ((Module.finrank ℚ K : ℝ) * (Module.finrank ℚ K : ℝ)⁻¹) - c * (Module.finrank ℚ
                  K : ℝ)⁻¹ +
              e * ((Module.finrank ℚ K : ℝ) * (Module.finrank ℚ K : ℝ)⁻¹) from fun a b c e => by
                  ring, h_diff_on_diff_hyp_6]
        ring

end ExplicitBounds.WittSubspaceNs696
