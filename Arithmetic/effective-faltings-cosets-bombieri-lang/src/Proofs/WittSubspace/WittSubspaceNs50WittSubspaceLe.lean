module
public import Proofs.WittSubspace.WittSubspaceNs50WittSubspaceNs184

@[expose] public section

noncomputable section
namespace Arithmetic2.Variants.WittSubspaceNs612.WittSubspaceNs50
open Arithmetic2.V.WittSubspaceNs60 NumberField Module AbcStatement
open Arithmetic2.WittSubspaceNs70 (logHeightFinrankDef_2 discrLogAbsDef_6)

namespace WittSubspaceNs892

theorem witt_subspace_le_of_inf_place_log_lem_4 (witt_subspace_eq_of_mvpoly_poly_lem_350 : InfPlaceFinrankLogStruct4) {F : Type} [Field F] [NumberField F] {x : 𝓞 F} {L : ℝ} (hL : 0 ≤ L)
    (h : ∀ v : InfinitePlace F, Real.log (v (x : F)) ≤ L) : logHeightFinrankDef_2 x ≤ L := by
  obtain ⟨-, -, -, -, -, -, -, -, hiff, -⟩ := (witt_subspace_eq_of_mvpoly_poly_lem_350 F).2 x x
  refine (hiff L hL).mpr fun v => ?_
  rcases (v.1.nonneg (x : F)).eq_or_lt with h0 | hpos
  · rw [show v (x : F) = 0 from h0.symm]
    exact (Real.exp_pos L).le
  · exact (Real.log_le_iff_le_exp hpos).mp (h v)

theorem log_le_of_inf_place_finrank_lem (matrixDef_584 : WittSubspaceNs720) {F : Type} [Field F] [NumberField F] {d : ℕ} (hd : finrank ℚ F = d)
    {x : F} {H : ℝ} (hH : 0 ≤ H) (hx : ht x ≤ H) (v : InfinitePlace F) : max 0 (Real.log (v x)) ≤ d * H := by
  have core_arithmetic_exists_lem_828 : (0 : ℝ) ≤ d := Nat.cast_nonneg _
  refine max_le (mul_nonneg core_arithmetic_exists_lem_828 hH) ?_
  rcases eq_or_ne x 0 with rfl | hx0
  · simpa using mul_nonneg core_arithmetic_exists_lem_828 hH
  · have := (matrixDef_584 F).2 x hx0 v
    rw [hd] at this
    exact (le_abs_self _).trans (this.trans (mul_le_mul_of_nonneg_left hx core_arithmetic_exists_lem_828))

theorem sum_le_of_inf_place_card_lem {F φ : Type} [Field F] [NumberField F] [Fintype φ] (v : InfinitePlace F) (x : φ → F)
    (f₀ : φ) (h : ∀ f, f ≠ f₀ → 2 * Fintype.card φ * v (x f) ≤ v (x f₀)) : v (x f₀) ≤ 2 * v (∑ f, x f) := by
  classical
  have hsplit := Finset.add_sum_erase Finset.univ x (Finset.mem_univ f₀)
  have heq : x f₀ = ∑ f, x f + -∑ f ∈ Finset.univ.erase f₀, x f := by rw [← hsplit]; ring
  have h1 : v (x f₀) ≤ v (∑ f, x f) + ∑ f ∈ Finset.univ.erase f₀, v (x f) :=
    calc v (x f₀) = v (∑ f, x f + -∑ f ∈ Finset.univ.erase f₀, x f) := congrArg v heq
      _ ≤ v (∑ f, x f) + v (-∑ f ∈ Finset.univ.erase f₀, x f) := v.1.add_le _ _
      _ = v (∑ f, x f) + v (∑ f ∈ Finset.univ.erase f₀, x f) := congrArg (v (∑ f, x f) + ·) (v.1.map_neg _)
      _ ≤ v (∑ f, x f) + ∑ f ∈ Finset.univ.erase f₀, v (x f) := add_le_add le_rfl (v.1.sum_le _ _)
  have h2 : (Fintype.card φ : ℝ) * (2 * ∑ f ∈ Finset.univ.erase f₀, v (x f)) ≤ Fintype.card φ * v (x f₀) :=
    calc (Fintype.card φ : ℝ) * (2 * ∑ f ∈ Finset.univ.erase f₀, v (x f))
        = ∑ f ∈ Finset.univ.erase f₀, 2 * (Fintype.card φ : ℝ) * v (x f) := by rw [Finset.mul_sum, Finset.mul_sum]; ring_nf
      _ ≤ ∑ f ∈ Finset.univ.erase f₀, v (x f₀) := Finset.sum_le_sum fun f hf => h f (Finset.ne_of_mem_erase hf)
      _ ≤ ∑ _f : φ, v (x f₀) :=
          Finset.sum_le_sum_of_subset_of_nonneg (Finset.erase_subset _ _) fun _ _ _ => v.1.nonneg _
      _ = Fintype.card φ * v (x f₀) := by simp
  have hm : (0 : ℝ) < Fintype.card φ := by exact_mod_cast Fintype.card_pos_iff.mpr ⟨f₀⟩
  have h3 := le_of_mul_le_mul_left h2 hm
  linarith

theorem log_eq_of_inf_place_lem_2 {F : Type} [Field F] [NumberField F] (v : InfinitePlace F) {y n β : F} (A : ℕ) (hy : y ≠ 0)
    (hn : n ≠ 0) (hβ : β ≠ 0) :
    Real.log (v (y * n ^ A / β)) = Real.log (v y) + A * Real.log (v n) - Real.log (v β) := by
  have hy' := (show 0 < v y from InfinitePlace.pos_iff.mpr hy).ne'
  have hn' := (show 0 < v n from InfinitePlace.pos_iff.mpr hn).ne'
  have hβ' := (show 0 < v β from InfinitePlace.pos_iff.mpr hβ).ne'
  rw [map_div₀, map_mul, map_pow, Real.log_div (mul_ne_zero hy' (pow_ne_zero _ hn')) hβ',
    Real.log_mul hy' (pow_ne_zero _ hn'), Real.log_pow]

theorem witt_subspace_le_of_log_lem_4 {c x y : ℝ} (hc : 0 < c) (hx : 0 < x) (hy : 0 < y)
    (h : Real.log c + Real.log x ≤ Real.log y) : c * x ≤ y := by
  rw [← Real.log_mul hc.ne' hx.ne'] at h
  exact (Real.log_le_log_iff (mul_pos hc hx) hy).mp h

theorem mvpoly_poly_ne_zero_lem_194 (witt_subspace_eq_of_mvpoly_poly_lem_350 : InfPlaceFinrankLogStruct4) (matrixDef_584 : WittSubspaceNs720) {F ζ : Type} [Field F] [NumberField F]
    [Fintype ζ] {d : ℕ} (hd : finrank ℚ F = d) {K : ℝ}
    (hK : ∀ (z : ζ → F) (H : ℝ), 0 ≤ H → (∀ i, ht (z i) ≤ H) → ∀ t : InfinitePlace F → ℝ,
      K * H ≤ ∑ v, v.mult * t v → ∃ n : 𝓞 F, n ≠ 0 ∧ (∀ i, ∃ y : 𝓞 F, (y : F) = n * z i) ∧
        ∀ v : InfinitePlace F, |Real.log (v (n : F)) - t v| ≤ 2 * d * discrLogAbsDef_6 F)
    (z : ζ → F) {H T₁ : ℝ} (hH : 0 ≤ H) (hz : ∀ i, ht (z i) ≤ H) (hT₁ : 0 ≤ T₁)
    (hK₁ : max K 0 * H + d * (Fintype.card ζ * (d * H)) ≤ d * T₁) :
    ∃ n : 𝓞 F, n ≠ 0 ∧ (∀ v : InfinitePlace F, Real.log (v (n : F)) ≤ T₁ + 2 * d * discrLogAbsDef_6 F) ∧
      logHeightFinrankDef_2 n ≤ T₁ + 2 * d * discrLogAbsDef_6 F ∧ (∀ i, ∃ y : 𝓞 F, (y : F) = n * z i ∧ logHeightFinrankDef_2 y ≤ T₁ + 2 * d * discrLogAbsDef_6 F) ∧
      ∀ v : InfinitePlace F, (∀ i, v (z i) ≤ 1) → T₁ - 2 * d * discrLogAbsDef_6 F ≤ Real.log (v (n : F)) := by
  obtain ⟨S, hS⟩ : ∃ S : InfinitePlace F → ℝ, S = fun v => ∑ i, max 0 (Real.log (v (z i))) := ⟨_, rfl⟩
  have hS0 : ∀ v, 0 ≤ S v := fun v => by rw [hS]; exact Finset.sum_nonneg fun i _ => le_max_left _ _
  have h_le_hyp_13786 : ∀ v, S v ≤ Fintype.card ζ * (d * H) := fun v => by
    rw [hS]
    calc ∑ i, max 0 (Real.log (v (z i))) ≤ ∑ _i : ζ, (d : ℝ) * H :=
          Finset.sum_le_sum fun i _ => log_le_of_inf_place_finrank_lem matrixDef_584 hd hH (hz i) v
      _ = _ := by simp
  have h_step_hyp_3496 : ∀ v i, max 0 (Real.log (v (z i))) ≤ S v := fun v i => by
    rw [hS]
    exact Finset.single_le_sum (f := fun i => max 0 (Real.log (v (z i)))) (fun j _ => le_max_left _ _)
      (Finset.mem_univ i)
  have h_step_hyp_6248 : ∑ v : InfinitePlace F, (v.mult : ℝ) = d := by
    rw [← Nat.cast_sum, InfinitePlace.sum_mult_eq, hd]
  have h_le_hyp_7034 : K * H ≤ ∑ v : InfinitePlace F, v.mult * (T₁ - S v) :=
    calc K * H ≤ max K 0 * H := mul_le_mul_of_nonneg_right (le_max_left _ _) hH
      _ ≤ d * (T₁ - Fintype.card ζ * (d * H)) := by linarith
      _ = ∑ v : InfinitePlace F, v.mult * (T₁ - Fintype.card ζ * (d * H)) := by rw [← Finset.sum_mul, h_step_hyp_6248]
      _ ≤ _ := Finset.sum_le_sum fun v _ => mul_le_mul_of_nonneg_left (by linarith [h_le_hyp_13786 v]) (Nat.cast_nonneg _)
  obtain ⟨n, core_arithmetic_le_lem_1142, hy, hn⟩ := hK z H hH hz (fun v => T₁ - S v) h_le_hyp_7034
  have h_le_hyp_15032 : 0 ≤ 2 * (d : ℝ) * discrLogAbsDef_6 F := by have := (witt_subspace_eq_of_mvpoly_poly_lem_350 F).1; positivity
  have mvpoly_poly_ideal_exists_lem_42 : ∀ v : InfinitePlace F, Real.log (v (n : F)) ≤ T₁ - S v + 2 * d * discrLogAbsDef_6 F := fun v => by
    linarith [(abs_le.mp (hn v)).2]
  have h_eq_hyp_1548 : (n : F) ≠ 0 := by exact_mod_cast core_arithmetic_le_lem_1142
  have h_eq_hyp_8056 : ∀ v : InfinitePlace F, Real.log (v (n : F)) ≤ T₁ + 2 * d * discrLogAbsDef_6 F := fun v => by
    linarith [mvpoly_poly_ideal_exists_lem_42 v, hS0 v]
  refine ⟨n, core_arithmetic_le_lem_1142, h_eq_hyp_8056, witt_subspace_le_of_inf_place_log_lem_4 witt_subspace_eq_of_mvpoly_poly_lem_350 (by linarith) h_eq_hyp_8056, fun i => ?_, fun v core_arithmetic_eq_lem_15176 => ?_⟩
  · obtain ⟨y, hyz⟩ := hy i
    refine ⟨y, hyz, witt_subspace_le_of_inf_place_log_lem_4 witt_subspace_eq_of_mvpoly_poly_lem_350 (by linarith) fun v => ?_⟩
    rw [hyz, map_mul]
    rcases eq_or_ne (z i) 0 with h0 | h0
    · simp only [h0, map_zero, mul_zero, Real.log_zero]
      linarith
    · have h_eq_hyp_8556 := (show 0 < v (n : F) from InfinitePlace.pos_iff.mpr h_eq_hyp_1548).ne'
      have witt_subspace_prop_lem_538 := (show 0 < v (z i) from InfinitePlace.pos_iff.mpr h0).ne'
      rw [Real.log_mul h_eq_hyp_8556 witt_subspace_prop_lem_538]
      linarith [mvpoly_poly_ideal_exists_lem_42 v, h_step_hyp_3496 v i, le_max_right 0 (Real.log (v (z i)))]
  · have h_eq_hyp_9568 : S v = 0 := by
      rw [hS]
      exact Finset.sum_eq_zero fun i _ => max_eq_left (Real.log_nonpos (v.1.nonneg _) (core_arithmetic_eq_lem_15176 i))
    linarith [(abs_le.mp (hn v)).1]

theorem sum_le_lem_96 (witt_subspace_eq_of_mvpoly_poly_lem_350 : InfPlaceFinrankLogStruct4) (finrank_lt_lem_48 : WittSubspaceNs124) {F φ : Type} [Field F] [NumberField F] {d : ℕ}
    (hd : finrank ℚ F = d) (a : InfinitePlace F → φ) (f : φ) {Y : ℝ} (hY : 0 ≤ Y) :
    ∃ y : 𝓞 F, y ≠ 0 ∧ logHeightFinrankDef_2 y ≤ Y + 2 * d * discrLogAbsDef_6 F ∧
      (∀ v, a v = f → Y - 2 * d * discrLogAbsDef_6 F ≤ Real.log (v (y : F))) ∧
      ∀ v, a v ≠ f → Real.log (v (y : F)) ≤ 2 * d * discrLogAbsDef_6 F := by
  classical
  have h_le_hyp_15032 : 0 ≤ 2 * (d : ℝ) * discrLogAbsDef_6 F := by have := (witt_subspace_eq_of_mvpoly_poly_lem_350 F).1; positivity
  obtain ⟨y, -, hy0, hy⟩ := finrank_lt_lem_48 F ⊤ top_ne_bot (fun v => if a v = f then Y else 0) (by
    rw [Ideal.absNorm_top, Nat.cast_one, Real.log_one]
    exact Finset.sum_nonneg fun v _ => mul_nonneg (Nat.cast_nonneg _) (by split_ifs <;> linarith))
  rw [hd] at hy
  have mvpoly_poly_ideal_exists_lem_42 : ∀ v : InfinitePlace F, Real.log (v (y : F)) ≤ Y + 2 * d * discrLogAbsDef_6 F := fun v => by
    have := (abs_le.mp (hy v)).2
    split_ifs at this <;> linarith
  refine ⟨y, hy0, witt_subspace_le_of_inf_place_log_lem_4 witt_subspace_eq_of_mvpoly_poly_lem_350 (by linarith) mvpoly_poly_ideal_exists_lem_42, fun v core_arithmetic_eq_lem_15176 => ?_, fun v core_arithmetic_eq_lem_15176 => ?_⟩
  · have := (abs_le.mp (hy v)).1
    simp only [core_arithmetic_eq_lem_15176, ↓reduceIte] at this
    linarith
  · have := (abs_le.mp (hy v)).2
    simp only [core_arithmetic_eq_lem_15176, ↓reduceIte] at this
    linarith

end WittSubspaceNs892

open WittSubspaceNs892 in
theorem witt_subspace_eq_lem_2290 : WittSubspaceNs892 := by
  intro witt_subspace_eq_of_mvpoly_poly_lem_350 finrank_lt_lem_48 matrixDef_584 sized ζ φ _ _ d A C
  obtain ⟨K, hK⟩ := sized d ζ
  obtain ⟨C₀, hC₀⟩ : ∃ x : ℝ, x = max C 0 := ⟨_, rfl⟩
  obtain ⟨a₁, ha₁⟩ : ∃ x : ℝ, x = C₀ + max K 0 * C₀ + d * Fintype.card ζ * C₀ + 2 * d := ⟨_, rfl⟩
  obtain ⟨b₁, hb₁⟩ : ∃ x : ℝ, x = 4 * d + 4 * A * d + 2 * d * C₀ + Real.log (2 * Fintype.card φ) + 1 :=
    ⟨_, rfl⟩
  obtain ⟨e₁, he₁⟩ : ∃ x : ℝ, x = d * (4 * d + 4 * A * d + 1) := ⟨_, rfl⟩
  refine ⟨⌈a₁ + (b₁ + 2 * d) + e₁⌉₊, ?_⟩
  intro F _ _ hd J T z β a matrix_eq_zero_lem_168 hz hβ ha val_fld_2864 h_lt_hyp_1882
  have h_le_hyp_2258 : 1 ≤ discrLogAbsDef_6 F := (witt_subspace_eq_of_mvpoly_poly_lem_350 F).1
  have hJ1 : 1 ≤ J := h_le_hyp_2258.trans matrix_eq_zero_lem_168
  have h_lt_hyp_1466 : 0 ≤ J := by linarith
  have core_arithmetic_eq_lem_3242 : (1 : ℝ) ≤ d := by rw [← hd]; exact Nat.one_le_cast.mpr Module.finrank_pos
  have h_le_hyp_4284 : 0 ≤ C₀ := hC₀ ▸ le_max_right _ _
  have hK₀ : 0 ≤ max K 0 := le_max_right _ _
  have h_ne_zero_hyp_1368 : (0 : ℝ) ≤ A := Nat.cast_nonneg _
  obtain ⟨v₀⟩ : Nonempty (InfinitePlace F) := inferInstance
  have hm1 : (1 : ℝ) ≤ Fintype.card φ := Nat.one_le_cast.mpr (Fintype.card_pos_iff.mpr ⟨a v₀⟩)
  have h_log_le_hyp_546 : 0 ≤ Real.log (2 * Fintype.card φ) := Real.log_nonneg (by linarith)
  have h_abs_le_hyp_124 : C * J ≤ C₀ * J := mul_le_mul_of_nonneg_right (hC₀ ▸ le_max_left _ _) h_lt_hyp_1466
  have h_step_hyp_6248 : ∑ v : InfinitePlace F, (v.mult : ℝ) = d := by
    rw [← Nat.cast_sum, InfinitePlace.sum_mult_eq, hd]
  have hN : a₁ + (b₁ + 2 * d) + e₁ ≤ (⌈a₁ + (b₁ + 2 * d) + e₁⌉₊ : ℝ) := Nat.le_ceil _
  have h_ne_zero_hyp_816 : 0 ≤ a₁ := by rw [ha₁]; positivity
  have h_le_hyp_4470 : 0 ≤ b₁ := by
    have : 0 ≤ 4 * (d : ℝ) + 4 * A * d + 2 * d * C₀ + 1 := by positivity
    linarith
  have h_le_hyp_7030 : 0 ≤ e₁ := by rw [he₁]; positivity
  have h_le_hyp_6944 : (d : ℝ) * discrLogAbsDef_6 F ≤ d * J := mul_le_mul_of_nonneg_left matrix_eq_zero_lem_168 (by linarith)
  obtain ⟨T₁, hT₁⟩ : ∃ x : ℝ, x = T + (max K 0 * C₀ + d * Fintype.card ζ * C₀) * J := ⟨_, rfl⟩
  have h_le_hyp_14734 : T ≤ T₁ := by
    have : 0 ≤ (max K 0 * C₀ + d * Fintype.card ζ * C₀) * J := by positivity
    linarith
  have hH : 0 ≤ C₀ * J := mul_nonneg h_le_hyp_4284 h_lt_hyp_1466
  have hK₁ : max K 0 * (C₀ * J) + d * (Fintype.card ζ * (d * (C₀ * J))) ≤ d * T₁ := by
    have h1 : max K 0 * (C₀ * J) ≤ d * (max K 0 * (C₀ * J)) := le_mul_of_one_le_left (by positivity) core_arithmetic_eq_lem_3242
    have h2 : 0 ≤ d * T := mul_nonneg (by linarith) val_fld_2864
    rw [hT₁]
    linarith
  choose n core_arithmetic_le_lem_1142 h_step_hyp_24058 h_step_hyp_48998 hw h_step_hyp_28950 using fun f =>
    mvpoly_poly_ne_zero_lem_194 witt_subspace_eq_of_mvpoly_poly_lem_350 matrixDef_584 hd (hK F hd) (z f) hH (fun i => (hz f i).trans h_abs_le_hyp_124) (by linarith) hK₁
  choose w hwz h_step_hyp_34522 using hw
  obtain ⟨Y, hY⟩ : ∃ x : ℝ, x = b₁ * J := ⟨_, rfl⟩
  choose y hy0 h_step_hyp_16562 h_step_hyp_58654 h_step_hyp_3322 using fun f => sum_le_lem_96 witt_subspace_eq_of_mvpoly_poly_lem_350 finrank_lt_lem_48 hd a f (hY ▸ mul_nonneg h_le_hyp_4470 h_lt_hyp_1466)
  have h_ne_zero_hyp_1696 : ∀ f, β f ≠ 0 := fun f => (hβ f).1
  have h_eq_hyp_1548 : ∀ f, (n f : F) ≠ 0 := fun f => by exact_mod_cast core_arithmetic_le_lem_1142 f
  have h_ne_zero_hyp_98 : ∀ f, (y f : F) ≠ 0 := fun f => by exact_mod_cast hy0 f
  have h_log_hyp_264 : ∀ (v : InfinitePlace F) f, |Real.log (v (β f))| ≤ d * (C₀ * J) := fun v f => by
    have := (matrixDef_584 F).2 (β f) (h_ne_zero_hyp_1696 f) v
    rw [hd] at this
    exact this.trans (mul_le_mul_of_nonneg_left ((hβ f).2.trans h_abs_le_hyp_124) (Nat.cast_nonneg _))
  have hpos : ∀ (v : InfinitePlace F) f, 0 < v ((y f : F) * n f ^ A / β f) := fun v f =>
    InfinitePlace.pos_iff.mpr (div_ne_zero (mul_ne_zero (h_ne_zero_hyp_98 f) (pow_ne_zero _ (h_eq_hyp_1548 f))) (h_ne_zero_hyp_1696 f))
  have diff_on_diff_exists_lem_8 : ∀ (v : InfinitePlace F) f, Real.log (v ((y f : F) * n f ^ A / β f)) =
      Real.log (v (y f : F)) + A * Real.log (v (n f : F)) - Real.log (v (β f)) := fun v f =>
    log_eq_of_inf_place_lem_2 v A (h_ne_zero_hyp_98 f) (h_eq_hyp_1548 f) (h_ne_zero_hyp_1696 f)
  have polynomial_rings_le_of_mvpoly_poly_lem_152 : ∀ v : InfinitePlace F, Y - 2 * d * discrLogAbsDef_6 F + A * (T₁ - 2 * d * discrLogAbsDef_6 F) - Real.log (v (β (a v))) ≤
      Real.log (v ((y (a v) : F) * n (a v) ^ A / β (a v))) := fun v => by
    rw [diff_on_diff_exists_lem_8]
    have := mul_le_mul_of_nonneg_left (h_step_hyp_28950 (a v) v (ha v)) h_ne_zero_hyp_1368
    linarith [h_step_hyp_58654 (a v) v rfl]
  have hdom : ∀ (v : InfinitePlace F) f, f ≠ a v →
      2 * Fintype.card φ * v ((y f : F) * n f ^ A / β f) ≤ v ((y (a v) : F) * n (a v) ^ A / β (a v)) :=
    fun v f hf => by
    refine witt_subspace_le_of_log_lem_4 (by linarith) (hpos v f) (hpos v (a v)) ?_
    have h1 := polynomial_rings_le_of_mvpoly_poly_lem_152 v
    rw [diff_on_diff_exists_lem_8]
    have h2 := mul_le_mul_of_nonneg_left (h_step_hyp_24058 f v) h_ne_zero_hyp_1368
    have h3 := h_step_hyp_3322 f v (Ne.symm hf)
    have h4 := abs_le.mp (h_log_hyp_264 v f)
    have h5 := abs_le.mp (h_log_hyp_264 v (a v))
    have h7 : (A : ℝ) * d * discrLogAbsDef_6 F ≤ A * d * J := mul_le_mul_of_nonneg_left matrix_eq_zero_lem_168 (by positivity)
    have h_dvd_hyp_98 : Real.log (2 * Fintype.card φ) ≤ Real.log (2 * Fintype.card φ) * J := le_mul_of_one_le_right h_log_le_hyp_546 hJ1
    have h_diff_on_diff_hyp_14 : Y = (4 * d + 4 * A * d + 2 * d * C₀ + Real.log (2 * Fintype.card φ) + 1) * J := by rw [hY, hb₁]
    linarith
  have hΘ : ∀ v : InfinitePlace F,
      v ((y (a v) : F) * n (a v) ^ A / β (a v)) ≤ 2 * v (∑ f, (y f : F) * n f ^ A / β f) := fun v =>
    sum_le_of_inf_place_card_lem v (fun f => (y f : F) * n f ^ A / β f) (a v) (hdom v)
  have hX : ∀ v : InfinitePlace F, Y + 2 * d * discrLogAbsDef_6 F + A * (T₁ + 2 * d * discrLogAbsDef_6 F) - (4 * d + 4 * A * d + 1) * discrLogAbsDef_6 F ≤
      Real.log (v (∑ f, (y f : F) * n f ^ A / β f)) + Real.log (v (β (a v))) := fun v => by
    have h1 : Real.log (v ((y (a v) : F) * n (a v) ^ A / β (a v))) - Real.log 2 ≤
        Real.log (v (∑ f, (y f : F) * n f ^ A / β f)) := by
      rw [← Real.log_div (hpos v (a v)).ne' two_ne_zero]
      exact Real.log_le_log (div_pos (hpos v (a v)) two_pos) (by linarith [hΘ v])
    have h2 := polynomial_rings_le_of_mvpoly_poly_lem_152 v
    have h3 : Real.log 2 ≤ discrLogAbsDef_6 F := (Real.log_two_lt_d9.le.trans (by norm_num)).trans h_le_hyp_2258
    linarith
  refine ⟨n, w, y, T₁ + 2 * d * discrLogAbsDef_6 F, Y + 2 * d * discrLogAbsDef_6 F, fun f => ⟨core_arithmetic_le_lem_1142 f, h_step_hyp_48998 f, fun i => ⟨hwz f i, h_step_hyp_34522 f i⟩⟩,
    h_step_hyp_16562, ?_, ?_, ?_, InfinitePlace.pos_iff.mp (by linarith [hΘ v₀, hpos v₀ (a v₀)]), ?_⟩
  · have : 0 ≤ 2 * (d : ℝ) * discrLogAbsDef_6 F := by positivity
    linarith
  · have : a₁ * J ≤ (⌈a₁ + (b₁ + 2 * d) + e₁⌉₊ : ℝ) * J := mul_le_mul_of_nonneg_right (by linarith) h_lt_hyp_1466
    have e : a₁ * J = (C₀ + max K 0 * C₀ + d * Fintype.card ζ * C₀ + 2 * d) * J := by rw [ha₁]
    rw [hT₁]
    linarith
  · have : (b₁ + 2 * d) * J ≤ (⌈a₁ + (b₁ + 2 * d) + e₁⌉₊ : ℝ) * J := mul_le_mul_of_nonneg_right (by linarith) h_lt_hyp_1466
    rw [hY]
    linarith
  · have hs : ∑ v : InfinitePlace F, v.mult * (Y + 2 * d * discrLogAbsDef_6 F + A * (T₁ + 2 * d * discrLogAbsDef_6 F) -
        (4 * d + 4 * A * d + 1) * discrLogAbsDef_6 F) ≤ ∑ v : InfinitePlace F, v.mult *
        (Real.log (v (∑ f, (y f : F) * n f ^ A / β f)) + Real.log (v (β (a v)))) :=
      Finset.sum_le_sum fun v _ => mul_le_mul_of_nonneg_left (hX v) (Nat.cast_nonneg _)
    rw [← Finset.sum_mul, h_step_hyp_6248] at hs
    have : e₁ * discrLogAbsDef_6 F ≤ (⌈a₁ + (b₁ + 2 * d) + e₁⌉₊ : ℝ) * discrLogAbsDef_6 F := mul_le_mul_of_nonneg_right (by linarith) (by linarith)
    have e : e₁ * discrLogAbsDef_6 F = d * (4 * d + 4 * A * d + 1) * discrLogAbsDef_6 F := by rw [he₁]
    linarith

end Arithmetic2.Variants.WittSubspaceNs612.WittSubspaceNs50
