module
public import Proofs.WittSubspace.WittSubspaceNs50WittSubspaceNs184

@[expose] public section

noncomputable section
namespace Arithmetic2.Variants.WittSubspaceNs612.WittSubspaceNs50
open Arithmetic2.V Arithmetic2.V.WittSubspaceNs60 NumberField Module AbcStatement
open Arithmetic2.WittSubspaceNs70 (logHeightFinrankDef_2 discrLogAbsDef_6)

namespace WittSubspaceNs636

variable {F : Type} [Field F] [NumberField F]

theorem combinatorics_graph_le_lem_412 (witt_subspace_eq_of_mvpoly_poly_lem_350 : InfPlaceFinrankLogStruct4) (x y : 𝓞 F) : logHeightFinrankDef_2 (x * y) ≤ logHeightFinrankDef_2 x + logHeightFinrankDef_2 y := ((witt_subspace_eq_of_mvpoly_poly_lem_350 F).2 x y).1

theorem combinatorics_graph_le_lem_2784 (witt_subspace_eq_of_mvpoly_poly_lem_350 : InfPlaceFinrankLogStruct4) (x y : 𝓞 F) : logHeightFinrankDef_2 (x + y) ≤ max (logHeightFinrankDef_2 x) (logHeightFinrankDef_2 y) + 1 := ((witt_subspace_eq_of_mvpoly_poly_lem_350 F).2 x y).2.1

theorem log_height_ne_zero_lem_4 (witt_subspace_eq_of_mvpoly_poly_lem_350 : InfPlaceFinrankLogStruct4) (x : 𝓞 F) : 0 ≤ logHeightFinrankDef_2 x := ((witt_subspace_eq_of_mvpoly_poly_lem_350 F).2 x x).2.2.2.1

theorem finrank_le_lem_320 (witt_subspace_eq_of_mvpoly_poly_lem_350 : InfPlaceFinrankLogStruct4) (x y : 𝓞 F) (hy : y ≠ 0) :
    logHeightFinrankDef_2 x ≤ logHeightFinrankDef_2 (x * y) + ((finrank ℚ F : ℝ) - 1) * logHeightFinrankDef_2 y := ((witt_subspace_eq_of_mvpoly_poly_lem_350 F).2 x y).2.2.2.2.1 hy

theorem log_abs_eq_lem_14 (witt_subspace_eq_of_mvpoly_poly_lem_350 : InfPlaceFinrankLogStruct4) (x : 𝓞 F) (hx : x ≠ 0) :
    artinGaloisDef (Algebra.norm ℤ x) = ∑ v : InfinitePlace F, v.mult * Real.log (v (x : F)) :=
  ((witt_subspace_eq_of_mvpoly_poly_lem_350 F).2 x x).2.2.2.2.2.2.2.1 hx

theorem inf_place_exp_le_lem_8 (witt_subspace_eq_of_mvpoly_poly_lem_350 : InfPlaceFinrankLogStruct4) (x : 𝓞 F) (L : ℝ) (hL : 0 ≤ L) :
    logHeightFinrankDef_2 x ≤ L ↔ ∀ v : InfinitePlace F, v (x : F) ≤ Real.exp L := ((witt_subspace_eq_of_mvpoly_poly_lem_350 F).2 x x).2.2.2.2.2.2.2.2.1 L hL

theorem log_height_eq_zero_lem_14 (witt_subspace_eq_of_mvpoly_poly_lem_350 : InfPlaceFinrankLogStruct4) : logHeightFinrankDef_2 (0 : 𝓞 F) = 0 := by
  have h := ((witt_subspace_eq_of_mvpoly_poly_lem_350 F).2 0 0).2.2.2.2.2.2.2.2.2 0
  simpa [artinGaloisDef] using h

theorem witt_subspace_eq_zero_lem_246 (witt_subspace_eq_of_mvpoly_poly_lem_350 : InfPlaceFinrankLogStruct4) : logHeightFinrankDef_2 (1 : 𝓞 F) = 0 := by
  have h := ((witt_subspace_eq_of_mvpoly_poly_lem_350 F).2 0 0).2.2.2.2.2.2.2.2.2 1
  simpa [artinGaloisDef] using h

theorem log_height_eq_lem_48 (witt_subspace_eq_of_mvpoly_poly_lem_350 : InfPlaceFinrankLogStruct4) (x : 𝓞 F) (n : ℕ) : logHeightFinrankDef_2 (x ^ n) ≤ n * logHeightFinrankDef_2 x := by
  induction n with
  | zero => simp [witt_subspace_eq_zero_lem_246 witt_subspace_eq_of_mvpoly_poly_lem_350]
  | succ n ih =>
    rw [pow_succ]
    have := combinatorics_graph_le_lem_412 witt_subspace_eq_of_mvpoly_poly_lem_350 (x ^ n) x
    push_cast
    linarith

theorem card_sum_le_lem_148 (witt_subspace_eq_of_mvpoly_poly_lem_350 : InfPlaceFinrankLogStruct4) {ι : Type} (s : Finset ι) (x : ι → 𝓞 F) (B : ℝ) (hB : 0 ≤ B)
    (h : ∀ i ∈ s, logHeightFinrankDef_2 (x i) ≤ B) : logHeightFinrankDef_2 (∑ i ∈ s, x i) ≤ B + s.card := by
  classical
  induction s using Finset.induction_on with
  | empty => simp [log_height_eq_zero_lem_14 witt_subspace_eq_of_mvpoly_poly_lem_350, hB]
  | insert a s ha ih =>
    rw [Finset.sum_insert ha, Finset.card_insert_of_notMem ha]
    have h1 := combinatorics_graph_le_lem_2784 witt_subspace_eq_of_mvpoly_poly_lem_350 (x a) (∑ i ∈ s, x i)
    have h2 := h a (Finset.mem_insert_self a s)
    have h3 := ih fun i hi => h i (Finset.mem_insert_of_mem hi)
    have h4 : (0 : ℝ) ≤ s.card := Nat.cast_nonneg _
    have h5 : max (logHeightFinrankDef_2 (x a)) (logHeightFinrankDef_2 (∑ i ∈ s, x i)) ≤ B + s.card := max_le (by linarith) h3
    push_cast
    linarith

theorem finrank_le_lem_126 (witt_subspace_eq_of_mvpoly_poly_lem_350 : InfPlaceFinrankLogStruct4) (matrixDef_584 : WittSubspaceNs720) (n y : 𝓞 F) (x : F) (B : ℝ) (hB : 0 ≤ B)
    (hx : ht x ≤ B) (hy : (y : F) = n * x) : logHeightFinrankDef_2 y ≤ logHeightFinrankDef_2 n + finrank ℚ F * B := by
  have hL : 0 ≤ logHeightFinrankDef_2 n + finrank ℚ F * B := add_nonneg (log_height_ne_zero_lem_4 witt_subspace_eq_of_mvpoly_poly_lem_350 n) (by positivity)
  refine (inf_place_exp_le_lem_8 witt_subspace_eq_of_mvpoly_poly_lem_350 y _ hL).2 fun v => ?_
  have hn := (inf_place_exp_le_lem_8 witt_subspace_eq_of_mvpoly_poly_lem_350 n (logHeightFinrankDef_2 n) (log_height_ne_zero_lem_4 witt_subspace_eq_of_mvpoly_poly_lem_350 n)).1 le_rfl v
  have hxv : v x ≤ Real.exp (finrank ℚ F * B) := by
    by_cases hx0 : x = 0
    · simp [hx0, Real.exp_nonneg]
    · have hpos : 0 < v x := InfinitePlace.pos_iff.2 hx0
      have habs := (matrixDef_584 F).2 x hx0 v
      have diff_on_diff_exists_lem_8 : Real.log (v x) ≤ finrank ℚ F * B :=
        (le_abs_self _).trans (habs.trans (mul_le_mul_of_nonneg_left hx (by positivity)))
      exact (Real.log_le_iff_le_exp hpos).1 diff_on_diff_exists_lem_8
  rw [hy, map_mul, Real.exp_add]
  exact mul_le_mul hn hxv (apply_nonneg v x) (Real.exp_nonneg _)

theorem witt_subspace_le_of_fin_place_lem_68 (w : FinitePlace F) (x : 𝓞 F) : w (x : F) ≤ 1 := by
  have h := FinitePlace.norm_le_one F w.maximalIdeal x
  rwa [FinitePlace.norm_embedding_eq] at h

theorem fin_place_log_exists_lem (w : FinitePlace F) (x : 𝓞 F) : Real.log (w (x : F)) ≤ 0 :=
  Real.log_nonpos (apply_nonneg w _) (witt_subspace_le_of_fin_place_lem_68 w x)

theorem fin_place_abs_le_lem {ι : Type} [Fintype ι] (x : ι → F) (hx : ∀ i, x i ≠ 0) :
    ∃ S : Finset (FinitePlace F), ∀ w, w ∉ S → ∀ i, w (x i) = 1 := by
  classical
  refine ⟨Finset.univ.biUnion fun i => (FinitePlace.hasFiniteMulSupport (hx i)).toFinset, fun w hw i => ?_⟩
  by_contra h
  exact hw (Finset.mem_biUnion.2 ⟨i, Finset.mem_univ _, (Set.Finite.mem_toFinset _).2 h⟩)

theorem sum_mem_of_fin_place_lem {S : Finset (FinitePlace F)} (g : FinitePlace F → ℝ) (hg : ∀ w, w ∉ S → g w = 0) :
    ∑ᶠ w, g w = ∑ w ∈ S, g w :=
  finsum_eq_sum_of_support_subset g fun w hw => by
    by_contra h
    exact hw (hg w h)


theorem log_card_le_of_fin_place_lem {ζ φ : Type} [Fintype φ] (S : Finset (FinitePlace F)) (n : φ → 𝓞 F) (z : φ → ζ → F)
    (b : FinitePlace F → φ) (K : ℝ) (hb : ∀ (w : FinitePlace F) i, w (z (b w) i) ≤ 1)
    (hK : ∀ f, -∑ᶠ (w : FinitePlace F) (_ : ∀ i, w (z f i) ≤ 1), Real.log (w (n f : F)) ≤ K * discrLogAbsDef_6 F)
    (hS : ∀ w, w ∉ S → ∀ f, w (n f : F) = 1) :
    -(Fintype.card φ * (K * discrLogAbsDef_6 F)) ≤ ∑ w ∈ S, Real.log (w (n (b w) : F)) := by
  classical
  have hf : ∀ f, ∑ᶠ (w : FinitePlace F) (_ : ∀ i, w (z f i) ≤ 1), Real.log (w (n f : F)) =
      ∑ w ∈ S, if ∀ i, w (z f i) ≤ 1 then Real.log (w (n f : F)) else 0 := fun f => by
    calc _ = ∑ᶠ w : FinitePlace F, if ∀ i, w (z f i) ≤ 1 then Real.log (w (n f : F)) else 0 :=
          finsum_congr fun w => finsum_eq_if
      _ = _ := sum_mem_of_fin_place_lem _ fun w hw => by simp [hS w hw f]
  have matrix_linear_exists_lem_288 : ∀ w : FinitePlace F,
      ∑ f, (if ∀ i, w (z f i) ≤ 1 then Real.log (w (n f : F)) else 0) ≤ Real.log (w (n (b w) : F)) := by
    intro w
    calc _ ≤ ∑ f, if f = b w then Real.log (w (n f : F)) else 0 := Finset.sum_le_sum fun f _ => by
          by_cases hfb : f = b w
          · subst hfb
            simp [hb w]
          · simp only [hfb, ↓reduceIte]
            split_ifs
            · exact fin_place_log_exists_lem w _
            · exact le_rfl
      _ = _ := by simp
  have h1 : ∑ f, ∑ w ∈ S, (if ∀ i, w (z f i) ≤ 1 then Real.log (w (n f : F)) else 0) ≤
      ∑ w ∈ S, Real.log (w (n (b w) : F)) := by
    rw [Finset.sum_comm]
    exact Finset.sum_le_sum fun w _ => matrix_linear_exists_lem_288 w
  have h2 : ∑ _f : φ, -(K * discrLogAbsDef_6 F) ≤
      ∑ f, ∑ w ∈ S, (if ∀ i, w (z f i) ≤ 1 then Real.log (w (n f : F)) else 0) :=
    Finset.sum_le_sum fun f _ => by
      rw [← hf f]
      linarith [hK f]
  rw [Finset.sum_const, Finset.card_univ, nsmul_eq_mul] at h2
  linarith

theorem log_eq_of_fin_place_lem_4 (w : FinitePlace F) (n N β : F) (A : ℕ) (hn : n ≠ 0) (hN : N ≠ 0) (hβ : β ≠ 0) :
    Real.log (w (n ^ A * (N * β⁻¹))) = A * Real.log (w n) + Real.log (w N) - Real.log (w β) := by
  have h1 : 0 < w n := FinitePlace.pos_iff.2 hn
  have h2 : 0 < w N := FinitePlace.pos_iff.2 hN
  have h3 : 0 < w β := FinitePlace.pos_iff.2 hβ
  simp only [map_mul, map_pow, map_inv₀]
  rw [Real.log_mul (pow_pos h1 A).ne' (mul_pos h2 (inv_pos.2 h3)).ne', Real.log_mul h2.ne' (inv_pos.2 h3).ne',
    Real.log_pow, Real.log_inv]
  ring

omit [NumberField F] in
theorem log_eq_of_inf_place_lem (v : InfinitePlace F) (N Θ : F) (hN : N ≠ 0) (hΘ : Θ ≠ 0) :
    Real.log (v (N * Θ)) = Real.log (v N) + Real.log (v Θ) := by
  rw [map_mul, Real.log_mul (InfinitePlace.pos_iff.2 hN).ne' (InfinitePlace.pos_iff.2 hΘ).ne']


end WittSubspaceNs636

open WittSubspaceNs636 in
theorem witt_subspace_eq_lem_2174 : WittSubspaceNs636 := by
  intro witt_subspace_eq_of_mvpoly_poly_lem_350 common matrixDef_584 product absNorm coprime quotient reduce infinite ζ φ _ _ d A C
  classical
  obtain ⟨K₁, hK₁⟩ := coprime d ζ
  obtain ⟨C₀, hC₀, h_step_hyp_31332⟩ : ∃ C₀ : ℝ, 0 ≤ C₀ ∧ C ≤ C₀ := ⟨max C 0, le_max_right _ _, le_max_left _ _⟩
  obtain ⟨K₁', h_le_hyp_7756, h_step_hyp_54012⟩ : ∃ K : ℝ, 0 ≤ K ∧ K₁ ≤ K := ⟨max K₁ 0, le_max_right _ _, le_max_left _ _⟩
  obtain ⟨MatrixLinearNs1992, h_exp_le_hyp_28⟩ := infinite ζ φ d A (K₁' * (C₀ + 1) + d * C₀ + C₀ + 1)
  obtain ⟨h_step_hyp_49924, h_step_hyp_35326⟩ := quotient d φ
  obtain ⟨ArtinGaloisStruct496, h_le_hyp_3118⟩ := reduce d φ
  obtain ⟨h_step_hyp_37226, h_le_hyp_12404, h_step_hyp_3912⟩ : ∃ K : ℝ, 0 ≤ K ∧ h_step_hyp_49924 ≤ K := ⟨max h_step_hyp_49924 0, le_max_right _ _, le_max_left _ _⟩
  obtain ⟨h_step_hyp_47614, h_le_hyp_15426, h_step_hyp_45386⟩ : ∃ K : ℝ, 0 ≤ K ∧ ArtinGaloisStruct496 ≤ K := ⟨max ArtinGaloisStruct496 0, le_max_right _ _, le_max_left _ _⟩
  obtain ⟨c, h_step_hyp_53444⟩ : ∃ c : ℝ, c = Fintype.card φ := ⟨_, rfl⟩
  have hc : 0 ≤ c := h_step_hyp_53444 ▸ Nat.cast_nonneg _
  have hA : (0 : ℝ) ≤ A := Nat.cast_nonneg _
  have h_le_hyp_7744 : (0 : ℝ) ≤ MatrixLinearNs1992 := Nat.cast_nonneg _
  have core_arithmetic_exists_lem_828 : (0 : ℝ) ≤ d := Nat.cast_nonneg _
  obtain ⟨h_le_hyp_7594, h_step_hyp_17626⟩ : ∃ B : ℝ, B = 2 * d * c * C₀ := ⟨_, rfl⟩
  have h_le_hyp_1734 : 0 ≤ h_le_hyp_7594 := by rw [h_step_hyp_17626]; positivity
  obtain ⟨X₀, h_step_hyp_60256⟩ : ∃ X : ℝ, X = MatrixLinearNs1992 + A * MatrixLinearNs1992 + h_le_hyp_7594 + c := ⟨_, rfl⟩
  have h_step_hyp_40824 : 0 ≤ X₀ := by rw [h_step_hyp_60256]; positivity
  have hAK : 0 ≤ (A : ℝ) * K₁' * (C₀ + 1) := by positivity
  have h_le_hyp_10014 : 0 ≤ (d : ℝ) * h_step_hyp_37226 * (X₀ + 1) := by positivity
  obtain ⟨Y, h_step_hyp_54166⟩ : ∃ Y : ℝ, Y = X₀ + 1 + A * K₁' * (C₀ + 1) + h_le_hyp_7594 + h_step_hyp_37226 + d * h_step_hyp_37226 * (X₀ + 1) := ⟨_, rfl⟩
  have hY : X₀ + 1 ≤ Y := by linarith
  have h_mem_hyp_2608 : 0 ≤ Y := by linarith
  have h_le_hyp_11716 : 0 ≤ h_step_hyp_37226 * (X₀ + 1) := by positivity
  have h_le_hyp_14282 : 0 ≤ h_step_hyp_47614 * Y := by positivity
  have h_le_hyp_5282 : 0 ≤ (A : ℝ) * c * K₁' := by positivity
  obtain ⟨ArtinGaloisNs2082, h_step_hyp_5612⟩ : ∃ N : ℝ, N = MatrixLinearNs1992 + h_step_hyp_37226 * (X₀ + 1) + h_step_hyp_47614 * Y + h_step_hyp_37226 + A * c * K₁' := ⟨_, rfl⟩
  refine ⟨⌈ArtinGaloisNs2082⌉₊, ?_⟩
  have h_le_hyp_2250 : ArtinGaloisNs2082 ≤ (⌈ArtinGaloisNs2082⌉₊ : ℝ) := Nat.le_ceil _
  intro F _ _ hd J z β a b matrix_eq_zero_lem_168 hz hβ hb ha
  have h_le_hyp_15032 : 1 ≤ discrLogAbsDef_6 F := (witt_subspace_eq_of_mvpoly_poly_lem_350 F).1
  have h_lt_hyp_1466 : 0 ≤ J := by linarith
  have hd' : (finrank ℚ F : ℝ) = d := by exact_mod_cast hd
  have core_arithmetic_eq_lem_3242 : (1 : ℝ) ≤ d := by
    rw [← hd']
    exact_mod_cast (Module.finrank_pos : 0 < finrank ℚ F)
  have h_abs_le_hyp_124 : C * J ≤ C₀ * J := mul_le_mul_of_nonneg_right h_step_hyp_31332 h_lt_hyp_1466
  have h_le_hyp_14160 : 0 ≤ C₀ * J := by positivity
  have hzC₀ : ∀ f i, ht (z f i) ≤ C₀ * J := fun f i => (hz f i).trans h_abs_le_hyp_124
  have hH : discrLogAbsDef_6 F ≤ (C₀ + 1) * J := by linarith
  choose n₀ hn₀ using fun f => hK₁ F hd (z f) ((C₀ + 1) * J) hH fun i => by linarith [hzC₀ f i]
  choose w₀ hw₀ using fun f i => (hn₀ f).2.1 i
  have h_step_hyp_13128 : ∀ f, logHeightFinrankDef_2 (n₀ f) ≤ K₁' * ((C₀ + 1) * J) := fun f =>
    (hn₀ f).2.2.1.trans (mul_le_mul_of_nonneg_right h_step_hyp_54012 (by positivity))
  obtain ⟨T, h_step_hyp_60652⟩ : ∃ T : ℝ, T = K₁' * ((C₀ + 1) * J) + d * (C₀ * J) := ⟨_, rfl⟩
  have h_mvpoly_poly_hyp_58 : 0 ≤ (d : ℝ) * (C₀ * J) := by positivity
  have hKC : 0 ≤ K₁' * ((C₀ + 1) * J) := by positivity
  have val_fld_2864 : 0 ≤ T := by linarith
  have h_step_hyp_22888 : ∀ f, logHeightFinrankDef_2 (n₀ f) ≤ T := fun f => by linarith [h_step_hyp_13128 f]
  have h_mem_hyp_1716 : ∀ f i, logHeightFinrankDef_2 (w₀ f i) ≤ T := fun f i => by
    have h := finrank_le_lem_126 witt_subspace_eq_of_mvpoly_poly_lem_350 matrixDef_584 (n₀ f) (w₀ f i) (z f i) (C₀ * J) h_le_hyp_14160 (hzC₀ f i) (hw₀ f i)
    rw [hd'] at h
    linarith [h_step_hyp_13128 f]
  have h_le_hyp_6648 : C₀ * J ≤ (K₁' * (C₀ + 1) + d * C₀ + C₀ + 1) * J := by
    have : (K₁' * (C₀ + 1) + d * C₀ + C₀ + 1) * J = K₁' * ((C₀ + 1) * J) + d * (C₀ * J) + C₀ * J + J := by ring
    linarith
  have h_eq_hyp_4666 : T ≤ (K₁' * (C₀ + 1) + d * C₀ + C₀ + 1) * J := by
    have : (K₁' * (C₀ + 1) + d * C₀ + C₀ + 1) * J = K₁' * ((C₀ + 1) * J) + d * (C₀ * J) + C₀ * J + J := by ring
    linarith
  obtain ⟨n₁, w₁, y, ν, ν', hn₁, hy, hTν, h_norm_lt_hyp_24, h_step_hyp_62558, hΘ, hinf⟩ := h_exp_le_hyp_28 F hd J T z β a matrix_eq_zero_lem_168
    (fun f i => (hzC₀ f i).trans h_le_hyp_6648) (fun f => ⟨(hβ f).1, ((hβ f).2.trans h_abs_le_hyp_124).trans h_le_hyp_6648⟩) ha val_fld_2864 h_eq_hyp_4666
  obtain ⟨h_step_hyp_39314, matrix_det_ne_zero_of_lin_indep_lem_4, h_step_hyp_26862, -, h_ne_zero_hyp_1932⟩ := common F φ fun f => (β f)⁻¹
  have h_sum_hyp_212 : ∑ f, ht (β f)⁻¹ ≤ c * (C₀ * J) := by
    have h := Finset.sum_le_sum fun f (_ : f ∈ Finset.univ) =>
      ((matrixDef_584 F).1 (β f)).trans_le ((hβ f).2.trans h_abs_le_hyp_124)
    rw [Finset.sum_const, Finset.card_univ, nsmul_eq_mul, ← h_step_hyp_53444] at h
    exact h
  have h_step_hyp_50314 : ∀ f, logHeightFinrankDef_2 (matrix_det_ne_zero_of_lin_indep_lem_4 f) ≤ h_le_hyp_7594 * J := fun f => by
    have h := (h_ne_zero_hyp_1932 f).2
    rw [hd'] at h
    have h2 : 2 * (d : ℝ) * ∑ f, ht (β f)⁻¹ ≤ 2 * d * (c * (C₀ * J)) :=
      mul_le_mul_of_nonneg_left h_sum_hyp_212 (by positivity)
    have h3 : h_le_hyp_7594 * J = 2 * d * (c * (C₀ * J)) := by rw [h_step_hyp_17626]; ring
    linarith
  have h_ne_zero_hyp_470 : (h_step_hyp_39314 : F) ≠ 0 := Nat.cast_ne_zero.2 h_step_hyp_26862.ne'
  obtain ⟨Θ, h_step_hyp_4054⟩ : ∃ Θ : F, Θ = ∑ f, (y f : F) * n₁ f ^ A / β f := ⟨_, rfl⟩
  rw [← h_step_hyp_4054] at hΘ hinf
  obtain ⟨L₀, h_step_hyp_38984⟩ : ∃ L₀ : 𝓞 F, L₀ = ∑ f, y f * n₁ f ^ A * matrix_det_ne_zero_of_lin_indep_lem_4 f := ⟨_, rfl⟩
  obtain ⟨L, h_log_abs_hyp_20⟩ : ∃ L : φ → 𝓞 F, L = fun f => n₀ f ^ A * matrix_det_ne_zero_of_lin_indep_lem_4 f := ⟨_, rfl⟩
  have h_eq_hyp_9814 : (L₀ : F) = h_step_hyp_39314 * Θ := by
    rw [h_step_hyp_38984, h_step_hyp_4054, Finset.mul_sum]
    simp only [map_sum, map_mul, map_pow, ← RingOfIntegers.coe_eq_algebraMap]
    refine Finset.sum_congr rfl fun f _ => ?_
    rw [(h_ne_zero_hyp_1932 f).1]
    ring
  have h_step_hyp_57816 : ∀ f, (L f : F) = (n₀ f : F) ^ A * (h_step_hyp_39314 * (β f)⁻¹) := fun f => by
    rw [h_log_abs_hyp_20]
    simp only [map_mul, map_pow, (h_ne_zero_hyp_1932 f).1]
  have h_lt_hyp_1648 : L₀ ≠ 0 := by
    intro h
    apply mul_ne_zero h_ne_zero_hyp_470 hΘ
    rw [← h_eq_hyp_9814, h]
    simp
  have h_step_hyp_52176 : ∀ f, (n₀ f : F) ≠ 0 := fun f h => (hn₀ f).1 (by exact_mod_cast h)
  have hL : ∀ f, L f ≠ 0 := fun f h => by
    have h' := h_step_hyp_57816 f
    have h0 : ((0 : 𝓞 F) : F) = 0 := by simp
    rw [h, h0] at h'
    exact mul_ne_zero (pow_ne_zero _ (h_step_hyp_52176 f)) (mul_ne_zero h_ne_zero_hyp_470 (inv_ne_zero (hβ f).1)) h'.symm
  have h_le_hyp_682 : logHeightFinrankDef_2 L₀ ≤ X₀ * J := by
    have hB : 0 ≤ (MatrixLinearNs1992 + A * MatrixLinearNs1992 + h_le_hyp_7594) * J := by positivity
    have h := card_sum_le_lem_148 witt_subspace_eq_of_mvpoly_poly_lem_350 Finset.univ (fun f => y f * n₁ f ^ A * matrix_det_ne_zero_of_lin_indep_lem_4 f) _ hB fun f _ => by
      have h1 := combinatorics_graph_le_lem_412 witt_subspace_eq_of_mvpoly_poly_lem_350 (y f * n₁ f ^ A) (matrix_det_ne_zero_of_lin_indep_lem_4 f)
      have h2 := combinatorics_graph_le_lem_412 witt_subspace_eq_of_mvpoly_poly_lem_350 (y f) (n₁ f ^ A)
      have h3 := log_height_eq_lem_48 witt_subspace_eq_of_mvpoly_poly_lem_350 (n₁ f) A
      have h4 : (A : ℝ) * logHeightFinrankDef_2 (n₁ f) ≤ A * (MatrixLinearNs1992 * J) := mul_le_mul_of_nonneg_left (((hn₁ f).2.1).trans h_norm_lt_hyp_24) hA
      have h5 := (hy f).trans h_step_hyp_62558
      have core_arithmetic_eq_lem_23628 := h_step_hyp_50314 f
      have h7 : (MatrixLinearNs1992 + A * MatrixLinearNs1992 + h_le_hyp_7594) * J = MatrixLinearNs1992 * J + A * (MatrixLinearNs1992 * J) + h_le_hyp_7594 * J := by ring
      linarith
    rw [Finset.card_univ, ← h_step_hyp_53444] at h
    have h_dvd_hyp_98 : X₀ * J = (MatrixLinearNs1992 + A * MatrixLinearNs1992 + h_le_hyp_7594) * J + c * J := by rw [h_step_hyp_60256]; ring
    have h_eq_hyp_32 : c ≤ c * J := le_mul_of_one_le_right hc (h_le_hyp_15032.trans matrix_eq_zero_lem_168)
    rw [h_step_hyp_38984]
    linarith
  have h_log_hyp_276 : ∀ f, logHeightFinrankDef_2 (L f) ≤ A * (K₁' * ((C₀ + 1) * J)) + h_le_hyp_7594 * J := fun f => by
    have h1 := combinatorics_graph_le_lem_412 witt_subspace_eq_of_mvpoly_poly_lem_350 (n₀ f ^ A) (matrix_det_ne_zero_of_lin_indep_lem_4 f)
    have h2 := log_height_eq_lem_48 witt_subspace_eq_of_mvpoly_poly_lem_350 (n₀ f) A
    have h3 : (A : ℝ) * logHeightFinrankDef_2 (n₀ f) ≤ A * (K₁' * ((C₀ + 1) * J)) := mul_le_mul_of_nonneg_left (h_step_hyp_13128 f) hA
    have h4 := h_step_hyp_50314 f
    rw [h_log_abs_hyp_20]
    linarith
  have h_le_hyp_13174 : 0 ≤ X₀ * J := by positivity
  have h_ideal_hyp_20 : discrLogAbsDef_6 F ≤ (X₀ + 1) * J := by linarith
  obtain ⟨U, M, x, hU, hM, h_step_hyp_6948, val_fld_5832, hxI, h_step_hyp_480, hnorm⟩ :=
    h_step_hyp_35326 F hd L₀ L ((X₀ + 1) * J) h_lt_hyp_1648 h_ideal_hyp_20 (by linarith)
  have h_matrix_eq_hyp_2 : logHeightFinrankDef_2 U ≤ h_step_hyp_37226 * ((X₀ + 1) * J) := h_step_hyp_6948.trans (mul_le_mul_of_nonneg_right h_step_hyp_3912 (by positivity))
  have h_le_hyp_7162 : logHeightFinrankDef_2 M ≤ h_step_hyp_37226 * discrLogAbsDef_6 F := val_fld_5832.trans (mul_le_mul_of_nonneg_right h_step_hyp_3912 (by linarith))
  have h_step_hyp_2166 : (d * h_step_hyp_37226 * (X₀ + 1) + h_step_hyp_37226 + X₀ + 1 + A * K₁' * (C₀ + 1) + h_le_hyp_7594) * J = Y * J := by rw [h_step_hyp_54166]; ring
  have hp1 : 0 ≤ d * h_step_hyp_37226 * ((X₀ + 1) * J) := by positivity
  have hp2 : 0 ≤ h_step_hyp_37226 * J := by positivity
  have hp3 : 0 ≤ A * K₁' * ((C₀ + 1) * J) := by positivity
  have h_le_hyp_6776 : 0 ≤ h_le_hyp_7594 * J := by positivity
  have hxB : logHeightFinrankDef_2 x ≤ Y * J := by
    have h1 := finrank_le_lem_320 witt_subspace_eq_of_mvpoly_poly_lem_350 x U hU
    rw [mul_comm x U, ← h_step_hyp_480, hd'] at h1
    have h2 := combinatorics_graph_le_lem_412 witt_subspace_eq_of_mvpoly_poly_lem_350 M L₀
    have h3 : ((d : ℝ) - 1) * logHeightFinrankDef_2 U ≤ d * (h_step_hyp_37226 * ((X₀ + 1) * J)) := by
      have h5 := log_height_ne_zero_lem_4 witt_subspace_eq_of_mvpoly_poly_lem_350 U
      have core_arithmetic_eq_lem_23628 : ((d : ℝ) - 1) * logHeightFinrankDef_2 U ≤ (d - 1) * (h_step_hyp_37226 * ((X₀ + 1) * J)) :=
        mul_le_mul_of_nonneg_left h_matrix_eq_hyp_2 (by linarith)
      have h7 : 0 ≤ h_step_hyp_37226 * ((X₀ + 1) * J) := by positivity
      linarith
    have h4 : h_step_hyp_37226 * discrLogAbsDef_6 F ≤ h_step_hyp_37226 * J := mul_le_mul_of_nonneg_left matrix_eq_zero_lem_168 h_le_hyp_12404
    linarith
  obtain ⟨g, μ, hxg, hg, hμ⟩ := h_le_hyp_3118 F hd L₀ L x (Y * J) h_lt_hyp_1648 (by linarith) (by linarith)
    (fun f => (h_log_hyp_276 f).trans (by linarith)) hxB hxI
  have coreArithmeticDef_2274 : (M : F) * Θ = U * (∑ f, (g f : F) * n₀ f ^ A / β f + μ * Θ) := by
    have h := congrArg (fun t : 𝓞 F => (t : F)) h_step_hyp_480
    simp only [hxg, map_add, map_sum, map_mul, ← RingOfIntegers.coe_eq_algebraMap] at h
    rw [h_eq_hyp_9814] at h
    simp only [h_step_hyp_57816] at h
    have hs : ∑ f, (g f : F) * ((n₀ f : F) ^ A * (h_step_hyp_39314 * (β f)⁻¹)) = h_step_hyp_39314 * ∑ f, (g f : F) * n₀ f ^ A / β f := by
      rw [Finset.mul_sum]
      exact Finset.sum_congr rfl fun f _ => by ring
    rw [hs] at h
    apply mul_left_cancel₀ h_ne_zero_hyp_470
    linear_combination h
  obtain ⟨S₁, hS₁⟩ := fin_place_abs_le_lem (fun f => (n₀ f : F)) h_step_hyp_52176
  obtain ⟨S₂, hS₂⟩ := fin_place_abs_le_lem β fun f => (hβ f).1
  obtain ⟨S₃, h_mvpoly_poly_eq_hyp_42⟩ := fin_place_abs_le_lem (fun _ : Unit => (h_step_hyp_39314 : F)) fun _ => h_ne_zero_hyp_470
  obtain ⟨S, hS⟩ : ∃ S : Finset (FinitePlace F), ∀ w, w ∉ S →
      (∀ f, w (n₀ f : F) = 1) ∧ (∀ f, w (β f) = 1) ∧ w (h_step_hyp_39314 : F) = 1 := by
    refine ⟨S₁ ∪ S₂ ∪ S₃, fun w hw => ?_⟩
    simp only [Finset.mem_union, not_or] at hw
    exact ⟨hS₁ w hw.1.1, hS₂ w hw.1.2, h_mvpoly_poly_eq_hyp_42 w hw.2 ()⟩
  have prop_fld_480 : ∑ᶠ w : FinitePlace F, Real.log (w (L (b w) : F)) = A * ∑ w ∈ S, Real.log (w (n₀ (b w) : F)) +
      ∑ w ∈ S, Real.log (w (h_step_hyp_39314 : F)) - ∑ w ∈ S, Real.log (w (β (b w))) := by
    rw [sum_mem_of_fin_place_lem (S := S) _ fun w hw => by
      rw [h_step_hyp_57816, log_eq_of_fin_place_lem_4 w _ _ _ A (h_step_hyp_52176 _) h_ne_zero_hyp_470 (hβ _).1, (hS w hw).1, (hS w hw).2.1, (hS w hw).2.2]
      simp]
    rw [Finset.mul_sum, ← Finset.sum_add_distrib, ← Finset.sum_sub_distrib]
    exact Finset.sum_congr rfl fun w _ => by rw [h_step_hyp_57816, log_eq_of_fin_place_lem_4 w _ _ _ A (h_step_hyp_52176 _) h_ne_zero_hyp_470 (hβ _).1]
  have mvpoly_poly_tot_deg_le_lem_206 := product F (h_step_hyp_39314 : F) h_ne_zero_hyp_470
  rw [sum_mem_of_fin_place_lem (S := S) _ fun w hw => by rw [(hS w hw).2.2, Real.log_one]] at mvpoly_poly_tot_deg_le_lem_206
  have habs := absNorm F φ (Ideal.span (insert L₀ (Set.range L))) L
    (fun f => ⟨Ideal.subset_span (Set.mem_insert_of_mem _ ⟨f, rfl⟩), hL f⟩) b
  have hFn := log_card_le_of_fin_place_lem S n₀ z b K₁ hb (fun f => (hn₀ f).2.2.2) fun w hw => (hS w hw).1
  rw [← h_step_hyp_53444] at hFn
  have hP : artinGaloisDef (Algebra.norm ℤ L₀) =
      ∑ v : InfinitePlace F, v.mult * Real.log (v (h_step_hyp_39314 : F)) + ∑ v : InfinitePlace F, v.mult * Real.log (v Θ) := by
    rw [log_abs_eq_lem_14 witt_subspace_eq_of_mvpoly_poly_lem_350 L₀ h_lt_hyp_1648, ← Finset.sum_add_distrib]
    exact Finset.sum_congr rfl fun v _ => by rw [h_eq_hyp_9814, log_eq_of_inf_place_lem v _ _ h_ne_zero_hyp_470 hΘ]; ring
  have hQR : ∑ v : InfinitePlace F, v.mult * (Real.log (v Θ) + Real.log (v (β (a v)))) =
      ∑ v : InfinitePlace F, v.mult * Real.log (v Θ) + ∑ v : InfinitePlace F, v.mult * Real.log (v (β (a v))) := by
    rw [← Finset.sum_add_distrib]
    exact Finset.sum_congr rfl fun v _ => by ring
  have h_step_hyp_30152 : infPlaceFinPlaceDef_2 β a b =
      -(∑ v : InfinitePlace F, v.mult * Real.log (v (β (a v))) + ∑ w ∈ S, Real.log (w (β (b w)))) := by
    rw [infPlaceFinPlaceDef_2, sum_mem_of_fin_place_lem (S := S) _ fun w hw => by rw [(hS w hw).2.1, Real.log_one]]
  have h_le_hyp_11648 : 0 ≤ discrLogAbsDef_6 F := by linarith
  have hAF : -(A * (c * (K₁' * discrLogAbsDef_6 F))) ≤ A * ∑ w ∈ S, Real.log (w (n₀ (b w) : F)) := by
    have h1 : c * (K₁ * discrLogAbsDef_6 F) ≤ c * (K₁' * discrLogAbsDef_6 F) :=
      mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_right h_step_hyp_54012 h_le_hyp_11648) hc
    have h2 := mul_le_mul_of_nonneg_left
      (show -(c * (K₁' * discrLogAbsDef_6 F)) ≤ ∑ w ∈ S, Real.log (w (n₀ (b w) : F)) by linarith) hA
    linarith
  have h_le_hyp_14938 : h_step_hyp_49924 * discrLogAbsDef_6 F ≤ h_step_hyp_37226 * discrLogAbsDef_6 F := mul_le_mul_of_nonneg_right h_step_hyp_3912 h_le_hyp_11648
  have h_step_hyp_40776 : ((MatrixLinearNs1992 : ℝ) + h_step_hyp_37226 + A * c * K₁') * discrLogAbsDef_6 F ≤ ⌈ArtinGaloisNs2082⌉₊ * discrLogAbsDef_6 F :=
    mul_le_mul_of_nonneg_right (by linarith) h_le_hyp_11648
  have h_le_hyp_5224 : ∀ t : ℝ, t ≤ ArtinGaloisNs2082 → t * J ≤ ⌈ArtinGaloisNs2082⌉₊ * J := fun t ht => mul_le_mul_of_nonneg_right (ht.trans h_le_hyp_2250) h_lt_hyp_1466
  have h_le_hyp_3216 : 0 ≤ Y * J := by positivity
  have h_le_hyp_7400 : ∀ f, logHeightFinrankDef_2 (g f) ≤ ⌈ArtinGaloisNs2082⌉₊ * J := fun f => by
    have h2 : ArtinGaloisStruct496 * (Y * J) ≤ h_step_hyp_47614 * (Y * J) := mul_le_mul_of_nonneg_right h_step_hyp_45386 h_le_hyp_3216
    have h3 := h_le_hyp_5224 (h_step_hyp_47614 * Y) (by linarith)
    linarith [hg f]
  have h_le_hyp_13864 : logHeightFinrankDef_2 μ ≤ ⌈ArtinGaloisNs2082⌉₊ * J := by
    have h2 : ArtinGaloisStruct496 * (Y * J) ≤ h_step_hyp_47614 * (Y * J) := mul_le_mul_of_nonneg_right h_step_hyp_45386 h_le_hyp_3216
    have h3 := h_le_hyp_5224 (h_step_hyp_47614 * Y) (by linarith)
    linarith
  have h_le_hyp_10746 : logHeightFinrankDef_2 U ≤ ⌈ArtinGaloisNs2082⌉₊ * J := by
    have h3 := h_le_hyp_5224 (h_step_hyp_37226 * (X₀ + 1)) (by linarith)
    linarith
  have hMN : logHeightFinrankDef_2 M ≤ ⌈ArtinGaloisNs2082⌉₊ * discrLogAbsDef_6 F := h_le_hyp_7162.trans (mul_le_mul_of_nonneg_right (by linarith) h_le_hyp_11648)
  refine ⟨fun f s => cond s (n₁ f) (n₀ f), fun f s i => cond s (w₁ f i) (w₀ f i), y, g, U, M, μ, ν, ν', ?_,
    fun f => ⟨hy f, h_le_hyp_7400 f⟩, h_norm_lt_hyp_24.trans (h_le_hyp_5224 MatrixLinearNs1992 (by linarith)), h_step_hyp_62558.trans (h_le_hyp_5224 MatrixLinearNs1992 (by linarith)), hU, h_le_hyp_10746, hM, hMN,
    h_le_hyp_13864, ?_, ?_, ?_⟩
  · intro f s
    cases s
    · exact ⟨(hn₀ f).1, (h_step_hyp_22888 f).trans hTν, fun i => ⟨hw₀ f i, (h_mem_hyp_1716 f i).trans hTν⟩⟩
    · exact hn₁ f
  · simp only [Bool.cond_true]
    rw [← h_step_hyp_4054]
    exact hΘ
  · simp only [Bool.cond_true, Bool.cond_false]
    rw [← h_step_hyp_4054]
    exact coreArithmeticDef_2274
  · linarith

end Arithmetic2.Variants.WittSubspaceNs612.WittSubspaceNs50
