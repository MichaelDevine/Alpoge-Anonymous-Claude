module
public import Proofs.NumberField.NumberFieldPlaceFinrank13

@[expose] public section

noncomputable section
namespace aux_sym_5167.AuxNs105.aux_sym_5681.AuxNs278
open aux_sym_5167.V aux_sym_5167.V.aux_sym_309 NumberField Module aux_sym_4157
open aux_sym_5167.aux_sym_349 (aux_sym_2211 aux_sym_7133)

namespace AuxNs3768

variable {F : Type} [Field F] [NumberField F]

theorem aux_lem_4545 (aux_sym_8186 : numberFieldPlaceDef_4) (x y : 𝓞 F) : aux_sym_2211 (x * y) ≤ aux_sym_2211 x + aux_sym_2211 y := ((aux_sym_8186 F).2 x y).1

theorem aux_le_lem_9496 (aux_sym_8186 : numberFieldPlaceDef_4) (x y : 𝓞 F) : aux_sym_2211 (x + y) ≤ max (aux_sym_2211 x) (aux_sym_2211 y) + 1 := ((aux_sym_8186 F).2 x y).2.1

theorem aux_le_lem_8466 (aux_sym_8186 : numberFieldPlaceDef_4) (x : 𝓞 F) : 0 ≤ aux_sym_2211 x := ((aux_sym_8186 F).2 x x).2.2.2.1

theorem aux_le_lem_9845 (aux_sym_8186 : numberFieldPlaceDef_4) (x y : 𝓞 F) (hy : y ≠ 0) :
    aux_sym_2211 x ≤ aux_sym_2211 (x * y) + ((finrank ℚ F : ℝ) - 1) * aux_sym_2211 y := ((aux_sym_8186 F).2 x y).2.2.2.2.1 hy

theorem norm_log_eq_lem_8 (aux_sym_8186 : numberFieldPlaceDef_4) (x : 𝓞 F) (hx : x ≠ 0) :
    aux_sym_17 (Algebra.norm ℤ x) = ∑ v : InfinitePlace F, v.mult * Real.log (v (x : F)) :=
  ((aux_sym_8186 F).2 x x).2.2.2.2.2.2.2.1 hx

theorem place_exp_iff_lem (aux_sym_8186 : numberFieldPlaceDef_4) (x : 𝓞 F) (L : ℝ) (hL : 0 ≤ L) :
    aux_sym_2211 x ≤ L ↔ ∀ v : InfinitePlace F, v (x : F) ≤ Real.exp L := ((aux_sym_8186 F).2 x x).2.2.2.2.2.2.2.2.1 L hL

theorem aux_eq_zero_lem_513 (aux_sym_8186 : numberFieldPlaceDef_4) : aux_sym_2211 (0 : 𝓞 F) = 0 := by
  have h := ((aux_sym_8186 F).2 0 0).2.2.2.2.2.2.2.2.2 0
  simpa [aux_sym_17] using h

theorem aux_lem_30658 (aux_sym_8186 : numberFieldPlaceDef_4) : aux_sym_2211 (1 : 𝓞 F) = 0 := by
  have h := ((aux_sym_8186 F).2 0 0).2.2.2.2.2.2.2.2.2 1
  simpa [aux_sym_17] using h

theorem aux_lem_26450 (aux_sym_8186 : numberFieldPlaceDef_4) (x : 𝓞 F) (n : ℕ) : aux_sym_2211 (x ^ n) ≤ n * aux_sym_2211 x := by
  induction n with
  | zero => simp [aux_lem_30658 aux_sym_8186]
  | succ n ih =>
    rw [pow_succ]
    have := aux_lem_4545 aux_sym_8186 (x ^ n) x
    push_cast
    linarith

theorem card_sum_le_of_finset_lem_16 (aux_sym_8186 : numberFieldPlaceDef_4) {ι : Type} (s : Finset ι) (x : ι → 𝓞 F) (B : ℝ) (hB : 0 ≤ B)
    (h : ∀ i ∈ s, aux_sym_2211 (x i) ≤ B) : aux_sym_2211 (∑ i ∈ s, x i) ≤ B + s.card := by
  classical
  induction s using Finset.induction_on with
  | empty => simp [aux_eq_zero_lem_513 aux_sym_8186, hB]
  | insert a s ha ih =>
    rw [Finset.sum_insert ha, Finset.card_insert_of_notMem ha]
    have h1 := aux_le_lem_9496 aux_sym_8186 (x a) (∑ i ∈ s, x i)
    have h2 := h a (Finset.mem_insert_self a s)
    have h3 := ih fun i hi => h i (Finset.mem_insert_of_mem hi)
    have h4 : (0 : ℝ) ≤ s.card := Nat.cast_nonneg _
    have h5 : max (aux_sym_2211 (x a)) (aux_sym_2211 (∑ i ∈ s, x i)) ≤ B + s.card := max_le (by linarith) h3
    push_cast
    linarith

theorem finrank_le_lem_35 (aux_sym_8186 : numberFieldPlaceDef_4) (aux_sym_6661 : AuxNs4252) (n y : 𝓞 F) (x : F) (B : ℝ) (hB : 0 ≤ B)
    (hx : ht x ≤ B) (hy : (y : F) = n * x) : aux_sym_2211 y ≤ aux_sym_2211 n + finrank ℚ F * B := by
  have hL : 0 ≤ aux_sym_2211 n + finrank ℚ F * B := add_nonneg (aux_le_lem_8466 aux_sym_8186 n) (by positivity)
  refine (place_exp_iff_lem aux_sym_8186 y _ hL).2 fun v => ?_
  have hn := (place_exp_iff_lem aux_sym_8186 n (aux_sym_2211 n) (aux_le_lem_8466 aux_sym_8186 n)).1 le_rfl v
  have hxv : v x ≤ Real.exp (finrank ℚ F * B) := by
    by_cases hx0 : x = 0
    · simp [hx0, Real.exp_nonneg]
    · have hpos : 0 < v x := InfinitePlace.pos_iff.2 hx0
      have habs := (aux_sym_6661 F).2 x hx0 v
      have aux_sym_5417 : Real.log (v x) ≤ finrank ℚ F * B :=
        (le_abs_self _).trans (habs.trans (mul_le_mul_of_nonneg_left hx (by positivity)))
      exact (Real.log_le_iff_le_exp hpos).1 aux_sym_5417
  rw [hy, map_mul, Real.exp_add]
  exact mul_le_mul hn hxv (apply_nonneg v x) (Real.exp_nonneg _)

theorem le_of_place_lem_68 (w : FinitePlace F) (x : 𝓞 F) : w (x : F) ≤ 1 := by
  have h := FinitePlace.norm_le_one F w.maximalIdeal x
  rwa [FinitePlace.norm_embedding_eq] at h

theorem log_le_of_place_lem_9 (w : FinitePlace F) (x : 𝓞 F) : Real.log (w (x : F)) ≤ 0 :=
  Real.log_nonpos (apply_nonneg w _) (le_of_place_lem_68 w x)

theorem finset_lem_2 {ι : Type} [Fintype ι] (x : ι → F) (hx : ∀ i, x i ≠ 0) :
    ∃ S : Finset (FinitePlace F), ∀ w, w ∉ S → ∀ i, w (x i) = 1 := by
  classical
  refine ⟨Finset.univ.biUnion fun i => (FinitePlace.hasFiniteMulSupport (hx i)).toFinset, fun w hw i => ?_⟩
  by_contra h
  exact hw (Finset.mem_biUnion.2 ⟨i, Finset.mem_univ _, (Set.Finite.mem_toFinset _).2 h⟩)

theorem sum_eq_of_place_finset_lem {S : Finset (FinitePlace F)} (g : FinitePlace F → ℝ) (hg : ∀ w, w ∉ S → g w = 0) :
    ∑ᶠ w, g w = ∑ w ∈ S, g w :=
  finsum_eq_sum_of_support_subset g fun w hw => by
    by_contra h
    exact hw (hg w h)


theorem log_card_le_of_place_lem_2 {ζ φ : Type} [Fintype φ] (S : Finset (FinitePlace F)) (n : φ → 𝓞 F) (z : φ → ζ → F)
    (b : FinitePlace F → φ) (K : ℝ) (hb : ∀ (w : FinitePlace F) i, w (z (b w) i) ≤ 1)
    (hK : ∀ f, -∑ᶠ (w : FinitePlace F) (_ : ∀ i, w (z f i) ≤ 1), Real.log (w (n f : F)) ≤ K * aux_sym_7133 F)
    (hS : ∀ w, w ∉ S → ∀ f, w (n f : F) = 1) :
    -(Fintype.card φ * (K * aux_sym_7133 F)) ≤ ∑ w ∈ S, Real.log (w (n (b w) : F)) := by
  classical
  have hf : ∀ f, ∑ᶠ (w : FinitePlace F) (_ : ∀ i, w (z f i) ≤ 1), Real.log (w (n f : F)) =
      ∑ w ∈ S, if ∀ i, w (z f i) ≤ 1 then Real.log (w (n f : F)) else 0 := fun f => by
    calc _ = ∑ᶠ w : FinitePlace F, if ∀ i, w (z f i) ≤ 1 then Real.log (w (n f : F)) else 0 :=
          finsum_congr fun w => finsum_eq_if
      _ = _ := sum_eq_of_place_finset_lem _ fun w hw => by simp [hS w hw f]
  have aux_sym_2202 : ∀ w : FinitePlace F,
      ∑ f, (if ∀ i, w (z f i) ≤ 1 then Real.log (w (n f : F)) else 0) ≤ Real.log (w (n (b w) : F)) := by
    intro w
    calc _ ≤ ∑ f, if f = b w then Real.log (w (n f : F)) else 0 := Finset.sum_le_sum fun f _ => by
          by_cases hfb : f = b w
          · subst hfb
            simp [hb w]
          · simp only [hfb, ↓reduceIte]
            split_ifs
            · exact log_le_of_place_lem_9 w _
            · exact le_rfl
      _ = _ := by simp
  have h1 : ∑ f, ∑ w ∈ S, (if ∀ i, w (z f i) ≤ 1 then Real.log (w (n f : F)) else 0) ≤
      ∑ w ∈ S, Real.log (w (n (b w) : F)) := by
    rw [Finset.sum_comm]
    exact Finset.sum_le_sum fun w _ => aux_sym_2202 w
  have h2 : ∑ _f : φ, -(K * aux_sym_7133 F) ≤
      ∑ f, ∑ w ∈ S, (if ∀ i, w (z f i) ≤ 1 then Real.log (w (n f : F)) else 0) :=
    Finset.sum_le_sum fun f _ => by
      rw [← hf f]
      linarith [hK f]
  rw [Finset.sum_const, Finset.card_univ, nsmul_eq_mul] at h2
  linarith

theorem log_eq_of_place_lem_4 (w : FinitePlace F) (n N β : F) (A : ℕ) (hn : n ≠ 0) (hN : N ≠ 0) (hβ : β ≠ 0) :
    Real.log (w (n ^ A * (N * β⁻¹))) = A * Real.log (w n) + Real.log (w N) - Real.log (w β) := by
  have h1 : 0 < w n := FinitePlace.pos_iff.2 hn
  have h2 : 0 < w N := FinitePlace.pos_iff.2 hN
  have h3 : 0 < w β := FinitePlace.pos_iff.2 hβ
  simp only [map_mul, map_pow, map_inv₀]
  rw [Real.log_mul (pow_pos h1 A).ne' (mul_pos h2 (inv_pos.2 h3)).ne', Real.log_mul h2.ne' (inv_pos.2 h3).ne',
    Real.log_pow, Real.log_inv]
  ring

omit [NumberField F] in
theorem log_eq_of_place_lem_2 (v : InfinitePlace F) (N Θ : F) (hN : N ≠ 0) (hΘ : Θ ≠ 0) :
    Real.log (v (N * Θ)) = Real.log (v N) + Real.log (v Θ) := by
  rw [map_mul, Real.log_mul (InfinitePlace.pos_iff.2 hN).ne' (InfinitePlace.pos_iff.2 hΘ).ne']


end AuxNs3768

open AuxNs3768 in
theorem aux_lem_20254 : AuxNs3768 := by
  intro aux_sym_8186 common aux_sym_6661 product absNorm coprime quotient reduce infinite ζ φ _ _ d A C
  classical
  obtain ⟨K₁, hK₁⟩ := coprime d ζ
  obtain ⟨C₀, hC₀, h_step_27643⟩ : ∃ C₀ : ℝ, 0 ≤ C₀ ∧ C ≤ C₀ := ⟨max C 0, le_max_right _ _, le_max_left _ _⟩
  obtain ⟨K₁', h_step_27736, h_step_47802⟩ : ∃ K : ℝ, 0 ≤ K ∧ K₁ ≤ K := ⟨max K₁ 0, le_max_right _ _, le_max_left _ _⟩
  obtain ⟨aux_sym_7768, h_step_15713⟩ := infinite ζ φ d A (K₁' * (C₀ + 1) + d * C₀ + C₀ + 1)
  obtain ⟨h_step_44178, h_step_31141⟩ := quotient d φ
  obtain ⟨aux_sym_8323, h_step_11496⟩ := reduce d φ
  obtain ⟨h_step_32872, h_step_44501, h_step_3444⟩ : ∃ K : ℝ, 0 ≤ K ∧ h_step_44178 ≤ K := ⟨max h_step_44178 0, le_max_right _ _, le_max_left _ _⟩
  obtain ⟨h_step_42101, h_step_56007, h_step_40062⟩ : ∃ K : ℝ, 0 ≤ K ∧ aux_sym_8323 ≤ K := ⟨max aux_sym_8323 0, le_max_right _ _, le_max_left _ _⟩
  obtain ⟨c, h_step_47321⟩ : ∃ c : ℝ, c = Fintype.card φ := ⟨_, rfl⟩
  have hc : 0 ≤ c := h_step_47321 ▸ Nat.cast_nonneg _
  have hA : (0 : ℝ) ≤ A := Nat.cast_nonneg _
  have h_step_27710 : (0 : ℝ) ≤ aux_sym_7768 := Nat.cast_nonneg _
  have aux_sym_6653 : (0 : ℝ) ≤ d := Nat.cast_nonneg _
  obtain ⟨h_step_27130, h_step_15538⟩ : ∃ B : ℝ, B = 2 * d * c * C₀ := ⟨_, rfl⟩
  have h_step_6508 : 0 ≤ h_step_27130 := by rw [h_step_15538]; positivity
  obtain ⟨X₀, h_step_53333⟩ : ∃ X : ℝ, X = aux_sym_7768 + A * aux_sym_7768 + h_step_27130 + c := ⟨_, rfl⟩
  have h_step_36059 : 0 ≤ X₀ := by rw [h_step_53333]; positivity
  have hAK : 0 ≤ (A : ℝ) * K₁' * (C₀ + 1) := by positivity
  have h_step_35709 : 0 ≤ (d : ℝ) * h_step_32872 * (X₀ + 1) := by positivity
  obtain ⟨Y, h_step_47949⟩ : ∃ Y : ℝ, Y = X₀ + 1 + A * K₁' * (C₀ + 1) + h_step_27130 + h_step_32872 + d * h_step_32872 * (X₀ + 1) := ⟨_, rfl⟩
  have hY : X₀ + 1 ≤ Y := by linarith
  have h_step_33655 : 0 ≤ Y := by linarith
  have h_step_42123 : 0 ≤ h_step_32872 * (X₀ + 1) := by positivity
  have h_step_51634 : 0 ≤ h_step_42101 * Y := by positivity
  have h_step_18942 : 0 ≤ (A : ℝ) * c * K₁' := by positivity
  obtain ⟨aux_sym_7106, h_step_4916⟩ : ∃ N : ℝ, N = aux_sym_7768 + h_step_32872 * (X₀ + 1) + h_step_42101 * Y + h_step_32872 + A * c * K₁' := ⟨_, rfl⟩
  refine ⟨⌈aux_sym_7106⌉₊, ?_⟩
  have h_step_8261 : aux_sym_7106 ≤ (⌈aux_sym_7106⌉₊ : ℝ) := Nat.le_ceil _
  intro F _ _ hd J z β a b aux_sym_5952 hz hβ hb ha
  have h_step_54600 : 1 ≤ aux_sym_7133 F := (aux_sym_8186 F).1
  have h_step_35628 : 0 ≤ J := by linarith
  have hd' : (finrank ℚ F : ℝ) = d := by exact_mod_cast hd
  have aux_sym_1538 : (1 : ℝ) ≤ d := by
    rw [← hd']
    exact_mod_cast (Module.finrank_pos : 0 < finrank ℚ F)
  have h_step_23322 : C * J ≤ C₀ * J := mul_le_mul_of_nonneg_right h_step_27643 h_step_35628
  have h_step_51185 : 0 ≤ C₀ * J := by positivity
  have hzC₀ : ∀ f i, ht (z f i) ≤ C₀ * J := fun f i => (hz f i).trans h_step_23322
  have hH : aux_sym_7133 F ≤ (C₀ + 1) * J := by linarith
  choose n₀ hn₀ using fun f => hK₁ F hd (z f) ((C₀ + 1) * J) hH fun i => by linarith [hzC₀ f i]
  choose w₀ hw₀ using fun f i => (hn₀ f).2.1 i
  have h_step_11573 : ∀ f, aux_sym_2211 (n₀ f) ≤ K₁' * ((C₀ + 1) * J) := fun f =>
    (hn₀ f).2.2.1.trans (mul_le_mul_of_nonneg_right h_step_47802 (by positivity))
  obtain ⟨T, h_step_53689⟩ : ∃ T : ℝ, T = K₁' * ((C₀ + 1) * J) + d * (C₀ * J) := ⟨_, rfl⟩
  have h_step_21744 : 0 ≤ (d : ℝ) * (C₀ * J) := by positivity
  have hKC : 0 ≤ K₁' * ((C₀ + 1) * J) := by positivity
  have aux_sym_4786 : 0 ≤ T := by linarith
  have h_step_20263 : ∀ f, aux_sym_2211 (n₀ f) ≤ T := fun f => by linarith [h_step_11573 f]
  have h_step_21449 : ∀ f i, aux_sym_2211 (w₀ f i) ≤ T := fun f i => by
    have h := finrank_le_lem_35 aux_sym_8186 aux_sym_6661 (n₀ f) (w₀ f i) (z f i) (C₀ * J) h_step_51185 (hzC₀ f i) (hw₀ f i)
    rw [hd'] at h
    linarith [h_step_11573 f]
  have h_step_23800 : C₀ * J ≤ (K₁' * (C₀ + 1) + d * C₀ + C₀ + 1) * J := by
    have : (K₁' * (C₀ + 1) + d * C₀ + C₀ + 1) * J = K₁' * ((C₀ + 1) * J) + d * (C₀ * J) + C₀ * J + J := by ring
    linarith
  have h_step_27001 : T ≤ (K₁' * (C₀ + 1) + d * C₀ + C₀ + 1) * J := by
    have : (K₁' * (C₀ + 1) + d * C₀ + C₀ + 1) * J = K₁' * ((C₀ + 1) * J) + d * (C₀ * J) + C₀ * J + J := by ring
    linarith
  obtain ⟨n₁, w₁, y, ν, ν', hn₁, hy, hTν, h_step_20257, h_step_55386, hΘ, hinf⟩ := h_step_15713 F hd J T z β a aux_sym_5952
    (fun f i => (hzC₀ f i).trans h_step_23800) (fun f => ⟨(hβ f).1, ((hβ f).2.trans h_step_23322).trans h_step_23800⟩) ha aux_sym_4786 h_step_27001
  obtain ⟨h_step_34744, aux_sym_1749, h_step_23747, -, h_step_51704⟩ := common F φ fun f => (β f)⁻¹
  have h_step_35312 : ∑ f, ht (β f)⁻¹ ≤ c * (C₀ * J) := by
    have h := Finset.sum_le_sum fun f (_ : f ∈ Finset.univ) =>
      ((aux_sym_6661 F).1 (β f)).trans_le ((hβ f).2.trans h_step_23322)
    rw [Finset.sum_const, Finset.card_univ, nsmul_eq_mul, ← h_step_47321] at h
    exact h
  have h_step_44538 : ∀ f, aux_sym_2211 (aux_sym_1749 f) ≤ h_step_27130 * J := fun f => by
    have h := (h_step_51704 f).2
    rw [hd'] at h
    have h2 : 2 * (d : ℝ) * ∑ f, ht (β f)⁻¹ ≤ 2 * d * (c * (C₀ * J)) :=
      mul_le_mul_of_nonneg_left h_step_35312 (by positivity)
    have h3 : h_step_27130 * J = 2 * d * (c * (C₀ * J)) := by rw [h_step_15538]; ring
    linarith
  have h_step_13966 : (h_step_34744 : F) ≠ 0 := Nat.cast_ne_zero.2 h_step_23747.ne'
  obtain ⟨Θ, h_step_3570⟩ : ∃ Θ : F, Θ = ∑ f, (y f : F) * n₁ f ^ A / β f := ⟨_, rfl⟩
  rw [← h_step_3570] at hΘ hinf
  obtain ⟨L₀, h_step_34450⟩ : ∃ L₀ : 𝓞 F, L₀ = ∑ f, y f * n₁ f ^ A * aux_sym_1749 f := ⟨_, rfl⟩
  obtain ⟨L, h_step_47527⟩ : ∃ L : φ → 𝓞 F, L = fun f => n₀ f ^ A * aux_sym_1749 f := ⟨_, rfl⟩
  have h_step_56014 : (L₀ : F) = h_step_34744 * Θ := by
    rw [h_step_34450, h_step_3570, Finset.mul_sum]
    simp only [map_sum, map_mul, map_pow, ← RingOfIntegers.coe_eq_algebraMap]
    refine Finset.sum_congr rfl fun f _ => ?_
    rw [(h_step_51704 f).1]
    ring
  have h_step_51169 : ∀ f, (L f : F) = (n₀ f : F) ^ A * (h_step_34744 * (β f)⁻¹) := fun f => by
    rw [h_step_47527]
    simp only [map_mul, map_pow, (h_step_51704 f).1]
  have h_step_39855 : L₀ ≠ 0 := by
    intro h
    apply mul_ne_zero h_step_13966 hΘ
    rw [← h_step_56014, h]
    simp
  have h_step_46190 : ∀ f, (n₀ f : F) ≠ 0 := fun f h => (hn₀ f).1 (by exact_mod_cast h)
  have hL : ∀ f, L f ≠ 0 := fun f h => by
    have h' := h_step_51169 f
    have h0 : ((0 : 𝓞 F) : F) = 0 := by simp
    rw [h, h0] at h'
    exact mul_ne_zero (pow_ne_zero _ (h_step_46190 f)) (mul_ne_zero h_step_13966 (inv_ne_zero (hβ f).1)) h'.symm
  have h_step_2482 : aux_sym_2211 L₀ ≤ X₀ * J := by
    have hB : 0 ≤ (aux_sym_7768 + A * aux_sym_7768 + h_step_27130) * J := by positivity
    have h := card_sum_le_of_finset_lem_16 aux_sym_8186 Finset.univ (fun f => y f * n₁ f ^ A * aux_sym_1749 f) _ hB fun f _ => by
      have h1 := aux_lem_4545 aux_sym_8186 (y f * n₁ f ^ A) (aux_sym_1749 f)
      have h2 := aux_lem_4545 aux_sym_8186 (y f) (n₁ f ^ A)
      have h3 := aux_lem_26450 aux_sym_8186 (n₁ f) A
      have h4 : (A : ℝ) * aux_sym_2211 (n₁ f) ≤ A * (aux_sym_7768 * J) := mul_le_mul_of_nonneg_left (((hn₁ f).2.1).trans h_step_20257) hA
      have h5 := (hy f).trans h_step_55386
      have aux_sym_10106 := h_step_44538 f
      have h7 : (aux_sym_7768 + A * aux_sym_7768 + h_step_27130) * J = aux_sym_7768 * J + A * (aux_sym_7768 * J) + h_step_27130 * J := by ring
      linarith
    rw [Finset.card_univ, ← h_step_47321] at h
    have h_step_21241 : X₀ * J = (aux_sym_7768 + A * aux_sym_7768 + h_step_27130) * J + c * J := by rw [h_step_53333]; ring
    have h_step_256 : c ≤ c * J := le_mul_of_one_le_right hc (h_step_54600.trans aux_sym_5952)
    rw [h_step_34450]
    linarith
  have h_step_27821 : ∀ f, aux_sym_2211 (L f) ≤ A * (K₁' * ((C₀ + 1) * J)) + h_step_27130 * J := fun f => by
    have h1 := aux_lem_4545 aux_sym_8186 (n₀ f ^ A) (aux_sym_1749 f)
    have h2 := aux_lem_26450 aux_sym_8186 (n₀ f) A
    have h3 : (A : ℝ) * aux_sym_2211 (n₀ f) ≤ A * (K₁' * ((C₀ + 1) * J)) := mul_le_mul_of_nonneg_left (h_step_11573 f) hA
    have h4 := h_step_44538 f
    rw [h_step_47527]
    linarith
  have h_step_47443 : 0 ≤ X₀ * J := by positivity
  have h_step_5900 : aux_sym_7133 F ≤ (X₀ + 1) * J := by linarith
  obtain ⟨U, M, x, hU, hM, h_step_6070, aux_sym_9596, hxI, h_step_388, hnorm⟩ :=
    h_step_31141 F hd L₀ L ((X₀ + 1) * J) h_step_39855 h_step_5900 (by linarith)
  have h_step_10717 : aux_sym_2211 U ≤ h_step_32872 * ((X₀ + 1) * J) := h_step_6070.trans (mul_le_mul_of_nonneg_right h_step_3444 (by positivity))
  have h_step_25686 : aux_sym_2211 M ≤ h_step_32872 * aux_sym_7133 F := aux_sym_9596.trans (mul_le_mul_of_nonneg_right h_step_3444 (by linarith))
  have h_step_1869 : (d * h_step_32872 * (X₀ + 1) + h_step_32872 + X₀ + 1 + A * K₁' * (C₀ + 1) + h_step_27130) * J = Y * J := by rw [h_step_47949]; ring
  have hp1 : 0 ≤ d * h_step_32872 * ((X₀ + 1) * J) := by positivity
  have hp2 : 0 ≤ h_step_32872 * J := by positivity
  have hp3 : 0 ≤ A * K₁' * ((C₀ + 1) * J) := by positivity
  have h_step_24319 : 0 ≤ h_step_27130 * J := by positivity
  have hxB : aux_sym_2211 x ≤ Y * J := by
    have h1 := aux_le_lem_9845 aux_sym_8186 x U hU
    rw [mul_comm x U, ← h_step_388, hd'] at h1
    have h2 := aux_lem_4545 aux_sym_8186 M L₀
    have h3 : ((d : ℝ) - 1) * aux_sym_2211 U ≤ d * (h_step_32872 * ((X₀ + 1) * J)) := by
      have h5 := aux_le_lem_8466 aux_sym_8186 U
      have aux_sym_10106 : ((d : ℝ) - 1) * aux_sym_2211 U ≤ (d - 1) * (h_step_32872 * ((X₀ + 1) * J)) :=
        mul_le_mul_of_nonneg_left h_step_10717 (by linarith)
      have h7 : 0 ≤ h_step_32872 * ((X₀ + 1) * J) := by positivity
      linarith
    have h4 : h_step_32872 * aux_sym_7133 F ≤ h_step_32872 * J := mul_le_mul_of_nonneg_left aux_sym_5952 h_step_44501
    linarith
  obtain ⟨g, μ, hxg, hg, hμ⟩ := h_step_11496 F hd L₀ L x (Y * J) h_step_39855 (by linarith) (by linarith)
    (fun f => (h_step_27821 f).trans (by linarith)) hxB hxI
  have aux_sym_8526 : (M : F) * Θ = U * (∑ f, (g f : F) * n₀ f ^ A / β f + μ * Θ) := by
    have h := congrArg (fun t : 𝓞 F => (t : F)) h_step_388
    simp only [hxg, map_add, map_sum, map_mul, ← RingOfIntegers.coe_eq_algebraMap] at h
    rw [h_step_56014] at h
    simp only [h_step_51169] at h
    have hs : ∑ f, (g f : F) * ((n₀ f : F) ^ A * (h_step_34744 * (β f)⁻¹)) = h_step_34744 * ∑ f, (g f : F) * n₀ f ^ A / β f := by
      rw [Finset.mul_sum]
      exact Finset.sum_congr rfl fun f _ => by ring
    rw [hs] at h
    apply mul_left_cancel₀ h_step_13966
    linear_combination h
  obtain ⟨S₁, hS₁⟩ := finset_lem_2 (fun f => (n₀ f : F)) h_step_46190
  obtain ⟨S₂, hS₂⟩ := finset_lem_2 β fun f => (hβ f).1
  obtain ⟨S₃, h_step_40384⟩ := finset_lem_2 (fun _ : Unit => (h_step_34744 : F)) fun _ => h_step_13966
  obtain ⟨S, hS⟩ : ∃ S : Finset (FinitePlace F), ∀ w, w ∉ S →
      (∀ f, w (n₀ f : F) = 1) ∧ (∀ f, w (β f) = 1) ∧ w (h_step_34744 : F) = 1 := by
    refine ⟨S₁ ∪ S₂ ∪ S₃, fun w hw => ?_⟩
    simp only [Finset.mem_union, not_or] at hw
    exact ⟨hS₁ w hw.1.1, hS₂ w hw.1.2, h_step_40384 w hw.2 ()⟩
  have aux_sym_2575 : ∑ᶠ w : FinitePlace F, Real.log (w (L (b w) : F)) = A * ∑ w ∈ S, Real.log (w (n₀ (b w) : F)) +
      ∑ w ∈ S, Real.log (w (h_step_34744 : F)) - ∑ w ∈ S, Real.log (w (β (b w))) := by
    rw [sum_eq_of_place_finset_lem (S := S) _ fun w hw => by
      rw [h_step_51169, log_eq_of_place_lem_4 w _ _ _ A (h_step_46190 _) h_step_13966 (hβ _).1, (hS w hw).1, (hS w hw).2.1, (hS w hw).2.2]
      simp]
    rw [Finset.mul_sum, ← Finset.sum_add_distrib, ← Finset.sum_sub_distrib]
    exact Finset.sum_congr rfl fun w _ => by rw [h_step_51169, log_eq_of_place_lem_4 w _ _ _ A (h_step_46190 _) h_step_13966 (hβ _).1]
  have aux_sym_8200 := product F (h_step_34744 : F) h_step_13966
  rw [sum_eq_of_place_finset_lem (S := S) _ fun w hw => by rw [(hS w hw).2.2, Real.log_one]] at aux_sym_8200
  have habs := absNorm F φ (Ideal.span (insert L₀ (Set.range L))) L
    (fun f => ⟨Ideal.subset_span (Set.mem_insert_of_mem _ ⟨f, rfl⟩), hL f⟩) b
  have hFn := log_card_le_of_place_lem_2 S n₀ z b K₁ hb (fun f => (hn₀ f).2.2.2) fun w hw => (hS w hw).1
  rw [← h_step_47321] at hFn
  have hP : aux_sym_17 (Algebra.norm ℤ L₀) =
      ∑ v : InfinitePlace F, v.mult * Real.log (v (h_step_34744 : F)) + ∑ v : InfinitePlace F, v.mult * Real.log (v Θ) := by
    rw [norm_log_eq_lem_8 aux_sym_8186 L₀ h_step_39855, ← Finset.sum_add_distrib]
    exact Finset.sum_congr rfl fun v _ => by rw [h_step_56014, log_eq_of_place_lem_2 v _ _ h_step_13966 hΘ]; ring
  have hQR : ∑ v : InfinitePlace F, v.mult * (Real.log (v Θ) + Real.log (v (β (a v)))) =
      ∑ v : InfinitePlace F, v.mult * Real.log (v Θ) + ∑ v : InfinitePlace F, v.mult * Real.log (v (β (a v))) := by
    rw [← Finset.sum_add_distrib]
    exact Finset.sum_congr rfl fun v _ => by ring
  have h_step_26621 : numberFieldPlaceLogDef_2 β a b =
      -(∑ v : InfinitePlace F, v.mult * Real.log (v (β (a v))) + ∑ w ∈ S, Real.log (w (β (b w)))) := by
    rw [numberFieldPlaceLogDef_2, sum_eq_of_place_finset_lem (S := S) _ fun w hw => by rw [(hS w hw).2.1, Real.log_one]]
  have h_step_41908 : 0 ≤ aux_sym_7133 F := by linarith
  have hAF : -(A * (c * (K₁' * aux_sym_7133 F))) ≤ A * ∑ w ∈ S, Real.log (w (n₀ (b w) : F)) := by
    have h1 : c * (K₁ * aux_sym_7133 F) ≤ c * (K₁' * aux_sym_7133 F) :=
      mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_right h_step_47802 h_step_41908) hc
    have h2 := mul_le_mul_of_nonneg_left
      (show -(c * (K₁' * aux_sym_7133 F)) ≤ ∑ w ∈ S, Real.log (w (n₀ (b w) : F)) by linarith) hA
    linarith
  have h_step_54252 : h_step_44178 * aux_sym_7133 F ≤ h_step_32872 * aux_sym_7133 F := mul_le_mul_of_nonneg_right h_step_3444 h_step_41908
  have h_step_36023 : ((aux_sym_7768 : ℝ) + h_step_32872 + A * c * K₁') * aux_sym_7133 F ≤ ⌈aux_sym_7106⌉₊ * aux_sym_7133 F :=
    mul_le_mul_of_nonneg_right (by linarith) h_step_41908
  have h_step_18732 : ∀ t : ℝ, t ≤ aux_sym_7106 → t * J ≤ ⌈aux_sym_7106⌉₊ * J := fun t ht => mul_le_mul_of_nonneg_right (ht.trans h_step_8261) h_step_35628
  have h_step_11755 : 0 ≤ Y * J := by positivity
  have h_step_26496 : ∀ f, aux_sym_2211 (g f) ≤ ⌈aux_sym_7106⌉₊ * J := fun f => by
    have h2 : aux_sym_8323 * (Y * J) ≤ h_step_42101 * (Y * J) := mul_le_mul_of_nonneg_right h_step_40062 h_step_11755
    have h3 := h_step_18732 (h_step_42101 * Y) (by linarith)
    linarith [hg f]
  have h_step_50151 : aux_sym_2211 μ ≤ ⌈aux_sym_7106⌉₊ * J := by
    have h2 : aux_sym_8323 * (Y * J) ≤ h_step_42101 * (Y * J) := mul_le_mul_of_nonneg_right h_step_40062 h_step_11755
    have h3 := h_step_18732 (h_step_42101 * Y) (by linarith)
    linarith
  have h_step_38400 : aux_sym_2211 U ≤ ⌈aux_sym_7106⌉₊ * J := by
    have h3 := h_step_18732 (h_step_32872 * (X₀ + 1)) (by linarith)
    linarith
  have hMN : aux_sym_2211 M ≤ ⌈aux_sym_7106⌉₊ * aux_sym_7133 F := h_step_25686.trans (mul_le_mul_of_nonneg_right (by linarith) h_step_41908)
  refine ⟨fun f s => cond s (n₁ f) (n₀ f), fun f s i => cond s (w₁ f i) (w₀ f i), y, g, U, M, μ, ν, ν', ?_,
    fun f => ⟨hy f, h_step_26496 f⟩, h_step_20257.trans (h_step_18732 aux_sym_7768 (by linarith)), h_step_55386.trans (h_step_18732 aux_sym_7768 (by linarith)), hU, h_step_38400, hM, hMN,
    h_step_50151, ?_, ?_, ?_⟩
  · intro f s
    cases s
    · exact ⟨(hn₀ f).1, (h_step_20263 f).trans hTν, fun i => ⟨hw₀ f i, (h_step_21449 f i).trans hTν⟩⟩
    · exact hn₁ f
  · simp only [Bool.cond_true]
    rw [← h_step_3570]
    exact hΘ
  · simp only [Bool.cond_true, Bool.cond_false]
    rw [← h_step_3570]
    exact aux_sym_8526
  · linarith

end aux_sym_5167.AuxNs105.aux_sym_5681.AuxNs278
