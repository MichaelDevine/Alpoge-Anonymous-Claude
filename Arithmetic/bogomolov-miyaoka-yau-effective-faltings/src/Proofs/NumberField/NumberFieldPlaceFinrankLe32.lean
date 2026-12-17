module
public import Proofs.NumberField.NumberFieldPlaceFinrank13

@[expose] public section

noncomputable section
namespace aux_sym_5167.AuxNs105.aux_sym_5681.AuxNs278
open aux_sym_5167.V.aux_sym_309 NumberField Module aux_sym_4157
open aux_sym_5167.aux_sym_349 (aux_sym_2211 aux_sym_7133)

namespace AuxNs5167

theorem le_of_number_field_place_lem_17 (aux_sym_8186 : numberFieldPlaceDef_4) {F : Type} [Field F] [NumberField F] {x : 𝓞 F} {L : ℝ} (hL : 0 ≤ L)
    (h : ∀ v : InfinitePlace F, Real.log (v (x : F)) ≤ L) : aux_sym_2211 x ≤ L := by
  obtain ⟨-, -, -, -, -, -, -, -, hiff, -⟩ := (aux_sym_8186 F).2 x x
  refine (hiff L hL).mpr fun v => ?_
  rcases (v.1.nonneg (x : F)).eq_or_lt with h0 | hpos
  · rw [show v (x : F) = 0 from h0.symm]
    exact (Real.exp_pos L).le
  · exact (Real.log_le_iff_le_exp hpos).mp (h v)

theorem log_le_of_number_field_place_lem_4 (aux_sym_6661 : AuxNs4252) {F : Type} [Field F] [NumberField F] {d : ℕ} (hd : finrank ℚ F = d)
    {x : F} {H : ℝ} (hH : 0 ≤ H) (hx : ht x ≤ H) (v : InfinitePlace F) : max 0 (Real.log (v x)) ≤ d * H := by
  have aux_sym_6653 : (0 : ℝ) ≤ d := Nat.cast_nonneg _
  refine max_le (mul_nonneg aux_sym_6653 hH) ?_
  rcases eq_or_ne x 0 with rfl | hx0
  · simpa using mul_nonneg aux_sym_6653 hH
  · have := (aux_sym_6661 F).2 x hx0 v
    rw [hd] at this
    exact (le_abs_self _).trans (this.trans (mul_le_mul_of_nonneg_left hx aux_sym_6653))

theorem sum_le_of_number_field_place_lem_5 {F φ : Type} [Field F] [NumberField F] [Fintype φ] (v : InfinitePlace F) (x : φ → F)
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

theorem log_eq_of_number_field_place_lem {F : Type} [Field F] [NumberField F] (v : InfinitePlace F) {y n β : F} (A : ℕ) (hy : y ≠ 0)
    (hn : n ≠ 0) (hβ : β ≠ 0) :
    Real.log (v (y * n ^ A / β)) = Real.log (v y) + A * Real.log (v n) - Real.log (v β) := by
  have hy' := (show 0 < v y from InfinitePlace.pos_iff.mpr hy).ne'
  have hn' := (show 0 < v n from InfinitePlace.pos_iff.mpr hn).ne'
  have hβ' := (show 0 < v β from InfinitePlace.pos_iff.mpr hβ).ne'
  rw [map_div₀, map_mul, map_pow, Real.log_div (mul_ne_zero hy' (pow_ne_zero _ hn')) hβ',
    Real.log_mul hy' (pow_ne_zero _ hn'), Real.log_pow]

theorem le_of_log_lem_55 {c x y : ℝ} (hc : 0 < c) (hx : 0 < x) (hy : 0 < y)
    (h : Real.log c + Real.log x ≤ Real.log y) : c * x ≤ y := by
  rw [← Real.log_mul hc.ne' hx.ne'] at h
  exact (Real.log_le_log_iff (mul_pos hc hx) hy).mp h

theorem aux_lem_21336 (aux_sym_8186 : numberFieldPlaceDef_4) (aux_sym_6661 : AuxNs4252) {F ζ : Type} [Field F] [NumberField F]
    [Fintype ζ] {d : ℕ} (hd : finrank ℚ F = d) {K : ℝ}
    (hK : ∀ (z : ζ → F) (H : ℝ), 0 ≤ H → (∀ i, ht (z i) ≤ H) → ∀ t : InfinitePlace F → ℝ,
      K * H ≤ ∑ v, v.mult * t v → ∃ n : 𝓞 F, n ≠ 0 ∧ (∀ i, ∃ y : 𝓞 F, (y : F) = n * z i) ∧
        ∀ v : InfinitePlace F, |Real.log (v (n : F)) - t v| ≤ 2 * d * aux_sym_7133 F)
    (z : ζ → F) {H T₁ : ℝ} (hH : 0 ≤ H) (hz : ∀ i, ht (z i) ≤ H) (hT₁ : 0 ≤ T₁)
    (hK₁ : max K 0 * H + d * (Fintype.card ζ * (d * H)) ≤ d * T₁) :
    ∃ n : 𝓞 F, n ≠ 0 ∧ (∀ v : InfinitePlace F, Real.log (v (n : F)) ≤ T₁ + 2 * d * aux_sym_7133 F) ∧
      aux_sym_2211 n ≤ T₁ + 2 * d * aux_sym_7133 F ∧ (∀ i, ∃ y : 𝓞 F, (y : F) = n * z i ∧ aux_sym_2211 y ≤ T₁ + 2 * d * aux_sym_7133 F) ∧
      ∀ v : InfinitePlace F, (∀ i, v (z i) ≤ 1) → T₁ - 2 * d * aux_sym_7133 F ≤ Real.log (v (n : F)) := by
  obtain ⟨S, hS⟩ : ∃ S : InfinitePlace F → ℝ, S = fun v => ∑ i, max 0 (Real.log (v (z i))) := ⟨_, rfl⟩
  have hS0 : ∀ v, 0 ≤ S v := fun v => by rw [hS]; exact Finset.sum_nonneg fun i _ => le_max_left _ _
  have h_step_49971 : ∀ v, S v ≤ Fintype.card ζ * (d * H) := fun v => by
    rw [hS]
    calc ∑ i, max 0 (Real.log (v (z i))) ≤ ∑ _i : ζ, (d : ℝ) * H :=
          Finset.sum_le_sum fun i _ => log_le_of_number_field_place_lem_4 aux_sym_6661 hd hH (hz i) v
      _ = _ := by simp
  have h_step_3067 : ∀ v i, max 0 (Real.log (v (z i))) ≤ S v := fun v i => by
    rw [hS]
    exact Finset.single_le_sum (f := fun i => max 0 (Real.log (v (z i)))) (fun j _ => le_max_left _ _)
      (Finset.mem_univ i)
  have h_step_5457 : ∑ v : InfinitePlace F, (v.mult : ℝ) = d := by
    rw [← Nat.cast_sum, InfinitePlace.sum_mult_eq, hd]
  have h_step_25190 : K * H ≤ ∑ v : InfinitePlace F, v.mult * (T₁ - S v) :=
    calc K * H ≤ max K 0 * H := mul_le_mul_of_nonneg_right (le_max_left _ _) hH
      _ ≤ d * (T₁ - Fintype.card ζ * (d * H)) := by linarith
      _ = ∑ v : InfinitePlace F, v.mult * (T₁ - Fintype.card ζ * (d * H)) := by rw [← Finset.sum_mul, h_step_5457]
      _ ≤ _ := Finset.sum_le_sum fun v _ => mul_le_mul_of_nonneg_left (by linarith [h_step_49971 v]) (Nat.cast_nonneg _)
  obtain ⟨n, aux_sym_1930, hy, hn⟩ := hK z H hH hz (fun v => T₁ - S v) h_step_25190
  have h_step_54600 : 0 ≤ 2 * (d : ℝ) * aux_sym_7133 F := by have := (aux_sym_8186 F).1; positivity
  have aux_sym_10764 : ∀ v : InfinitePlace F, Real.log (v (n : F)) ≤ T₁ - S v + 2 * d * aux_sym_7133 F := fun v => by
    linarith [(abs_le.mp (hn v)).2]
  have h_step_8984 : (n : F) ≠ 0 := by exact_mod_cast aux_sym_1930
  have h_step_46294 : ∀ v : InfinitePlace F, Real.log (v (n : F)) ≤ T₁ + 2 * d * aux_sym_7133 F := fun v => by
    linarith [aux_sym_10764 v, hS0 v]
  refine ⟨n, aux_sym_1930, h_step_46294, le_of_number_field_place_lem_17 aux_sym_8186 (by linarith) h_step_46294, fun i => ?_, fun v aux_sym_6589 => ?_⟩
  · obtain ⟨y, hyz⟩ := hy i
    refine ⟨y, hyz, le_of_number_field_place_lem_17 aux_sym_8186 (by linarith) fun v => ?_⟩
    rw [hyz, map_mul]
    rcases eq_or_ne (z i) 0 with h0 | h0
    · simp only [h0, map_zero, mul_zero, Real.log_zero]
      linarith
    · have h_step_48919 := (show 0 < v (n : F) from InfinitePlace.pos_iff.mpr h_step_8984).ne'
      have aux_sym_6080 := (show 0 < v (z i) from InfinitePlace.pos_iff.mpr h0).ne'
      rw [Real.log_mul h_step_48919 aux_sym_6080]
      linarith [aux_sym_10764 v, h_step_3067 v i, le_max_right 0 (Real.log (v (z i)))]
  · have h_step_54617 : S v = 0 := by
      rw [hS]
      exact Finset.sum_eq_zero fun i _ => max_eq_left (Real.log_nonpos (v.1.nonneg _) (aux_sym_6589 i))
    linarith [(abs_le.mp (hn v)).1]

theorem aux_lem_2351 (aux_sym_8186 : numberFieldPlaceDef_4) (aux_sym_4647 : AuxNs770) {F φ : Type} [Field F] [NumberField F] {d : ℕ}
    (hd : finrank ℚ F = d) (a : InfinitePlace F → φ) (f : φ) {Y : ℝ} (hY : 0 ≤ Y) :
    ∃ y : 𝓞 F, y ≠ 0 ∧ aux_sym_2211 y ≤ Y + 2 * d * aux_sym_7133 F ∧
      (∀ v, a v = f → Y - 2 * d * aux_sym_7133 F ≤ Real.log (v (y : F))) ∧
      ∀ v, a v ≠ f → Real.log (v (y : F)) ≤ 2 * d * aux_sym_7133 F := by
  classical
  have h_step_54600 : 0 ≤ 2 * (d : ℝ) * aux_sym_7133 F := by have := (aux_sym_8186 F).1; positivity
  obtain ⟨y, -, hy0, hy⟩ := aux_sym_4647 F ⊤ top_ne_bot (fun v => if a v = f then Y else 0) (by
    rw [Ideal.absNorm_top, Nat.cast_one, Real.log_one]
    exact Finset.sum_nonneg fun v _ => mul_nonneg (Nat.cast_nonneg _) (by split_ifs <;> linarith))
  rw [hd] at hy
  have aux_sym_10764 : ∀ v : InfinitePlace F, Real.log (v (y : F)) ≤ Y + 2 * d * aux_sym_7133 F := fun v => by
    have := (abs_le.mp (hy v)).2
    split_ifs at this <;> linarith
  refine ⟨y, hy0, le_of_number_field_place_lem_17 aux_sym_8186 (by linarith) aux_sym_10764, fun v aux_sym_6589 => ?_, fun v aux_sym_6589 => ?_⟩
  · have := (abs_le.mp (hy v)).1
    simp only [aux_sym_6589, ↓reduceIte] at this
    linarith
  · have := (abs_le.mp (hy v)).2
    simp only [aux_sym_6589, ↓reduceIte] at this
    linarith

end AuxNs5167

open AuxNs5167 in
theorem aux_lem_21430 : AuxNs5167 := by
  intro aux_sym_8186 aux_sym_4647 aux_sym_6661 sized ζ φ _ _ d A C
  obtain ⟨K, hK⟩ := sized d ζ
  obtain ⟨C₀, hC₀⟩ : ∃ x : ℝ, x = max C 0 := ⟨_, rfl⟩
  obtain ⟨a₁, ha₁⟩ : ∃ x : ℝ, x = C₀ + max K 0 * C₀ + d * Fintype.card ζ * C₀ + 2 * d := ⟨_, rfl⟩
  obtain ⟨b₁, hb₁⟩ : ∃ x : ℝ, x = 4 * d + 4 * A * d + 2 * d * C₀ + Real.log (2 * Fintype.card φ) + 1 :=
    ⟨_, rfl⟩
  obtain ⟨e₁, he₁⟩ : ∃ x : ℝ, x = d * (4 * d + 4 * A * d + 1) := ⟨_, rfl⟩
  refine ⟨⌈a₁ + (b₁ + 2 * d) + e₁⌉₊, ?_⟩
  intro F _ _ hd J T z β a aux_sym_5952 hz hβ ha aux_sym_4786 h_step_45494
  have h_step_8284 : 1 ≤ aux_sym_7133 F := (aux_sym_8186 F).1
  have hJ1 : 1 ≤ J := h_step_8284.trans aux_sym_5952
  have h_step_35628 : 0 ≤ J := by linarith
  have aux_sym_1538 : (1 : ℝ) ≤ d := by rw [← hd]; exact Nat.one_le_cast.mpr Module.finrank_pos
  have h_step_15698 : 0 ≤ C₀ := hC₀ ▸ le_max_right _ _
  have hK₀ : 0 ≤ max K 0 := le_max_right _ _
  have h_step_37854 : (0 : ℝ) ≤ A := Nat.cast_nonneg _
  obtain ⟨v₀⟩ : Nonempty (InfinitePlace F) := inferInstance
  have hm1 : (1 : ℝ) ≤ Fintype.card φ := Nat.one_le_cast.mpr (Fintype.card_pos_iff.mpr ⟨a v₀⟩)
  have h_step_27957 : 0 ≤ Real.log (2 * Fintype.card φ) := Real.log_nonneg (by linarith)
  have h_step_23322 : C * J ≤ C₀ * J := mul_le_mul_of_nonneg_right (hC₀ ▸ le_max_left _ _) h_step_35628
  have h_step_5457 : ∑ v : InfinitePlace F, (v.mult : ℝ) = d := by
    rw [← Nat.cast_sum, InfinitePlace.sum_mult_eq, hd]
  have hN : a₁ + (b₁ + 2 * d) + e₁ ≤ (⌈a₁ + (b₁ + 2 * d) + e₁⌉₊ : ℝ) := Nat.le_ceil _
  have h_step_23080 : 0 ≤ a₁ := by rw [ha₁]; positivity
  have h_step_16301 : 0 ≤ b₁ := by
    have : 0 ≤ 4 * (d : ℝ) + 4 * A * d + 2 * d * C₀ + 1 := by positivity
    linarith
  have h_step_25182 : 0 ≤ e₁ := by rw [he₁]; positivity
  have h_step_24930 : (d : ℝ) * aux_sym_7133 F ≤ d * J := mul_le_mul_of_nonneg_left aux_sym_5952 (by linarith)
  obtain ⟨T₁, hT₁⟩ : ∃ x : ℝ, x = T + (max K 0 * C₀ + d * Fintype.card ζ * C₀) * J := ⟨_, rfl⟩
  have h_step_53405 : T ≤ T₁ := by
    have : 0 ≤ (max K 0 * C₀ + d * Fintype.card ζ * C₀) * J := by positivity
    linarith
  have hH : 0 ≤ C₀ * J := mul_nonneg h_step_15698 h_step_35628
  have hK₁ : max K 0 * (C₀ * J) + d * (Fintype.card ζ * (d * (C₀ * J))) ≤ d * T₁ := by
    have h1 : max K 0 * (C₀ * J) ≤ d * (max K 0 * (C₀ * J)) := le_mul_of_one_le_left (by positivity) aux_sym_1538
    have h2 : 0 ≤ d * T := mul_nonneg (by linarith) aux_sym_4786
    rw [hT₁]
    linarith
  choose n aux_sym_1930 h_step_21323 h_step_43356 hw h_step_25576 using fun f =>
    aux_lem_21336 aux_sym_8186 aux_sym_6661 hd (hK F hd) (z f) hH (fun i => (hz f i).trans h_step_23322) (by linarith) hK₁
  choose w hwz h_step_30436 using hw
  obtain ⟨Y, hY⟩ : ∃ x : ℝ, x = b₁ * J := ⟨_, rfl⟩
  choose y hy0 h_step_14583 h_step_51923 h_step_2880 using fun f => aux_lem_2351 aux_sym_8186 aux_sym_4647 hd a f (hY ▸ mul_nonneg h_step_16301 h_step_35628)
  have h_step_45916 : ∀ f, β f ≠ 0 := fun f => (hβ f).1
  have h_step_8984 : ∀ f, (n f : F) ≠ 0 := fun f => by exact_mod_cast aux_sym_1930 f
  have h_step_2737 : ∀ f, (y f : F) ≠ 0 := fun f => by exact_mod_cast hy0 f
  have h_step_27026 : ∀ (v : InfinitePlace F) f, |Real.log (v (β f))| ≤ d * (C₀ * J) := fun v f => by
    have := (aux_sym_6661 F).2 (β f) (h_step_45916 f) v
    rw [hd] at this
    exact this.trans (mul_le_mul_of_nonneg_left ((hβ f).2.trans h_step_23322) (Nat.cast_nonneg _))
  have hpos : ∀ (v : InfinitePlace F) f, 0 < v ((y f : F) * n f ^ A / β f) := fun v f =>
    InfinitePlace.pos_iff.mpr (div_ne_zero (mul_ne_zero (h_step_2737 f) (pow_ne_zero _ (h_step_8984 f))) (h_step_45916 f))
  have aux_sym_5417 : ∀ (v : InfinitePlace F) f, Real.log (v ((y f : F) * n f ^ A / β f)) =
      Real.log (v (y f : F)) + A * Real.log (v (n f : F)) - Real.log (v (β f)) := fun v f =>
    log_eq_of_number_field_place_lem v A (h_step_2737 f) (h_step_8984 f) (h_step_45916 f)
  have aux_sym_8976 : ∀ v : InfinitePlace F, Y - 2 * d * aux_sym_7133 F + A * (T₁ - 2 * d * aux_sym_7133 F) - Real.log (v (β (a v))) ≤
      Real.log (v ((y (a v) : F) * n (a v) ^ A / β (a v))) := fun v => by
    rw [aux_sym_5417]
    have := mul_le_mul_of_nonneg_left (h_step_25576 (a v) v (ha v)) h_step_37854
    linarith [h_step_51923 (a v) v rfl]
  have hdom : ∀ (v : InfinitePlace F) f, f ≠ a v →
      2 * Fintype.card φ * v ((y f : F) * n f ^ A / β f) ≤ v ((y (a v) : F) * n (a v) ^ A / β (a v)) :=
    fun v f hf => by
    refine le_of_log_lem_55 (by linarith) (hpos v f) (hpos v (a v)) ?_
    have h1 := aux_sym_8976 v
    rw [aux_sym_5417]
    have h2 := mul_le_mul_of_nonneg_left (h_step_21323 f v) h_step_37854
    have h3 := h_step_2880 f v (Ne.symm hf)
    have h4 := abs_le.mp (h_step_27026 v f)
    have h5 := abs_le.mp (h_step_27026 v (a v))
    have h7 : (A : ℝ) * d * aux_sym_7133 F ≤ A * d * J := mul_le_mul_of_nonneg_left aux_sym_5952 (by positivity)
    have h_step_21241 : Real.log (2 * Fintype.card φ) ≤ Real.log (2 * Fintype.card φ) * J := le_mul_of_one_le_right h_step_27957 hJ1
    have h_step_20093 : Y = (4 * d + 4 * A * d + 2 * d * C₀ + Real.log (2 * Fintype.card φ) + 1) * J := by rw [hY, hb₁]
    linarith
  have hΘ : ∀ v : InfinitePlace F,
      v ((y (a v) : F) * n (a v) ^ A / β (a v)) ≤ 2 * v (∑ f, (y f : F) * n f ^ A / β f) := fun v =>
    sum_le_of_number_field_place_lem_5 v (fun f => (y f : F) * n f ^ A / β f) (a v) (hdom v)
  have hX : ∀ v : InfinitePlace F, Y + 2 * d * aux_sym_7133 F + A * (T₁ + 2 * d * aux_sym_7133 F) - (4 * d + 4 * A * d + 1) * aux_sym_7133 F ≤
      Real.log (v (∑ f, (y f : F) * n f ^ A / β f)) + Real.log (v (β (a v))) := fun v => by
    have h1 : Real.log (v ((y (a v) : F) * n (a v) ^ A / β (a v))) - Real.log 2 ≤
        Real.log (v (∑ f, (y f : F) * n f ^ A / β f)) := by
      rw [← Real.log_div (hpos v (a v)).ne' two_ne_zero]
      exact Real.log_le_log (div_pos (hpos v (a v)) two_pos) (by linarith [hΘ v])
    have h2 := aux_sym_8976 v
    have h3 : Real.log 2 ≤ aux_sym_7133 F := (Real.log_two_lt_d9.le.trans (by norm_num)).trans h_step_8284
    linarith
  refine ⟨n, w, y, T₁ + 2 * d * aux_sym_7133 F, Y + 2 * d * aux_sym_7133 F, fun f => ⟨aux_sym_1930 f, h_step_43356 f, fun i => ⟨hwz f i, h_step_30436 f i⟩⟩,
    h_step_14583, ?_, ?_, ?_, InfinitePlace.pos_iff.mp (by linarith [hΘ v₀, hpos v₀ (a v₀)]), ?_⟩
  · have : 0 ≤ 2 * (d : ℝ) * aux_sym_7133 F := by positivity
    linarith
  · have : a₁ * J ≤ (⌈a₁ + (b₁ + 2 * d) + e₁⌉₊ : ℝ) * J := mul_le_mul_of_nonneg_right (by linarith) h_step_35628
    have e : a₁ * J = (C₀ + max K 0 * C₀ + d * Fintype.card ζ * C₀ + 2 * d) * J := by rw [ha₁]
    rw [hT₁]
    linarith
  · have : (b₁ + 2 * d) * J ≤ (⌈a₁ + (b₁ + 2 * d) + e₁⌉₊ : ℝ) * J := mul_le_mul_of_nonneg_right (by linarith) h_step_35628
    rw [hY]
    linarith
  · have hs : ∑ v : InfinitePlace F, v.mult * (Y + 2 * d * aux_sym_7133 F + A * (T₁ + 2 * d * aux_sym_7133 F) -
        (4 * d + 4 * A * d + 1) * aux_sym_7133 F) ≤ ∑ v : InfinitePlace F, v.mult *
        (Real.log (v (∑ f, (y f : F) * n f ^ A / β f)) + Real.log (v (β (a v)))) :=
      Finset.sum_le_sum fun v _ => mul_le_mul_of_nonneg_left (hX v) (Nat.cast_nonneg _)
    rw [← Finset.sum_mul, h_step_5457] at hs
    have : e₁ * aux_sym_7133 F ≤ (⌈a₁ + (b₁ + 2 * d) + e₁⌉₊ : ℝ) * aux_sym_7133 F := mul_le_mul_of_nonneg_right (by linarith) (by linarith)
    have e : e₁ * aux_sym_7133 F = d * (4 * d + 4 * A * d + 1) * aux_sym_7133 F := by rw [he₁]
    linarith

end aux_sym_5167.AuxNs105.aux_sym_5681.AuxNs278
