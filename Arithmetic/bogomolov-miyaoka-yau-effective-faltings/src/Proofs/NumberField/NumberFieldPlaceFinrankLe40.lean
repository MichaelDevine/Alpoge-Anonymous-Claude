import Proofs.NumberField.NumberFieldPlaceMvpoly91
import Proofs.NumberField.NumberFieldPlaceFinrankLe23
import Proofs.NumberField.NumberFieldFinrankExpLt

noncomputable section
namespace aux_sym_5167.Flat
open NumberField Module aux_sym_5167.aux_sym_349 aux_sym_5167.aux_sym_10058
open aux_sym_5167.aux_sym_10058.AuxNs781.AuxStruct29.AuxNs4715 (le_of_place_lem_37 le_of_place_lem_115 log_le_lem_300)
open scoped nonZeroDivisors

namespace AuxNs1050
variable {F : Type} [Field F] [NumberField F]

theorem le_of_place_lem_71 (w : InfinitePlace F) (x y : F) : w (x - y) ≤ w x + w y := by
  simp only [← InfinitePlace.norm_embedding_eq, map_sub]
  exact norm_sub_le _ _

theorem le_of_place_lem_5 (w : InfinitePlace F) (x y : F) : w (x + y) ≤ w x + w y := by
  simp only [← InfinitePlace.norm_embedding_eq, map_add]
  exact norm_add_le _ _

theorem eq_of_place_lem_62 (w : InfinitePlace F) (n : ℕ) (x : F) : w ((n : F) * x) = n * w x := by
  rw [map_mul, InfinitePlace.map_natCast]

theorem exp_le_lem_274 (x : 𝓞 F) : house (x : F) ≤ Real.exp (aux_sym_2211 x) := by
  unfold aux_sym_2211
  rw [Real.exp_log (lt_max_of_lt_left one_pos)]
  exact le_max_right _ _

theorem exp_le_of_place_lem_5 (w : InfinitePlace F) (x : 𝓞 F) : w (x : F) ≤ Real.exp (aux_sym_2211 x) :=
  (le_of_place_lem_115 w _).trans (exp_le_lem_274 x)

theorem finrank_norm_le_lem_2 (x : 𝓞 F) :
    |((Algebra.norm ℤ x : ℤ) : ℝ)| ≤ house (x : F) ^ finrank ℚ F := by
  obtain ⟨σ⟩ : Nonempty (F →+* ℂ) := inferInstance
  have hd : 0 < finrank ℚ F := Module.finrank_pos
  have hN : |((Algebra.norm ℤ x : ℤ) : ℝ)| = ‖Algebra.norm ℚ (x : F)‖ := by
    rw [← Algebra.coe_norm_int, ← Rat.norm_cast_real, Real.norm_eq_abs, Rat.cast_intCast]
  rw [hN]
  calc ‖Algebra.norm ℚ (x : F)‖ ≤ ‖σ x‖ * house (x : F) ^ (finrank ℚ F - 1) :=
        norm_norm_le_norm_mul_house_pow _ σ
    _ ≤ house (x : F) * house (x : F) ^ (finrank ℚ F - 1) :=
        mul_le_mul_of_nonneg_right (norm_embedding_le_house _ σ) (pow_nonneg (house_nonneg _) _)
    _ = house (x : F) ^ finrank ℚ F := by
        rw [← pow_succ', Nat.sub_add_cancel hd]

theorem of_place_finrank_lem (w : InfinitePlace F) (a b : F) (θ : ℝ)
    (hb : Real.exp (θ - 5) ≤ 8 * finrank ℚ F * w b) {j₁ j₂ : ℕ} (h12 : j₁ < j₂)
    (b₁ : (finrank ℚ F : ℝ) * w (a + j₁ * b) < Real.exp (θ - 9))
    (b₂ : (finrank ℚ F : ℝ) * w (a + j₂ * b) < Real.exp (θ - 9)) : False := by
  have hd : (1 : ℝ) ≤ finrank ℚ F := by exact_mod_cast Module.finrank_pos
  obtain ⟨k, rfl⟩ : ∃ k, j₂ = j₁ + (k + 1) := ⟨j₂ - j₁ - 1, by omega⟩
  have e : ((k + 1 : ℕ) : F) * b = (a + ((j₁ + (k + 1) : ℕ) : F) * b) - (a + (j₁ : F) * b) := by
    push_cast; ring
  have h1 : ((k + 1 : ℕ) : ℝ) * w b ≤ w (a + ((j₁ + (k + 1) : ℕ) : F) * b) + w (a + (j₁ : F) * b) := by
    rw [← eq_of_place_lem_62, e]; exact le_of_place_lem_71 w _ _
  have hk : (1 : ℝ) ≤ ((k + 1 : ℕ) : ℝ) := by exact_mod_cast Nat.succ_pos k
  have aux_sym_989 : 0 ≤ w b := apply_nonneg w b
  have hwb : w b ≤ w (a + ((j₁ + (k + 1) : ℕ) : F) * b) + w (a + (j₁ : F) * b) := by nlinarith
  have he : Real.exp (θ - 5) = Real.exp 4 * Real.exp (θ - 9) := by
    rw [← Real.exp_add]; ring_nf
  have h_step_17156 : (16 : ℝ) < Real.exp 4 := by
    have h_step_19903 : (2.7 : ℝ) ≤ Real.exp 1 := by linarith [Real.exp_one_gt_d9]
    have aux_sym_755 : Real.exp 4 = Real.exp 1 ^ 4 := by rw [← Real.exp_nat_mul]; norm_num
    have hp := pow_le_pow_left₀ (by norm_num : (0 : ℝ) ≤ 2.7) h_step_19903 4
    rw [aux_sym_755]; norm_num at hp; linarith
  have hE : 0 < Real.exp (θ - 9) := Real.exp_pos _
  nlinarith [mul_le_mul_of_nonneg_left hwb (by linarith : (0 : ℝ) ≤ finrank ℚ F)]

theorem eq_of_place_finrank_lem (w : InfinitePlace F) (a b : F) (θ : ℝ) (hab : Real.exp (θ - 5) ≤ max (w a) (w b))
    {j₁ j₂ : ℕ} (h₁ : j₁ ≤ 4 * finrank ℚ F)
    (b₁ : (finrank ℚ F : ℝ) * w (a + j₁ * b) < Real.exp (θ - 9))
    (b₂ : (finrank ℚ F : ℝ) * w (a + j₂ * b) < Real.exp (θ - 9)) : j₁ = j₂ := by
  have hd : (1 : ℝ) ≤ finrank ℚ F := by exact_mod_cast Module.finrank_pos
  have aux_sym_989 : 0 ≤ w b := apply_nonneg w b
  have hE : 0 < Real.exp (θ - 9) := Real.exp_pos _
  have h_step_53030 : Real.exp (θ - 9) ≤ Real.exp (θ - 5) / 2 := by
    have he : Real.exp (θ - 5) = Real.exp 4 * Real.exp (θ - 9) := by
      rw [← Real.exp_add]; ring_nf
    have h2 : (2 : ℝ) ≤ Real.exp 4 := by
      have := Real.add_one_le_exp (4 : ℝ); linarith
    rw [he]; nlinarith
  rcases lt_or_ge (8 * finrank ℚ F * w b) (w a) with h_step_41736 | h_step_34892
  ·
    exfalso
    have hmax : max (w a) (w b) = w a := max_eq_left (by nlinarith)
    rw [hmax] at hab
    have hj : ((j₁ : ℕ) : ℝ) ≤ 4 * finrank ℚ F := by exact_mod_cast h₁
    have e : a = (a + (j₁ : F) * b) - (j₁ : F) * b := by ring
    have h1 : w a ≤ w (a + (j₁ : F) * b) + j₁ * w b := by
      rw [← eq_of_place_lem_62]; conv_lhs => rw [e]
      exact le_of_place_lem_71 w _ _
    have h2 : (j₁ : ℝ) * w b ≤ w a / 2 := by nlinarith
    have h3 : w a / 2 ≤ w (a + (j₁ : F) * b) := by linarith
    have h4 : w (a + (j₁ : F) * b) ≤ finrank ℚ F * w (a + (j₁ : F) * b) :=
      le_mul_of_one_le_left (apply_nonneg _ _) hd
    linarith
  · have hb : Real.exp (θ - 5) ≤ 8 * finrank ℚ F * w b :=
      hab.trans (max_le h_step_34892 (le_mul_of_one_le_left aux_sym_989 (by linarith)))
    rcases lt_trichotomy j₁ j₂ with h | h | h
    · exact (of_place_finrank_lem w a b θ hb h b₁ b₂).elim
    · exact h
    · exact (of_place_finrank_lem w a b θ hb h b₂ b₁).elim

theorem place_finrank_le_lem_12 : Fintype.card (InfinitePlace F) ≤ finrank ℚ F := by
  have h1 := InfinitePlace.card_eq_nrRealPlaces_add_nrComplexPlaces (K := F)
  have h2 := InfinitePlace.card_add_two_mul_card_eq_rank F
  omega

theorem aux_sym_3478 (a b : F) (θ : ℝ) (hab : ∀ w : InfinitePlace F, Real.exp (θ - 5) ≤ max (w a) (w b)) :
    ∃ j : ℕ, j ≤ 4 * finrank ℚ F ∧ ∀ w : InfinitePlace F, Real.exp (θ - 9) ≤ finrank ℚ F * w (a + j * b) := by
  by_contra h
  push_neg at h
  have h' : ∀ i : Fin (4 * finrank ℚ F + 1), ∃ w : InfinitePlace F,
      (finrank ℚ F : ℝ) * w (a + ((i : ℕ) : F) * b) < Real.exp (θ - 9) :=
    fun i => h i (Nat.lt_succ_iff.1 i.2)
  choose f hf using h'
  have hc : Fintype.card (InfinitePlace F) < Fintype.card (Fin (4 * finrank ℚ F + 1)) := by
    rw [Fintype.card_fin]; have := place_finrank_le_lem_12 (F := F); omega
  obtain ⟨i, i', aux_sym_8036, heq⟩ := Fintype.exists_ne_map_eq_of_card_lt f hc
  have h2 := hf i'
  rw [← heq] at h2
  exact aux_sym_8036 (Fin.ext (eq_of_place_finrank_lem (f i) a b θ (hab (f i)) (Nat.lt_succ_iff.1 i.2) (hf i) h2))

theorem place_exp_le_of_finrank_lem (hB : numberFieldPlaceProdDef_3) (a b Δ : 𝓞 F) (θ : ℝ) (hΔ : Δ ≠ 0) (hab : a ≠ 0 ∨ b ≠ 0)
    (hN : 4 * Real.log (Ideal.absNorm (Ideal.span {a, b})) ≤ finrank ℚ F * θ) :
    ∃ x y : 𝓞 F, ∀ w : InfinitePlace F,
      finrankExpDef F * Real.exp (aux_sym_2211 Δ + θ / 4) ≤ w ((Δ * (x * a + y * b) : 𝓞 F) : F) ∧
      w ((Δ * (x * a + y * b) : 𝓞 F) : F) ≤ 3 * finrankExpDef F * Real.exp (aux_sym_2211 Δ + θ / 4) := by
  have h_step_26802 : Ideal.span ({a, b} : Set (𝓞 F)) ≠ ⊥ := by
    intro h
    have ha : a ∈ Ideal.span ({a, b} : Set (𝓞 F)) := Ideal.subset_span (by simp)
    have hb : b ∈ Ideal.span ({a, b} : Set (𝓞 F)) := Ideal.subset_span (by simp)
    rw [h, Ideal.mem_bot] at ha hb
    rcases hab with h' | h'
    · exact h' ha
    · exact h' hb
  have h_step_11975 : Ideal.span {Δ} * Ideal.span ({a, b} : Set (𝓞 F)) ≠ ⊥ := by
    rw [Ne, Ideal.mul_eq_bot, not_or]
    exact ⟨by rw [Ideal.span_singleton_eq_bot]; exact hΔ, h_step_26802⟩
  have hI0 : ((Ideal.span {Δ} * Ideal.span ({a, b} : Set (𝓞 F)) : Ideal (𝓞 F)) : FractionalIdeal (𝓞 F)⁰ F) ≠ 0 := by
    intro h
    exact h_step_11975 (FractionalIdeal.coeIdeal_eq_zero.1 h)
  have h_step_49324 : ((Algebra.norm ℤ Δ).natAbs : ℝ) ≤ Real.exp (aux_sym_2211 Δ) ^ finrank ℚ F := by
    rw [Nat.cast_natAbs, Int.cast_abs]
    exact (finrank_norm_le_lem_2 Δ).trans (pow_le_pow_left₀ (house_nonneg _) (exp_le_lem_274 Δ) _)
  have hab' : ((Ideal.absNorm (Ideal.span ({a, b} : Set (𝓞 F))) : ℕ) : ℝ) ≤ Real.exp (θ / 4) ^ finrank ℚ F := by
    rcases (Nat.cast_nonneg (α := ℝ) (Ideal.absNorm (Ideal.span ({a, b} : Set (𝓞 F))))).eq_or_lt with h0 | hpos
    · rw [← h0]; positivity
    · rw [← Real.exp_nat_mul]
      exact (Real.log_le_iff_le_exp hpos).1 (by linarith)
  have key : ((Algebra.norm ℤ Δ).natAbs : ℝ) * ((Ideal.absNorm (Ideal.span ({a, b} : Set (𝓞 F))) : ℕ) : ℝ) ≤
      Real.exp (aux_sym_2211 Δ + θ / 4) ^ finrank ℚ F := by
    rw [Real.exp_add, mul_pow]
    exact mul_le_mul h_step_49324 hab' (Nat.cast_nonneg _) (by positivity)
  have hnorm : ((FractionalIdeal.absNorm ((Ideal.span {Δ} * Ideal.span ({a, b} : Set (𝓞 F)) : Ideal (𝓞 F)) :
      FractionalIdeal (𝓞 F)⁰ F) : ℚ) : ℝ) ≤ ∏ w : InfinitePlace F, Real.exp (aux_sym_2211 Δ + θ / 4) ^ w.mult := by
    rw [FractionalIdeal.coeIdeal_absNorm, Finset.prod_pow_eq_pow_sum, InfinitePlace.sum_mult_eq, map_mul,
      Ideal.absNorm_span_singleton]
    exact_mod_cast key
  obtain ⟨u, h_step_31596, hu⟩ := hB F _ (fun _ => Real.exp (aux_sym_2211 Δ + θ / 4)) hI0 (fun _ => Real.exp_pos _) hnorm
  obtain ⟨M, hMI, rfl⟩ := (FractionalIdeal.mem_coeIdeal _).1 h_step_31596
  obtain ⟨z, hz, rfl⟩ := Ideal.mem_span_singleton_mul.1 hMI
  obtain ⟨x, y, rfl⟩ := Ideal.mem_span_pair.1 hz
  exact ⟨x, y, hu⟩

end AuxNs1050

open AuxNs1050 in
theorem aux_lem_23528 : AuxNs1050 := by
  intro hB hR F _ _ a b Δ θ hΔ ha hb h_step_38588 hθ hab hN
  have hd : (1 : ℝ) ≤ finrank ℚ F := by exact_mod_cast Module.finrank_pos
  have hC := AuxNs781.AuxStruct29.aux_lem_19497 F
  have h_step_14704 : 0 ≤ aux_sym_2211 Δ := aux_sym_349.aux_le_lem_8466 Δ
  have h_step_54337 : 0 ≤ θ := by linarith
  have h_step_29192 : 2 * (finrank ℚ F : ℝ) ≤ finrankExpDef F := by
    have h1 : (1 : ℝ) ≤ Real.exp (numberFieldFinrankLogDef_102 F) := Real.one_le_exp hC.1
    unfold finrankExpDef; nlinarith
  have hK : 3 * finrankExpDef F * Real.exp (aux_sym_2211 Δ) ≤ Real.exp (θ / 32) := by
    have h3 : 0 < 3 * finrankExpDef F := by linarith
    calc 3 * finrankExpDef F * Real.exp (aux_sym_2211 Δ) = Real.exp (Real.log (3 * finrankExpDef F) + aux_sym_2211 Δ) := by
          rw [Real.exp_add, Real.exp_log h3]
      _ ≤ Real.exp (θ / 32) := Real.exp_le_exp.2 (by linarith)
  have h_step_47537 : (1 : ℝ) ≤ Real.exp (aux_sym_2211 Δ) := Real.one_le_exp h_step_14704
  have h_step_9963 : (finrank ℚ F : ℝ) ≤ Real.exp (θ / 32) / 6 := by nlinarith
  have h_step_6154 : a ≠ 0 ∨ b ≠ 0 := by
    by_contra h
    push_neg at h
    obtain ⟨w⟩ : Nonempty (InfinitePlace F) := inferInstance
    have := hab w
    simp [h.1, h.2] at this <;> linarith [Real.exp_pos (θ - 5)]
  obtain ⟨x, y, hM⟩ := place_exp_le_of_finrank_lem hB a b Δ θ hΔ h_step_6154 hN
  obtain ⟨j, hj, h_step_52168⟩ := aux_sym_3478 (a : F) (b : F) θ hab
  obtain ⟨M, h_step_40996⟩ : ∃ M : 𝓞 F, M = Δ * (x * a + y * b) := ⟨_, rfl⟩
  rw [← h_step_40996] at hM
  have h_step_4270 : ∀ w : InfinitePlace F, w (M : F) ≤ Real.exp (θ / 32) * Real.exp (θ / 4) := by
    intro w
    refine (hM w).2.trans ?_
    have e : 3 * finrankExpDef F * Real.exp (aux_sym_2211 Δ + θ / 4) = 3 * finrankExpDef F * Real.exp (aux_sym_2211 Δ) * Real.exp (θ / 4) := by
      rw [Real.exp_add]; ring
    rw [e]
    exact mul_le_mul_of_nonneg_right hK (Real.exp_pos _).le
  have aux_sym_7333 : M ≠ 0 := by
    obtain ⟨w⟩ : Nonempty (InfinitePlace F) := inferInstance
    intro h0
    have h1 := (hM w).1
    rw [h0] at h1
    have h2 : 0 < finrankExpDef F * Real.exp (aux_sym_2211 Δ + θ / 4) := mul_pos (by linarith) (Real.exp_pos _)
    simp at h1
    linarith
  refine ⟨j, M, hj, aux_sym_7333, Dvd.intro _ h_step_40996.symm, ?_, ?_, ?_⟩
  · have h1 : aux_sym_2211 M ≤ Real.log (Real.exp (θ / 32) * Real.exp (θ / 4)) :=
      log_le_lem_300 M (by rw [← Real.exp_add]; exact Real.one_le_exp (by linarith))
        (le_of_place_lem_37 _ (by positivity) h_step_4270)
    rw [← Real.exp_add, Real.log_exp] at h1
    linarith
  · intro w
    have := h_step_52168 w
    push_cast
    exact this
  · intro N aux_sym_4271
    have hT : ∀ z : ℝ, z ≤ 3 * θ + -(θ / 2) → Real.exp z ≤ N * Real.exp (-(θ / 2)) := fun z hz =>
      calc Real.exp z ≤ Real.exp (3 * θ + -(θ / 2)) := Real.exp_le_exp.2 hz
        _ = Real.exp (3 * θ) * Real.exp (-(θ / 2)) := Real.exp_add _ _
        _ ≤ N * Real.exp (-(θ / 2)) := mul_le_mul_of_nonneg_right aux_sym_4271 (Real.exp_pos _).le
    have aux_sym_6804 : (0 : ℝ) ≤ N := Nat.cast_nonneg N
    have aux_sym_9572 : (1 : ℝ) ≤ N * Real.exp (-(θ / 2)) := by
      have := hT 0 (by linarith); rwa [Real.exp_zero] at this
    have h_step_8625 : Real.log (N * Real.exp (-(θ / 2))) = Real.log N - θ / 2 := by
      have h_step_16365 : (0 : ℝ) < N := by nlinarith [Real.exp_pos (-(θ / 2))]
      rw [Real.log_mul h_step_16365.ne' (Real.exp_pos _).ne', Real.log_exp]; ring
    obtain ⟨g, hg⟩ : ∃ g : 𝓞 F, g = a + j * b := ⟨_, rfl⟩
    rw [← hg]
    have h_step_41195 : ∀ w : InfinitePlace F, Real.exp (θ - 9) ≤ finrank ℚ F * w (g : F) := by
      intro w; have := h_step_52168 w; rw [hg]; push_cast; exact this
    have hg0 : g ≠ 0 := by
      obtain ⟨w⟩ : Nonempty (InfinitePlace F) := inferInstance
      intro h0
      have := h_step_41195 w
      rw [h0] at this
      simp at this
      linarith [Real.exp_pos (θ - 9)]
    have hwa : ∀ w : InfinitePlace F, w (a : F) ≤ Real.exp θ := fun w =>
      (exp_le_of_place_lem_5 w a).trans (Real.exp_le_exp.2 ha)
    have hwb : ∀ w : InfinitePlace F, w (b : F) ≤ Real.exp θ := fun w =>
      (exp_le_of_place_lem_5 w b).trans (Real.exp_le_exp.2 hb)
    have h_step_26831 : ∀ w : InfinitePlace F, w (g : F) ≤ 5 * finrank ℚ F * Real.exp θ := by
      intro w
      rw [hg]
      push_cast
      have h1 := le_of_place_lem_5 w (a : F) ((j : F) * b)
      rw [eq_of_place_lem_62] at h1
      have hj' : (j : ℝ) ≤ 4 * finrank ℚ F := by exact_mod_cast hj
      nlinarith [hwa w, hwb w, apply_nonneg w (b : F), Real.exp_pos θ]
    obtain ⟨c₀, hc₀⟩ := hR F ((N : 𝓞 F) * Δ * (y - x * j)) (Δ * g) (mul_ne_zero hΔ hg0)
    obtain ⟨t, ht⟩ : ∃ t : 𝓞 F, t = (N : 𝓞 F) * Δ * (y - x * j) - c₀ * (Δ * g) := ⟨_, rfl⟩
    obtain ⟨s, hs⟩ : ∃ s : 𝓞 F, s = Δ * ((N : 𝓞 F) * x + c₀ * b) := ⟨_, rfl⟩
    rw [← ht] at hc₀
    have aux_sym_8526 : (N : 𝓞 F) * M = s * g + t * b := by rw [hs, ht, h_step_40996, hg]; ring
    have h_step_50472 : ∀ w : InfinitePlace F, w (t : F) ≤ Real.exp (θ / 32) ^ 2 * Real.exp θ := by
      intro w
      have h1 := hc₀ w
      have h2 : w ((Δ * g : 𝓞 F) : F) = w (Δ : F) * w (g : F) := by push_cast; exact map_mul w _ _
      rw [h2] at h1
      have hP : finrankExpDef F * Real.exp (aux_sym_2211 Δ) ≤ Real.exp (θ / 32) / 3 := by linarith
      have h_step_4790 : w (Δ : F) ≤ Real.exp (aux_sym_2211 Δ) := exp_le_of_place_lem_5 w Δ
      have hg' := h_step_26831 w
      have hμ0 : 0 ≤ finrankExpDef F := by linarith
      calc w (t : F) ≤ finrankExpDef F * (w (Δ : F) * w (g : F)) := h1
        _ ≤ finrankExpDef F * (Real.exp (aux_sym_2211 Δ) * (5 * finrank ℚ F * Real.exp θ)) := by
            gcongr
        _ = (finrankExpDef F * Real.exp (aux_sym_2211 Δ)) * (5 * finrank ℚ F) * Real.exp θ := by ring
        _ ≤ (Real.exp (θ / 32) / 3) * (5 * (Real.exp (θ / 32) / 6)) * Real.exp θ := by
            gcongr
        _ ≤ Real.exp (θ / 32) ^ 2 * Real.exp θ := by nlinarith [Real.exp_pos θ, sq_nonneg (Real.exp (θ / 32))]
    have aux_sym_2947 : Real.exp (θ / 32) ^ 2 * Real.exp θ = Real.exp (θ / 16 + θ) := by
      rw [sq, ← Real.exp_add, ← Real.exp_add]; ring_nf
    have htT : ∀ w : InfinitePlace F, w (t : F) ≤ N * Real.exp (-(θ / 2)) := fun w =>
      (h_step_50472 w).trans (by rw [aux_sym_2947]; exact hT _ (by linarith))
    have e : ((s : 𝓞 F) : F) * (g : F) = (N : F) * (M : F) - (t : F) * (b : F) := by
      have := congrArg (fun z : 𝓞 F => (z : F)) aux_sym_8526
      push_cast at this
      linear_combination -this
    have h_step_12413 : ∀ w : InfinitePlace F, w (s : F) ≤ N * Real.exp (-(θ / 2)) := by
      intro w
      obtain ⟨X, hX⟩ : ∃ X : ℝ,
          X = (N : ℝ) * (Real.exp (θ / 32) * Real.exp (θ / 4)) + Real.exp (θ / 32) ^ 2 * Real.exp θ * Real.exp θ :=
        ⟨_, rfl⟩
      have hsg : w (s : F) * w (g : F) ≤ X := by
        rw [hX, ← map_mul, e]
        refine (le_of_place_lem_71 w _ _).trans ?_
        rw [map_mul, map_mul, InfinitePlace.map_natCast]
        exact add_le_add (mul_le_mul_of_nonneg_left (h_step_4270 w) aux_sym_6804)
          (mul_le_mul (h_step_50472 w) (hwb w) (apply_nonneg _ _) (by positivity))
      have h_step_54353 : 0 ≤ X := by rw [hX]; positivity
      have h_step_1831 : (2 : ℝ) ≤ Real.exp 1 := by linarith [Real.add_one_le_exp (1 : ℝ)]
      have hX1 : Real.exp (θ / 32) * Real.exp (θ / 4) * Real.exp (θ / 32) ≤ Real.exp (θ / 2 - 9) / 2 := by
        rw [← Real.exp_add, ← Real.exp_add]
        have : Real.exp (θ / 32 + θ / 4 + θ / 32) * Real.exp 1 ≤ Real.exp (θ / 2 - 9) := by
          rw [← Real.exp_add]; exact Real.exp_le_exp.2 (by linarith)
        nlinarith [Real.exp_pos (θ / 32 + θ / 4 + θ / 32)]
      have hX2 : Real.exp (θ / 32) ^ 2 * Real.exp θ * Real.exp θ * Real.exp (θ / 32) ≤
          N * Real.exp (θ / 2 - 9) / 2 := by
        have aux_sym_7858 : Real.exp (θ / 32) ^ 2 * Real.exp θ * Real.exp θ * Real.exp (θ / 32) =
            Real.exp (3 * θ / 32 + 2 * θ) := by
          rw [sq, ← Real.exp_add, ← Real.exp_add, ← Real.exp_add, ← Real.exp_add]; ring_nf
        rw [aux_sym_7858]
        have h1 : Real.exp (3 * θ / 32 + 2 * θ) * Real.exp 1 ≤ Real.exp (3 * θ) * Real.exp (θ / 2 - 9) := by
          rw [← Real.exp_add, ← Real.exp_add]; exact Real.exp_le_exp.2 (by linarith)
        have h2 : Real.exp (3 * θ) * Real.exp (θ / 2 - 9) ≤ N * Real.exp (θ / 2 - 9) :=
          mul_le_mul_of_nonneg_right aux_sym_4271 (Real.exp_pos _).le
        nlinarith [Real.exp_pos (3 * θ / 32 + 2 * θ)]
      have h_step_39840 : N * Real.exp (-(θ / 2)) * Real.exp (θ - 9) = N * Real.exp (θ / 2 - 9) := by
        rw [mul_assoc, ← Real.exp_add]; ring_nf
      have hXE : X * Real.exp (θ / 32) ≤ N * Real.exp (-(θ / 2)) * Real.exp (θ - 9) := by
        rw [h_step_39840, hX]
        calc ((N : ℝ) * (Real.exp (θ / 32) * Real.exp (θ / 4)) + Real.exp (θ / 32) ^ 2 * Real.exp θ * Real.exp θ) *
              Real.exp (θ / 32)
            = N * (Real.exp (θ / 32) * Real.exp (θ / 4) * Real.exp (θ / 32)) +
                Real.exp (θ / 32) ^ 2 * Real.exp θ * Real.exp θ * Real.exp (θ / 32) := by ring
          _ ≤ N * (Real.exp (θ / 2 - 9) / 2) + N * Real.exp (θ / 2 - 9) / 2 :=
              add_le_add (mul_le_mul_of_nonneg_left hX1 aux_sym_6804) hX2
          _ = N * Real.exp (θ / 2 - 9) := by ring
      have h_step_37235 : X * finrank ℚ F ≤ X * Real.exp (θ / 32) :=
        mul_le_mul_of_nonneg_left (by linarith [h_step_9963, Real.exp_pos (θ / 32)]) h_step_54353
      have aux_sym_4448 : 0 < (finrank ℚ F : ℝ) * w (g : F) := lt_of_lt_of_le (Real.exp_pos _) (h_step_41195 w)
      have h_step_7668 : N * Real.exp (-(θ / 2)) * Real.exp (θ - 9) ≤ N * Real.exp (-(θ / 2)) * (finrank ℚ F * w (g : F)) :=
        mul_le_mul_of_nonneg_left (h_step_41195 w) (by positivity)
      by_contra hlt
      push_neg at hlt
      have h3 := mul_lt_mul_of_pos_right hlt aux_sym_4448
      have h4 : w (s : F) * w (g : F) * finrank ℚ F ≤ X * finrank ℚ F :=
        mul_le_mul_of_nonneg_right hsg (by linarith)
      have h5 : w (s : F) * ((finrank ℚ F : ℝ) * w (g : F)) = w (s : F) * w (g : F) * finrank ℚ F := by ring
      linarith
    refine ⟨s, t, Dvd.intro _ hs.symm, Dvd.intro ((N : 𝓞 F) * (y - x * j) - c₀ * g) (by rw [ht]; ring), aux_sym_8526, ?_, ?_⟩
    · rw [← h_step_8625]
      exact log_le_lem_300 s aux_sym_9572 (le_of_place_lem_37 _ (by linarith) h_step_12413)
    · rw [← h_step_8625]
      exact log_le_lem_300 t aux_sym_9572 (le_of_place_lem_37 _ (by linarith) htT)

end aux_sym_5167.Flat
