module
public import Proofs.CoreArithmetic.MatrixLinearNs1650CoreArithmeticEqPart3

@[expose] public section

open Filter Topology
open scoped NNReal BigOperators

noncomputable section

namespace PlacedTensorLiouville.MatrixLinearNs1650
open Heights

private theorem core_arithmetic_eq_lem_24618 {x y : ℝ} (h0 : 0 ≤ x) (h : x < y) :
    ∃ t : ℝ≥0, x < t ∧ (t : ℝ) < y ∧ ∃ q : ℚ, (t : ℝ) = q := by
  obtain ⟨q, hxq, h_step_hyp_36240⟩ := exists_rat_btwn h
  exact ⟨⟨q, h0.trans hxq.le⟩, hxq, h_step_hyp_36240, q, rfl⟩

private theorem abelianHeightsDef_2 {ι : Type} [Fintype ι] {d e g : ι → ℝ} {T Λ C δ ρ α val_fld_1590 TensorLiouvilleStruct34 γ : ℝ} (hd : ∀ f, 0 ≤ d f)
    (he : ∀ f, 0 ≤ e f) (hg : ∀ f, T * ((e f - 1) * Λ - C * e f) ≤ g f) (hT : 0 < T) (hδ : 0 < δ)
    (h₁ : ∑ f, d f * e f ≤ 3 / 2) (h₂ : 1 / 2 + α + δ / 2 - 3 * ρ ≤ ∑ f, d f * (e f - 1)) (hρ : ρ ≤ δ / 20)
    (ha : val_fld_1590 < α + ρ) (hb : TensorLiouvilleStruct34 < 1 / 2 + ρ) (hΛ : (1 + 3 * |C|) * 4 / δ ≤ Λ) (hγ : γ ≤ T * ((val_fld_1590 + TensorLiouvilleStruct34) * Λ + C)) :
    γ < ∑ f, d f * g f := by
  have h_le_hyp_6862 : 0 < Λ := lt_of_lt_of_le (by positivity) hΛ
  have h_le_hyp_152 : (1 + 3 * |C|) * 4 ≤ Λ * δ := by rwa [div_le_iff₀ hδ] at hΛ
  set S := ∑ f, d f * e f
  set E := ∑ f, d f * (e f - 1)
  have hS : C * S ≤ |C| * (3 / 2) :=
    (mul_le_mul_of_nonneg_right (le_abs_self C)
        (Finset.sum_nonneg fun f _ => mul_nonneg (hd f) (he f))).trans
      (mul_le_mul_of_nonneg_left h₁ (abs_nonneg C))
  have hE := mul_le_mul_of_nonneg_left h₂ h_le_hyp_6862.le
  have h_le_hyp_10960 := mul_le_mul_of_nonneg_left hρ h_le_hyp_6862.le
  have hτ : (val_fld_1590 + TensorLiouvilleStruct34) * Λ < (α + ρ + (1 / 2 + ρ)) * Λ := mul_lt_mul_of_pos_right (by linarith) h_le_hyp_6862
  have key : (val_fld_1590 + TensorLiouvilleStruct34) * Λ + C < Λ * E - C * S := by linarith [le_abs_self C, abs_nonneg C]
  have sum : T * (Λ * E - C * S) = ∑ f, d f * (T * ((e f - 1) * Λ - C * e f)) := by
    simp only [S, E, Finset.mul_sum, ← Finset.sum_sub_distrib]
    exact Finset.sum_congr rfl fun f _ => by ring
  calc γ ≤ T * ((val_fld_1590 + TensorLiouvilleStruct34) * Λ + C) := hγ
    _ < T * (Λ * E - C * S) := mul_lt_mul_of_pos_left key hT
    _ = _ := sum
    _ ≤ ∑ f, d f * g f := Finset.sum_le_sum fun f _ => mul_le_mul_of_nonneg_left (hg f) (hd f)

theorem artin_galois_prop_lem_1100 {X : WittSubspaceNs304} {D : primeZmodDef_28} (hA : IsCoreArithmeticExistsPred74 D) (hD : IsPrimeZmodExistsPred18 X D) (hL : IsCoreArithmeticExistsPred170 X) : IsCoprimeExistsPred4 := by
  by_contra coeff_ne_zero_of_val_lem
  obtain ⟨R₀, δ, a, b, c, hδ, h₀⟩ := prime_spectrum_ideal_norm_lt_of_diff_norm_lem coeff_ne_zero_of_val_lem
  obtain ⟨C, hC⟩ := hA
  obtain ⟨r₀, hr₀⟩ := exists_nat_ge (20 / δ)
  have h_lt_hyp_2164 : (0 : ℝ) < r₀ := (by positivity : (0 : ℝ) < 20 / δ).trans_le hr₀
  have hr1 : 1 ≤ r₀ :=
    Nat.one_le_cast.1 (by exact_mod_cast Nat.one_le_iff_ne_zero.2 (by exact_mod_cast h_lt_hyp_2164.ne'))
  set ρ : ℝ := 1 / r₀
  have h_lt_hyp_894 : 0 < ρ := by positivity
  have hρ : ρ ≤ δ / 20 := by
    rw [div_le_iff₀ hδ] at hr₀
    rw [div_le_div_iff₀ h_lt_hyp_2164 (by norm_num)]
    linarith
  have hlc : ∀ {u : ℕ → ℕ}, (∀ i, u i ≤ c i) → (∀ i, 0 < u i) → _ := fun hu hu0 =>
    h₀.log_abs_le_lem_110 (u := _) fun i => ⟨hu0 i, hu i⟩
  have hpos : ∀ i, 0 < a i ∧ 0 < b i ∧ 0 < c i := fun i =>
    ⟨(h₀.pos i).1, (h₀.pos i).1.trans (h₀.pos i).2, h₀.add i ▸ by have := (h₀.pos i).1; omega⟩
  have hac : ∀ i, a i ≤ c i := fun i => h₀.add i ▸ Nat.le_add_right _ _
  have hbc : ∀ i, b i ≤ c i := fun i => h₀.add i ▸ Nat.le_add_left _ _
  obtain ⟨-, hα0, hα, -⟩ := hlc hac fun i => (hpos i).1
  set α := (CoreArithmeticNs226.fin a).depth R₀
  obtain ⟨val_fld_1590, h_step_hyp_2296, h_step_hyp_37340, matrix_linear_prop_lem_860, hqa⟩ := core_arithmetic_eq_lem_24618 hα0
    (lt_min (by linarith : α < α + ρ) (by linarith : α < 3 / 5))
  obtain ⟨TensorLiouvilleStruct34, h_eq_hyp_8288, h_step_hyp_13006, artin_galois_exists_lem_488, hqb⟩ := core_arithmetic_eq_lem_24618 (by norm_num)
    (lt_min (by linarith : (1 / 2 : ℝ) < 1 / 2 + ρ) (by norm_num : (1 / 2 : ℝ) < 3 / 5))
  have h_le_hyp_11724 : val_fld_1590 ≤ 3 / 5 := by
    rw [← NNReal.coe_le_coe]
    push_cast
    linarith [min_le_right (α + ρ) (3 / 5)]
  have h_le_hyp_12634 : TensorLiouvilleStruct34 ≤ 3 / 5 := by
    rw [← NNReal.coe_le_coe]
    push_cast
    linarith [min_le_right (1 / 2 + ρ) (3 / 5)]
  have h_lt_hyp_288 : 1 / 2 < TensorLiouvilleStruct34 := by
    rw [← NNReal.coe_lt_coe]
    push_cast
    exact h_eq_hyp_8288
  obtain ⟨k, T, Λ, N₀, P₀, hr, hka, abs_eq_lem_1206, hn, hT, hΛ, hθ, hph, hg, h_coeff_hyp_50, h_step_hyp_25574, h_step_hyp_56298, h_step_hyp_36844, hF⟩ :=
    hC r₀ ((1 + 3 * |C|) * 4 / δ) val_fld_1590 TensorLiouvilleStruct34 hr1 h_le_hyp_11724 h_lt_hyp_288.le h_le_hyp_12634
  subst hr hka abs_eq_lem_1206
  have hk : k.CoreArithmeticPointsNs2 := ⟨hθ,
    ⟨(NNReal.coe_pos.1 (hα0.trans_lt h_step_hyp_2296)),
      h_le_hyp_11724.trans (by rw [← NNReal.coe_le_coe]; push_cast; norm_num)⟩,
    ⟨h_lt_hyp_288, h_le_hyp_12634.trans (by rw [← NNReal.coe_le_coe]; push_cast; norm_num)⟩, h_coeff_hyp_50, h_step_hyp_56298, h_step_hyp_36844⟩
  let R := artinGaloisDef_744 R₀ k.n
  have h : ArtinGaloisNs2700 R δ a b c := ⟨h₀.1, h₀.2, h₀.3, h₀.4, h₀.5⟩
  have ha : (CoreArithmeticNs226.fin a).depth R < k.val_fld_1590 := h_step_hyp_2296
  obtain ⟨F, val_fld_1424, val_fld_2760⟩ := h.sum_le_lem_14 hr1
  have hτ : ∀ l, 0 < k.τ l ∧ k.τ l < 2 ∧ ∃ q : ℚ, (k.τ l : ℝ) = q := by
    have two : (3 / 5 : ℝ≥0) < 2 := by rw [← NNReal.coe_lt_coe]; push_cast; norm_num
    have hA : 0 < k.val_fld_1590 ∧ k.val_fld_1590 < 2 ∧ ∃ q : ℚ, (k.val_fld_1590 : ℝ) = q := ⟨hk.val_fld_1590.1, h_le_hyp_11724.trans_lt two, matrix_linear_prop_lem_860, hqa⟩
    have hB : 0 < k.TensorLiouvilleStruct34 ∧ k.TensorLiouvilleStruct34 < 2 ∧ ∃ q : ℚ, (k.TensorLiouvilleStruct34 : ℝ) = q :=
      ⟨lt_trans (by norm_num) h_lt_hyp_288, h_le_hyp_12634.trans_lt two, artin_galois_exists_lem_488, hqb⟩
    have h1 : (0 : ℝ≥0) < 1 ∧ (1 : ℝ≥0) < 2 ∧ ∃ q : ℚ, ((1 : ℝ≥0) : ℝ) = q := ⟨one_pos, one_lt_two, 1, by simp⟩
    have h32 : (0 : ℝ≥0) < 3 / 2 ∧ (3 / 2 : ℝ≥0) < 2 ∧ ∃ q : ℚ, ((3 / 2 : ℝ≥0) : ℝ) = q :=
      ⟨by positivity, by rw [← NNReal.coe_lt_coe]; push_cast; norm_num, 3 / 2, by push_cast; rfl⟩
    intro l
    fin_cases l
    exacts [hA, hB, hA, hB, h1, h1, h32]
  obtain ⟨W⟩ := hL R k.τ hn hτ
  have hγ : k.γ₁ < ∑ f, (CoreArithmeticNs226.fin (F.u f)).depth R * k.g (F.e f) :=
    abelianHeightsDef_2 (e := fun f => (F.e f : ℝ)) (fun f => (F.ok f).2.le) (fun f => Nat.cast_nonneg _)
      (fun f => hg _ (F.he f).1 (F.he f).2) hT hδ val_fld_1424 (by rw [mul_one_div]; exact val_fld_2760) hρ
      (lt_min_iff.1 h_step_hyp_37340).1 (lt_min_iff.1 h_step_hyp_13006).1 hΛ h_step_hyp_25574
  obtain ⟨C₁, h_le_hyp_3296, hC₁⟩ := core_arithmetic_eq_of_norm_lem_34 h hk ha F hn W hγ
  obtain ⟨C₂, h_le_hyp_9922, hC₂⟩ := core_arithmetic_exists_lem_148 h hk ha F hn W h_le_hyp_3296
  set η := k.absDef_232 / (2 * (1 + C₂))
  have hη : 0 < η := by positivity
  have h0 : ConvexMeasureNs1540 R k.τ 0 := by
    convert tendsto_eq_lem_498 R (fun l => (hτ l).1) 0 using 1
  obtain ⟨s, hs⟩ := W.approx hD hn h0 _ (matrix_linear_mem_lem_618 h hk ha F) hη
  have hN : 0 < s.N := div_pos s.ε_pos s.combinatorics_graph_lt_lem_578
  have matrix_linear_eq_lem_5150 : ∀ {u : ℕ → ℕ}, (∀ i, u i ≤ c i) → (∀ i, 0 < u i) →
      ∀ᶠ p in R.primeDef_32, ¬ (p.2 : ℕ) ∣ u p.1 :=
    fun hu hu0 => (R.convex_measure_eventually_lem_16 _ (h.log_abs_le_lem_110 fun i => ⟨hu0 i, hu i⟩).1
      (.of_forall fun i => by simp [IsAbelianHeightsLePred24, (hu0 i).ne'])).mono
        fun p hp hd => hp (Int.natCast_dvd_natCast.2 hd)
  obtain ⟨p, hp, h_eq_hyp_6070, h_step_hyp_47216, hb, hc⟩ := (hs.and <| ((W.matrix_linear_mem_of_mvpoly_poly_lem_134.const_mul_atTop hN).eventually_ge_atTop
    (max N₀ (max P₀ 1))).and <| (W.small s.N).and <| (matrix_linear_eq_lem_5150 hbc fun i => (hpos i).2.1).and
    (matrix_linear_eq_lem_5150 (fun _ => le_rfl) fun i => (hpos i).2.2)).exists
  have : Fact (p.2 : ℕ).Prime := ⟨p.2.2⟩
  set N := s.N * W.σ p
  have hN1 : 1 ≤ N := le_trans (le_max_right _ _) ((le_max_right _ _).trans h_eq_hyp_6070)
  have h_lt_hyp_628 : N ≤ (p.2 : ℕ) := le_trans (by nlinarith [pow_le_pow_left₀ zero_le_one hN1 2]) h_step_hyp_47216
  have h_irred_hyp_62 : k.ConvexMeasureNs1966 D p.2 N :=
    hF p.2 N (((le_max_left _ _).trans ((le_max_right _ _).trans h_eq_hyp_6070)).trans h_lt_hyp_628)
      ((le_max_left _ _).trans h_eq_hyp_6070) h_step_hyp_47216
  obtain ⟨ℓ, hℓ, hq⟩ := hp
  have hr : 0 ≤ η * ℓ := by positivity
  have h_sum_hyp_72 : ∀ q ∈ k.absDef_100 F, ConvexMeasureNs2062.rel (W.ev s q.1) (W.ev s q.2) ≤ η * ℓ := fun q hq' => by
    have := hq q (List.mem_cons_of_mem _ hq')
    rw [core_arithmetic_eq_zero_lem_1042 h hk F h_irred_hyp_62 p.1 q hq', mul_zero, sub_zero] at this
    exact (le_abs_self _).trans this
  have hlast := hC₂ s _ hr h_sum_hyp_72 (hC₁ s _ hr h_sum_hyp_72)
  have IsSumExistsPred28 := core_arithmetic_le_lem_3764 h h_irred_hyp_62 p.1 hb hc
  have := (abs_le.1 (hq _ List.mem_cons_self)).1
  have h_step_hyp_14824 : 2 * (1 + C₂) * η = k.absDef_232 := mul_div_cancel₀ _ (by positivity)
  have h_lt_hyp_764 : 0 < η * ℓ := by positivity
  linarith [mul_le_mul_of_nonneg_left IsSumExistsPred28 hℓ.le, congrArg (· * ℓ) h_step_hyp_14824, mul_nonneg h_le_hyp_9922 h_lt_hyp_764.le]

end PlacedTensorLiouville.MatrixLinearNs1650
