module
public import Proofs.Topology.FilterNnrealFinsetEq2

@[expose] public section

open Filter Topology
open scoped NNReal BigOperators

noncomputable section

namespace aux_sym_4249.AuxNs4096
open AuxNs1028

private theorem nnreal_lt_lem_27 {x y : ℝ} (h0 : 0 ≤ x) (h : x < y) :
    ∃ t : ℝ≥0, x < t ∧ (t : ℝ) < y ∧ ∃ q : ℚ, (t : ℝ) = q := by
  obtain ⟨q, hxq, h_step_31961⟩ := exists_rat_btwn h
  exact ⟨⟨q, h0.trans hxq.le⟩, hxq, h_step_31961, q, rfl⟩

private theorem aux_decl_39 {ι : Type} [Fintype ι] {d e g : ι → ℝ} {T Λ C δ ρ α aux_sym_2856 aux_sym_7745 γ : ℝ} (hd : ∀ f, 0 ≤ d f)
    (he : ∀ f, 0 ≤ e f) (hg : ∀ f, T * ((e f - 1) * Λ - C * e f) ≤ g f) (hT : 0 < T) (hδ : 0 < δ)
    (h₁ : ∑ f, d f * e f ≤ 3 / 2) (h₂ : 1 / 2 + α + δ / 2 - 3 * ρ ≤ ∑ f, d f * (e f - 1)) (hρ : ρ ≤ δ / 20)
    (ha : aux_sym_2856 < α + ρ) (hb : aux_sym_7745 < 1 / 2 + ρ) (hΛ : (1 + 3 * |C|) * 4 / δ ≤ Λ) (hγ : γ ≤ T * ((aux_sym_2856 + aux_sym_7745) * Λ + C)) :
    γ < ∑ f, d f * g f := by
  have h_step_24673 : 0 < Λ := lt_of_lt_of_le (by positivity) hΛ
  have h_step_560 : (1 + 3 * |C|) * 4 ≤ Λ * δ := by rwa [div_le_iff₀ hδ] at hΛ
  set S := ∑ f, d f * e f
  set E := ∑ f, d f * (e f - 1)
  have hS : C * S ≤ |C| * (3 / 2) :=
    (mul_le_mul_of_nonneg_right (le_abs_self C)
        (Finset.sum_nonneg fun f _ => mul_nonneg (hd f) (he f))).trans
      (mul_le_mul_of_nonneg_left h₁ (abs_nonneg C))
  have hE := mul_le_mul_of_nonneg_left h₂ h_step_24673.le
  have h_step_39170 := mul_le_mul_of_nonneg_left hρ h_step_24673.le
  have hτ : (aux_sym_2856 + aux_sym_7745) * Λ < (α + ρ + (1 / 2 + ρ)) * Λ := mul_lt_mul_of_pos_right (by linarith) h_step_24673
  have key : (aux_sym_2856 + aux_sym_7745) * Λ + C < Λ * E - C * S := by linarith [le_abs_self C, abs_nonneg C]
  have sum : T * (Λ * E - C * S) = ∑ f, d f * (T * ((e f - 1) * Λ - C * e f)) := by
    simp only [S, E, Finset.mul_sum, ← Finset.sum_sub_distrib]
    exact Finset.sum_congr rfl fun f _ => by ring
  calc γ ≤ T * ((aux_sym_2856 + aux_sym_7745) * Λ + C) := hγ
    _ < T * (Λ * E - C * S) := mul_lt_mul_of_pos_left key hT
    _ = _ := sum
    _ ≤ ∑ f, d f * g f := Finset.sum_le_sum fun f _ => mul_le_mul_of_nonneg_left (hg f) (hd f)

theorem aux_sym_3819 {X : aux_sym_2678} {D : zmodPrimeDef_10} (hA : primeNnrealDef D) (hD : zmodPrimeListDef_2 X D) (hL : nnrealDef_64 X) : coprimeDef_4 := by
  by_contra aux_sym_8036
  obtain ⟨R₀, δ, a, b, c, hδ, h₀⟩ := aux_lem_3360 aux_sym_8036
  obtain ⟨C, hC⟩ := hA
  obtain ⟨r₀, hr₀⟩ := exists_nat_ge (20 / δ)
  have h_step_52784 : (0 : ℝ) < r₀ := (by positivity : (0 : ℝ) < 20 / δ).trans_le hr₀
  have hr1 : 1 ≤ r₀ :=
    Nat.one_le_cast.1 (by exact_mod_cast Nat.one_le_iff_ne_zero.2 (by exact_mod_cast h_step_52784.ne'))
  set ρ : ℝ := 1 / r₀
  have h_step_22640 : 0 < ρ := by positivity
  have hρ : ρ ≤ δ / 20 := by
    rw [div_le_iff₀ hδ] at hr₀
    rw [div_le_div_iff₀ h_step_52784 (by norm_num)]
    linarith
  have hlc : ∀ {u : ℕ → ℕ}, (∀ i, u i ≤ c i) → (∀ i, 0 < u i) → _ := fun hu hu0 =>
    h₀.aux_sym_5834 (u := _) fun i => ⟨hu0 i, hu i⟩
  have hpos : ∀ i, 0 < a i ∧ 0 < b i ∧ 0 < c i := fun i =>
    ⟨(h₀.pos i).1, (h₀.pos i).1.trans (h₀.pos i).2, h₀.add i ▸ by have := (h₀.pos i).1; omega⟩
  have hac : ∀ i, a i ≤ c i := fun i => h₀.add i ▸ Nat.le_add_right _ _
  have hbc : ∀ i, b i ≤ c i := fun i => h₀.add i ▸ Nat.le_add_left _ _
  obtain ⟨-, hα0, hα, -⟩ := hlc hac fun i => (hpos i).1
  set α := (aux_sym_360.fin a).depth R₀
  obtain ⟨aux_sym_2856, h_step_1968, h_step_32967, aux_sym_4055, hqa⟩ := nnreal_lt_lem_27 hα0
    (lt_min (by linarith : α < α + ρ) (by linarith : α < 3 / 5))
  obtain ⟨aux_sym_7745, h_step_47604, h_step_11469, aux_sym_5581, hqb⟩ := nnreal_lt_lem_27 (by norm_num)
    (lt_min (by linarith : (1 / 2 : ℝ) < 1 / 2 + ρ) (by norm_num : (1 / 2 : ℝ) < 3 / 5))
  have h_step_42153 : aux_sym_2856 ≤ 3 / 5 := by
    rw [← NNReal.coe_le_coe]
    push_cast
    linarith [min_le_right (α + ρ) (3 / 5)]
  have h_step_45331 : aux_sym_7745 ≤ 3 / 5 := by
    rw [← NNReal.coe_le_coe]
    push_cast
    linarith [min_le_right (1 / 2 + ρ) (3 / 5)]
  have h_step_7352 : 1 / 2 < aux_sym_7745 := by
    rw [← NNReal.coe_lt_coe]
    push_cast
    exact h_step_47604
  obtain ⟨k, T, Λ, N₀, P₀, hr, hka, aux_sym_8713, hn, hT, hΛ, hθ, hph, hg, h_step_33313, h_step_22609, h_step_49831, h_step_32523, hF⟩ :=
    hC r₀ ((1 + 3 * |C|) * 4 / δ) aux_sym_2856 aux_sym_7745 hr1 h_step_42153 h_step_7352.le h_step_45331
  subst hr hka aux_sym_8713
  have hk : k.AuxNs2103 := ⟨hθ,
    ⟨(NNReal.coe_pos.1 (hα0.trans_lt h_step_1968)),
      h_step_42153.trans (by rw [← NNReal.coe_le_coe]; push_cast; norm_num)⟩,
    ⟨h_step_7352, h_step_45331.trans (by rw [← NNReal.coe_le_coe]; push_cast; norm_num)⟩, h_step_33313, h_step_49831, h_step_32523⟩
  let R := auxDef_6434 R₀ k.n
  have h : aux_sym_9380 R δ a b c := ⟨h₀.1, h₀.2, h₀.3, h₀.4, h₀.5⟩
  have ha : (aux_sym_360.fin a).depth R < k.aux_sym_2856 := h_step_1968
  obtain ⟨F, aux_sym_2568, aux_sym_4641⟩ := h.sum_le_lem_3 hr1
  have hτ : ∀ l, 0 < k.τ l ∧ k.τ l < 2 ∧ ∃ q : ℚ, (k.τ l : ℝ) = q := by
    have two : (3 / 5 : ℝ≥0) < 2 := by rw [← NNReal.coe_lt_coe]; push_cast; norm_num
    have hA : 0 < k.aux_sym_2856 ∧ k.aux_sym_2856 < 2 ∧ ∃ q : ℚ, (k.aux_sym_2856 : ℝ) = q := ⟨hk.aux_sym_2856.1, h_step_42153.trans_lt two, aux_sym_4055, hqa⟩
    have hB : 0 < k.aux_sym_7745 ∧ k.aux_sym_7745 < 2 ∧ ∃ q : ℚ, (k.aux_sym_7745 : ℝ) = q :=
      ⟨lt_trans (by norm_num) h_step_7352, h_step_45331.trans_lt two, aux_sym_5581, hqb⟩
    have h1 : (0 : ℝ≥0) < 1 ∧ (1 : ℝ≥0) < 2 ∧ ∃ q : ℚ, ((1 : ℝ≥0) : ℝ) = q := ⟨one_pos, one_lt_two, 1, by simp⟩
    have h32 : (0 : ℝ≥0) < 3 / 2 ∧ (3 / 2 : ℝ≥0) < 2 ∧ ∃ q : ℚ, ((3 / 2 : ℝ≥0) : ℝ) = q :=
      ⟨by positivity, by rw [← NNReal.coe_lt_coe]; push_cast; norm_num, 3 / 2, by push_cast; rfl⟩
    intro l
    fin_cases l
    exacts [hA, hB, hA, hB, h1, h1, h32]
  obtain ⟨W⟩ := hL R k.τ hn hτ
  have hγ : k.γ₁ < ∑ f, (aux_sym_360.fin (F.u f)).depth R * k.g (F.e f) :=
    aux_decl_39 (e := fun f => (F.e f : ℝ)) (fun f => (F.ok f).2.le) (fun f => Nat.cast_nonneg _)
      (fun f => hg _ (F.he f).1 (F.he f).2) hT hδ aux_sym_2568 (by rw [mul_one_div]; exact aux_sym_4641) hρ
      (lt_min_iff.1 h_step_32967).1 (lt_min_iff.1 h_step_11469).1 hΛ h_step_22609
  obtain ⟨C₁, h_step_12040, hC₁⟩ := aux_lem_25019 h hk ha F hn W hγ
  obtain ⟨C₂, h_step_35402, hC₂⟩ := aux_le_lem_1078 h hk ha F hn W h_step_12040
  set η := k.aux_sym_4184 / (2 * (1 + C₂))
  have hη : 0 < η := by positivity
  have h0 : aux_sym_7570 R k.τ 0 := by
    convert of_nnreal_lem_374 R (fun l => (hτ l).1) 0 using 1
  obtain ⟨s, hs⟩ := W.approx hD hn h0 _ (aux_mem_lem_619 h hk ha F) hη
  have hN : 0 < s.N := div_pos s.ε_pos s.aux_sym_8143
  have aux_sym_4200 : ∀ {u : ℕ → ℕ}, (∀ i, u i ≤ c i) → (∀ i, 0 < u i) →
      ∀ᶠ p in R.filterComapDef, ¬ (p.2 : ℕ) ∣ u p.1 :=
    fun hu hu0 => (R.eventually_of_filter_lem _ (h.aux_sym_5834 fun i => ⟨hu0 i, hu i⟩).1
      (.of_forall fun i => by simp [aux_sym_2745, (hu0 i).ne'])).mono
        fun p hp hd => hp (Int.natCast_dvd_natCast.2 hd)
  obtain ⟨p, hp, h_step_34892, h_step_41736, hb, hc⟩ := (hs.and <| ((W.aux_sym_7269.const_mul_atTop hN).eventually_ge_atTop
    (max N₀ (max P₀ 1))).and <| (W.small s.N).and <| (aux_sym_4200 hbc fun i => (hpos i).2.1).and
    (aux_sym_4200 (fun _ => le_rfl) fun i => (hpos i).2.2)).exists
  have : Fact (p.2 : ℕ).Prime := ⟨p.2.2⟩
  set N := s.N * W.σ p
  have hN1 : 1 ≤ N := le_trans (le_max_right _ _) ((le_max_right _ _).trans h_step_34892)
  have h_step_16365 : N ≤ (p.2 : ℕ) := le_trans (by nlinarith [pow_le_pow_left₀ zero_le_one hN1 2]) h_step_41736
  have h_step_34492 : k.AuxStruct299 D p.2 N :=
    hF p.2 N (((le_max_left _ _).trans ((le_max_right _ _).trans h_step_34892)).trans h_step_16365)
      ((le_max_left _ _).trans h_step_34892) h_step_41736
  obtain ⟨ℓ, hℓ, hq⟩ := hp
  have hr : 0 ≤ η * ℓ := by positivity
  have h_step_12206 : ∀ q ∈ k.aux_sym_1882 F, AuxStruct315.rel (W.ev s q.1) (W.ev s q.2) ≤ η * ℓ := fun q hq' => by
    have := hq q (List.mem_cons_of_mem _ hq')
    rw [aux_eq_zero_lem_2112 h hk F h_step_34492 p.1 q hq', mul_zero, sub_zero] at this
    exact (le_abs_self _).trans this
  have hlast := hC₂ s _ hr h_step_12206 (hC₁ s _ hr h_step_12206)
  have aux_sym_1561 := aux_le_lem_5741 h h_step_34492 p.1 hb hc
  have := (abs_le.1 (hq _ List.mem_cons_self)).1
  have h_step_13076 : 2 * (1 + C₂) * η = k.aux_sym_4184 := mul_div_cancel₀ _ (by positivity)
  have h_step_19202 : 0 < η * ℓ := by positivity
  linarith [mul_le_mul_of_nonneg_left aux_sym_1561 hℓ.le, congrArg (· * ℓ) h_step_13076, mul_nonneg h_step_35402 h_step_19202.le]

end aux_sym_4249.AuxNs4096
