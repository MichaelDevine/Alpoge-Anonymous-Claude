module
public import Proofs.Matrix.MatrixZmodPrimeLe3
public import Proofs.Norm.ZmodPrimeComplex6
public import Proofs.Norm.RingHomZmodPrime

@[expose] public section

namespace AuxNs3019

open Real UpperHalfPlane Matrix
open scoped MatrixGroups

open AuxNs2613

variable {p : ℕ} [Fact p.Prime]


private theorem sum_lt_lem_12 (hG : zmodPrimeComplexDef_7) (hp : auxDef_5059 ≤ p) {n : ℕ}
    (hn : n = 1 ∨ n = 7 ∨ n = 13 ∨ n = 19) {κ : (Fin 3 → ℤ) → ℤ} (hκ : complexExpSumDef_7 n κ) {τ : ℍ}
    (hτ : τ ∈ ModularGroup.fd) (hy : log p ^ 20 ≤ τ.im) :
    0 < ∑ c, (auxDef_772 κ c : ℝ) ^ 2 * (∏ i, complexNormSumDef_6 (zmodComplexExpDef (p := p) (c i) τ)) ^ 2 := by
  obtain ⟨c0, hc0⟩ := aux_ne_zero_lem_749 hn hκ
  have hs : (auxDef_772 κ c0 : ℝ) ^ 2 = 1 := by
    rcases aux_sym_8718 hκ c0 with h | h
    · exact absurd (pow_eq_zero_iff (n := 2) (by norm_num) |>.1 h) hc0
    · exact_mod_cast h
  have hpos : 0 < ∏ i, complexNormSumDef_6 (zmodComplexExpDef (p := p) (c0 i) τ) :=
    Finset.prod_pos fun i _ => Real.sqrt_pos.2 ((hG p τ hp hτ hy).1 (c0 i))
  refine lt_of_lt_of_le ?_ (Finset.single_le_sum
    (f := fun c => (auxDef_772 κ c : ℝ) ^ 2 * (∏ i, complexNormSumDef_6 (zmodComplexExpDef (p := p) (c i) τ)) ^ 2)
    (fun c _ => mul_nonneg (sq_nonneg _) (sq_nonneg _)) (Finset.mem_univ c0))
  rw [hs, one_mul]
  exact pow_pos hpos 2

private theorem sum_prod_le_lem_2 (κ : (Fin 3 → ℤ) → ℤ) (τ : ℍ) :
    (∑ c, |(auxDef_772 κ c : ℝ)| * ∏ i, complexNormSumDef_6 (zmodComplexExpDef (p := p) (c i) τ)) ^ 2 ≤
      48 ^ 3 * ∑ c, (auxDef_772 κ c : ℝ) ^ 2 * (∏ i, complexNormSumDef_6 (zmodComplexExpDef (p := p) (c i) τ)) ^ 2 := by
  have h := sq_sum_le_card_mul_sum_sq (s := Finset.univ)
    (f := fun c : Fin 3 → ZMod 48 =>
      |(auxDef_772 κ c : ℝ)| * ∏ i, complexNormSumDef_6 (zmodComplexExpDef (p := p) (c i) τ))
  have hcard : ((Finset.univ : Finset (Fin 3 → ZMod 48)).card : ℝ) = 48 ^ 3 := by
    rw [Finset.card_univ, Fintype.card_pi, Finset.prod_const, ZMod.card, Finset.card_univ,
      Fintype.card_fin]
    norm_num
  rw [hcard] at h
  refine h.trans (le_of_eq ?_)
  congr 1
  refine Finset.sum_congr rfl fun c _ => ?_
  rw [mul_pow, sq_abs]

private theorem norm_log_le_of_matrix_lem (h_step_5525 : zmodPrimeNormDef) (hp : auxDef_5059 ≤ p) {n : ℕ}
    (hn : n = 1 ∨ n = 7 ∨ n = 13 ∨ n = 19) {κ : (Fin 3 → ℤ) → ℤ} (hκ : complexExpSumDef_7 n κ)
    {ρ : SL(2, ZMod p) →* Matrix (ZMod p) (ZMod p) ℂ} (hρ : matrixZmodComplexDef_7 ρ) {τ : ℍ}
    (hτ : τ ∈ ModularGroup.fd) (hy : log p ^ 20 ≤ τ.im) {g : SL(2, ZMod p)} (h_step_42554 : g 1 0 = 0)
    (aux_sym_2090 : g 0 0 ^ 2 = -1) :
    ‖aux_sym_71 (aux_sym_9481 ρ g (aux_sym_5297 κ τ)) (aux_sym_5297 κ τ)‖ ≤
      (log p)⁻¹ *
        (∑ c, |(auxDef_772 κ c : ℝ)| * ∏ i, complexNormSumDef_6 (zmodComplexExpDef (p := p) (c i) τ)) ^ 2 := by
  have aux_sym_8215 := aux_sym_10850 hp
  have h2 := zmod_ne_zero_lem_6 aux_sym_8215
  have aux_sym_4153 : g 0 0 ≠ 1 := fun h => h2 (by rw [h] at aux_sym_2090; linear_combination aux_sym_2090)
  have h_step_42236 : g 0 0 ≠ -1 := fun h => h2 (by rw [h] at aux_sym_2090; linear_combination aux_sym_2090)
  have ha0 : g 0 0 ≠ 0 := fun h => by
    rw [h] at aux_sym_2090
    exact one_ne_zero (by linear_combination aux_sym_2090 : (1 : ZMod p) = 0)
  have hL : 0 ≤ (log p)⁻¹ := inv_nonneg.2 (Real.log_natCast_nonneg p)
  refine norm_sum_le_of_matrix_lem_8 hκ ρ g τ _ fun c c' hc _ => ?_
  have h_step_4310 : c ≠ 0 := fun h => hc (h ▸ aux_eq_zero_lem_562 hn hκ)
  obtain ⟨i0, aux_sym_8999⟩ : ∃ i0, c i0 ≠ 0 := by
    by_contra h
    push Not at h
    exact h_step_4310 (funext h)
  have hb : ∀ i, ‖aux_sym_71 (ρ g *ᵥ zmodComplexExpDef (c i) τ) (zmodComplexExpDef (c' i) τ)‖ ≤
      (if i = i0 then (log p)⁻¹ else 1) *
        (complexNormSumDef_6 (zmodComplexExpDef (p := p) (c i) τ) * complexNormSumDef_6 (zmodComplexExpDef (p := p) (c' i) τ)) := by
    intro i
    refine (norm_sum_le_of_matrix_lem_6 hρ g h_step_42554 _ _).trans ?_
    split_ifs with hi
    · subst hi
      have := h_step_5525 p τ (g 0 0) hp hτ hy aux_sym_4153 h_step_42236 ⟨2, by simp, Or.inr aux_sym_2090⟩ (c i) (c' i) aux_sym_8999
      unfold complexNormSumDef_6
      calc _ ≤ _ := this
        _ = _ := by ring
    · rw [one_mul]
      exact norm_sum_le_of_zmod_lem_3 _ ha0 _ _
  have aux_sym_8200 := norm_prod_le_lem (fun i => by split_ifs <;> [exact hL; exact zero_le_one])
    (fun i => Real.sqrt_nonneg _) (fun i => Real.sqrt_nonneg _) hb
  rw [Finset.prod_ite_eq' Finset.univ i0 (fun _ => (log p)⁻¹)] at aux_sym_8200
  simp only [Finset.mem_univ, if_true] at aux_sym_8200
  exact aux_sym_8200

private theorem norm_sum_le_of_matrix_lem_3 (hU : zmodPrimeNormDef_2) (hp : auxDef_5059 ≤ p) {n : ℕ}
    {κ : (Fin 3 → ℤ) → ℤ} (hκ : complexExpSumDef_7 n κ) {ρ : SL(2, ZMod p) →* Matrix (ZMod p) (ZMod p) ℂ}
    (hρ : matrixZmodComplexDef_7 ρ) {τ : ℍ} (hτ : τ ∈ ModularGroup.fd) {g : SL(2, ZMod p)} (h_step_42554 : g 1 0 ≠ 0)
    {s : ℝ} (hs0 : 0 ≤ s)
    (hs : ∀ c c' : ZMod 48, ‖aux_sym_71 (ρ g *ᵥ zmodComplexExpDef c τ) (zmodComplexExpDef c' τ)‖ ≤
      s * (complexNormSumDef_6 (zmodComplexExpDef (p := p) c τ) * complexNormSumDef_6 (zmodComplexExpDef (p := p) c' τ))) :
    ‖aux_sym_71 (aux_sym_9481 ρ g (aux_sym_5297 κ τ)) (aux_sym_5297 κ τ)‖ ≤
      100 * (1 + √(p / τ.im)) / √p * s ^ 2 *
        (∑ c, |(auxDef_772 κ c : ℝ)| * ∏ i, complexNormSumDef_6 (zmodComplexExpDef (p := p) (c i) τ)) ^ 2 := by
  set e := 100 * (1 + √(p / τ.im)) / √p
  have he : 0 ≤ e := by positivity
  refine norm_sum_le_of_matrix_lem_8 hκ ρ g τ _ fun c c' _ _ => ?_
  have hb : ∀ i, ‖aux_sym_71 (ρ g *ᵥ zmodComplexExpDef (c i) τ) (zmodComplexExpDef (c' i) τ)‖ ≤
      (if i = 0 then e else s) *
        (complexNormSumDef_6 (zmodComplexExpDef (p := p) (c i) τ) * complexNormSumDef_6 (zmodComplexExpDef (p := p) (c' i) τ)) := by
    intro i
    split_ifs
    · exact norm_le_of_matrix_zmod_lem hU hρ hp hτ g h_step_42554 _ _
    · exact hs _ _
  have aux_sym_8200 := norm_prod_le_lem (fun i => by split_ifs <;> assumption)
    (fun i => Real.sqrt_nonneg _) (fun i => Real.sqrt_nonneg _) hb
  have hm : ∏ i : Fin 3, (if i = 0 then e else s) = e * s ^ 2 := by
    simp only [Fin.prod_univ_three]
    simp
    ring
  rw [hm] at aux_sym_8200
  exact aux_sym_8200

private theorem aux_lem_17190 (hG : zmodPrimeComplexDef_7) (h_step_5525 : zmodPrimeNormDef) :
    auxDef_4451 := by
  intro h_step_25942 hW hU p n _ κ ρ J a b c τ hp0 hn hκ hρ h_step_18911 hθ hc ha hb haJ h_step_47458 ha0 aux_sym_989 hτ hy hS
  have aux_sym_8215 : 5 ≤ p := aux_sym_10850 hp0
  have hL : (2 : ℝ) ^ 150 ≤ log p := log_le_lem_761 hp0
  have h2p := log_le_lem_794 hp0
  have hpf : ∀ _ : Unit, auxDef_5059 ≤ p := fun _ => hp0
  clear hp0
  have h_step_25146 : 0 < log p := lt_of_lt_of_le (by positivity) hL
  have h_step_19598 := sum_lt_lem_12 hG (hpf ()) hn hκ hτ hy
  have h_step_24390 := sum_prod_le_lem_2 (p := p) κ τ
  have h_step_33977 := sum_prod_le_of_matrix_lem hG (hpf ()) hκ ρ hτ hy
  have h_step_19766 : ∀ g ∈ matrixZmodFinsetDef_7 J, g 1 0 = 0 → g ≠ 1 → g ≠ -1 →
      ‖aux_sym_71 (aux_sym_9481 ρ g (aux_sym_5297 κ τ)) (aux_sym_5297 κ τ)‖ ≤
        (log p)⁻¹ * (∑ c, |(auxDef_772 κ c : ℝ)| * ∏ i, complexNormSumDef_6 (zmodComplexExpDef (p := p) (c i) τ)) ^ 2 :=
    fun g h_step_26496 h_step_42554 h1 h2 => norm_log_le_of_matrix_lem h_step_5525 (hpf ()) hn hκ hρ hτ hy h_step_42554
      (eq_of_matrix_zmod_lem_60 aux_sym_8215 hc haJ h_step_47458 ha0 aux_sym_989 h_step_26496 h_step_42554 h1 h2)
  have hKr : ∀ g : SL(2, ZMod p), g 1 0 ≠ 0 → ∀ s : ℝ, 0 ≤ s →
      (∀ c c' : ZMod 48, ‖aux_sym_71 (ρ g *ᵥ zmodComplexExpDef c τ) (zmodComplexExpDef c' τ)‖ ≤
        s * (complexNormSumDef_6 (zmodComplexExpDef (p := p) c τ) * complexNormSumDef_6 (zmodComplexExpDef (p := p) c' τ))) →
      ‖aux_sym_71 (aux_sym_9481 ρ g (aux_sym_5297 κ τ)) (aux_sym_5297 κ τ)‖ ≤
        100 * (1 + √(p / τ.im)) / √p * s ^ 2 *
          (∑ c, |(auxDef_772 κ c : ℝ)| * ∏ i, complexNormSumDef_6 (zmodComplexExpDef (p := p) (c i) τ)) ^ 2 :=
    fun g h_step_42554 s hs0 hs => norm_sum_le_of_matrix_lem_3 hU (hpf ()) hκ hρ hτ h_step_42554 hs0 hs
  have h_step_41356 : ∀ g : SL(2, ZMod p), g 1 0 ≠ 0 → ∀ c c' : ZMod 48,
      ‖aux_sym_71 (ρ g *ᵥ zmodComplexExpDef c τ) (zmodComplexExpDef c' τ)‖ ≤
        100 * (1 + √(p / τ.im)) / √p *
          (complexNormSumDef_6 (zmodComplexExpDef (p := p) c τ) * complexNormSumDef_6 (zmodComplexExpDef (p := p) c' τ)) :=
    fun g h_step_42554 c c' => norm_le_of_matrix_zmod_lem hU hρ (hpf ()) hτ g h_step_42554 c c'
  have aux_sym_8976 := fun hyp : τ.im ≤ (p : ℝ) ^ (9 / 10 : ℝ) => log_le_lem_241 (hpf ()) hy hyp
  have h_step_30432 := fun hyp : (p : ℝ) ^ (9 / 10 : ℝ) < τ.im => log_le_lem_337 (hpf ()) hyp
  have he0 : 0 ≤ 100 * (1 + √(p / τ.im)) / √p := by positivity
  generalize (∑ c, |(auxDef_772 κ c : ℝ)| * ∏ i, complexNormSumDef_6 (zmodComplexExpDef (p := p) (c i) τ)) = S1
    at h_step_24390 h_step_33977 h_step_19766 hKr
  generalize (∑ c, (auxDef_772 κ c : ℝ) ^ 2 * (∏ i, complexNormSumDef_6 (zmodComplexExpDef (p := p) (c i) τ)) ^ 2) = D
    at h_step_19598 h_step_24390 h_step_33977
  generalize 100 * (1 + √(p / τ.im)) / √p = e at hKr h_step_41356 aux_sym_8976 h_step_30432 he0
  set θ := aux_sym_5297 (p := p) κ τ with h_step_34178
  set N := matrixZmodFinsetDef_7 J with hN
  set X : SL(2, ZMod p) → ℂ := fun g => aux_sym_71 (aux_sym_9481 ρ g θ) θ with hX
  have key : ∑ g ∈ N, X g = 0 := by
    rw [hX, ← sum_eq_of_matrix_zmod_lem_7, hS]
    simp [aux_sym_71]
  have h_step_23923 : (1 : SL(2, ZMod p)) ∈ N := by simp [N, matrixZmodFinsetDef_7]
  have h_step_16467 : (-1 : SL(2, ZMod p)) ∈ N := by simp [N, matrixZmodFinsetDef_7]
  have aux_sym_8036 : (1 : SL(2, ZMod p)) ≠ -1 := zmod_ne_lem_6 (by omega)
  have hX1 : X 1 = ((complexNormSumDef_6 θ ^ 2 : ℝ) : ℂ) := by simp only [X, eq_of_zmod_complex_lem_11, aux_sym_2604]
  have h_step_721 : X (-1) = ((complexNormSumDef_6 θ ^ 2 : ℝ) : ℂ) := by simp only [X]; rw [hθ, aux_sym_2604]
  set R := (N.erase 1).erase (-1) with hR
  have hsum : ∑ g ∈ N, X g = X 1 + X (-1) + ∑ g ∈ R, X g := by
    rw [← Finset.add_sum_erase N X h_step_23923,
      ← Finset.add_sum_erase (N.erase 1) X (Finset.mem_erase.2 ⟨aux_sym_8036.symm, h_step_16467⟩)]
    ring
  have h_step_7966 : ∀ g ∈ R, g ∈ N ∧ g ≠ 1 ∧ g ≠ -1 := by
    intro g hg
    simp only [R, Finset.mem_erase] at hg
    exact ⟨hg.2.2, hg.2.1, hg.1⟩
  have aux_sym_7560 : 0 ≤ complexNormSumDef_6 θ := Real.sqrt_nonneg _
  have h2 : 2 * complexNormSumDef_6 θ ^ 2 ≤ ∑ g ∈ R, ‖X g‖ := by
    have hc : (((2 * complexNormSumDef_6 θ ^ 2 : ℝ)) : ℂ) = -∑ g ∈ R, X g := by
      rw [hsum, hX1, h_step_721] at key
      push_cast at key ⊢
      linear_combination key
    have h := congrArg norm hc
    rw [norm_neg, Complex.norm_real,
      Real.norm_of_nonneg (mul_nonneg zero_le_two (sq_nonneg _))] at h
    rw [h]
    exact norm_sum_le _ _
  rw [← Finset.sum_filter_add_sum_filter_not R (fun g => g 1 0 = 0)] at h2
  have h_step_55910 : 0 ≤ S1 ^ 2 := sq_nonneg _
  have h_step_26368 : 0 ≤ (log p)⁻¹ := inv_nonneg.2 h_step_25146.le
  have hT : ∑ g ∈ R.filter (fun g => g 1 0 = 0), ‖X g‖ ≤ 2 * ((log p)⁻¹ * S1 ^ 2) := by
    have hcard : (R.filter fun g => g 1 0 = 0).card ≤ 2 := by
      refine le_trans (Finset.card_le_card ?_) (card_eq_zero_of_matrix_zmod_lem_2 aux_sym_8215 hc haJ h_step_47458 ha0 aux_sym_989)
      intro g hg
      simp only [Finset.mem_filter] at hg ⊢
      obtain ⟨h_step_26496, h1, h2⟩ := h_step_7966 g hg.1
      exact ⟨h_step_26496, hg.2, h1, h2⟩
    have hbound : ∀ g ∈ R.filter (fun g => g 1 0 = 0), ‖X g‖ ≤ (log p)⁻¹ * S1 ^ 2 := by
      intro g hg
      simp only [Finset.mem_filter] at hg
      obtain ⟨h_step_26496, hg1, h_step_28658⟩ := h_step_7966 g hg.1
      exact h_step_19766 g h_step_26496 hg.2 hg1 h_step_28658
    calc _ ≤ (R.filter fun g => g 1 0 = 0).card • ((log p)⁻¹ * S1 ^ 2) :=
          Finset.sum_le_card_nsmul _ _ _ hbound
      _ ≤ 2 * ((log p)⁻¹ * S1 ^ 2) := by
        rw [nsmul_eq_mul]
        exact mul_le_mul_of_nonneg_right (by exact_mod_cast hcard) (mul_nonneg h_step_26368 h_step_55910)
  have hK : ∑ g ∈ R.filter (fun g => ¬ g 1 0 = 0), ‖X g‖ ≤ 1 / log p * S1 ^ 2 := by
    by_cases hyp : τ.im ≤ (p : ℝ) ^ (9 / 10 : ℝ)
    · have hbound : ∀ g ∈ R.filter (fun g => ¬ g 1 0 = 0), ‖X g‖ ≤
          e * (((zmodFinsetCardDef τ.im g : ℝ) + 2 / (p : ℝ) ^ 7) / p) * S1 ^ 2 := by
        intro g hg
        simp only [Finset.mem_filter] at hg
        have hA : 0 ≤ ((zmodFinsetCardDef τ.im g : ℝ) + 2 / (p : ℝ) ^ 7) / p := by positivity
        have h := hKr g hg.2 _ (Real.sqrt_nonneg (((zmodFinsetCardDef τ.im g : ℝ) + 2 / (p : ℝ) ^ 7) / p))
          fun c c' => by
          have hll :
              0 ≤ complexNormSumDef_6 (zmodComplexExpDef (p := p) c τ) * complexNormSumDef_6 (zmodComplexExpDef (p := p) c' τ) :=
            mul_nonneg (Real.sqrt_nonneg _) (Real.sqrt_nonneg _)
          calc _ ≤ √(((zmodFinsetCardDef τ.im g : ℝ) + 2 / (p : ℝ) ^ 7) / p *
                (complexNormSumDef_6 (zmodComplexExpDef (p := p) c τ) *
                  complexNormSumDef_6 (zmodComplexExpDef (p := p) c' τ)) ^ 2) :=
                Real.le_sqrt_of_sq_le (by
                  rw [mul_pow (complexNormSumDef_6 _)]
                  exact norm_le_of_matrix_zmod_lem_3 hW hU hρ (hpf ()) hτ hyp g c c')
            _ = _ := by rw [Real.sqrt_mul hA, Real.sqrt_sq hll]
        rw [Real.sq_sqrt hA] at h
        exact h
      calc _ ≤ ∑ g ∈ R.filter (fun g => ¬ g 1 0 = 0),
            e * (((zmodFinsetCardDef τ.im g : ℝ) + 2 / (p : ℝ) ^ 7) / p) * S1 ^ 2 := Finset.sum_le_sum hbound
        _ ≤ ∑ g ∈ N, e * (((zmodFinsetCardDef τ.im g : ℝ) + 2 / (p : ℝ) ^ 7) / p) * S1 ^ 2 := by
          refine Finset.sum_le_sum_of_subset_of_nonneg ?_ fun g _ _ => by positivity
          intro g hg
          exact (h_step_7966 g (Finset.mem_filter.1 hg).1).1
        _ = e * ((∑ g ∈ N, (zmodFinsetCardDef τ.im g : ℝ) + N.card * (2 / (p : ℝ) ^ 7)) / p) * S1 ^ 2 := by
          rw [← Finset.sum_mul, ← Finset.mul_sum, ← Finset.sum_div, Finset.sum_add_distrib,
            Finset.sum_const, nsmul_eq_mul]
        _ ≤ e * ((10 ^ 11 * p * log p ^ 6 + 2 * p * (2 / (p : ℝ) ^ 7)) / p) * S1 ^ 2 := by
          gcongr
          · exact log_sum_le_of_matrix_lem_4 h_step_25942 (hpf ()) hc haJ h_step_47458 ha0 aux_sym_989 hy hyp
          · exact_mod_cast card_le_of_matrix_zmod_lem_3 aux_sym_8215 hc haJ h_step_47458 ha0 aux_sym_989
        _ ≤ 1 / log p * S1 ^ 2 := mul_le_mul_of_nonneg_right (aux_sym_8976 hyp) h_step_55910
    · push Not at hyp
      have hbound : ∀ g ∈ R.filter (fun g => ¬ g 1 0 = 0), ‖X g‖ ≤ e ^ 3 * S1 ^ 2 := by
        intro g hg
        simp only [Finset.mem_filter] at hg
        have h := hKr g hg.2 e he0 (h_step_41356 g hg.2)
        calc _ ≤ _ := h
          _ = _ := by ring
      have hcard : ((R.filter fun g => ¬ g 1 0 = 0).card : ℝ) ≤ 2 * p := by
        have := (Finset.card_le_card (s := R.filter fun g => ¬ g 1 0 = 0) (t := N)
          (fun g hg => (h_step_7966 g (Finset.mem_filter.1 hg).1).1)).trans
          (card_le_of_matrix_zmod_lem_3 aux_sym_8215 hc haJ h_step_47458 ha0 aux_sym_989)
        exact_mod_cast this
      calc _ ≤ (R.filter fun g => ¬ g 1 0 = 0).card • (e ^ 3 * S1 ^ 2) :=
            Finset.sum_le_card_nsmul _ _ _ hbound
        _ ≤ 2 * p * (e ^ 3 * S1 ^ 2) := by
          rw [nsmul_eq_mul]
          exact mul_le_mul_of_nonneg_right hcard (mul_nonneg (pow_nonneg he0 3) h_step_55910)
        _ = 2 * p * e ^ 3 * S1 ^ 2 := by ring
        _ ≤ 1 / log p * S1 ^ 2 := mul_le_mul_of_nonneg_right (h_step_30432 hyp) h_step_55910
  have hfin : 2 * D ≤ 5 / log p * S1 ^ 2 := by
    have h3 : 2 * (p : ℝ)⁻¹ * S1 ^ 2 ≤ 1 / log p * S1 ^ 2 := by
      rw [← div_eq_mul_inv]
      exact mul_le_mul_of_nonneg_right h2p h_step_55910
    have h4 : 2 * ((log p)⁻¹ * S1 ^ 2) = 2 * (1 / log p * S1 ^ 2) := by rw [one_div]
    have h5 : 5 / log p * S1 ^ 2 = 5 * (1 / log p * S1 ^ 2) := by ring
    nlinarith
  have aux_sym_10106 : 5 / log p * S1 ^ 2 ≤ 5 / log p * (48 ^ 3 * D) :=
    mul_le_mul_of_nonneg_left h_step_24390 (div_nonneg (by norm_num) h_step_25146.le)
  have h7 : 5 / log p * (48 ^ 3 * D) < 2 * D := by
    rw [div_mul_eq_mul_div, div_lt_iff₀ h_step_25146]
    have : (5 : ℝ) * 48 ^ 3 < 2 * 2 ^ 150 := by norm_num
    nlinarith
  linarith


theorem aux_lem_23995 : auxDef_4451 :=
  aux_lem_17190 aux_lem_21080 aux_lem_1279

end AuxNs3019
