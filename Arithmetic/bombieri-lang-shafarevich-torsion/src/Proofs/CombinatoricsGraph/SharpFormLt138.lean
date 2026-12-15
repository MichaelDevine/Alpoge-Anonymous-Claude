module
public import Proofs.PolynomialRings.SharpFormCoreArithmeticNs88

namespace Arithmetic2.V.SharpForm

variable {Ω : Type} [Field Ω] {O : ValuationSubring Ω}

private theorem val_lt_lem_138 {y z : Ω} (hy : O.valuation y < 1) (hz : O.valuation z ≤ 1) :
    O.valuation (y * z) < 1 := by
  rw [map_mul]
  exact (mul_le_of_le_one_right' hz).trans_lt hy

private theorem val_lt_lem_44 {y z : Ω} (hy : O.valuation y < 1) (hz : O.valuation z < 1) :
    O.valuation (y - z) < 1 := by
  rw [sub_eq_add_neg]
  exact O.valuation.map_add_lt hy (by rwa [Valuation.map_neg])

private theorem polynomial_rings_ne_zero_lem_4 {y : Ω} (hy : y ≠ 0) : O.valuation y ≠ 0 :=
  fun h => hy ((Valuation.zero_iff _).1 h)

private theorem val_lt_lem_24 {t c : Ω} (ht : O.valuation t ≤ 1) (hc : 1 < O.valuation c) :
    O.valuation (c⁻¹ * t) < 1 := by
  have hc0 : O.valuation c ≠ 0 := ne_of_gt (zero_lt_one.trans hc)
  rw [map_mul, map_inv₀]
  by_contra h
  have h2 := mul_le_mul_right (not_lt.1 h) (O.valuation c)
  rw [mul_one, mul_inv_cancel_left₀ hc0] at h2
  exact absurd (h2.trans ht) (not_le.2 hc)

variable [CharZero Ω]

private theorem val_le_lem_208 {N : ℕ} {𝒲 : CoreArithmeticNs88 O N} {D : Derivation ℚ Ω Ω} {y : Ω}
    (h : 𝒲.MatrixLinearExpansionNs D y) : O.valuation (D y / y) ≤ 1 := by
  rcases h with rfl | ⟨hy, hd⟩
  · simp
  · have hc : O.valuation (𝒲.ch y) ≤ 1 := (O.valuation_le_one_iff _).2 (𝒲.integral y hy)
    calc O.valuation (D y / y) = O.valuation ((D y / y - 𝒲.ch y) + 𝒲.ch y) := by
          rw [sub_add_cancel]
      _ ≤ max _ _ := O.valuation.map_add _ _
      _ ≤ 1 := max_le hd.le hc

private theorem combinatorics_graph_eq_lem_6382 {N : ℕ} (𝒲 : CoreArithmeticNs88 O N) (D : Derivation ℚ Ω Ω) : 𝒲.MatrixLinearExpansionNs D 1 := by
  have h := 𝒲.unit 1 (map_one _)
  refine Or.inr ⟨h.1, ?_⟩
  rw [Derivation.map_one_eq_zero, zero_div, zero_sub, Valuation.map_neg]
  exact h.2

private theorem combinatorics_graph_mem_of_val_lem_2 {N : ℕ} {𝒲 : CoreArithmeticNs88 O N} {D : Derivation ℚ Ω Ω} {ρ σ η : Ω}
    (hρ : ρ ≠ 0) (hσ : O.valuation σ = 1) (hη : O.valuation η < 1)
    (hq : 𝒲.MatrixLinearExpansionNs D (ρ * (σ + η))) : ρ ∈ 𝒲.H := by
  have hu : O.valuation (σ + η) = 1 := by
    rw [O.valuation.map_add_eq_of_lt_left (by rwa [hσ]), hσ]
  have hu0 : σ + η ≠ 0 := by
    intro h
    rw [h, map_zero] at hu
    exact zero_ne_one hu
  have huH := (𝒲.unit _ hu).1
  rcases hq with hq | ⟨h_ne_zero_hyp_4, -⟩
  · exact absurd hq (mul_ne_zero hρ hu0)
  · have := (𝒲.mul _ h_ne_zero_hyp_4 _ (𝒲.inv _ huH)).1
    rwa [mul_inv_cancel_right₀ hu0] at this

private theorem val_lt_lem_150 (hL : PolyCoeffNatDegStruct4) {N : ℕ} {𝒲 : CoreArithmeticNs88 O N}
    {D : Derivation ℚ Ω Ω} {ρ σ η : Ω} (hρ : ρ ≠ 0) (h_mem_hyp_2016 : ρ ∈ 𝒲.H)
    (h_val_hyp_76 : O.valuation (D ρ / ρ) ≤ 1) (hσ : O.valuation σ ≤ 1) (hη : O.valuation η < 1)
    (h_val_hyp_260 : O.valuation (D η) < 1) (hq : 𝒲.MatrixLinearExpansionNs D (ρ * (σ + η))) :
    O.valuation (D σ + σ * (D ρ / ρ - 𝒲.ch ρ)) < 1 := by
  have hd : O.valuation (D ρ / ρ - 𝒲.ch ρ) ≤ 1 := by
    have hc : O.valuation (𝒲.ch ρ) ≤ 1 := (O.valuation_le_one_iff _).2 (𝒲.integral ρ h_mem_hyp_2016)
    exact (O.valuation.map_sub _ _).trans (max_le h_val_hyp_76 hc)
  have hu : O.valuation (σ + η) ≤ 1 := (O.valuation.map_add _ _).trans (max_le hσ hη.le)
  have key : D σ + σ * (D ρ / ρ - 𝒲.ch ρ) =
      (D (σ + η) + (σ + η) * (D ρ / ρ - 𝒲.ch ρ)) - D η - η * (D ρ / ρ - 𝒲.ch ρ) := by
    rw [map_add]
    ring
  rw [key]
  refine val_lt_lem_44 (val_lt_lem_44 ?_ h_val_hyp_260) (val_lt_lem_138 hη hd)
  generalize σ + η = u at hu hq
  rcases hq with hq | ⟨h_ne_zero_hyp_4, h_step_hyp_9328⟩
  · have hu0 : u = 0 := (mul_eq_zero.1 hq).resolve_left hρ
    rw [hu0, map_zero, zero_mul, add_zero, map_zero]
    exact zero_lt_one
  · have hu0 : u ≠ 0 := right_ne_zero_of_mul fun h => 𝒲.ne_zero (h ▸ h_ne_zero_hyp_4)
    have huH : u ∈ 𝒲.H := by
      have := (𝒲.mul _ h_ne_zero_hyp_4 _ (𝒲.inv _ h_mem_hyp_2016)).1
      rwa [mul_comm ρ u, mul_inv_cancel_right₀ hρ] at this
    have hch := (𝒲.mul u huH ρ h_mem_hyp_2016).2
    have h3 := (hL Ω O N 𝒲 D).2.2.1 u huH ((O.valuation_le_one_iff _).1 hu)
    have diff_on_diff_exists_lem_8 : D (ρ * u) / (ρ * u) = D u / u + D ρ / ρ := by
      rw [Derivation.leibniz, smul_eq_mul, smul_eq_mul]
      field_simp
    have core_arithmetic_eq_of_matrix_lem_356 : D u + u * (D ρ / ρ - 𝒲.ch ρ) = (D u - u * (D u / u - 𝒲.ch u)) +
        u * ((D (ρ * u) / (ρ * u) - 𝒲.ch (ρ * u)) + (𝒲.ch (u * ρ) - 𝒲.ch u - 𝒲.ch ρ)) := by
      rw [diff_on_diff_exists_lem_8, mul_comm ρ u]
      field_simp
      ring
    rw [core_arithmetic_eq_of_matrix_lem_356]
    refine O.valuation.map_add_lt h3 ?_
    rw [mul_comm]
    exact val_lt_lem_138 (O.valuation.map_add_lt h_step_hyp_9328 hch) hu

private theorem combinatorics_graph_exists_of_card_val_lem (hL : PolyCoeffNatDegStruct4) (hE : CoreArithmeticNs3464) {N n m : ℕ}
    (𝒲 : CoreArithmeticNs88 O N) (D : Derivation ℚ Ω Ω) {a ρ : Ω} {x : Fin n → Ω} {U : Finset (Fin n)}
    {l : Fin n} (ha : a ≠ 0) (hρ : ρ ≠ 0) (hna : 𝒲.MatrixLinearExpansionNs D a) (hw : 𝒲.MatrixLinearExpansionNs D (polyDef_40 a x m l))
    (hU : ∀ k, k ∈ U ↔ O.valuation (x l - x k) ≤ O.valuation ρ) (hcard : U.card = m + 1)
    (h_norm_le_hyp_172 : ∀ k ∉ U, 𝒲.MatrixLinearExpansionNs D (x l - x k)) (h_val_hyp_76 : D ρ / ρ ∈ O)
    (hD : ∀ k, D (x l - x k) / (x l - x k) ∈ O) :
    ∃ η, O.valuation η < 1 ∧ O.valuation (D η) < 1 ∧
      𝒲.MatrixLinearExpansionNs D (ρ * (∑ k ∈ U, (x l - x k) / ρ + η)) := by
  obtain ⟨h1, h2⟩ := hE Ω O n m a ρ x U l ha hρ hU hcard
  refine ⟨_, h1, h2 D h_val_hyp_76 hD, ?_⟩
  have h_ne_zero_hyp_1178 : ∀ k ∈ Uᶜ, x l - x k ≠ 0 := by
    intro k hk h
    have := (hU k).not.1 (Finset.mem_compl.1 hk)
    rw [h, map_zero] at this
    exact this zero_le
  have mvpoly_poly_tot_deg_le_lem_206 : ∏ k ∈ Uᶜ, (x l - x k) ≠ 0 := Finset.prod_ne_zero_iff.2 h_ne_zero_hyp_1178
  have hmul : ∀ y y', 𝒲.MatrixLinearExpansionNs D y → 𝒲.MatrixLinearExpansionNs D y' → 𝒲.MatrixLinearExpansionNs D (y * y') :=
    fun y y' hy hy' => ((hL Ω O N 𝒲 D).1 y y' hy hy').1
  have hP : 𝒲.MatrixLinearExpansionNs D (a * ∏ k ∈ Uᶜ, (x l - x k)) :=
    hmul _ _ hna (Finset.prod_induction _ _ hmul (combinatorics_graph_eq_lem_6382 𝒲 D)
      fun k hk => h_norm_le_hyp_172 k (Finset.mem_compl.1 hk))
  have hq : 𝒲.MatrixLinearExpansionNs D (polyDef_40 a x m l * (a * ∏ k ∈ Uᶜ, (x l - x k))⁻¹) :=
    hmul _ _ hw ((hL Ω O N 𝒲 D).1 _ _ hP hP).2.1
  convert hq using 1
  rw [add_sub_cancel]
  field_simp

private theorem combinatorics_graph_prop_lem_186 (hL : PolyCoeffNatDegStruct4) (hE : CoreArithmeticNs3464) {N n : ℕ}
    (𝒲 : CoreArithmeticNs88 O N) (D : Derivation ℚ Ω Ω) {a : Ω} {x : Fin n → Ω} (hn : n ≤ N) (ha : a ≠ 0)
    (hna : 𝒲.MatrixLinearExpansionNs D a) (hw : ∀ (m i : Fin n), 𝒲.MatrixLinearExpansionNs D (polyDef_40 a x m i))
    (hD : ∀ i k, D (x i - x k) / (x i - x k) ∈ O) : ∀ i k, 𝒲.MatrixLinearExpansionNs D (x i - x k) := by
  classical
  by_contra hcon
  push Not at hcon
  obtain ⟨i₀, k₀, h₀⟩ := hcon
  let S := (Finset.univ : Finset (Fin n × Fin n)).filter fun p => ¬ 𝒲.MatrixLinearExpansionNs D (x p.1 - x p.2)
  have h_nonempty_hyp_44 : S.Nonempty := ⟨(i₀, k₀), by simpa [S] using h₀⟩
  obtain ⟨⟨i, k⟩, hp, hmax⟩ := S.exists_max_image (fun p => O.valuation (x p.1 - x p.2)) h_nonempty_hyp_44
  have hnot : ¬ 𝒲.MatrixLinearExpansionNs D (x i - x k) := by simpa [S] using hp
  have h_eq_hyp_6070 : ∀ l k', O.valuation (x i - x k) < O.valuation (x l - x k') →
      𝒲.MatrixLinearExpansionNs D (x l - x k') := by
    intro l k' hlt
    by_contra h
    exact absurd (hmax (l, k') (by simpa [S] using h)) (not_le.2 hlt)
  have hρ : x i - x k ≠ 0 := fun h => hnot (Or.inl h)
  let U := (Finset.univ : Finset (Fin n)).filter
    fun l => O.valuation (x i - x l) ≤ O.valuation (x i - x k)
  have h_step_hyp_61630 : ∀ l, l ∈ U ↔ O.valuation (x i - x l) ≤ O.valuation (x i - x k) := by
    intro l
    simp [U]
  have h_step_hyp_25466 : ∀ l, l ∈ U ↔ O.valuation (x k - x l) ≤ O.valuation (x i - x k) := by
    intro l
    rw [h_step_hyp_61630]
    constructor
    · intro h
      have e : x k - x l = (x i - x l) + -(x i - x k) := by ring
      rw [e]
      exact (O.valuation.map_add _ _).trans (max_le h (by rw [Valuation.map_neg]))
    · intro h
      have e : x i - x l = (x k - x l) + (x i - x k) := by ring
      rw [e]
      exact (O.valuation.map_add _ _).trans (max_le h le_rfl)
  have hik : i ≠ k := fun h => hρ (by rw [h, sub_self])
  have hiU : i ∈ U := (h_step_hyp_61630 i).2 (by rw [sub_self, map_zero]; exact zero_le)
  have h_mem_hyp_2372 : k ∈ U := (h_step_hyp_61630 k).2 le_rfl
  have h_step_hyp_8424 : 2 ≤ U.card := by
    have := Finset.card_le_card (Finset.insert_subset hiU (Finset.singleton_subset_iff.2 h_mem_hyp_2372))
    rwa [Finset.card_pair hik] at this
  have h_card_le_hyp_74 : U.card ≤ n := (Finset.card_le_univ U).trans_eq (Fintype.card_fin n)
  obtain ⟨m, hm⟩ : ∃ m, U.card = m + 1 := ⟨U.card - 1, by omega⟩
  have hmn : m < n := by omega
  have h_norm_le_hyp_172 : ∀ l, (∀ k', k' ∈ U ↔ O.valuation (x l - x k') ≤ O.valuation (x i - x k)) →
      ∀ k' ∉ U, 𝒲.MatrixLinearExpansionNs D (x l - x k') :=
    fun l hl k' hk' => h_eq_hyp_6070 l k' (not_le.1 fun h => hk' ((hl k').2 h))
  have h_step_hyp_2640 : ∀ l, (∀ k', k' ∈ U ↔ O.valuation (x l - x k') ≤ O.valuation (x i - x k)) →
      O.valuation (∑ k' ∈ U, (x l - x k') / (x i - x k)) ≤ 1 := by
    intro l hl
    refine O.valuation.map_sum_le fun k' hk' => ?_
    rw [div_eq_inv_mul, map_mul, map_inv₀]
    calc (O.valuation (x i - x k))⁻¹ * O.valuation (x l - x k')
        ≤ (O.valuation (x i - x k))⁻¹ * O.valuation (x i - x k) :=
          mul_le_mul_right ((hl k').1 hk') _
      _ = 1 := inv_mul_cancel₀ (polynomial_rings_ne_zero_lem_4 hρ)
  obtain ⟨h_ne_zero_hyp_1258, h_eventually_hyp_204, h_step_hyp_10544, h_ideal_mem_hyp_54⟩ := combinatorics_graph_exists_of_card_val_lem hL hE 𝒲 D ha hρ hna (hw ⟨m, hmn⟩ i) h_step_hyp_61630 hm
    (h_norm_le_hyp_172 i h_step_hyp_61630) (hD i k) (hD i)
  obtain ⟨h_card_le_hyp_152, h_step_hyp_38716, h_step_hyp_63264, h_step_hyp_58130⟩ := combinatorics_graph_exists_of_card_val_lem hL hE 𝒲 D ha hρ hna (hw ⟨m, hmn⟩ k) h_step_hyp_25466 hm
    (h_norm_le_hyp_172 k h_step_hyp_25466) (hD i k) (hD k)
  have hdiff : ∑ l ∈ U, (x i - x l) / (x i - x k) - ∑ l ∈ U, (x k - x l) / (x i - x k) =
      (U.card : Ω) := by
    rw [← Finset.sum_sub_distrib, Finset.card_eq_sum_ones, Nat.cast_sum, Nat.cast_one]
    refine Finset.sum_congr rfl fun l _ => ?_
    rw [← sub_div, sub_sub_sub_cancel_right, div_self hρ]
  have h_exp_le_hyp_16 : O.valuation (U.card : Ω) = 1 := 𝒲.nat _ (by omega) (h_card_le_hyp_74.trans hn)
  have h_mem_hyp_2016 : x i - x k ∈ 𝒲.H := by
    rcases (h_step_hyp_2640 i h_step_hyp_61630).lt_or_eq with hi | hi
    · rcases (h_step_hyp_2640 k h_step_hyp_25466).lt_or_eq with hk | hk
      · have := val_lt_lem_44 hi hk
        rw [hdiff, h_exp_le_hyp_16] at this
        exact absurd this (lt_irrefl 1)
      · exact combinatorics_graph_mem_of_val_lem_2 hρ hk h_step_hyp_38716 h_step_hyp_58130
    · exact combinatorics_graph_mem_of_val_lem_2 hρ hi h_eventually_hyp_204 h_ideal_mem_hyp_54
  have h_val_hyp_76 := (O.valuation_le_one_iff _).2 (hD i k)
  have hsub := val_lt_lem_44 (val_lt_lem_150 hL hρ h_mem_hyp_2016 h_val_hyp_76 (h_step_hyp_2640 i h_step_hyp_61630) h_eventually_hyp_204 h_step_hyp_10544 h_ideal_mem_hyp_54)
    (val_lt_lem_150 hL hρ h_mem_hyp_2016 h_val_hyp_76 (h_step_hyp_2640 k h_step_hyp_25466) h_step_hyp_38716 h_step_hyp_63264 h_step_hyp_58130)
  have e : ∀ s t d : Ω, D s + s * d - (D t + t * d) = D (s - t) + (s - t) * d := by
    intro s t d
    rw [map_sub]
    ring
  rw [e, hdiff, Derivation.map_natCast, zero_add, map_mul, h_exp_le_hyp_16, one_mul] at hsub
  exact hnot (Or.inr ⟨h_mem_hyp_2016, hsub⟩)

public theorem combinatorics_graph_mem_lem_342 : IsPolynomialRingsEqPred706 := by
  classical
  intro hL hE Ω _ _ O N n 𝒲 D a x hn ha hna hw
  have hD : ∀ i k, D (x i - x k) / (x i - x k) ∈ O := by
    by_contra hcon
    push Not at hcon
    obtain ⟨i₀, k₀, h₀⟩ := hcon
    let T := (Finset.univ : Finset (Fin n × Fin n)).image
      fun p => D (x p.1 - x p.2) / (x p.1 - x p.2)
    have hT₀ : D (x i₀ - x k₀) / (x i₀ - x k₀) ∈ T :=
      Finset.mem_image_of_mem _ (Finset.mem_univ (i₀, k₀))
    obtain ⟨c, h_card_hyp_30, h_log_le_hyp_710⟩ := T.exists_max_image O.valuation ⟨_, hT₀⟩
    obtain ⟨⟨i, k⟩, -, h_eq_hyp_9468⟩ := Finset.mem_image.1 h_card_hyp_30
    have hc1 : 1 < O.valuation c :=
      (not_le.1 fun h => h₀ ((O.valuation_le_one_iff _).1 h)).trans_le (h_log_le_hyp_710 _ hT₀)
    have hc0 : c ≠ 0 := fun h => by rw [h, map_zero] at hc1; exact not_lt.2 zero_le hc1
    let h_step_hyp_56324 : CoreArithmeticNs88 O N :=
      { H := {y | y ≠ 0}
        ch := fun _ => 0
        ne_zero := fun h => h rfl
        unit := fun y hy => ⟨fun h => by rw [h, map_zero] at hy; exact zero_ne_one hy, by simp⟩
        mul := fun y hy y' hy' => ⟨mul_ne_zero hy hy', by simp⟩
        inv := fun y hy => inv_ne_zero hy
        root := fun y j hj _ h hy => h (by rw [hy, zero_pow hj.ne'])
        integral := fun _ _ => O.zero_mem
        nat := 𝒲.nat }
    have h_step_hyp_11742 : ∀ y, 𝒲.MatrixLinearExpansionNs D y → h_step_hyp_56324.MatrixLinearExpansionNs (c⁻¹ • D) y := by
      intro y hy
      by_cases hy0 : y = 0
      · exact Or.inl hy0
      · refine Or.inr ⟨hy0, ?_⟩
        change O.valuation ((c⁻¹ • D) y / y - 0) < 1
        rw [Derivation.smul_apply, smul_eq_mul, mul_div_assoc, sub_zero]
        exact val_lt_lem_24 (val_le_lem_208 hy) hc1
    have hD' : ∀ i' k', (c⁻¹ • D) (x i' - x k') / (x i' - x k') ∈ O := by
      intro i' k'
      rw [← O.valuation_le_one_iff, Derivation.smul_apply, smul_eq_mul, mul_div_assoc, map_mul,
        map_inv₀]
      calc (O.valuation c)⁻¹ * O.valuation (D (x i' - x k') / (x i' - x k'))
          ≤ (O.valuation c)⁻¹ * O.valuation c :=
            mul_le_mul_right (h_log_le_hyp_710 _ (Finset.mem_image_of_mem _ (Finset.mem_univ (i', k')))) _
        _ = 1 := inv_mul_cancel₀ (polynomial_rings_ne_zero_lem_4 hc0)
    rcases combinatorics_graph_prop_lem_186 hL hE h_step_hyp_56324 (c⁻¹ • D) hn ha (h_step_hyp_11742 a hna)
      (fun m i => h_step_hyp_11742 _ (hw m i)) hD' i k with h | ⟨-, h⟩
    · rw [h, map_zero, zero_div] at h_eq_hyp_9468
      exact hc0 h_eq_hyp_9468.symm
    · change O.valuation ((c⁻¹ • D) (x i - x k) / (x i - x k) - 0) < 1 at h
      rw [Derivation.smul_apply, smul_eq_mul, mul_div_assoc, sub_zero, h_eq_hyp_9468,
        inv_mul_cancel₀ hc0, map_one] at h
      exact lt_irrefl _ h
  exact combinatorics_graph_prop_lem_186 hL hE 𝒲 D hn ha hna hw hD

end Arithmetic2.V.SharpForm
