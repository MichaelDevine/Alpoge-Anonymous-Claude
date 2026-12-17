import Proofs.NumberField.NumberFieldMvpolyAlgHomEqZero
import Proofs.NumberField.NumberFieldPlaceFinrankLt3

noncomputable section

open MvPolynomial aux_sym_5167.V aux_sym_5167.V.aux_sym_956 NumberField Module Height

namespace aux_sym_5167.AuxNs5216.AuxNs2168

open aux_sym_5167.AuxNs5216.AuxNs5170

section AuxNs4562

variable {k K F E : Type} [Field k] [Field K] [Algebra k K] [Field F] [Algebra k F] [Field E]

theorem aeval_eq_of_mvpoly_alg_hom_lem_15 {M : ℕ} (s : AuxStruct13 K F) (hk : ∀ a : k, s.val (algebraMap k K a) = algebraMap k F a)
    (x : Fin (M + 1) → K) (y : Fin (M + 1) → F) (hx : ∀ i, x i ∈ s.A ∧ y i = y 0 * s.val (x i)) (hy0 : y 0 ≠ 0)
    {b : Fin (M + 1)} (hb : (x b)⁻¹ ∈ s.A) {Q : MvPolynomial (Fin (M + 1)) k} {n : ℕ} (hQ : Q.IsHomogeneous n) :
    aeval x Q / x b ^ n ∈ s.A ∧ aeval y Q / y b ^ n = s.val (aeval x Q / x b ^ n) := by
  obtain ⟨hm, aux_sym_6589⟩ := aeval_eq_of_mvpoly_alg_hom_lem_14 s hk x y hx hQ
  have hinv : (x b ^ n)⁻¹ ∈ s.A := by
    rw [← inv_pow]
    exact pow_mem hb n
  refine ⟨by rw [div_eq_mul_inv]; exact mul_mem hm hinv, ?_⟩
  have hyb : y b ^ n = y 0 ^ n * s.val (x b) ^ n := by rw [(hx b).2, mul_pow]
  rw [aux_lem_517 s hm (pow_mem (hx b).1 n) hinv, aux_lem_531 s (hx b).1, aux_sym_6589, hyb, mul_div_mul_left _ _ (pow_ne_zero n hy0)]

theorem aux_mem_lem_768 {π : AuxStruct13 F E} (hπ : AuxNs3083 π) (w : AbsoluteValue E ℝ) (O : ValuationSubring F)
    (hO : ∀ a ∈ π.A, (a ∈ O ↔ w (π.val a) ≤ 1) ∧ (O.valuation a < 1 ↔ w (π.val a) < 1)) {a : F} (ha : a ∈ O) :
    a ∈ π.A := by
  by_contra hna
  rcases hπ a with h | ⟨h1, h2⟩
  · exact hna h
  have ha0 : a ≠ 0 := fun h0 => hna (h0 ▸ zero_mem _)
  have hlt : O.valuation a⁻¹ < 1 := (hO a⁻¹ h1).2.2 (by rw [h2, map_zero]; exact zero_lt_one)
  have hle : O.valuation a ≤ 1 := (O.valuation_le_one_iff a).2 ha
  have aux_sym_3753 : O.valuation a * O.valuation a⁻¹ = 1 := by rw [← map_mul, mul_inv_cancel₀ ha0, map_one]
  have aux_sym_8200 : O.valuation a * O.valuation a⁻¹ < 1 := (mul_le_of_le_one_left' hle).trans_lt hlt
  rw [aux_sym_3753] at aux_sym_8200
  exact lt_irrefl _ aux_sym_8200

variable [NumberField E]

theorem aux_lem_20108 (aux_sym_734 : auxDef_5635) {Y : AuxNs400 k K} (Δ : AuxNs4000 Y) (s : AuxStruct13 K F) {π : AuxStruct13 F E}
    (hπ : AuxNs3083 π) (y : Fin (Y.M + 1) → F) (T : Finset F)
    (hk : ∀ a : k, s.val (algebraMap k K a) = algebraMap k F a)
    (hy : ∀ i, Y.x i ∈ s.A ∧ y i = y 0 * s.val (Y.x i)) (hy0 : y 0 ≠ 0) (h_step_48036 : ∀ i, (Y.x i)⁻¹ ∈ s.A)
    (hT : ∀ c ∈ T, c ∈ π.A) (hc : Δ.finsetAevalDef T y)
    (w : FinitePlace E) (hw : ∀ c ∈ T, w (π.val c) ≤ 1) : Δ.AuxNs168 (comp π s) w := by
  intro j b l hl hx hr he hlt
  obtain ⟨O, hO⟩ := aux_sym_734 F E π w.1 (fun a c => w.add_le a c)
  have hsub : ∀ a ∈ O, a ∈ π.A := fun a ha => aux_mem_lem_768 hπ w.1 O hO ha
  have h_step_49015 : ∀ a ∈ π.A, w (π.val a) ≤ 1 → a ∈ O := fun a ha h => (hO a ha).1.2 h
  have h_step_18087 : ∀ a ∈ O, w (π.val a) ≤ 1 := fun a ha => (hO a (hsub a ha)).1.1 ha
  have h_step_13577 : ∀ a, O.valuation a < 1 → w (π.val a) < 1 := fun a ha =>
    (hO a (hsub a ((O.valuation_le_one_iff a).1 ha.le))).2.1 ha
  have hxb := hy b
  have h_step_49652 : s.val (Y.x b) ≠ 0 := aux_lem_253 s hxb.1 (h_step_48036 b) (Y.x_ne b)
  have hyb : y b ≠ 0 := by
    rw [hxb.2]
    exact mul_ne_zero hy0 h_step_49652
  have h_step_28292 : ∀ i, y i / y b ∈ O := fun i => by
    obtain ⟨hm, h_step_28213⟩ := hx i
    have aux_sym_1515 : y i / y b = s.val (Y.x i / Y.x b) := by
      rw [aux_lem_517 s (hy i).1 hxb.1 (h_step_48036 b), (hy i).2, hxb.2, mul_div_mul_left _ _ hy0]
    rw [aux_sym_1515]
    exact h_step_49015 _ (aux_iff_lem_1306.1 hm).2 (by rwa [aux_eq_lem_15704] at h_step_28213)
  have hE : ∀ l', aeval Y.x (Δ.eqn j l') / Y.x b ^ Δ.deg j ∈ s.A ∧
      aeval y (Δ.eqn j l') / y b ^ Δ.deg j = s.val (aeval Y.x (Δ.eqn j l') / Y.x b ^ Δ.deg j) := fun l' =>
    aeval_eq_of_mvpoly_alg_hom_lem_15 s hk Y.x y hy hy0 (h_step_48036 b) (Δ.homogeneous j l')
  obtain ⟨aux_sym_2136, h_step_38732⟩ := aux_iff_lem_1306.1 he
  rw [aux_eq_lem_15704] at hlt ⊢
  have hvu : O.valuation (s.val (aeval Y.x (Δ.eqn j l) / Y.x b ^ Δ.deg j)) < 1 := (hO _ h_step_38732).2.2 hlt
  have h_step_41736 : ∀ l', O.valuation (aeval y (Δ.eqn j l') / y b ^ Δ.deg j) < 1 := by
    intro l'
    obtain ⟨hrm, hrw⟩ := hr l'
    obtain ⟨hr1, aux_sym_4352⟩ := aux_iff_lem_1306.1 hrm
    have h_step_46878 := h_step_49015 _ aux_sym_4352 (by rwa [aux_eq_lem_15704] at hrw)
    have heq : aeval Y.x (Δ.eqn j l') / Y.x b ^ Δ.deg j =
        aeval Y.x (Δ.eqn j l') / aeval Y.x (Δ.eqn j l) * (aeval Y.x (Δ.eqn j l) / Y.x b ^ Δ.deg j) := by
      rw [div_mul_div_cancel₀ hl]
    rw [(hE l').2, heq, aux_lem_585 s hr1 aux_sym_2136, map_mul]
    exact (mul_le_of_le_one_left' ((O.valuation_le_one_iff _).2 h_step_46878)).trans_lt hvu
  rcases hc O (fun c h_step_14040 => h_step_49015 c (hT c h_step_14040) (hw c h_step_14040)) j b hyb h_step_28292 with ⟨l', hl'⟩ | ⟨x', h_step_43394, h_step_11524⟩
  · exact absurd hl' (not_le.2 (h_step_41736 l'))
  have h_step_4305 := h_step_11524 l
  rw [(hE l).2] at h_step_4305
  set u := s.val (aeval Y.x (Δ.eqn j l) / Y.x b ^ Δ.deg j) with h_step_37092
  have h_step_21305 := Δ.aux_sym_1705
  have h_step_46004 : O.valuation x' ^ Δ.level < 1 := pow_lt_one₀ zero_le h_step_43394 h_step_21305.ne'
  rcases Nat.eq_zero_or_pos (Δ.weight j) with hw0 | h_step_22472
  · rw [hw0, pow_zero] at h_step_4305
    exact absurd h_step_4305 (not_le.2 h_step_46004)
  have h_step_31649 : x' ∈ O := (O.valuation_le_one_iff x').1 h_step_43394.le
  have h_step_36276 := hsub x' h_step_31649
  have hwx' := ideal_le_of_place_lem_3 w (h_step_13577 x' h_step_43394)
  have key : w (π.val u) ^ Δ.weight j ≤ w (π.val x') ^ Δ.level := by
    by_cases hx0 : x' = 0
    · have aux_sym_10642 : O.valuation u = 0 := by
        rw [hx0, map_zero, zero_pow h_step_21305.ne'] at h_step_4305
        exact (pow_eq_zero_iff h_step_22472.ne').1 (le_antisymm h_step_4305 zero_le)
      rw [(Valuation.zero_iff _).1 aux_sym_10642, aux_eq_zero_lem_891, map_zero, zero_pow h_step_22472.ne']
      exact pow_nonneg (apply_nonneg w _) _
    have h_step_40182 : x' ^ Δ.level ≠ 0 := pow_ne_zero _ hx0
    have h_step_54392 : u ^ Δ.weight j / x' ^ Δ.level ∈ O := by
      rw [← O.valuation_le_one_iff, map_div₀, map_pow, map_pow]
      exact div_le_one_of_le₀ h_step_4305 zero_le
    have hq := hsub _ h_step_54392
    calc w (π.val u) ^ Δ.weight j = w (π.val (u ^ Δ.weight j)) := by rw [aux_lem_531 π h_step_38732, map_pow]
      _ = w (π.val (u ^ Δ.weight j / x' ^ Δ.level)) * w (π.val x') ^ Δ.level := by
          conv_lhs => rw [← div_mul_cancel₀ (u ^ Δ.weight j) h_step_40182]
          rw [aux_lem_585 π hq (pow_mem h_step_36276 _), aux_lem_531 π h_step_36276, map_mul, map_pow]
      _ ≤ 1 * w (π.val x') ^ Δ.level :=
          mul_le_mul_of_nonneg_right (h_step_18087 _ h_step_54392) (pow_nonneg (apply_nonneg w _) _)
      _ = _ := one_mul _
  have hN : (0 : ℝ) < Ideal.absNorm w.maximalIdeal.asIdeal := lt_trans zero_lt_one (ideal_lt_lem w)
  calc w (π.val u) ^ Δ.weight j * (Ideal.absNorm w.maximalIdeal.asIdeal : ℝ) ^ Δ.level ≤
        ((Ideal.absNorm w.maximalIdeal.asIdeal : ℝ)⁻¹) ^ Δ.level *
          (Ideal.absNorm w.maximalIdeal.asIdeal : ℝ) ^ Δ.level :=
        mul_le_mul_of_nonneg_right (key.trans (pow_le_pow_left₀ (apply_nonneg w _) hwx' _)) (by positivity)
    _ = 1 := by rw [← mul_pow, inv_mul_cancel₀ hN.ne', one_pow]

end AuxNs4562

end aux_sym_5167.AuxNs5216.AuxNs2168
