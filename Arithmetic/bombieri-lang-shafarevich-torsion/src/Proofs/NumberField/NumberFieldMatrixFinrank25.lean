import Proofs.IntermediateField.IntermediateFieldNumberFieldValuation5
set_option autoImplicit false
noncomputable section
namespace aux_sym_9078.aux_sym_6091.aux_sym_5345
open Matrix Complex NumberField
open aux_sym_9078.aux_sym_7320 (AuxStruct297 AuxStruct101 AuxNs211)
variable {g M : ℕ}

def aux_sym_4211 (k : AuxStruct297) (x : k) (A p : ℕ) : Prop := x ≠ 0 ∧ p.Prime ∧ ∃ (w : ValuationSubring k) (π : k),
  w.valuation (p : k) < 1 ∧ w.valuation π < 1 ∧ w.valuation x ≤ w.valuation π ^ A

theorem ne_zero_of_number_field_ring_hom_lem (M0 : 0 < M) (k : AuxStruct297) [NumberField k] (c₀ : aux_sym_6119 g M) (y : aux_sym_6119 g M → k) (aux_sym_2778 : y c₀ = 1)
    (T₀ : Finset (aux_sym_6119 g M)) (hT₀ : finsetCardDef_52 T₀) (aux_sym_8380 : ∀ c ∈ T₀, y c ≠ 0) (A p : ℕ) (aux_sym_2105 : 0 < A) (pp : p.Prime)
    (pM : ¬ p ∣ M) (O : ValuationSubring ℂ) (σ : ℂ ≃+* ℂ) (vp : O.valuation (p : ℂ) < 1) (aux_sym_8025 : AuxNs3849 O σ)
    (c₂ : aux_sym_6119 g M) (mv : σ (y c₂) ≠ y c₂) : ∃ c', y c' ≠ 0 ∧ ((∃ T φ c₁, aux_sym_6736 k (fun c => y c / y c') T φ c₁ p) ∨
      (∃ (a : aux_sym_6119 g M → Fin A) (c₁ : aux_sym_6119 g M), aux_sym_7689 k (fun c => y c / y c') (fun c => a c) c₁ p) ∨
      ∃ c, aux_sym_4211 k (y c / y c') A p) := by
  classical
  have : Nonempty (aux_sym_6119 g M) := ⟨c₀⟩
  obtain ⟨c', hc'⟩ := Finite.exists_max fun c => O.valuation (y c : ℂ)
  have aux_sym_3129 : y c' ≠ 0 := fun e => by simpa [e, aux_sym_2778] using hc' c₀
  refine ⟨c', aux_sym_3129, ?_⟩
  have aux_sym_7049 : y c₂ = (y c₂ / y c') / (y c₀ / y c') := by rw [aux_sym_2778]; field_simp
  have mem : ∀ c, ((y c / y c' : k) : ℂ) ∈ O := fun c => by
    rw [← O.valuation_le_one_iff]
    simpa using div_le_one_of_le₀ (hc' c) zero_le
  have u0 : ∀ c ∈ T₀, y c / y c' ≠ 0 := fun c hc => div_ne_zero (aux_sym_8380 c hc) aux_sym_3129
  obtain ⟨u, hu⟩ : ∃ u : aux_sym_6119 g M → k, ∀ c, y c / y c' = u c := ⟨_, fun _ => rfl⟩
  simp only [hu] at aux_sym_7049 mem u0 ⊢
  by_cases good : ∀ b : AuxStruct24 g, ∃ c, AuxNs2220 b c ∧ O.valuation (u c : ℂ) = 1
  · left
    obtain ⟨T, hT, un⟩ := aux_mem_lem_1854 M0 _ good
    obtain ⟨c₁, aux_sym_4537⟩ := Finite.exists_max fun c => O.valuation ((u c : ℂ) - σ (u c))
    refine ⟨T, (σ : ℂ →+* ℂ).comp (algebraMap k ℂ), c₁, hT, fun e => mv ?_, pp, pM, O, σ, vp, aux_sym_8025, fun _ => rfl, un,
      mem, aux_sym_4537⟩
    have e' : (u c₁ : ℂ) - σ (u c₁) = 0 := sub_eq_zero.2 e
    have fx : ∀ c, σ (u c) = u c := fun c => by
      have := aux_sym_4537 c
      rw [e', map_zero, le_zero_iff, map_eq_zero, sub_eq_zero] at this
      exact this.symm
    rw [aux_sym_7049]
    simp [fx]
  right
  push Not at good
  obtain ⟨b, hb⟩ := good
  have wp := (comap_iff_of_ring_hom_lem_22 (algebraMap k ℂ) O (p : k)).2 (by simpa using vp)
  obtain ⟨π, h_step_47251, h_step_31248, aux_sym_4537, ord⟩ := aux_sym_4795 _ (Nat.cast_ne_zero.2 pp.ne_zero) wp
  choose! a ha using fun c => ord (u c) (mem c)
  by_cases aux_sym_7269 : ∃ c, u c ≠ 0 ∧ A ≤ a c
  · obtain ⟨c, c0, hc⟩ := aux_sym_7269
    exact .inr ⟨c, c0, pp, _, π, wp, h_step_31248, (ha c c0).le.trans (pow_le_pow_right_of_le_one' h_step_31248.le hc)⟩
  left
  push Not at aux_sym_7269
  have pos : ∀ c, AuxNs2220 b c → u c ≠ 0 → 0 < a c := fun c hc c0 => Nat.pos_of_ne_zero fun e => by
    have h := (comap_iff_of_ring_hom_lem_22 (algebraMap k ℂ) O (u c)).2
      (lt_of_le_of_ne ((O.valuation_le_one_iff _).2 (mem c)) (hb c hc))
    rw [ha c c0, e, pow_zero] at h
    exact lt_irrefl _ h
  obtain ⟨c₁, h1, h2⟩ := hT₀.2 b
  have aux_sym_10896 : ∀ c, u c ≠ 0 → ((if h : u c = 0 then ⟨0, aux_sym_2105⟩ else ⟨a c, aux_sym_7269 c h⟩ : Fin A) : ℕ) = a c := fun c h => by
    rw [dif_neg h]
  refine ⟨fun c => if h : u c = 0 then ⟨0, aux_sym_2105⟩ else ⟨a c, aux_sym_7269 c h⟩, c₁, u0 c₁ h1, ?_, ⟨b, fun c hc => ?_⟩, pp, pM, _, π,
    wp, h_step_47251, h_step_31248, aux_sym_4537, fun c c0 => ?_⟩
  · exact (pos c₁ h2 (u0 c₁ h1)).trans_eq (aux_sym_10896 c₁ (u0 c₁ h1)).symm
  · exact or_iff_not_imp_left.2 fun c0 => (pos c hc c0).trans_eq (aux_sym_10896 c c0).symm
  · exact (ha c c0).trans (congrArg _ (aux_sym_10896 c c0).symm)

def aux_sym_1756 (q P : ℕ) : ℕ := 3 * P * (q * q) + 1
def aux_sym_7757 (q P : ℕ) : ℕ := q * (2 ^ q * (P * q)) + q * (aux_sym_1756 q P ^ q * q)
def aux_sym_10767 (q P : ℕ) : ℕ := 3 * P * aux_sym_7757 q P + aux_sym_1756 q P + P

theorem aux_sym_4326 {n P Q h : ℝ} (h0 : 0 ≤ h) (P0 : 0 < P) (aux_sym_9284 : 0 < Q) (e : 3 * P * n ≤ Q) : n * (h / Q) ≤ h / P / 3 := by
  rw [← mul_div_assoc, div_div, div_le_div_iff₀ aux_sym_9284 (by positivity)]
  nlinarith [mul_le_mul_of_nonneg_left e h0]

theorem aux_lem_28658 : auxDef_11616 := by
  intro hC h1 h2 aux_sym_5952 hB hH hT h5 _ g M lv
  classical
  obtain ⟨c1, aux_sym_7200⟩ := aux_sym_7200 hC hH h1 aux_sym_5952 hT lv
  obtain ⟨c2, aux_sym_5657⟩ := aux_sym_5657 hC hH h2 lv
  obtain ⟨q, hq⟩ : ∃ q, Fintype.card (aux_sym_6119 g M) = q := ⟨_, rfl⟩
  have aux_sym_2443 : aux_sym_5800 (aux_sym_1756 q) := (((aux_sym_5800.const 3).mul aux_sym_5800.aux_decl_6).mul (aux_sym_5800.const _)).add (aux_sym_5800.const 1)
  have aux_sym_1137 : aux_sym_5800 (aux_sym_7757 q) := ((aux_sym_5800.const q).mul ((aux_sym_5800.const _).mul (aux_sym_5800.aux_decl_6.mul (aux_sym_5800.const q)))).add
    ((aux_sym_5800.const q).mul ((aux_sym_2443.pow q).mul (aux_sym_5800.const q)))
  have aux_sym_5409 : aux_sym_5800 (aux_sym_10767 q) := ((((aux_sym_5800.const 3).mul aux_sym_5800.aux_decl_6).mul aux_sym_1137).add aux_sym_2443).add aux_sym_5800.aux_decl_6
  obtain ⟨c, hc⟩ := (aux_sym_1137.add (aux_sym_5800.const 1)).mul (aux_sym_5409.pow (c1 + c2))
  refine ⟨c, fun τ k _ c₀ y 𝔥 N A P 𝒬 aux_sym_7472 n0 hy aux_sym_5150 hden aux_sym_3199 aux_sym_2105 AP hk hN hQ => or_iff_not_imp_left.2 fun aux_sym_1793 => ?_⟩
  obtain ⟨v, hpr⟩ := ((h5 g 𝔥 τ (aux_lem_4423 aux_sym_5150.1)).2.2.2.1 N).1 hden
  have hc' : ((aux_sym_7757 q P : ℝ) + 1) * (aux_sym_10767 q P : ℝ) ^ (c1 + c2) ≤ P ^ c := by exact_mod_cast hc P aux_sym_3199
  have PQ : P ≤ aux_sym_10767 q P := Nat.le_add_left _ _
  have aux_sym_4464 : aux_sym_1756 q P ≤ aux_sym_10767 q P := (Nat.le_add_left _ _).trans (Nat.le_add_right _ _)
  have aux_sym_4884 : (1 : ℝ) ≤ aux_sym_10767 q P := Nat.one_le_cast.2 (by omega)
  have A1 : 0 < aux_sym_1756 q P := Nat.succ_pos _
  have h0 := Height.logHeight_nonneg y
  have aux_sym_5737 : (0 : ℝ) ≤ (aux_sym_10767 q P : ℝ) ^ (c1 + c2) := by positivity
  have top : (aux_sym_10767 q P : ℝ) ^ (c1 + c2) ≤ P ^ c := by
    have : (0 : ℝ) ≤ aux_sym_7757 q P * (aux_sym_10767 q P : ℝ) ^ (c1 + c2) := by positivity
    linarith
  have t1 : (aux_sym_10767 q P : ℝ) ^ c1 ≤ (aux_sym_10767 q P : ℝ) ^ (c1 + c2) := pow_le_pow_right₀ aux_sym_4884 (Nat.le_add_right _ _)
  have t2 : (aux_sym_10767 q P : ℝ) ^ c2 ≤ (aux_sym_10767 q P : ℝ) ^ (c1 + c2) := pow_le_pow_right₀ aux_sym_4884 (Nat.le_add_left _ _)
  have aux_sym_821 : ∀ c, y c ≠ 0 ↔ aux_sym_9136 M τ c ≠ 0 := fun c => by
    rw [← (map_ne_zero (algebraMap k ℂ))]
    change (y c : ℂ) ≠ 0 ↔ _
    rw [hy, aux_sym_177, div_ne_zero_iff]
    exact and_iff_left n0
  have yr : ∀ c' c, ((y c / y c' : k) : ℂ) = aux_sym_177 M c' τ c := fun c' c => by
    change (y c : ℂ) / (y c' : ℂ) = _
    rw [hy, hy, aux_sym_177, aux_sym_177, aux_sym_177, div_div_div_cancel_right₀ n0]
  obtain ⟨T₀, hT₀, aux_sym_8380⟩ : ∃ T₀, finsetCardDef_52 T₀ ∧ ∀ c ∈ T₀, y c ≠ 0 := by
    obtain ⟨-, ⟨𝒯, ⟨-, -, _, _, _, -, -, -, -, -, hb⟩, h_step_12787⟩, -⟩ := lv
    obtain ⟨T, hT, hχ⟩ := hb.aux_sym_4076 τ aux_sym_7472.1
    exact ⟨T, (h_step_12787 T).1 hT, fun c hc => (aux_sym_821 c).2 (Finset.prod_ne_zero_iff.1 hχ c hc)⟩
  have hh := (hH k k _ y).2.1
  have key := AuxNs334 (ι := (aux_sym_6119 g M × Finset (aux_sym_6119 g M) × (k →+* ℂ) × aux_sym_6119 g M) ⊕
      (aux_sym_6119 g M × (aux_sym_6119 g M → Fin (aux_sym_1756 q P)) × aux_sym_6119 g M) ⊕ aux_sym_6119 g M × aux_sym_6119 g M)
    (Sum.elim (fun i p => y i.1 ≠ 0 ∧ aux_sym_6736 k (fun c => y c / y i.1) i.2.1 i.2.2.1 i.2.2.2 p)
      (Sum.elim (fun i p => y i.1 ≠ 0 ∧ aux_sym_7689 k (fun c => y c / y i.1) (fun c => i.2.1 c) i.2.2 p)
        fun i p => aux_sym_4211 k (y i.2 / y i.1) (aux_sym_1756 q P) p))
    (Sum.elim (fun _ => Height.logHeight y / aux_sym_10767 q P + (aux_sym_10767 q P : ℝ) ^ (c1 + c2))
      (Sum.elim (fun _ => Height.logHeight y / aux_sym_10767 q P + (aux_sym_10767 q P : ℝ) ^ (c1 + c2))
        fun _ => Height.logHeight y / aux_sym_1756 q P)) 𝒬 (fun p hp => by
      obtain ⟨pp, pM, O, σ, vp, aux_sym_8025, c₂, mv⟩ := hQ p hp
      obtain ⟨c', aux_sym_3129, ⟨T, φ, c₁, h⟩ | ⟨a, c₁, h⟩ | ⟨c, h⟩⟩ := ne_zero_of_number_field_ring_hom_lem (aux_lt_lem_1122 lv) k c₀ y
        (Subtype.ext ((hy c₀).trans (div_self n0))) T₀ hT₀ aux_sym_8380 _ p A1 pp pM O σ vp aux_sym_8025 c₂ mv
      exacts [⟨.inl (c', T, φ, c₁), aux_sym_3129, h⟩, ⟨.inr (.inl (c', a, c₁)), aux_sym_3129, h⟩, ⟨.inr (.inr (c', c)), h⟩]) (by
      intro i s hs
      rcases s.eq_empty_or_nonempty with rfl | ⟨p, hp⟩
      · rcases i with i | i | i <;> simp only [Finset.sum_empty, Sum.elim_inl, Sum.elim_inr] <;> positivity
      rcases i with ⟨c', T, φ, c₁⟩ | ⟨c', a, c₁⟩ | ⟨c', c₁⟩
      · exact ((aux_sym_7200 τ k c' _ 𝔥 N (aux_sym_10767 q P) v T φ c₁ s _ aux_sym_7472 ((aux_sym_821 c').1 (hs p hp).1) (yr c') aux_sym_5150 hpr (aux_sym_3199.trans PQ)
          (hk.trans PQ) (hN.trans (Nat.pow_le_pow_right two_pos PQ)) h0 (fun c => hh c c') ⟨p, hp⟩
          fun p hp => (hs p hp).2).resolve_left fun h => aux_sym_1793 (aux_lem_30828 h (t1.trans top))).trans (add_le_add_right t1 _)
      · exact ((aux_sym_5657 τ k c' _ 𝔥 N (aux_sym_10767 q P) v (fun c => a c) c₁ s _ aux_sym_7472 ((aux_sym_821 c').1 (hs p hp).1) (yr c') aux_sym_5150 hpr
          (aux_sym_3199.trans PQ) (hk.trans PQ) (hN.trans (Nat.pow_le_pow_right two_pos PQ)) h0 (fun c => hh c c')
          ⟨T₀, hT₀, fun c hc => div_ne_zero (aux_sym_8380 c hc) (hs p hp).1⟩ (fun c => (a c).2.le.trans aux_sym_4464) ⟨p, hp⟩
          fun p hp => (hs p hp).2).resolve_left fun h => aux_sym_1793 (aux_lem_30828 h (t2.trans top))).trans (add_le_add_right t2 _)
      · have := (hB k _ (aux_sym_1756 q P) s (hs p hp).1 fun p hp => (hs p hp).2).trans (hh c₁ c')
        exact (le_div_iff₀' (Nat.cast_pos.2 A1)).2 this)
  simp only [Fintype.sum_sum_type, Sum.elim_inl, Sum.elim_inr, Finset.sum_const, Finset.card_univ, Fintype.card_prod,
    Fintype.card_finset, NumberField.Embeddings.card, hq, nsmul_eq_mul] at key
  rw [Fintype.card_fun, Fintype.card_fin, hq, ← add_assoc, ← add_mul, ← Nat.cast_add] at key
  have P0 : (0 : ℝ) < P := Nat.cast_pos.2 (by omega)
  have aux_sym_8407 : ((q * (2 ^ q * (Module.finrank ℚ k * q)) + q * (aux_sym_1756 q P ^ q * q) : ℕ) : ℝ) ≤ aux_sym_7757 q P :=
    Nat.cast_le.2 (by unfold aux_sym_7757; gcongr)
  have aux_sym_6691 := mul_le_mul_of_nonneg_right aux_sym_8407 (add_nonneg (div_nonneg h0 (zero_le_one.trans aux_sym_4884)) aux_sym_5737)
  have aux_sym_5404 := aux_sym_4326 (n := aux_sym_7757 q P) h0 P0 (zero_lt_one.trans_le aux_sym_4884)
    (by exact_mod_cast (Nat.le_add_right _ _).trans (Nat.le_add_right _ _))
  have aux_sym_9087 := aux_sym_4326 (n := (q * q : ℕ)) h0 P0 (Nat.cast_pos.2 A1) (by exact_mod_cast Nat.le_succ _)
  have aux_sym_7089 : Height.logHeight y / P ≤ Height.logHeight y / A :=
    div_le_div_of_nonneg_left h0 (Nat.cast_pos.2 aux_sym_2105) (Nat.cast_le.2 AP)
  have aux_sym_4226 := div_nonneg h0 P0.le
  linarith
end aux_sym_9078.aux_sym_6091.aux_sym_5345
