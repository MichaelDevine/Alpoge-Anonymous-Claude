module
public import Proofs.Measure.MeasureExpLogDefs
public import Proofs.Measure.MeasureZmodDistDefs
public import Proofs.Measure.MeasureLogNnreal3
public import Proofs.Measure.MeasureDistExp
public import Proofs.Measure.MeasureZmodDist40
public import Proofs.Metric.DistNnrealFinset13
public import Proofs.Measure.MeasurableMeasureIntegrableLe53
public import Proofs.Metric.DistNnrealFinsetEq11
public import Proofs.Measure.MeasureLogNnreal16

@[expose] public section

open MeasureTheory
open scoped NNReal BigOperators

noncomputable section

namespace aux_sym_10207.MeasureLogNs7

open aux_sym_10207.AuxNs200

open aux_sym_9833 aux_sym_4249 aux_sym_4249.aux_sym_1256 aux_sym_10020 aux_sym_10207.AuxNs207 aux_sym_10207.AuxNs829 aux_sym_10207.aux_sym_1917

section Aux

variable {w : aux_sym_9833.AuxNs1686}

private theorem aux_lem_2542 {Γ : Type} [Fintype Γ] {y y' : AuxStruct302 w Γ} {R R' o o' : ℝ} (h : AuxNs5581 y R o)
    (hy : ∀ X, y.Y X = y'.Y X) (hR : R ≤ R') (ho : o ≤ o') : AuxNs5581 y' R' o' := by
  intro X hX
  obtain ⟨u, hu, hd⟩ := h X hX
  exact ⟨u, hu.mono hR, by rw [← hy X]; exact hd.trans ho⟩

private theorem card_of_log_nnreal_lem_6 {sc : AuxStruct286} {σ : Type} [Fintype σ] [DecidableEq σ] {q : σ → ℕ}
    [∀ α, NeZero (q α)] {st : σ → ℕ → ℝ → ℝ≥0} (ζ : ∀ α, ZmodDistLogStruct2 w sc (q α) (st α)) (hζ : ∀ α, aux_sym_7357.ZmodNnrealStruct (ζ α)) {S K : ℝ}
    (hS : 100 ≤ S) (hΛ : S ^ 10 ≤ sc.ω.Λ) (hK0 : 0 ≤ K)
    (hRS : (Fintype.card σ : ℝ) * (sc.G + 1) ≤ S) (hBS : (Fintype.card σ : ℝ) * (sc.G + K) ≤ S)
    (hK : 10 ^ 4 * ((Fintype.card σ : ℝ) * (sc.G + 1) + 1) * Real.log S ≤ K) :
    AuxNs243 (AuxStruct302.aux_decl_151 fun α => (ζ α).toAuxStruct302) (Fintype.card σ * (sc.G + 1))
      (Fintype.card σ * (sc.G + K)) (Fintype.card σ * ((1 / sc.T) + 1 / S)) := by
  intro X hX
  have h_step_6166 : ∀ α, AuxNs2909 fun o => X o α := aux_sym_9833.of_zmod_lem_169 (X := fun α o => X o α) hX
  have hS0 : 0 < S := by linarith
  have h_step_41509 : 0 ≤ sc.G := by linarith [sc.aux_sym_5686, sc.aux_sym_10381]
  have he0 : 0 ≤ (1 / sc.T) := by have := sc.aux_sym_5686; positivity
  have hL : 0 ≤ Real.log S := Real.log_nonneg (by linarith)
  have hinv : ∀ n : ℝ, 0 ≤ n → n / S ≤ n := fun n hn => div_le_self hn (by linarith)
  let N := Fintype.card σ
  let rel : w.A.M.F → ℕ → Prop := fun x n => (n = 0 → x = 0) ∧ (1 ≤ n → n ≤ N →
    w.aux_sym_49 x (n * sc.G + ((n : ℝ) - 1) / S) (n * sc.G + ((n : ℝ) - 1) * K) (n * (1 / sc.T) + ((n : ℝ) - 1) / S))
  have hbase : rel 0 0 := ⟨fun _ => rfl, fun h => absurd h (by norm_num)⟩
  have aux_sym_5024 : ∀ (x : w.A.M.F) (a : ℕ) (y : w.A.M.F) (b : ℕ), rel x a → rel y b → rel (box x y) (a + b) := by
    intro x a y b hx hy
    obtain ⟨hx0, hx1⟩ := hx
    obtain ⟨hy0, hy1⟩ := hy
    refine ⟨fun hab => ?_, fun h1 hN => ?_⟩
    · rw [hx0 (by omega), hy0 (by omega), aux_sym_3680]
    rcases Nat.eq_zero_or_pos a with ha | ha
    · subst ha
      rw [hx0 rfl, aux_sym_3680]
      simpa using hy1 (by omega) (by omega)
    rcases Nat.eq_zero_or_pos b with hb | hb
    · subst hb
      rw [hy0 rfl, aux_sym_4274]
      simpa using hx1 ha (by omega)
    have hxa := hx1 ha (by omega)
    have hyb := hy1 hb (by omega)
    have aux_sym_4153 : (1 : ℝ) ≤ a := by exact_mod_cast ha
    have hb1 : (1 : ℝ) ≤ b := by exact_mod_cast hb
    have h_step_5100 : (a : ℝ) + b ≤ N := by exact_mod_cast hN
    have aux_sym_6804 : (0 : ℝ) ≤ N := Nat.cast_nonneg _
    have hra := hinv ((a : ℝ) - 1) (by linarith)
    have aux_sym_9763 := hinv ((b : ℝ) - 1) (by linarith)
    have h_step_51060 : 0 ≤ ((a : ℝ) - 1) / S := div_nonneg (by linarith) hS0.le
    have h_step_46674 : 0 ≤ ((b : ℝ) - 1) / S := div_nonneg (by linarith) hS0.le
    have h_step_30107 : (a : ℝ) * sc.G + ((a : ℝ) - 1) / S ≤ S := by nlinarith
    have hRb : (b : ℝ) * sc.G + ((b : ℝ) - 1) / S ≤ S := by nlinarith
    have h_step_37978 : (a : ℝ) * sc.G + ((a : ℝ) - 1) * K ≤ S := by nlinarith
    have h_step_16121 : (b : ℝ) * sc.G + ((b : ℝ) - 1) * K ≤ S := by nlinarith
    have hA := aux_sym_10207.aux_sym_5838.AuxNs4733.log_lem_25 (w := w) sc.ω hS h_step_30107 hRb h_step_37978 h_step_16121 hΛ hxa hyb
    refine aux_sym_9833.AuxNs1686.aux_sym_49.mono _ hA (le_of_eq ?_) ?_ (le_of_eq ?_)
    · push_cast; ring
    · have hsum : (a : ℝ) * sc.G + ((a : ℝ) - 1) / S + ((b : ℝ) * sc.G + ((b : ℝ) - 1) / S) + 1 ≤
          (N : ℝ) * (sc.G + 1) + 1 := by nlinarith
      have h_step_48209 : 10 ^ 4 * ((a : ℝ) * sc.G + ((a : ℝ) - 1) / S + ((b : ℝ) * sc.G + ((b : ℝ) - 1) / S) + 1) *
          Real.log S ≤ K := le_trans (by gcongr) hK
      push_cast
      nlinarith
    · push_cast; ring
  have hrel := sum_mem_of_finset_lem_15 (r := rel) hbase aux_sym_5024 (s := Finset.univ) (u := fun α => (ζ α).Y fun o => X o α)
    (c := fun _ => 1) (fun α _ => ⟨by simp, fun _ _ => by
      have := (hζ α).approx _ (h_step_6166 α)
      simpa using this⟩)
  simp only [Finset.sum_const, Finset.card_univ, smul_eq_mul, mul_one] at hrel
  show w.aux_sym_49 (aux_sym_4518 Finset.univ fun α => (ζ α).Y fun o => X o α) _ _ _
  rcases Nat.eq_zero_or_pos N with hN | hN
  · rw [hrel.1 hN]
    have hN' : (Fintype.card σ : ℝ) = 0 := by exact_mod_cast hN
    rw [hN']
    exact ⟨0, by simpa using IsRat.aux_sym_256 w.aux_sym_8186, by simp⟩
  · have hN1 : (1 : ℝ) ≤ N := by exact_mod_cast hN
    have hr := hinv ((N : ℝ) - 1) (by linarith)
    refine aux_sym_9833.AuxNs1686.aux_sym_49.mono _ (hrel.2 hN le_rfl) ?_ ?_ ?_
    · show (N : ℝ) * sc.G + ((N : ℝ) - 1) / S ≤ N * (sc.G + 1)
      nlinarith
    · show (N : ℝ) * sc.G + ((N : ℝ) - 1) * K ≤ N * (sc.G + K)
      nlinarith
    · show (N : ℝ) * (1 / sc.T) + ((N : ℝ) - 1) / S ≤ N * ((1 / sc.T) + 1 / S)
      have : ((N : ℝ) - 1) / S ≤ N * (1 / S) := by
        rw [mul_one_div]; exact div_le_div_of_nonneg_right (by linarith) hS0.le
      linarith


end Aux

private theorem aux_le_lem_6413 {sc : AuxStruct286} {M : ℝ} (h_step_5649 : (10 : ℝ) ^ 9 ≤ sc.T) (aux_sym_7114 : 10 ^ 6 * sc.T ^ 3 ≤ sc.G)
    (h_step_41943 : sc.T ≤ sc.G) (h_step_19339 : M ≤ sc.T ^ (1 / 1000 : ℝ)) (h_step_26114 : M ≤ sc.T) :
    M * (1 / sc.T + 1 / sc.G ^ 3) + 6 * (1 / sc.G ^ 2) ≤ 4 * aux_sym_7357.aux_decl_302 sc 5 := by
  have aux_sym_9572 : (1 : ℝ) ≤ sc.T := le_trans (by norm_num) h_step_5649
  have aux_sym_4786 : (0 : ℝ) < sc.T := lt_of_lt_of_le one_pos aux_sym_9572
  obtain ⟨h_step_6430, -⟩ := aux_le_lem_9022 (M := M) (e := 0) h_step_5649 aux_sym_7114 h_step_41943 h_step_26114 le_rfl (by positivity)
  have h_step_1013 : 1 / sc.T ≤ aux_sym_7357.aux_decl_302 sc 5 := by
    unfold aux_sym_7357.aux_decl_302
    rw [one_div, ← Real.rpow_neg_one]
    exact Real.rpow_le_rpow_of_exponent_le aux_sym_9572 (by norm_num)
  have h_step_25455 : M * (1 / sc.T) ≤ aux_sym_7357.aux_decl_302 sc 5 := by
    have h1 : M * (1 / sc.T) ≤ sc.T ^ (1 / 1000 : ℝ) * sc.T ^ (-1 : ℝ) := by
      rw [Real.rpow_neg_one, ← one_div]
      exact mul_le_mul_of_nonneg_right h_step_19339 (by positivity)
    have h2 : sc.T ^ (1 / 1000 : ℝ) * sc.T ^ (-1 : ℝ) = sc.T ^ ((1 / 1000 : ℝ) + -1) :=
      (Real.rpow_add aux_sym_4786 _ _).symm
    have h3 : sc.T ^ ((1 / 1000 : ℝ) + -1) ≤ aux_sym_7357.aux_decl_302 sc 5 := by
      unfold aux_sym_7357.aux_decl_302
      exact Real.rpow_le_rpow_of_exponent_le aux_sym_9572 (by norm_num)
    linarith only [h1, h2, h3]
  have e : M * (1 / sc.T + 1 / sc.G ^ 3) + 6 * (1 / sc.G ^ 2) =
      M * (1 / sc.T) + (M * (0 + 1 / sc.G ^ 3) + 6 * (1 / sc.G ^ 2)) := by ring
  rw [e]
  linarith only [h_step_25455, h_step_6430, h_step_1013]

set_option maxHeartbeats 800000 in
theorem log_le_lem_739 : ∃ c : ℕ, ∀ {w : aux_sym_9833.AuxNs1686} {sc : AuxStruct286} {h η β : ℝ} {r : ℕ} {Φ : Type} [Fintype Φ]
    [DecidableEq Φ] {k₀ : ℤ} {Θ z lo U h_step_38513 US zc : ℝ} {aux_sym_3342 Q q₁ aux_sym_4692 : ℕ} [NeZero aux_sym_3342] [NeZero Q] [NeZero q₁]
    [NeZero aux_sym_4692] {R₀ : ℕ},
    aux_sym_25 h η β r k₀ → AuxNs1240 c Θ w sc h η β r Φ k₀ z lo U h_step_38513 US zc 0 0 0 0 0 →
    Real.log aux_sym_3342 ≤ US → Real.log q₁ ≤ US → aux_sym_9400 h * aux_sym_3513 β r * sc.G ^ 2 + 2 ≤ R₀ →
    ∀ J : ∀ x : aux_sym_4585 Φ β r, w.AuxNs3805 sc aux_sym_3342 ((auxDef_11121 (β := β) h η k₀ x).aux_sym_3831 h η),
    ∀ ζ : ∀ x : aux_sym_4585 Φ β r, ZmodDistLogStruct2 w sc q₁ ((auxDef_11121 (β := β) h η k₀ x).aux_sym_3831 h η), (∀ x, aux_sym_7357.ZmodNnrealStruct (ζ x)) →
    ∀ i : Fin 3,
      AuxNs5581 (aux_sym_9018 (β := β) (some (auxDef_8627 i)) Q (AuxStruct302.aux_decl_151 fun x => (J x).toAuxStruct96.toAuxStruct302))
              (R₀ / (Real.toNNReal (aux_sym_9400 h * aux_sym_3513 β r) : ℝ)) (4 * aux_sym_7357.aux_decl_302 sc 5) ∧
        AuxNs5581 (aux_sym_9018 (β := β) (some (auxDef_8627 i)) aux_sym_4692 (AuxStruct302.aux_decl_151 fun x => (ζ x).toAuxStruct302))
          (R₀ / (Real.toNNReal (aux_sym_9400 h * aux_sym_3513 β r) : ℝ)) (4 * aux_sym_7357.aux_decl_302 sc 5) := by
  refine ⟨4000, ?_⟩
  intro w sc h η β r Φ _ _ k₀ Θ z lo U h_step_38513 US zc aux_sym_3342 Q q₁ aux_sym_4692 _ _ _ _ R₀ hN hR h_step_22731 hl₁ hR₁ J ζ hζ
  have hE := hR.env
  have h_step_22640 : 0 < aux_sym_3513 β r := by
    have := hN.fld_2639
    unfold aux_sym_3513
    omega
  set t : ℝ≥0 := Real.toNNReal (aux_sym_9400 h * aux_sym_3513 β r) with h_step_26333
  obtain ⟨h_step_5649, h_step_29533, h_step_6216, aux_sym_7114⟩ := aux_le_lem_6696 hE.aux_sym_4140.1 hE.aux_sym_10381 hE.fld_2759
  obtain ⟨hu0, h_step_6040, h_step_3958, h_step_22072⟩ := aux_le_lem_702 hE.aux_sym_4140.1
  set u : ℝ := sc.T ^ (1 / 1000 : ℝ) with hu
  have aux_sym_9572 : (1 : ℝ) ≤ sc.T := le_trans (by norm_num) h_step_5649
  have aux_sym_4786 : (0 : ℝ) < sc.T := lt_of_lt_of_le one_pos aux_sym_9572
  have h_step_41943 := sc.aux_sym_10381
  have aux_sym_4939 : (1 : ℝ) ≤ sc.G := aux_sym_9572.trans h_step_41943
  have h_step_41509 : (0 : ℝ) < sc.G := lt_of_lt_of_le one_pos aux_sym_4939
  have h_step_29897 : sc.T ≤ sc.G ^ 2 := h_step_41943.trans (le_self_pow₀ aux_sym_4939 (by norm_num))
  set M : ℝ := (Fintype.card (aux_sym_4585 Φ β r) : ℝ) with h_step_20107
  have h_step_19339 : M ≤ u := hE.aux_sym_2731
  have h_step_26114 : M ≤ sc.T := h_step_19339.trans h_step_3958
  have h_step_47355 : (0 : ℝ) ≤ M := Nat.cast_nonneg _
  have h_step_29463 : Real.log aux_sym_3342 ≤ u := h_step_22731.trans hR.fld_2164
  have h_step_11176 : ∀ {L : ℝ}, L ≤ u → M * L ≤ u * u := fun hL =>
    (mul_le_mul_of_nonneg_left hL h_step_47355).trans (mul_le_mul_of_nonneg_right h_step_19339 hu0)
  have h_step_40948 : u * u ≤ sc.T ^ 2 := by rw [sq]; exact mul_le_mul h_step_3958 h_step_3958 hu0 aux_sym_4786.le
  have aux_sym_8200 : ∀ n : ℕ, Real.log (∏ _α : aux_sym_4585 Φ β r, (n : ℝ)) = M * Real.log n := by
    intro n
    rw [Finset.prod_const, Finset.card_univ, Real.log_pow]
  have hβ := hN.fld_2271
  have hr0 : (0 : ℝ) ≤ r := Nat.cast_nonneg r
  have hr1 : (1 : ℝ) ≤ r := by exact_mod_cast hN.fld_2639
  have h_step_28049 : (r : ℝ) ≤ aux_sym_637 β r := by
    have h1 : 60 * (r : ℝ) / β ≤ aux_sym_637 β r := Nat.le_ceil _
    have h2 : (r : ℝ) ≤ 60 * r / β := by
      rw [le_div_iff₀ hβ]
      have := mul_le_mul_of_nonneg_left hN.fld_1526 hr0
      linarith only [this, hr0]
    linarith only [h1, h2]
  have h_step_42797 : (20 : ℝ) ≤ Θ := by
    have h1 := hR.fld_472
    have h2 : (20 : ℝ) ≤ 1 / β := by rw [le_div_iff₀ hβ]; linarith only [hN.fld_1526]
    linarith only [h1, h2]
  have aux_sym_7601 : Θ ^ 2 ≤ sc.T := le_trans (pow_le_pow_right₀ (by linarith only [h_step_42797]) (by norm_num)) hE.fld_1300
  have h_step_49983 : (aux_sym_3513 β r : ℝ) = aux_sym_637 β r + 2 * r := by simp [aux_sym_3513]
  have h_step_17569 : (aux_sym_637 β r : ℝ) + 2 * r ≤ sc.T := by
    have h_step_4301 : (aux_sym_637 β r : ℝ) ≤ Θ := hR.fld_2346
    have h3 := mul_le_mul_of_nonneg_right h_step_42797 (by linarith only [h_step_42797] : (0 : ℝ) ≤ Θ)
    have e : Θ * Θ = Θ ^ 2 := by ring
    linarith only [h_step_4301, h3, e, aux_sym_7601, h_step_28049, h_step_42797]
  have h_step_36804 : (1 : ℝ) ≤ aux_sym_3513 β r := by rw [h_step_49983]; linarith only [h_step_28049, hr1]
  have h_step_6880 : (aux_sym_3513 β r : ℝ) ≤ sc.T := by rw [h_step_49983]; exact h_step_17569
  have h_step_46942 : 0 < aux_sym_9400 h * aux_sym_3513 β r := by
    unfold aux_sym_9400; have := hN.h_pos; positivity
  have ht : 0 < t := by rw [h_step_26333]; exact Real.toNNReal_pos.mpr h_step_46942
  have h_step_41314 : (t : ℝ) = aux_sym_9400 h * aux_sym_3513 β r := Real.coe_toNNReal _ h_step_46942.le
  have h_step_23382 : sc.T ≤ (t : ℝ) := by
    rw [h_step_41314]
    refine h_step_6216.trans ?_
    unfold aux_sym_9400
    have := hN.h_pos
    nlinarith only [h_step_36804, this]
  have h_step_1013 : 1 / sc.T ≤ aux_sym_7357.aux_decl_302 sc 5 := by
    unfold aux_sym_7357.aux_decl_302
    rw [one_div, ← Real.rpow_neg_one]
    exact Real.rpow_le_rpow_of_exponent_le aux_sym_9572 (by norm_num)
  have h_step_17170 : sc.G ^ 2 ≤ R₀ / (t : ℝ) := by
    rw [le_div_iff₀ (by rw [h_step_41314]; exact h_step_46942), h_step_41314]
    have e : sc.G ^ 2 * (aux_sym_9400 h * aux_sym_3513 β r) = aux_sym_9400 h * aux_sym_3513 β r * sc.G ^ 2 := by ring
    linarith only [e, hR₁]
  have htT : (1 / t : ℝ) ≤ aux_sym_7357.aux_decl_302 sc 5 := (one_div_le_one_div_of_le aux_sym_4786 h_step_23382).trans h_step_1013
  have h_step_46111 : Real.log sc.G ≤ sc.G := (Real.log_le_sub_one_of_pos h_step_41509).trans (by linarith only)
  have h_step_21364 : sc.T / (1 / sc.G ^ 2) = sc.T * sc.G ^ 2 := by field_simp
  have h_step_22934 : Real.log (sc.T / (1 / sc.G ^ 2)) ≤ 3 * sc.G := by
    rw [h_step_21364]
    have h2 : sc.T * sc.G ^ 2 ≤ sc.G ^ 3 := by
      have := mul_le_mul_of_nonneg_right h_step_41943 (sq_nonneg sc.G)
      have e : sc.G * sc.G ^ 2 = sc.G ^ 3 := by ring
      linarith only [this, e]
    calc Real.log (sc.T * sc.G ^ 2) ≤ Real.log (sc.G ^ 3) := Real.log_le_log (by positivity) h2
      _ = 3 * Real.log sc.G := by rw [Real.log_pow]; norm_num
      _ ≤ 3 * sc.G := by linarith only [h_step_46111]
  have h_step_14704 : 0 ≤ Real.log (sc.T / (1 / sc.G ^ 2)) := by
    apply Real.log_nonneg
    rw [h_step_21364]
    exact one_le_mul_of_one_le_of_one_le aux_sym_9572 (one_le_pow₀ aux_sym_4939)
  obtain ⟨h_step_9485, h_step_30758, h_step_53794, h_step_27003, h_step_30985⟩ := aux_le_lem_8993 (T := sc.T) (G := sc.G) (M := M) (ρ := (aux_sym_3513 β r : ℝ))
    (L := Real.log (sc.T / (1 / sc.G ^ 2))) h_step_5649 aux_sym_7114 h_step_41943 h_step_47355 h_step_26114 h_step_36804 h_step_6880 h_step_14704 h_step_22934
  set K : ℝ := 10 ^ 4 * (M * (sc.G + 1) + 1) * Real.log (sc.G ^ 3) with hK
  obtain ⟨hK0, h_step_19266, h_step_15992⟩ := log_le_lem_154 (T := sc.T) (G := sc.G) (M := M) (ρ := (aux_sym_3513 β r : ℝ))
    h_step_5649 aux_sym_7114 h_step_41943 h_step_47355 h_step_26114 h_step_36804 h_step_6880 hK
  have aux_sym_5187 : sc.e ≤ (sc.T ^ 2)⁻¹ :=
    hE.aux_sym_2272.trans (inv_anti₀ (by positivity) (pow_le_pow_right₀ aux_sym_9572 (by norm_num)))
  obtain ⟨h_step_6430, h_step_5150⟩ := aux_le_lem_9022 (M := M) h_step_5649 aux_sym_7114 h_step_41943 h_step_26114 sc.aux_sym_1729.le aux_sym_5187
  have hr : AuxNs207.AuxStruct74 (sc.G ^ 20) (sc.G ^ 2) (1 / sc.G ^ 2) := by
    refine ⟨?_, ?_, ?_, ?_, le_rfl, ?_, ⟨sc.ω, ?_⟩⟩
    · linarith only [le_self_pow₀ aux_sym_4939 (show 20 ≠ 0 by norm_num), h_step_5649, h_step_41943]
    · linarith only [le_self_pow₀ aux_sym_4939 (show 2 ≠ 0 by norm_num), h_step_5649, h_step_41943]
    · exact pow_le_pow_right₀ aux_sym_4939 (by norm_num)
    · rw [← pow_mul]; exact pow_le_pow_right₀ aux_sym_4939 (by norm_num)
    · rw [div_le_one (by positivity)]; exact one_le_pow₀ aux_sym_4939
    · rw [← pow_mul]; exact le_trans (pow_le_pow_right₀ aux_sym_4939 (by norm_num)) hE.fld_2092
  have hpi := card_of_log_nnreal_lem_9 (w := w) (sc := sc) J (S := sc.G ^ 3) (K := K)
    (by linarith only [le_self_pow₀ aux_sym_4939 (show 3 ≠ 0 by norm_num), h_step_5649, h_step_41943])
    (by rw [← pow_mul]; exact le_trans (pow_le_pow_right₀ aux_sym_4939 (by norm_num)) hE.fld_2092) hK0 h_step_30758 h_step_19266 le_rfl
  have h_step_11527 := card_of_log_nnreal_lem_6 (w := w) (sc := sc) ζ hζ (S := sc.G ^ 3) (K := K)
    (by linarith only [le_self_pow₀ aux_sym_4939 (show 3 ≠ 0 by norm_num), h_step_5649, h_step_41943])
    (by rw [← pow_mul]; exact le_trans (pow_le_pow_right₀ aux_sym_4939 (by norm_num)) hE.fld_2092) hK0 h_step_30758 h_step_19266 le_rfl
  have h_step_18935 : 0 ≤ aux_sym_7357.aux_decl_302 sc 5 := Real.rpow_nonneg aux_sym_4786.le _
  have h_step_45223 := aux_le_lem_6413 h_step_5649 aux_sym_7114 h_step_41943 h_step_19339 h_step_26114
  intro i
  refine ⟨?_, ?_⟩
  · have hH : Real.log (∏ _α : aux_sym_4585 Φ β r, (aux_sym_3342 : ℝ)) ≤ sc.T ^ 2 := by
      rw [aux_sym_8200]; exact (h_step_11176 h_step_29463).trans h_step_40948
    have hl := aux_sym_10207.AuxNs200.MeasureLogNs3.log_of_prod_lem hr (some (auxDef_8627 i)) Q (Y := AuxStruct302.aux_decl_151 fun x => (J x).toAuxStruct96.toAuxStruct302)
      (σ := sc.T) hN.fld_2639 aux_sym_9572 h_step_29897 hH (h_step_6880.trans h_step_29897) h_step_9485 h_step_53794 h_step_15992 hpi
    exact aux_lem_2542 (aux_sym_10207.aux_sym_5838.aux_lem_11380 hl) (fun _ => rfl) (h_step_27003.trans h_step_17170)
      (by linarith only [h_step_6430, h_step_1013, h_step_18935])
  · have hH : Real.log (∏ _α : aux_sym_4585 Φ β r, (q₁ : ℝ)) ≤ sc.T ^ 2 := by
      rw [aux_sym_8200]; exact (h_step_11176 (hl₁.trans hR.fld_2164)).trans h_step_40948
    have hl := aux_sym_10207.AuxNs200.MeasureLogNs3.log_of_prod_lem hr (some (auxDef_8627 i)) aux_sym_4692 (Y := AuxStruct302.aux_decl_151 fun x => (ζ x).toAuxStruct302)
      (σ := sc.T) hN.fld_2639 aux_sym_9572 h_step_29897 hH (h_step_6880.trans h_step_29897) h_step_9485 h_step_53794 h_step_15992 h_step_11527
    exact aux_lem_2542 (aux_sym_10207.aux_sym_5838.aux_lem_11380 hl) (fun _ => rfl) (h_step_27003.trans h_step_17170) h_step_45223

end aux_sym_10207.MeasureLogNs7
