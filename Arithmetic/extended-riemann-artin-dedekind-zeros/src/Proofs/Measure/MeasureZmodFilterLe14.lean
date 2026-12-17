module

public import Proofs.Measure.MeasureFilterNnreal9
public import Proofs.Measure.MeasureFilterDistEq11
public import Proofs.Measure.MeasureZmodNnrealLe13
public import Proofs.Measure.MeasureFinsetCard2

@[expose] public section

open MeasureTheory
open scoped NNReal BigOperators

noncomputable section

namespace aux_sym_10207.Filter.AuxNs5754

open aux_sym_9833 aux_sym_4249 aux_sym_4249.aux_sym_1256 aux_sym_10020 aux_sym_10207.AuxNs829 aux_sym_10207.AuxNs5264


section Bounds

variable {w : aux_sym_9833.AuxNs1686}

private lemma aux_le_lem_9132 {Γ : Type} [Fintype Γ] (y : AuxStruct302 w Γ) {B : ℝ} (hB : 0 ≤ B)
    (h : ∀ X : aux_sym_1797 → Γ, AuxNs2909 X → aux_sym_2804 (y.Y X) ≤ B) : AuxNs207.aux_sym_1607 y ≤ B := by
  by_cases hX : ∃ X : aux_sym_1797 → Γ, AuxNs2909 X
  · obtain ⟨X, h_step_45997⟩ := hX
    rw [AuxNs207.aux_eq_lem_14495 y X h_step_45997]
    exact h X h_step_45997
  · simp [AuxNs207.aux_sym_1607, hX, hB]

private lemma le_of_zmod_nnreal_lem_32 {sc : AuxStruct286} {q : ℕ} [NeZero q] {a : ℕ → ℝ → ℝ≥0} (hT : aux_sym_7357.auxDef_12108 sc)
    (J : w.AuxNs3805 sc q a) {X : aux_sym_1797 → ZMod q} (hX : AuxNs2909 X) : aux_sym_2804 (J.Y X) ≤ 2 * sc.T ^ (1 / 2000 : ℝ) := by
  have h := aux_sym_7357.AuxNs2771.le_of_zmod_lem_71 hT J hX
  have aux_sym_4786 : 0 ≤ sc.T := le_trans (by positivity) hT.1
  have hs : (sc.T ^ (1 / 2000 : ℝ)) ^ 2 = sc.T ^ (1 / 1000 : ℝ) := by
    rw [← Real.rpow_natCast, ← Real.rpow_mul aux_sym_4786]
    norm_num
  have h0 : 0 ≤ sc.T ^ (1 / 2000 : ℝ) := Real.rpow_nonneg aux_sym_4786 _
  nlinarith [aux_sym_6881 (J.Y X)]

private lemma card_le_of_nnreal_lem_20 {σ : Type} [Fintype σ] [DecidableEq σ] {Γ : σ → Type} [∀ α, Fintype (Γ α)]
    {B M : ℝ} (F : ∀ α, AuxStruct302 w (Γ α)) (c : σ → ℝ≥0) (hc : ∀ α, (c α : ℝ) ≤ M)
    (hF : ∀ α (Z : aux_sym_1797 → Γ α), AuxNs2909 Z → aux_sym_2804 ((F α).Y Z) ≤ B) (X : aux_sym_1797 → ∀ α, Γ α) (hX : AuxNs2909 X) :
    aux_sym_2804 ((AuxStruct302.aux_decl_151 fun α => AuxStruct302.smul (c α) (F α)).Y X) ≤ Fintype.card σ * (M * B) := by
  show aux_sym_2804 (aux_sym_4518 Finset.univ fun α => (c α) • (F α).Y fun o => X o α) ≤ _
  refine (sum_le_lem_402 _ _).trans ?_
  have h_step_6166 := ((aux_iff_lem_1763 (E := fun α o => X o α)).mp hX).1
  calc ∑ α, aux_sym_2804 (c α • (F α).Y fun o => X o α) ≤ ∑ _α : σ, M * B := by
        refine Finset.sum_le_sum fun α _ => ?_
        rw [aux_eq_lem_14871]
        exact mul_le_mul (hc α) (hF α _ (h_step_6166 α)) (aux_sym_6881 _) (le_trans (NNReal.coe_nonneg _) (hc α))
    _ = Fintype.card σ * (M * B) := by simp

private lemma aux_le_lem_1310 (m i : ℕ) : (((m : ℝ≥0) - (i : ℝ≥0) : ℝ≥0) : ℝ) ≤ m := by
  have h : (m : ℝ≥0) - (i : ℝ≥0) ≤ m := tsub_le_self
  exact_mod_cast h

private lemma card_le_of_nnreal_lem_4 {sc : AuxStruct286} {κ m : ℕ} {Q : Fin (m + 1) → ℕ} [∀ i, NeZero (Q i)]
    {a : ℕ → ℝ → ℝ≥0} (hT : aux_sym_7357.auxDef_12108 sc) (J : ∀ i, w.AuxNs3805 sc (Q i) a) (v : AuxNs269)
    (X : aux_sym_1797 → aux_sym_2880 (κ := κ) Q) (hX : AuxNs2909 X) :
    aux_sym_2804 ((nnrealDef_22 (κ := κ) J v).Y X) ≤ (Fintype.card (AuxStruct196 κ m) : ℝ) * (m * (2 * sc.T ^ (1 / 2000 : ℝ))) := by
  cases v with
  | some b =>
    exact card_le_of_nnreal_lem_20 (fun α : AuxStruct196 κ m => (J α.2).toAuxStruct96.toAuxStruct302) (fun α => (m : ℝ≥0) - (α.2 : ℕ))
      (fun α => aux_le_lem_1310 m α.2) (fun α Z aux_sym_5944 => le_of_zmod_nnreal_lem_32 hT (J α.2) aux_sym_5944) (fun o => aux_decl_229 b (X o))
      (AuxNs207.aux_lem_24513 (aux_lem_11283 (aux_bijective_lem_53 b)) X hX)
  | none =>
    exact card_le_of_nnreal_lem_20 (fun α : AuxStruct196 κ m => (J (Fin.rev α.2)).toAuxStruct96.toAuxStruct302)
      (fun α => (m : ℝ≥0) - (α.2 : ℕ)) (fun α => aux_le_lem_1310 m α.2)
      (fun α Z aux_sym_5944 => le_of_zmod_nnreal_lem_32 hT (J (Fin.rev α.2)) aux_sym_5944) (fun o => zmodDef_267 (X o))
      (AuxNs207.aux_lem_24513 (aux_lem_11283 aux_bijective_lem_32) X hX)

private lemma le_of_log_nnreal_lem_5 {sc : AuxStruct286} {g : aux_sym_6503} {ε Θ : ℝ} {r κ m N : ℕ} [NeZero N] {ϖ : ℝ≥0}
    {i₀ kl aux_sym_2565 C c : ℕ} (hS : AuxNs6858 C c sc g ε Θ r κ m N ϖ i₀ kl aux_sym_2565) (h_step_3055 : (40 : ℝ) ≤ ϖ)
    (𝓔 : Finset (AuxStruct196 κ m → ℤ)) (hinj : Function.Injective (finsetDef_400 𝓔 N)) {aux_sym_2776 : ℝ}
    (h_step_15686 : ∀ x α, |(finsetDef_400 𝓔 N x α : ℝ)| ≤ aux_sym_2776) (aux_sym_5417 : Real.log aux_sym_2776 ≤ Θ ^ 2) (R : ℕ)
    (X : aux_sym_1797 → aux_sym_8954 𝓔 N) (h_step_45997 : AuxNs2909 X) : aux_sym_2804 ((aux_sym_2578 (w := w) 𝓔 N ϖ R).Y X) ≤ Θ ^ 4 := by
  have hΘ := hS.aux_sym_1209
  have h_step_2318 : 0 < ϖ := by exact_mod_cast (show (0 : ℝ) < ϖ by linarith)
  have h_step_9480 : 1 ≤ κ := by
    rw [hS.fld_690]
    exact Nat.one_le_iff_ne_zero.mpr (by
      have := hS.ε_pos
      exact (Nat.ceil_pos.mpr (by positivity)).ne')
  have h_step_12408 : 0 ≤ aux_sym_2776 :=
    le_trans (abs_nonneg _) (h_step_15686 (X (Classical.arbitrary aux_sym_1797)) (⟨0, h_step_9480⟩, 0))
  have hm : (m : ℝ) ≤ Θ := le_trans (by exact_mod_cast hS.fld_1062) hS.r_le
  have hκ : (κ : ℝ) ≤ Θ := hS.fld_2473
  have h_step_11388 : Real.log (2 * aux_sym_2776 + 1) ≤ 2 * Θ ^ 2 := by
    rcases le_or_gt aux_sym_2776 1 with h1 | h1
    · have : Real.log (2 * aux_sym_2776 + 1) ≤ Real.log 3 := Real.log_le_log (by linarith) (by linarith)
      have h3 : Real.log 3 ≤ 2 := by
        have := Real.log_le_sub_one_of_pos (show (0 : ℝ) < 3 by norm_num)
        linarith
      nlinarith
    · have h3 : Real.log (2 * aux_sym_2776 + 1) ≤ Real.log 3 + Real.log aux_sym_2776 := by
        rw [← Real.log_mul (by norm_num) (by linarith)]
        exact Real.log_le_log (by linarith) (by linarith)
      have h4 : Real.log 3 ≤ 2 := by
        have := Real.log_le_sub_one_of_pos (show (0 : ℝ) < 3 by norm_num)
        linarith
      nlinarith
  have h_step_43623 : (0 : ℝ) < Fintype.card (aux_sym_8954 𝓔 N) := by
    have : Nonempty (aux_sym_8954 𝓔 N) := ⟨X (Classical.arbitrary aux_sym_1797)⟩
    exact_mod_cast Fintype.card_pos
  have hL : Real.log (Fintype.card (aux_sym_8954 𝓔 N)) ≤ 4 * Θ ^ 4 := by
    have hc := card_le_of_finset_lem_6 𝓔 hinj h_step_15686 h_step_12408
    have h1 : Real.log (Fintype.card (aux_sym_8954 𝓔 N)) ≤ (κ * (m + 1) : ℕ) * Real.log (2 * aux_sym_2776 + 1) := by
      rw [← Real.log_pow]
      exact Real.log_le_log h_step_43623 hc
    have h2 : ((κ * (m + 1) : ℕ) : ℝ) ≤ 2 * Θ ^ 2 := by
      push_cast
      nlinarith
    have h3 : 0 ≤ Real.log (2 * aux_sym_2776 + 1) := Real.log_nonneg (by linarith)
    calc Real.log (Fintype.card (aux_sym_8954 𝓔 N)) ≤ (κ * (m + 1) : ℕ) * Real.log (2 * aux_sym_2776 + 1) := h1
      _ ≤ (2 * Θ ^ 2) * (2 * Θ ^ 2) := mul_le_mul h2 h_step_11388 h3 (by positivity)
      _ = 4 * Θ ^ 4 := by ring
  have hsq : √(Real.log (Fintype.card (aux_sym_8954 𝓔 N))) ≤ 2 * Θ ^ 2 := by
    rw [Real.sqrt_le_left (by positivity)]
    nlinarith
  have hF : ∀ v (Y : aux_sym_1797 → aux_sym_8954 𝓔 N), AuxNs2909 Y → aux_sym_2804 ((auxDef_66 (w := w) m v (finsetDef_400 𝓔 N)).Y Y) ≤ 2 * Θ ^ 3 := by
    intro v Y hY
    refine (log_card_le_lem_88 v (finsetDef_400 𝓔 N) Y hY).trans ?_
    calc (m : ℝ) * √(Real.log (Fintype.card (aux_sym_8954 𝓔 N))) ≤ Θ * (2 * Θ ^ 2) :=
          mul_le_mul hm hsq (Real.sqrt_nonneg _) (by linarith)
      _ = 2 * Θ ^ 3 := by ring
  have hH := le_of_nnreal_lem_141 h_step_2318 R (fun v => auxDef_66 (w := w) m v (finsetDef_400 𝓔 N)) hF X h_step_45997
  have h_step_26491 : aux_sym_2804 ((aux_sym_2578 (w := w) 𝓔 N ϖ R).Y X) ≤ aux_sym_2804 ((aux_sym_10576 (w := w) 𝓔 N ϖ R).Y X) :=
    le_of_nnreal_lem_192 _ h_step_45997.1 ((aux_sym_10576 (w := w) 𝓔 N ϖ R).fix X h_step_45997)
  have hb : aux_sym_2804 ((aux_sym_2578 (w := w) 𝓔 N ϖ R).Y X) ≤ Θ ^ 4 := by
    have h_step_43846 : (2 : ℝ) / ϖ + 22 / ϖ ≤ 1 := by
      rw [show (2 : ℝ) / ϖ + 22 / ϖ = 24 / ϖ by ring, div_le_one (by linarith)]
      linarith
    have : aux_sym_2804 ((aux_sym_10576 (w := w) 𝓔 N ϖ R).Y X) ≤ 3 * ((4 * (2 * Θ ^ 3) + 2 / ϖ) + 22 / ϖ) := hH
    have h_step_7507 : 1 ≤ Θ ^ 3 := one_le_pow₀ (by linarith)
    have h4 : Θ ^ 4 = Θ * Θ ^ 3 := by ring
    have h5 : 100 * Θ ^ 3 ≤ Θ * Θ ^ 3 := mul_le_mul_of_nonneg_right hΘ (by linarith)
    linarith
  exact hb

private lemma aux_le_lem_3872 {sc : AuxStruct286} {Θ a b : ℝ} (hT : (10 : ℝ) ^ 5000 ≤ sc.T) (hΘ : 100 ≤ Θ)
    (aux_sym_5406 : Θ ^ 2916 ≤ sc.T) (ha : a ≤ 48 * Θ ^ 3 * sc.T ^ (1 / 2000 : ℝ) + 2) (hb : b ≤ Θ ^ 4) :
    aux_sym_7357.aux_decl_302 sc 5 * (1 + a + b) ≤ 1 := by
  have h_step_41466 : 0 < sc.T := lt_of_lt_of_le (by positivity) hT
  have aux_sym_9572 : 1 ≤ sc.T := le_trans (one_le_pow₀ (by norm_num)) hT
  have h_step_23845 : 0 ≤ Θ := by linarith
  have aux_sym_7601 : Θ ≤ sc.T ^ (1 / 2916 : ℝ) := by
    have h1 : (Θ ^ 2916 : ℝ) ^ (1 / 2916 : ℝ) ≤ sc.T ^ (1 / 2916 : ℝ) :=
      Real.rpow_le_rpow (by positivity) aux_sym_5406 (by norm_num)
    have h2 : (Θ ^ 2916 : ℝ) ^ (1 / 2916 : ℝ) = Θ := by
      rw [← Real.rpow_natCast, ← Real.rpow_mul h_step_23845]
      norm_num
    linarith
  have h_step_38512 : ∀ k : ℕ, Θ ^ k ≤ sc.T ^ ((k : ℝ) / 2916) := by
    intro k
    have h1 : Θ ^ k ≤ (sc.T ^ (1 / 2916 : ℝ)) ^ k := pow_le_pow_left₀ h_step_23845 aux_sym_7601 k
    have h2 : (sc.T ^ (1 / 2916 : ℝ)) ^ k = sc.T ^ ((k : ℝ) / 2916) := by
      rw [← Real.rpow_natCast, ← Real.rpow_mul h_step_41466.le]
      congr 1
      ring
    linarith
  set x := sc.T ^ (1 / 486 : ℝ) with hx
  have h3 : Θ ^ 3 * sc.T ^ (1 / 2000 : ℝ) ≤ x := by
    have h1 := h_step_38512 3
    have h2 : sc.T ^ (((3 : ℕ) : ℝ) / 2916) * sc.T ^ (1 / 2000 : ℝ) ≤ x := by
      rw [← Real.rpow_add h_step_41466]
      exact Real.rpow_le_rpow_of_exponent_le aux_sym_9572 (by norm_num)
    exact le_trans (mul_le_mul_of_nonneg_right h1 (by positivity)) h2
  have h4 : Θ ^ 4 ≤ x :=
    le_trans (h_step_38512 4) (Real.rpow_le_rpow_of_exponent_le aux_sym_9572 (by norm_num))
  have h_step_47032 : (52 : ℝ) ≤ x := by
    have h1 : ((10 : ℝ) ^ 5000) ^ (1 / 486 : ℝ) ≤ x := Real.rpow_le_rpow (by positivity) hT (by norm_num)
    have h2 : ((10 : ℝ) ^ 5000) ^ (1 / 486 : ℝ) = (10 : ℝ) ^ (((5000 : ℕ) : ℝ) * (1 / 486 : ℝ)) := by
      rw [← Real.rpow_natCast, ← Real.rpow_mul (by norm_num)]
    have h3 : (10 : ℝ) ^ ((2 : ℕ) : ℝ) ≤ (10 : ℝ) ^ (((5000 : ℕ) : ℝ) * (1 / 486 : ℝ)) :=
      Real.rpow_le_rpow_of_exponent_le (by norm_num) (by norm_num)
    rw [Real.rpow_natCast] at h3
    linarith
  have hxx : x * x = sc.T ^ ((1 / 3 : ℝ) ^ 5) := by
    rw [hx, ← Real.rpow_add h_step_41466]
    norm_num
  have h_step_1806 : aux_sym_7357.aux_decl_302 sc 5 = (x * x)⁻¹ := by
    rw [hxx]
    unfold aux_sym_7357.aux_decl_302
    rw [Real.rpow_neg h_step_41466.le]
  have hx0 : 0 < x := by linarith
  have hsum : 1 + a + b ≤ x * x := by nlinarith
  rw [h_step_1806, inv_mul_le_iff₀ (by positivity)]
  linarith

end Bounds

theorem log_nnreal_le_lem_12 (hH : expNnrealDef_4) : ∃ C c : ℕ, ∀ (w : aux_sym_9833.AuxNs1686) (sc : AuxStruct286) (g : aux_sym_6503), aux_sym_6649 c sc g →
    ∀ (ε Θ : ℝ) (r κ m N : ℕ) [NeZero N] (ϖ : ℝ≥0) (i₀ kl aux_sym_2565 : ℕ),
      AuxNs6858 C c sc g ε Θ r κ m N ϖ i₀ kl aux_sym_2565 →
    ∀ 𝓔 : Finset (AuxStruct196 κ m → ℤ), Function.Injective (finsetDef_400 𝓔 N) →
    ∀ aux_sym_2776 : ℝ, (∀ x α, |(finsetDef_400 𝓔 N x α : ℝ)| ≤ aux_sym_2776) → Real.log aux_sym_2776 ≤ Θ ^ 2 →
    ∀ (Q' : Fin (m + 1) → ℕ) [∀ i, NeZero (Q' i)], (∀ i, aux_sym_2776 * (g.β * sc.T) ^ c ≤ Q' i) →
      (∀ i, sc.T ^ (1 / 2000 : ℝ) ≤ Real.log (Q' i)) → (∀ i, Real.log (Q' i) ≤ sc.T ^ (1 / 1000 : ℝ) / 2) →
      AuxNs3837 ((g.β * sc.T) ^ c) Q' →
    ∀ aux_sym_10635 : ∀ i, w.AuxNs3805 sc (Q' i) (Cone.auxDef_5939 m ((auxDef_568 g i₀ kl aux_sym_2565).indicator 1)),
    ∀ R : ℕ, (ϖ : ℝ) * Θ ^ C ≤ R → (R : ℝ) ≤ ϖ * sc.T →
    ∀ R' : ℕ, (ϖ : ℝ) * sc.G ^ 2 ≤ R' → (R' : ℝ) ≤ sc.G ^ 4 →
    aux_sym_7357.aux_decl_302 sc 5 * (1 + AuxNs207.aux_sym_1607 (nnrealDef_97 (κ := κ) aux_sym_10635 ϖ R') + AuxNs207.aux_sym_1607 (aux_sym_2578 (w := w) 𝓔 N ϖ R)) ≤ 1 := by
  refine ⟨0, 2916, ?_⟩
  intro w sc g hE ε Θ r κ m N _ ϖ i₀ kl aux_sym_2565 hS 𝓔 hinj aux_sym_2776 h_step_15686 aux_sym_5417 Q' _ _ _ _ _ aux_sym_10635 R _ _ R' _ _
  have hT := hE.aux_sym_4140
  have hΘ := hS.aux_sym_1209
  have hβ : (100 : ℝ) ≤ g.β := by
    have hw := hE.aux_sym_7415.2.2.2.1
    have := sc.aux_sym_5686
    have : sc.T ≤ sc.T ^ 2916 := le_self_pow₀ (by linarith) (by norm_num)
    linarith
  have h_step_3055 : (40 : ℝ) ≤ ϖ := by
    rw [hS.exp_fld_16]
    have : 1 ≤ Real.exp (i₀ * g.η) := Real.one_le_exp (by have := g.fld_2681; positivity)
    nlinarith
  have h_step_2318 : 0 < ϖ := by exact_mod_cast (show (0 : ℝ) < ϖ by linarith)
  have hm : (m : ℝ) ≤ Θ := le_trans (by exact_mod_cast hS.fld_1062) hS.r_le
  have hκ : (κ : ℝ) ≤ Θ := hS.fld_2473
  have hs0 : 0 ≤ sc.T ^ (1 / 2000 : ℝ) := Real.rpow_nonneg (le_trans (by positivity) hT.1) _
  have hF : ∀ v (Y : aux_sym_1797 → aux_sym_2880 (κ := κ) Q'), AuxNs2909 Y →
      aux_sym_2804 ((nnrealDef_22 (κ := κ) aux_sym_10635 v).Y Y) ≤ 4 * Θ ^ 3 * sc.T ^ (1 / 2000 : ℝ) := by
    intro v Y hY
    refine (card_le_of_nnreal_lem_4 hT aux_sym_10635 v Y hY).trans ?_
    have hK : (Fintype.card (AuxStruct196 κ m) : ℝ) ≤ 2 * Θ ^ 2 := by
      simp only [AuxStruct196, Fintype.card_prod, Fintype.card_fin]
      push_cast
      nlinarith
    have hM : (m : ℝ) * (2 * sc.T ^ (1 / 2000 : ℝ)) ≤ Θ * (2 * sc.T ^ (1 / 2000 : ℝ)) :=
      mul_le_mul_of_nonneg_right hm (by positivity)
    calc (Fintype.card (AuxStruct196 κ m) : ℝ) * (m * (2 * sc.T ^ (1 / 2000 : ℝ)))
        ≤ 2 * Θ ^ 2 * (Θ * (2 * sc.T ^ (1 / 2000 : ℝ))) :=
          mul_le_mul hK hM (by positivity) (by positivity)
      _ = 4 * Θ ^ 3 * sc.T ^ (1 / 2000 : ℝ) := by ring
  have hxi : AuxNs207.aux_sym_1607 (nnrealDef_97 (κ := κ) aux_sym_10635 ϖ R') ≤ 48 * Θ ^ 3 * sc.T ^ (1 / 2000 : ℝ) + 2 := by
    refine aux_le_lem_9132 _ (by positivity) fun X hX => ?_
    have h1 := le_of_nnreal_lem_141 h_step_2318 R' (nnrealDef_22 (κ := κ) aux_sym_10635) hF X hX
    have h2 : aux_sym_2804 ((nnrealDef_97 (κ := κ) aux_sym_10635 ϖ R').Y X) ≤ aux_sym_2804 ((nnrealDef_221 ϖ R' (nnrealDef_22 (κ := κ) aux_sym_10635)).Y X) :=
      le_of_nnreal_lem_192 _ hX.1 ((nnrealDef_221 ϖ R' (nnrealDef_22 (κ := κ) aux_sym_10635)).fix X hX)
    have h3 : (72 : ℝ) / ϖ ≤ 2 := by
      rw [div_le_iff₀ (by linarith)]
      linarith
    have h4 : 3 * ((4 * (4 * Θ ^ 3 * sc.T ^ (1 / 2000 : ℝ)) + 2 / ϖ) + 22 / ϖ) =
        48 * Θ ^ 3 * sc.T ^ (1 / 2000 : ℝ) + 72 / ϖ := by ring
    linarith
  have hum : AuxNs207.aux_sym_1607 (aux_sym_2578 (w := w) 𝓔 N ϖ R) ≤ Θ ^ 4 :=
    aux_le_lem_9132 _ (by positivity) fun X hX => le_of_log_nnreal_lem_5 hS h_step_3055 𝓔 hinj h_step_15686 aux_sym_5417 R X hX
  exact aux_le_lem_3872 hT.1 hΘ hS.fld_748 hxi hum

end aux_sym_10207.Filter.AuxNs5754
