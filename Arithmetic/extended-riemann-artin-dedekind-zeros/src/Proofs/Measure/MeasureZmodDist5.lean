module

public import Proofs.Measure.MeasureZmodNnreal19
public import Proofs.Measure.MeasureZmodDistDefs
public import Proofs.Measure.MeasureZmodDist39
public import Proofs.Measure.MeasureDistSqrt2
public import Proofs.Measure.MeasureZmodLog10
public import Proofs.Measure.MeasurableMeasureIntegrable95
public import Proofs.Measure.MeasurePrimeFilterLe12
public import Proofs.Measure.MeasureZmodFinsetIff2
public import Proofs.Measure.MeasureFinsetCard2

@[expose] public section

open MeasureTheory
open scoped NNReal BigOperators

noncomputable section

namespace aux_sym_10207.aux_sym_5838

open aux_sym_9833 aux_sym_4249 aux_sym_4249.aux_sym_1256 aux_sym_10020 aux_sym_10207.AuxNs207

private def nnrealDef_182 {w : aux_sym_9833.AuxNs1686} {sc : AuxStruct286} {a : ℕ → ℝ → ℝ≥0} {r r' : ℕ} [NeZero r] [NeZero r']
    (e : r = r') (ζ : ZmodDistLogStruct2 w sc r a) : ZmodDistLogStruct2 w sc r' a := by
  subst e
  exact ζ

private theorem zmod_eq_of_nnreal_lem {w : aux_sym_9833.AuxNs1686} {sc : AuxStruct286} {a : ℕ → ℝ → ℝ≥0} {r r' : ℕ} [NeZero r]
    [NeZero r'] (e : r = r') (ζ : ZmodDistLogStruct2 w sc r a) (X : aux_sym_1797 → ZMod r') :
    (nnrealDef_182 e ζ).Y X = ζ.Y (fun o => ((X o).val : ZMod r)) := by
  subst e
  change ζ.Y X = _
  congr 1
  funext o
  exact (ZMod.natCast_zmod_val _).symm

private theorem of_nnreal_lem_329 {w : aux_sym_9833.AuxNs1686} {sc : AuxStruct286} {a : ℕ → ℝ → ℝ≥0} {r r' : ℕ} [NeZero r]
    [NeZero r'] (e : r = r') (ζ : ZmodDistLogStruct2 w sc r a) (h : aux_sym_7357.ZmodNnrealStruct ζ) : aux_sym_7357.ZmodNnrealStruct (nnrealDef_182 e ζ) := by
  subst e
  exact h

private theorem aux_lem_11669 {w : aux_sym_9833.AuxNs1686} {Γ Δ : Type} [Fintype Γ] [Fintype Δ] {act act' : Γ → Δ → Γ}
    {ξ : AuxStruct302 w Γ} {y : AuxStruct302 w Δ} {δ : ℝ} (h : Le act ξ y δ)
    (hb : ∀ d, Function.Bijective fun a => act' a d)
    (he : ∀ (A : aux_sym_1797 → Γ) (X : aux_sym_1797 → Δ),
      ξ.Y (fun o => act (A o) (X o)) = ξ.Y (fun o => act' (A o) (X o))) :
    Le act' ξ y δ := by
  refine ⟨hb, fun A X h_step_34477 => ?_⟩
  rw [← he A X]
  exact h.2 A X h_step_34477

private theorem sqrt_le_lem_35 {T : ℝ} (hT : (10 : ℝ) ^ 5000 ≤ T) :
    4 * Real.sqrt (1 / T) + 2 * T ^ (-((1 / 3 : ℝ) ^ 1)) ≤ T ^ (-((1 / 3 : ℝ) ^ 5)) := by
  have aux_sym_4786 : 0 < T := lt_of_lt_of_le (by positivity) hT
  have h_step_42554 : (1 : ℝ) ≤ 10 ^ 5000 := one_le_pow₀ (by norm_num)
  have aux_sym_9572 : (1 : ℝ) ≤ T := le_trans h_step_42554 hT
  have hs : Real.sqrt (1 / T) = T ^ (-(1 / 2 : ℝ)) := by
    rw [Real.sqrt_eq_rpow, one_div, Real.inv_rpow aux_sym_4786.le, Real.rpow_neg aux_sym_4786.le]
  have h1 : T ^ (-(1 / 2 : ℝ)) ≤ T ^ (-((1 / 3 : ℝ) ^ 1)) :=
    Real.rpow_le_rpow_of_exponent_le aux_sym_9572 (by norm_num)
  have h2 : 6 * T ^ (-((1 / 3 : ℝ) ^ 1)) ≤ T ^ (-((1 / 3 : ℝ) ^ 5)) := by
    have e : T ^ (-((1 / 3 : ℝ) ^ 5)) = T ^ ((1 / 3 : ℝ) - (1 / 3) ^ 5) * T ^ (-((1 / 3 : ℝ) ^ 1)) := by
      rw [← Real.rpow_add aux_sym_4786]
      congr 1
      ring
    rw [e]
    apply mul_le_mul_of_nonneg_right _ (Real.rpow_nonneg aux_sym_4786.le _)
    calc (6 : ℝ) ≤ ((10 : ℝ) ^ 5000) ^ ((1 / 3 : ℝ) - (1 / 3) ^ 5) := by
          rw [← Real.rpow_natCast, ← Real.rpow_mul (by norm_num)]
          calc (6 : ℝ) ≤ 10 ^ (1 : ℝ) := by norm_num
            _ ≤ 10 ^ (((5000 : ℕ) : ℝ) * ((1 / 3 : ℝ) - (1 / 3) ^ 5)) :=
              Real.rpow_le_rpow_of_exponent_le (by norm_num) (by norm_num)
      _ ≤ T ^ ((1 / 3 : ℝ) - (1 / 3) ^ 5) := Real.rpow_le_rpow (by positivity) hT (by norm_num)
  rw [hs]
  linarith [Real.rpow_nonneg aux_sym_4786.le (-(1 / 2 : ℝ))]

private theorem log_le_lem_266 {T U : ℝ} (hT : (10 : ℝ) ^ 5000 ≤ T) {Q q : ℕ} (hQ : 0 < Q) (hq : 0 < q)
    (h_step_7095 : Real.log Q + 10 * Real.log T ≤ U) (h_step_51167 : Real.log q + 30 * Real.log T ≤ U) :
    (Q : ℝ) * T ^ 4 ≤ (Q * ⌈T⌉₊ ^ 4 + q * ⌈T⌉₊ ^ 10 : ℕ) ∧ (q : ℝ) * T ^ 10 ≤ (Q * ⌈T⌉₊ ^ 4 + q * ⌈T⌉₊ ^ 10 : ℕ) ∧
      Real.log (Q * ⌈T⌉₊ ^ 4 + q * ⌈T⌉₊ ^ 10 : ℕ) ≤ U := by
  have h_step_42554 : (1 : ℝ) ≤ 10 ^ 5000 := one_le_pow₀ (by norm_num)
  have aux_sym_9572 : (1 : ℝ) ≤ T := le_trans h_step_42554 hT
  have aux_sym_4786 : 0 < T := lt_of_lt_of_le one_pos aux_sym_9572
  have h_step_49552 : 100 ≤ T := le_trans (by
    calc (100 : ℝ) = 10 ^ 2 := by norm_num
      _ ≤ 10 ^ 5000 := pow_le_pow_right₀ (by norm_num) (by norm_num)) hT
  have hN1 : T ≤ (⌈T⌉₊ : ℝ) := Nat.le_ceil T
  have hN2 : (⌈T⌉₊ : ℝ) ≤ 2 * T := by
    have := Nat.ceil_lt_add_one aux_sym_4786.le
    linarith only [this, aux_sym_9572]
  have h_step_17208 : (0 : ℝ) < Q := by exact_mod_cast hQ
  have aux_sym_2439 : (0 : ℝ) < q := by exact_mod_cast hq
  have hcast : ((Q * ⌈T⌉₊ ^ 4 + q * ⌈T⌉₊ ^ 10 : ℕ) : ℝ) = Q * (⌈T⌉₊ : ℝ) ^ 4 + q * (⌈T⌉₊ : ℝ) ^ 10 := by
    push_cast; ring
  have hA : (Q : ℝ) * T ^ 10 ≤ Real.exp U := by
    rw [← Real.log_le_iff_le_exp (by positivity), Real.log_mul h_step_17208.ne' (by positivity), Real.log_pow]
    push_cast; linarith only [h_step_7095]
  have hB : (q : ℝ) * T ^ 30 ≤ Real.exp U := by
    rw [← Real.log_le_iff_le_exp (by positivity), Real.log_mul aux_sym_2439.ne' (by positivity), Real.log_pow]
    push_cast; linarith only [h_step_51167]
  have aux_sym_2364 : (0 : ℝ) ≤ T ^ 4 := by positivity
  have h_step_6081 : (0 : ℝ) ≤ T ^ 10 := by positivity
  have aux_sym_9796 : T ^ 4 ≤ (⌈T⌉₊ : ℝ) ^ 4 := pow_le_pow_left₀ aux_sym_4786.le hN1 4
  have h_step_16745 : T ^ 10 ≤ (⌈T⌉₊ : ℝ) ^ 10 := pow_le_pow_left₀ aux_sym_4786.le hN1 10
  have h_step_35330 : (⌈T⌉₊ : ℝ) ^ 4 ≤ (2 * T) ^ 4 := pow_le_pow_left₀ (by positivity) hN2 4
  have h_step_41833 : (⌈T⌉₊ : ℝ) ^ 10 ≤ (2 * T) ^ 10 := pow_le_pow_left₀ (by positivity) hN2 10
  refine ⟨?_, ?_, ?_⟩
  · rw [hcast]
    have a1 := mul_le_mul_of_nonneg_left aux_sym_9796 h_step_17208.le
    have a2 : (0 : ℝ) ≤ q * (⌈T⌉₊ : ℝ) ^ 10 := by positivity
    linarith only [a1, a2]
  · rw [hcast]
    have a1 := mul_le_mul_of_nonneg_left h_step_16745 aux_sym_2439.le
    have a2 : (0 : ℝ) ≤ Q * (⌈T⌉₊ : ℝ) ^ 4 := by positivity
    linarith only [a1, a2]
  · rw [Real.log_le_iff_le_exp (by rw [hcast]; positivity), hcast]
    have e1 : (Q : ℝ) * (⌈T⌉₊ : ℝ) ^ 4 ≤ Real.exp U / 2 := by
      have aux_sym_10106 : (2 : ℝ) ^ 5 ≤ T ^ 6 := by
        calc (2 : ℝ) ^ 5 ≤ 100 ^ 6 := by norm_num
          _ ≤ T ^ 6 := pow_le_pow_left₀ (by norm_num) h_step_49552 6
      have : (Q : ℝ) * (⌈T⌉₊ : ℝ) ^ 4 * T ^ 6 ≤ 16 * Real.exp U := by
        calc (Q : ℝ) * (⌈T⌉₊ : ℝ) ^ 4 * T ^ 6 ≤ Q * (2 * T) ^ 4 * T ^ 6 := by gcongr
          _ = 16 * (Q * T ^ 10) := by ring
          _ ≤ 16 * Real.exp U := by linarith only [hA]
      have hx : (0 : ℝ) ≤ Q * (⌈T⌉₊ : ℝ) ^ 4 := by positivity
      nlinarith only [this, aux_sym_10106, hx]
    have e2 : (q : ℝ) * (⌈T⌉₊ : ℝ) ^ 10 ≤ Real.exp U / 2 := by
      have h_step_41701 : (2 : ℝ) ^ 11 ≤ T ^ 20 := by
        calc (2 : ℝ) ^ 11 ≤ 100 ^ 20 := by norm_num
          _ ≤ T ^ 20 := pow_le_pow_left₀ (by norm_num) h_step_49552 20
      have : (q : ℝ) * (⌈T⌉₊ : ℝ) ^ 10 * T ^ 20 ≤ 1024 * Real.exp U := by
        calc (q : ℝ) * (⌈T⌉₊ : ℝ) ^ 10 * T ^ 20 ≤ q * (2 * T) ^ 10 * T ^ 20 := by gcongr
          _ = 1024 * (q * T ^ 30) := by ring
          _ ≤ 1024 * Real.exp U := by linarith only [hB]
      have hx : (0 : ℝ) ≤ q * (⌈T⌉₊ : ℝ) ^ 10 := by positivity
      nlinarith only [this, h_step_41701, hx]
    linarith only [e1, e2]

theorem log_card_le_lem_29 : ∃ c : ℕ, ∀ {w : aux_sym_9833.AuxNs1686} {sc : AuxStruct286} {h η : ℝ} {m : ℕ} {k₀ k₁ : ℤ} {lo U zc z : ℝ}
    {σ : Type} [Fintype σ] [DecidableEq σ] {P : σ → aux_sym_2427} {q : σ → ℕ} [∀ α, NeZero (q α)]
    {D R o ε S S₁ h_step_27043 : ℝ}
    (q₂ : σ → ℕ) [∀ α, NeZero (q₂ α)] [∀ α, NeZero (auxDef_8175 P q q₂ α)],
    aux_sym_7357.auxDef_12108 sc → sc.e ≤ (sc.T ^ c)⁻¹ → AuxNs2680 w sc h η m k₀ k₁ lo (U + 30 * Real.log sc.T) zc →
    (∀ α, (P α).AuxNs149 m k₀ k₁) → (∀ α, zc ≤ Real.log (q α)) → (∀ α, Real.log (q α) ≤ z) → 1 ≤ z →
    (Fintype.card σ : ℝ) * z ≤ sc.T ^ (1 / 1000 : ℝ) → AuxNs207.AuxStruct74 S S₁ h_step_27043 → R ≤ S₁ / 2 →
    (Fintype.card σ : ℝ) * z ≤ S₁ → D ≤ S / 10 ^ 10 → (∀ α, Real.log (q α) + 30 * Real.log sc.T ≤ U) →
    lo + (c + 30) * Real.log sc.T ≤ U → zc ≤ lo → U + 30 * Real.log sc.T ≤ sc.T ^ (1 / 1000 : ℝ) →
    (∀ α, zc ≤ Real.log (q₂ α) ∧ Real.log (q₂ α) ≤ z) → (∀ α, Real.log (q₂ α) + 30 * Real.log sc.T ≤ U) → 1 ≤ Fintype.card σ →
    ∀ s : AuxStruct23 w sc h η P q D R o ε,
      ∃ s' : AuxStruct23 w sc h η P (auxDef_8175 P q q₂) (D + S₁ ^ 6 * Real.log S) (R + h_step_27043) (o + 2 * h_step_27043) (ε + o₁ sc),
        s'.y = auxDef_8418 P q₂ s.y ∧ ∀ δ : ℝ, aux_sym_7357.AuxNs6750 sc (aux_sym_9581 h η P) s.y lo U δ →
          aux_sym_7357.AuxNs6750 sc (aux_sym_9581 h η (P)) s'.y lo (U - 10 * Real.log sc.T) (δ + o₁ sc) := by
  refine ⟨0, ?_⟩
  intro w sc h η m k₀ k₁ lo U zc z σ _ _ P q _ D R o ε S S₁ h_step_27043 q₂ _ _ hT h_step_8583 hsup h_step_1921 h_step_18139 h_step_38489 aux_sym_10234 h_step_12873
    hr hR h_step_24253 hD h_step_51167 h_step_43246 h_step_572 hUT hq₂ h_step_15786 h_step_44072 s
  classical
  have aux_sym_9572 : (1 : ℝ) ≤ sc.T := le_trans (one_le_pow₀ (by norm_num : (1 : ℝ) ≤ 10)) hT.1
  have aux_sym_4786 : 0 < sc.T := lt_of_lt_of_le one_pos aux_sym_9572
  have h_step_8625 : 0 ≤ Real.log sc.T := Real.log_nonneg aux_sym_9572
  set M : ℝ := (Fintype.card σ : ℝ) with h_step_20107
  have aux_sym_7333 : 0 ≤ M := Nat.cast_nonneg _
  have h_step_35520 : 0 ≤ Real.sqrt M := Real.sqrt_nonneg _
  set b : ℝ := Real.sqrt (1 / sc.T) with h_step_48490
  have aux_sym_989 : 0 ≤ b := Real.sqrt_nonneg _
  have hnum := sqrt_le_lem_35 hT.1
  have h_step_2075 : 0 ≤ sc.T ^ (-((1 / 3 : ℝ) ^ 1)) := Real.rpow_nonneg aux_sym_4786.le _
  have hsq : Real.sqrt (∑ _α : σ, b ^ 2) = b * Real.sqrt M := by
    rw [Finset.sum_const, Finset.card_univ, nsmul_eq_mul, Real.sqrt_mul aux_sym_7333, Real.sqrt_sq aux_sym_989, mul_comm]
  have h_step_24644 : ∀ α, AuxNs434 P α → (P α).aux_sym_3831 h η = fun _ _ => 0 := by
    intro α hα
    funext j μ
    simp only [aux_sym_2427.aux_sym_3831]
    split_ifs <;> simp [hα j]
  have h_step_31935 : ∀ α, AuxNs434 P α → integralNnrealFinsetDef sc.n ((P α).aux_sym_3831 h η) ((P α).aux_sym_3831 h η) = 0 := by
    intro α hα
    rw [h_step_24644 α hα]
    simp [integralNnrealFinsetDef]
  have h_step_41736 : ∀ (x : w.A.M.F) (g : ℝ), |aux_sym_2804 x ^ 2 - g| ≤ 1 / sc.T → g = 0 → dist x 0 ≤ b := by
    intro x g hx hg
    subst hg
    rw [sub_zero, abs_of_nonneg (sq_nonneg _)] at hx
    exact (le_abs_self _).trans (Real.abs_le_sqrt hx)
  have he : 100 * sc.e * sc.T ≤ 1 / sc.T := by
    have h_step_41701 : sc.e ≤ (sc.T ^ (20 : ℕ))⁻¹ := by
      have := hT.2.2
      rwa [Real.rpow_neg aux_sym_4786.le, show (20 : ℝ) = ((20 : ℕ) : ℝ) by norm_num, Real.rpow_natCast] at this
    have h_step_49552 : (100 : ℝ) ≤ sc.T := le_trans (by
      calc (100 : ℝ) = 10 ^ 2 := by norm_num
        _ ≤ 10 ^ 5000 := pow_le_pow_right₀ (by norm_num) (by norm_num)) hT.1
    have hp : 100 * sc.T ^ 2 ≤ sc.T ^ 20 := by
      have e : sc.T ^ 20 = sc.T ^ 18 * sc.T ^ 2 := by ring
      rw [e]
      exact mul_le_mul_of_nonneg_right (le_trans h_step_49552 (le_self_pow₀ aux_sym_9572 (by norm_num))) (sq_nonneg _)
    have h_step_18917 : 0 < sc.T ^ 20 := by positivity
    rw [le_div_iff₀ aux_sym_4786]
    calc 100 * sc.e * sc.T * sc.T ≤ 100 * (sc.T ^ 20)⁻¹ * sc.T * sc.T := by gcongr
      _ = 100 * sc.T ^ 2 / sc.T ^ 20 := by rw [div_eq_mul_inv]; ring
      _ ≤ 1 := by rw [div_le_one h_step_18917]; exact hp
  have hcell : ∀ α, AuxNs434 P α → ∃ ζ : ZmodDistLogStruct2 w sc (q₂ α) ((P α).aux_sym_3831 h η), aux_sym_7357.ZmodNnrealStruct ζ := by
    intro α _
    exact (hsup (P α) (h_step_1921 α)).2 (q₂ α) (hq₂ α).1 (by linarith [h_step_15786 α, h_step_8625])
  have h_step_32443 : ∀ α, ¬ AuxNs434 P α → q α = auxDef_8175 P q q₂ α := fun α hα => by simp [auxDef_8175, hα]
  have h_step_9156 : ∀ α, AuxNs434 P α → q₂ α = auxDef_8175 P q q₂ α := fun α hα => by simp [auxDef_8175, hα]
  let ζ' : ∀ α, ZmodDistLogStruct2 w sc (auxDef_8175 P q q₂ α) ((P α).aux_sym_3831 h η) := fun α =>
    if hα : AuxNs434 P α then nnrealDef_182 (h_step_9156 α hα) (hcell α hα).choose else nnrealDef_182 (h_step_32443 α hα) (s.ζ α)
  have h_step_52168 : ∀ α, aux_sym_7357.ZmodNnrealStruct (ζ' α) := by
    intro α
    by_cases hα : AuxNs434 P α
    · simp only [ζ', hα, ↓reduceDIte]
      exact of_nnreal_lem_329 _ _ (hcell α hα).choose_spec
    · simp only [ζ', hα, ↓reduceDIte]
      exact of_nnreal_lem_329 _ _ (s.good α)
  have : Nonempty (Box q) := ⟨fun _ => 0⟩
  have aux_sym_8683 : AuxNs243 (auxDef_8418 P q₂ s.y) (R + h_step_27043) (D + S₁ ^ 6 * Real.log S) (o + 2 * h_step_27043) := by
    have hS₁ := hr.fld_2679
    have hS := hr.fld_1307
    exact log_lem_6 hr (by linarith) (by linarith) (aux_lem_9576 _ s.rat)
  let F : ∀ α, AuxStruct302 w (ZMod (q α)) := fun α => if AuxNs434 P α then aux_sym_256 else (s.ζ α).toAuxStruct302
  let G : ∀ α, AuxStruct302 w (ZMod (auxDef_8175 P q q₂ α)) := fun α => if AuxNs434 P α then aux_sym_256 else (ζ' α).toAuxStruct302
  have h_step_27243 : aux_sym_7087 (AuxStruct302.aux_decl_151 fun α => (s.ζ α).toAuxStruct302) (AuxStruct302.aux_decl_151 F) (b * Real.sqrt M) := by
    rw [← hsq]
    refine aux_sym_7087.aux_decl_151 fun α X hX => ?_
    by_cases hα : AuxNs434 P α
    · simp only [F, hα, ↓reduceIte]
      exact h_step_41736 _ _ ((s.good α).aux_sym_9005 X hX) (h_step_31935 α hα)
    · simp only [F, hα, ↓reduceIte, dist_self]
      exact aux_sym_989
  have h_step_22317 : aux_sym_7087 (AuxStruct302.aux_decl_151 fun α => (ζ' α).toAuxStruct302) (AuxStruct302.aux_decl_151 G) (b * Real.sqrt M) := by
    rw [← hsq]
    refine aux_sym_7087.aux_decl_151 fun α X hX => ?_
    by_cases hα : AuxNs434 P α
    · simp only [G, hα, ↓reduceIte]
      exact h_step_41736 _ _ ((h_step_52168 α).aux_sym_9005 X hX) (h_step_31935 α hα)
    · simp only [G, hα, ↓reduceIte, dist_self]
      exact aux_sym_989
  have h_step_27571 : ∀ X : aux_sym_1797 → Box (auxDef_8175 P q q₂), AuxNs2909 X →
      (auxDef_8418 P q₂ (AuxStruct302.aux_decl_151 F)).Y X = (AuxStruct302.aux_decl_151 G).Y X := by
    intro X hX
    obtain ⟨U', hU', hind⟩ := aux_lem_9289 (Box q) hX.1
    have h_step_36681 : AuxNs2909 (aux_sym_352 X U') := aux_sym_3104.mpr ⟨hX, hU', hind.symm⟩
    have aux_sym_1515 : (aux_sym_254 (zmodDef_146 P) (aux_lem_19730 P) (AuxStruct302.aux_decl_151 F)).Y (aux_sym_352 X U') = (AuxStruct302.aux_decl_151 G).Y X := by
      show AuxStruct302.auxDef_6884 F (fun o => zmodDef_146 P (aux_sym_352 X U' o)) = AuxStruct302.auxDef_6884 G X
      unfold AuxStruct302.auxDef_6884
      congr 1
      funext α
      by_cases hα : AuxNs434 P α
      · simp only [F, G, hα, ↓reduceIte]
        rfl
      · simp only [F, G, hα, ζ', ↓reduceDIte, ↓reduceIte]
        rw [zmod_eq_of_nnreal_lem]
        congr 1
        funext o
        simp [zmodDef_146, hα]
    show (push _).Y X = _
    rw [aux_eq_lem_14559 _ X U' h_step_36681, aux_sym_1515]
    exact AuxNs1721.aux_eq_lem_14152 ((AuxStruct302.aux_decl_151 G).fix X hX)
  have hn1 : aux_sym_7087 (auxDef_8418 P q₂ s.y) (auxDef_8418 P q₂ (AuxStruct302.aux_decl_151 fun α => (s.ζ α).toAuxStruct302)) (ε * Real.sqrt M) :=
    aux_sym_7087.push (aux_sym_7087.aux_sym_254 (aux_lem_19730 P) s.aux_sym_3679)
  have hn2 : aux_sym_7087 (auxDef_8418 P q₂ (AuxStruct302.aux_decl_151 fun α => (s.ζ α).toAuxStruct302)) (auxDef_8418 P q₂ (AuxStruct302.aux_decl_151 F)) (b * Real.sqrt M) :=
    aux_sym_7087.push (aux_sym_7087.aux_sym_254 (aux_lem_19730 P) h_step_27243)
  have hbo : 2 * b ≤ o₁ sc := by
    unfold o₁ aux_sym_7357.aux_decl_302
    linarith [hnum, h_step_2075, aux_sym_989]
  have h_step_42453 : aux_sym_7087 (auxDef_8418 P q₂ s.y) (AuxStruct302.aux_decl_151 fun α => (ζ' α).toAuxStruct302) ((ε + o₁ sc) * Real.sqrt M) := by
    intro X hX
    have e1 := hn1 X hX
    have e2 := hn2 X hX
    have aux_sym_7858 := h_step_22317 X hX
    rw [h_step_27571 X hX] at e2
    rw [dist_comm] at aux_sym_7858
    have aux_sym_755 := mul_le_mul_of_nonneg_right hbo h_step_35520
    calc dist _ _ ≤ dist ((auxDef_8418 P q₂ s.y).Y X) ((auxDef_8418 P q₂ (AuxStruct302.aux_decl_151 fun α => (s.ζ α).toAuxStruct302)).Y X) +
          dist ((auxDef_8418 P q₂ (AuxStruct302.aux_decl_151 fun α => (s.ζ α).toAuxStruct302)).Y X) ((AuxStruct302.aux_decl_151 G).Y X) +
          dist ((AuxStruct302.aux_decl_151 G).Y X) ((AuxStruct302.aux_decl_151 fun α => (ζ' α).toAuxStruct302).Y X) := dist_triangle4 _ _ _ _
      _ ≤ (ε + o₁ sc) * Real.sqrt M := by nlinarith
  refine ⟨⟨ζ', h_step_52168, auxDef_8418 P q₂ s.y, aux_sym_8683, h_step_42453⟩, rfl, ?_⟩
  intro δ h_step_46904
  unfold aux_sym_7357.AuxNs6750 at h_step_46904 ⊢
  intro Q _ hQq hQl J
  have hσ : M ≤ sc.T ^ (1 / 1000 : ℝ) := le_trans (le_mul_of_one_le_right aux_sym_7333 aux_sym_10234) h_step_12873
  have hN : 0 < ⌈sc.T⌉₊ := Nat.ceil_pos.mpr aux_sym_4786
  have h_step_18664 : ∀ α, 0 < Q α := fun α => Nat.pos_of_ne_zero (NeZero.ne _)
  have h_step_4520 := fun α => log_le_lem_266 hT.1 (h_step_18664 α) (Nat.pos_of_ne_zero (NeZero.ne (q α)))
    (by linarith [(hQl α).2]) (h_step_51167 α)
  let Q₀ : σ → ℕ := fun α => Q α * ⌈sc.T⌉₊ ^ 4 + q α * ⌈sc.T⌉₊ ^ 10
  have h_step_20239 : ∀ α, 0 < Q₀ α := fun α =>
    lt_of_lt_of_le (Nat.mul_pos (h_step_18664 α) (pow_pos hN 4)) (Nat.le_add_right _ _)
  have : ∀ α, NeZero (Q₀ α) := fun α => ⟨(h_step_20239 α).ne'⟩
  have h_step_46566 : ∀ α, (q α : ℝ) * sc.T ^ 10 ≤ Q₀ α := fun α => (h_step_4520 α).2.1
  have h_step_12417 : ∀ α, (Q α : ℝ) * sc.T ^ 4 ≤ Q₀ α := fun α => (h_step_4520 α).1
  have h_step_20372 : ∀ α, lo ≤ Real.log (Q₀ α) ∧ Real.log (Q₀ α) ≤ U := fun α => by
    refine ⟨?_, (h_step_4520 α).2.2⟩
    have hle : (Q α : ℝ) ≤ Q₀ α :=
      le_trans (le_mul_of_one_le_right (Nat.cast_nonneg _) (one_le_pow₀ aux_sym_9572)) (h_step_12417 α)
    exact le_trans (hQl α).1 (Real.log_le_log (by exact_mod_cast h_step_18664 α) hle)
  have J₀ : ∀ α, w.AuxNs3805 sc (Q₀ α) ((P α).aux_sym_3831 h η) := fun α =>
    Classical.choice ((hsup (P α) (h_step_1921 α)).1 (Q₀ α) (h_step_20372 α).1 (by linarith [(h_step_20372 α).2, h_step_8625]))
  have h0 : Le zmodDef_292 (AuxStruct302.aux_decl_151 fun α => (J₀ α).toAuxStruct96.toAuxStruct302) s.y (δ * Real.sqrt M) :=
    h_step_46904 Q₀ h_step_46566 h_step_20372 J₀
  let K : ∀ α, AuxStruct302 w (ZMod (Q₀ α)) := fun α => if AuxNs434 P α then aux_sym_256 else (J₀ α).toAuxStruct96.toAuxStruct302
  have hK : aux_sym_7087 (AuxStruct302.aux_decl_151 fun α => (J₀ α).toAuxStruct96.toAuxStruct302) (AuxStruct302.aux_decl_151 K) (b * Real.sqrt M) := by
    rw [← hsq]
    refine aux_sym_7087.aux_decl_151 fun α X hX => ?_
    by_cases hα : AuxNs434 P α
    · simp only [K, hα, ↓reduceIte]
      exact h_step_41736 _ _ (((J₀ α).le_of_nnreal_lem_24 w hX).trans he) (h_step_31935 α hα)
    · simp only [K, hα, ↓reduceIte, dist_self]
      exact aux_sym_989
  have h_step_21585 : ∀ Z Z' : aux_sym_1797 → (∀ α, ZMod (Q₀ α)), (∀ o α, ¬ AuxNs434 P α → Z o α = Z' o α) →
      (AuxStruct302.aux_decl_151 K).Y Z = (AuxStruct302.aux_decl_151 K).Y Z' := by
    intro Z Z' aux_sym_5944
    show AuxStruct302.auxDef_6884 K Z = AuxStruct302.auxDef_6884 K Z'
    unfold AuxStruct302.auxDef_6884
    congr 1
    funext α
    by_cases hα : AuxNs434 P α
    · simp only [K, hα, ↓reduceIte]
      rfl
    · rw [show (fun o => Z o α) = (fun o => Z' o α) from funext fun o => aux_sym_5944 o α hα]
  let h_step_14603 : (∀ α, ZMod (Q₀ α)) → Box q → (∀ α, ZMod (Q₀ α)) := fun a d α =>
    if AuxNs434 P α then a α else a α + ((d α).val : ZMod (Q₀ α))
  let aux_sym_4719 : (∀ α, ZMod (Q₀ α)) → Box (auxDef_8175 P q q₂) → (∀ α, ZMod (Q₀ α)) := fun a d α =>
    if AuxNs434 P α then a α else a α + ((d α).val : ZMod (Q₀ α))
  have hbq : ∀ d, Function.Bijective fun a => h_step_14603 a d := by
    intro d
    have e : (fun a => h_step_14603 a d) =
        fun a => a + (fun α => if AuxNs434 P α then 0 else ((d α).val : ZMod (Q₀ α))) := by
      funext a α
      by_cases hα : AuxNs434 P α <;> simp [h_step_14603, hα]
    rw [e]
    exact (Equiv.addRight _).bijective
  have aux_sym_1264 : ∀ d : Box (auxDef_8175 P q q₂), Function.Bijective fun a : (∀ α, ZMod (Q₀ α)) => zmodDef_292 a d :=
    fun d => (Equiv.addRight (fun α => ((d α).val : ZMod (Q₀ α)))).bijective
  have h1 := aux_lem_9056 h0 hK
  have h2 : Le h_step_14603 (AuxStruct302.aux_decl_151 K) s.y (δ * Real.sqrt M + 2 * (b * Real.sqrt M)) :=
    aux_lem_11669 h1 hbq (fun A X => h_step_21585 _ _ (fun o α hα => by simp [zmodDef_292, h_step_14603, hα]))
  have h3 := aux_lem_28672 h2 (aux_lem_19730 (q := q) (q₂ := q₂) P)
  have h4 : Le aux_sym_4719 (AuxStruct302.aux_decl_151 K) (auxDef_8418 P q₂ s.y) (δ * Real.sqrt M + 2 * (b * Real.sqrt M)) := by
    refine aux_lem_29895 (h_step_36240 := aux_sym_4719) ?_ h3
    intro a p
    funext α
    by_cases hα : AuxNs434 P α
    · simp [h_step_14603, aux_sym_4719, hα]
    · have hlt : (p.1 α).val < q α := lt_of_lt_of_eq (ZMod.val_lt _) (h_step_32443 α hα).symm
      have hm : zmodDef_146 P p α = (((p.1 α).val : ℕ) : ZMod (q α)) := by
        simp only [zmodDef_146, hα, ↓reduceIte]
      simp only [h_step_14603, aux_sym_4719, hα, ↓reduceIte]
      rw [hm, ZMod.val_natCast, Nat.mod_eq_of_lt hlt]
  have h5 : Le zmodDef_292 (AuxStruct302.aux_decl_151 K) (auxDef_8418 P q₂ s.y) (δ * Real.sqrt M + 2 * (b * Real.sqrt M)) :=
    aux_lem_11669 h4 aux_sym_1264 (fun A X => h_step_21585 _ _ (fun o α hα => by simp [zmodDef_292, aux_sym_4719, hα]))
  have hKs : aux_sym_7087 (AuxStruct302.aux_decl_151 K) (AuxStruct302.aux_decl_151 fun α => (J₀ α).toAuxStruct96.toAuxStruct302) (b * Real.sqrt M) := fun X hX => by
    rw [dist_comm]
    exact hK X hX
  have aux_sym_10106 := aux_lem_9056 h5 hKs
  have h7 : Le zmodDef_292 (AuxStruct302.aux_decl_151 fun α => (J₀ α).toAuxStruct96.toAuxStruct302) (auxDef_8418 P q₂ s.y) ((δ + 4 * b) * Real.sqrt M) :=
    aux_lem_29511 aux_sym_10106 (le_of_eq (by ring))
  have h_step_21241 := aux_sym_7357.aux_lem_32676 (p := aux_sym_9581 h η P) hT hσ (auxDef_8418 P q₂ s.y) (Q₀ := Q₀) (Q := Q)
    (fun α => le_trans (h_step_20372 α).2 (by linarith [hUT, h_step_8625])) J₀ h7
    (fun α => le_trans (mul_le_mul_of_nonneg_left (pow_le_pow_right₀ aux_sym_9572 (by norm_num)) (Nat.cast_nonneg _))
      (hQq α)) h_step_12417 J
  refine aux_lem_29511 h_step_21241 (mul_le_mul_of_nonneg_right ?_ h_step_35520)
  unfold o₁ aux_sym_7357.aux_decl_302
  linarith [hnum]

end aux_sym_10207.aux_sym_5838
