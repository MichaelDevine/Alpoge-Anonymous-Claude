module

public import Proofs.Measure.MeasureExpLog5
public import Proofs.Measure.MeasureZmodDistDefs
public import Proofs.General.LogNnrealDefs4
public import Proofs.Metric.ZmodDistLog2
public import Proofs.Measure.MeasureDistExpLe2
public import Proofs.Metric.DistNnrealFinsetEq11

@[expose] public section

open MeasureTheory
open scoped NNReal BigOperators

noncomputable section

namespace aux_sym_10207.aux_sym_5838

open aux_sym_9833 aux_sym_4249 aux_sym_4249.aux_sym_1256 aux_sym_10020 aux_sym_10207.AuxNs207

theorem aux_lem_11380 {w : aux_sym_9833.AuxNs1686} {Γ : Type} [Fintype Γ] {y : AuxStruct302 w Γ} {R D o : ℝ} (h : AuxNs243 y R D o) :
    AuxNs5581 y R o := by
  intro X hX
  obtain ⟨u, hu, hd⟩ := h X hX
  exact ⟨u, hu.range, hd⟩

private theorem aux_injective_lem_230 {σ Pl h_step_43816 : Type} (e : aux_sym_6449 Pl h_step_43816 σ) : Function.Injective e.up := by
  intro π π' h
  have h' := e.injective h
  simp only [Sum.inl.injEq, Prod.mk.injEq] at h'
  exact h'.1

private theorem card_le_lem_285 {σ Pl h_step_43816 : Type} [Fintype σ] [DecidableEq σ] [Fintype Pl] [DecidableEq Pl]
    (e : aux_sym_6449 Pl h_step_43816 σ) {q : σ → ℕ} (v : ℤ) {X : aux_sym_1797 → Box q} (hX : Loc X) {z : ℝ} (hz : 1 ≤ z) :
    H (fun o => e.aux_sym_6877 v (X o)) ≤ (Fintype.card σ : ℝ) * z := by
  have hloc : Loc (fun o => e.aux_sym_6877 v (X o)) := Loc.comp hX (e.aux_sym_6877 v)
  have h1 := aux_sym_9833.log_card_le_lem_38 hloc
  rw [Fintype.card_fun, Fintype.card_fin, Nat.cast_pow, Real.log_pow] at h1
  have hc : (Fintype.card Pl : ℝ) ≤ Fintype.card σ := by
    exact_mod_cast Fintype.card_le_of_injective _ (aux_injective_lem_230 e)
  have aux_sym_7560 : Real.log 2 ≤ z := by linarith [Real.log_two_lt_d9]
  have h_step_17229 : 0 ≤ Real.log 2 := Real.log_nonneg (by norm_num)
  have hm : (Fintype.card Pl : ℝ) * Real.log ((2 : ℕ) : ℝ) ≤ Fintype.card σ * z := by
    push_cast
    exact mul_le_mul hc aux_sym_7560 h_step_17229 (Nat.cast_nonneg _)
  linarith

theorem log_sqrt_lem_7 {w : aux_sym_9833.AuxNs1686} {σ Pl h_step_43816 : Type} [Fintype σ] [DecidableEq σ] [Fintype Pl] [DecidableEq Pl]
    (e : aux_sym_6449 Pl h_step_43816 σ) {q : σ → ℕ} [∀ α, NeZero (q α)] {y : AuxStruct302 w (Box q)} {R D o z S S₁ h_step_27043 : ℝ}
    (v : ℤ) (hr : AuxNs207.AuxStruct74 S S₁ h_step_27043) (hq : ∀ α, Real.log (q α) ≤ z) (hz : 1 ≤ z)
    (hM : (Fintype.card σ : ℝ) * z ≤ S₁) (hR : R ≤ S₁ / 2) (hD : D ≤ S / 10 ^ 10) (h : AuxNs243 y R D o) :
    AuxNs243 (e.auxDef_15 v y) (R + 100 * Real.sqrt (Fintype.card σ * z) * Real.log S₁) (D + S₁ ^ 6 * Real.log S)
      (o + 3 * h_step_27043) := by
  have h_step_256 : (10 : ℝ) ^ 9 = 1000000000 := by norm_num
  have hS₁ : (1000000000 : ℝ) ≤ S₁ := h_step_256 ▸ hr.fld_2679
  have hS : (100 : ℝ) ≤ S := hr.fld_1307
  have h_step_45509 : 0 < S₁ := by linarith
  have aux_sym_6035 : 0 < h_step_27043 := lt_of_lt_of_le (by positivity) hr.fld_1423
  have h_step_39578 : 0 ≤ Real.log S := Real.log_nonneg (by linarith)
  have aux_sym_9303 : 1 ≤ Real.log S₁ := by
    have := Real.log_le_log (Real.exp_pos 1) (show Real.exp 1 ≤ S₁ by linarith [Real.exp_one_lt_d9])
    rwa [Real.log_exp] at this
  have hc := aux_lem_9576 (e.aux_lem_9120 v) h
  have hD' : D ≤ S / 10 ^ 9 := by
    have : S / 10 ^ 10 ≤ S / 10 ^ 9 := div_le_div_of_nonneg_left (by linarith) (by norm_num) (by norm_num)
    linarith
  have h_step_35426 : D ≤ D + S₁ ^ 6 * Real.log S := le_add_of_nonneg_right (by positivity)
  rcases isEmpty_or_nonempty σ with hσ | hσ
  ·
    have : IsEmpty Pl := ⟨fun π => hσ.false (e.up π)⟩
    have key : ∀ X : aux_sym_1797 → Box q, (e.auxDef_15 v y).Y X = (aux_sym_254 (e.aux_sym_4519 v) (e.aux_lem_9120 v) y).Y X := by
      intro X
      have hconst : (fun o => e.aux_sym_6877 v (X o)) = fun _ => (fun π => isEmptyElim π : Pl → Fin 2) := by
        funext o π
        exact isEmptyElim π
      show (aux_sym_254 (e.aux_sym_4519 v) (e.aux_lem_9120 v) y).Y X ⊞₂
          (1 : ℝ≥0) • aux_sym_9505 w.A.toAuxStruct53 (fun o => e.aux_sym_6877 v (X o)) = _
      rw [hconst, aux_eq_zero_lem_579, aux_sym_4249.aux_sym_10020.eq_zero_of_nnreal_lem, aux_sym_4249.aux_sym_10020.aux_sym_4274]
    have h0 : AuxNs243 (e.auxDef_15 v y) R D o := by
      intro X hX
      rw [key X]
      exact hc X hX
    refine aux_lem_32701 h0 ?_ h_step_35426 (by linarith)
    have : 0 ≤ 100 * Real.sqrt (Fintype.card σ * z) * Real.log S₁ :=
      mul_nonneg (mul_nonneg (by norm_num) (Real.sqrt_nonneg _)) (by linarith)
    linarith
  ·
    set N := Real.sqrt (Fintype.card σ * z) with h_step_50861
    have hcard : (1 : ℝ) ≤ Fintype.card σ := by exact_mod_cast Fintype.card_pos
    have h_step_51707 : 1 ≤ (Fintype.card σ : ℝ) * z := by nlinarith
    have hN1 : 1 ≤ N := by
      rw [h_step_50861, show (1 : ℝ) = Real.sqrt 1 by simp]
      exact Real.sqrt_le_sqrt h_step_51707
    have h_step_11155 : N ^ 2 = Fintype.card σ * z := Real.sq_sqrt (by linarith)
    have h_step_44574 : N ≤ S₁ := by nlinarith
    have hH : ∀ X : aux_sym_1797 → Box q, AuxNs2909 X → H (fun o => e.aux_sym_6877 v (X o)) ≤ N ^ 2 := by
      intro X hX
      rw [h_step_11155]
      exact card_le_lem_285 e v hX.1 hz
    have ha := log_of_nnreal_lem_4 hr 1 (by simp; linarith) (e.aux_sym_6877 v) (σ := N) hN1 h_step_44574 hH (by linarith) hD' hc
    have hl : Real.log (N / h_step_27043) ≤ 2 * Real.log S₁ := by
      have h_step_7190 : 0 < N := by linarith
      have h1 : N / h_step_27043 ≤ N * S₁ := by
        have := div_le_div_of_nonneg_left h_step_7190.le (by positivity : (0 : ℝ) < 1 / S₁) hr.fld_1423
        simpa [div_div_eq_mul_div] using this
      have h2 := Real.log_le_log (by positivity) h1
      rw [Real.log_mul h_step_7190.ne' h_step_45509.ne'] at h2
      have h3 := Real.log_le_log h_step_7190 h_step_44574
      linarith
    refine aux_lem_32701 ha ?_ le_rfl (by norm_num)
    simp only [NNReal.coe_one, mul_one]
    have aux_sym_6804 : 0 ≤ N := by linarith
    have e1 : 20 * N * (1 + Real.log (N / h_step_27043)) ≤ 20 * N * (1 + 2 * Real.log S₁) :=
      mul_le_mul_of_nonneg_left (by linarith) (by positivity)
    nlinarith

private theorem dist_log_le_lem_2 {w : aux_sym_9833.AuxNs1686} {sc : AuxStruct286} {σ Pl h_step_43816 : Type} [Fintype σ] [DecidableEq σ]
    [Fintype Pl] [DecidableEq Pl] (e : aux_sym_6449 Pl h_step_43816 σ) {q : σ → ℕ} (v : ℤ) {X : aux_sym_1797 → Box q} (hX : Loc X)
    (hT : aux_sym_7357.auxDef_12108 sc) (hM : (Fintype.card σ : ℝ) ≤ sc.T ^ (1 / 1000 : ℝ)) :
    ∃ u : w.A.M.F, aux_sym_740 u (60 * Real.sqrt (Fintype.card σ) * Real.log sc.T) ∧
      dist u ((1 : ℝ≥0) • aux_sym_9505 w.A.toAuxStruct53 fun o => e.aux_sym_6877 v (X o)) ≤ 1 / sc.T := by
  have aux_sym_4786 : (10 : ℝ) ^ 5000 ≤ sc.T := hT.1
  have h_step_41466 : 0 < sc.T := lt_of_lt_of_le (by positivity) aux_sym_4786
  have aux_sym_9572 : 1 ≤ sc.T := le_trans (one_le_pow₀ (by norm_num)) aux_sym_4786
  have aux_sym_9303 : 1 ≤ Real.log sc.T := by
    have h3 : Real.exp 1 ≤ sc.T := by
      have h_step_42554 : (10 : ℝ) ≤ 10 ^ 5000 := le_self_pow₀ (by norm_num) (by norm_num)
      have : Real.exp 1 ≤ (10 : ℝ) ^ 5000 :=
        (Real.exp_one_lt_d9.le.trans (by norm_num)).trans h_step_42554
      linarith
    have := Real.log_le_log (Real.exp_pos 1) h3
    rwa [Real.log_exp] at this
  rcases isEmpty_or_nonempty σ with hσ | hσ
  · have : IsEmpty Pl := ⟨fun π => hσ.false (e.up π)⟩
    have hconst : (fun o => e.aux_sym_6877 v (X o)) = fun _ => (fun π => isEmptyElim π : Pl → Fin 2) := by
      funext o π
      exact isEmptyElim π
    refine ⟨0, ((IsRat.aux_sym_256 w.aux_sym_8186).range).mono (by positivity), ?_⟩
    rw [hconst, aux_eq_zero_lem_579, aux_sym_4249.aux_sym_10020.eq_zero_of_nnreal_lem, dist_self]
    positivity
  · set N := Real.sqrt (Fintype.card σ) with h_step_50861
    have hcard : (1 : ℝ) ≤ Fintype.card σ := by exact_mod_cast Fintype.card_pos
    have hN1 : 1 ≤ N := by
      rw [h_step_50861, show (1 : ℝ) = Real.sqrt 1 by simp]
      exact Real.sqrt_le_sqrt hcard
    have h_step_11155 : N ^ 2 = Fintype.card σ := Real.sq_sqrt (by linarith)
    have hH : H (fun o => e.aux_sym_6877 v (X o)) ≤ N ^ 2 := by
      rw [h_step_11155]
      simpa using card_le_lem_285 e v hX (le_refl (1 : ℝ))
    have hloc : Loc (fun o => e.aux_sym_6877 v (X o)) := Loc.comp hX (e.aux_sym_6877 v)
    obtain ⟨y, hy, h_step_33282, -⟩ := dist_log_le_lem_12 w.aux_sym_8186 hloc hN1 (δ := 1 / sc.T) (by positivity)
      (by rw [div_le_one h_step_41466]; exact aux_sym_9572) hH
    refine ⟨(1 : ℝ≥0) • y, ?_, ?_⟩
    · refine (hy.range.smul 1).mono ?_
      simp only [NNReal.coe_one, one_mul]
      have h_step_7190 : 0 < N := by linarith
      have h_step_33088 : 2 * Real.log N ≤ Real.log sc.T / 1000 := by
        have h1 : Real.log (N ^ 2) ≤ Real.log (sc.T ^ (1 / 1000 : ℝ)) :=
          Real.log_le_log (by positivity) (h_step_11155 ▸ hM)
        rw [Real.log_pow, Real.log_rpow h_step_41466] at h1
        push_cast at h1
        linarith
      have aux_sym_2075 : N / (1 / sc.T) = N * sc.T := by field_simp
      rw [aux_sym_2075, Real.log_mul h_step_7190.ne' h_step_41466.ne']
      have h_step_2706 : 0 ≤ Real.log N := Real.log_nonneg hN1
      nlinarith
    · rw [aux_sym_4249.aux_sym_10020.dist_eq_of_nnreal_lem]
      simpa using h_step_33282

theorem log_sqrt_of_nnreal_lem {w : aux_sym_9833.AuxNs1686} {sc : AuxStruct286} {σ Pl h_step_43816 : Type} [Fintype σ] [DecidableEq σ] [Fintype Pl]
    [DecidableEq Pl] (e : aux_sym_6449 Pl h_step_43816 σ) {q : σ → ℕ} [∀ α, NeZero (q α)] {st : σ → ℕ → ℝ → ℝ≥0}
    (ζ : ∀ α, ZmodDistLogStruct2 w sc (q α) (st α)) (hζ : ∀ α, aux_sym_7357.ZmodNnrealStruct (ζ α)) (v : ℤ) (hT : aux_sym_7357.auxDef_12108 sc)
    (hM : (Fintype.card σ : ℝ) ≤ sc.T ^ (1 / 1000 : ℝ)) :
    AuxNs5581 (e.auxDef_15 v (AuxStruct302.aux_decl_151 fun α => (ζ α).toAuxStruct302))
      (sc.G * Fintype.card σ + 60 * Real.sqrt (Fintype.card σ) * Real.log sc.T + 1) ((Fintype.card σ + 3) / sc.T) := by
  intro X hX
  have hX' : AuxNs2909 fun o => e.aux_sym_4519 v (X o) := aux_lem_24513 (e.aux_lem_9120 v) X hX
  have hc : ∀ α, AuxNs2909 fun o => e.aux_sym_4519 v (X o) α := fun α =>
    ((aux_iff_lem_1763 (E := fun α o => e.aux_sym_4519 v (X o) α)).1 hX').1 α
  have hap := fun α => (hζ α).approx _ (hc α)
  choose u hu hd using hap
  obtain ⟨p, hp, hpd⟩ := dist_log_le_lem_2 (w := w) e v hX.1 hT hM
  have hU : aux_sym_740 (aux_sym_4518 Finset.univ u) (∑ _α : σ, sc.G) :=
    sum_mem_of_finset_lem_15 (r := fun x (a : ℝ) => aux_sym_740 x a) (IsRat.aux_sym_256 w.aux_sym_8186).range (fun _ _ _ _ hx hy => hx.box hy)
      (fun i _ => (hu i).range)
  have aux_sym_6465 : dist (aux_sym_4518 Finset.univ u) (aux_sym_4518 Finset.univ fun α => (ζ α).Y fun o => e.aux_sym_4519 v (X o) α) ≤
      ∑ _α : σ, 1 / sc.T :=
    (dist_sum_le_of_finset_lem_2 _ _ _).trans (Finset.sum_le_sum fun α _ => hd α)
  simp only [Finset.sum_const, Finset.card_univ, nsmul_eq_mul] at hU aux_sym_6465
  refine ⟨aux_sym_4249.aux_sym_10020.box (aux_sym_4518 Finset.univ u) p, ?_, ?_⟩
  · refine (hU.box hp).mono ?_
    nlinarith [Real.sqrt_nonneg (Fintype.card σ)]
  · show dist _ (aux_sym_4249.aux_sym_10020.box (aux_sym_4518 Finset.univ fun α => (ζ α).Y fun o => e.aux_sym_4519 v (X o) α)
      ((1 : ℝ≥0) • aux_sym_9505 w.A.toAuxStruct53 fun o => e.aux_sym_6877 v (X o))) ≤ _
    refine (dist_triangle _ (aux_sym_4249.aux_sym_10020.box (aux_sym_4518 Finset.univ u)
      ((1 : ℝ≥0) • aux_sym_9505 w.A.toAuxStruct53 fun o => e.aux_sym_6877 v (X o))) _).trans ?_
    have h1 := aux_sym_4249.AuxNs1028.dist_le_lem_370 (aux_sym_4518 Finset.univ u) p
      ((1 : ℝ≥0) • aux_sym_9505 w.A.toAuxStruct53 fun o => e.aux_sym_6877 v (X o))
    have h2 := aux_sym_4249.AuxNs1028.dist_le_lem_370 ((1 : ℝ≥0) • aux_sym_9505 w.A.toAuxStruct53 fun o => e.aux_sym_6877 v (X o))
      (aux_sym_4518 Finset.univ u) (aux_sym_4518 Finset.univ fun α => (ζ α).Y fun o => e.aux_sym_4519 v (X o) α)
    rw [aux_sym_4249.aux_sym_10020.aux_sym_7494 _ (aux_sym_4518 Finset.univ u), aux_sym_4249.aux_sym_10020.aux_sym_7494 _ (aux_sym_4518 Finset.univ _)] at h2
    have h_step_41466 : 0 < sc.T := lt_of_lt_of_le (by positivity) hT.1
    have : (Fintype.card σ : ℝ) * (1 / sc.T) + 1 / sc.T ≤ (Fintype.card σ + 3) / sc.T := by
      have he : (Fintype.card σ : ℝ) * (1 / sc.T) + 1 / sc.T = (Fintype.card σ + 1) / sc.T := by ring
      rw [he]
      exact div_le_div_of_nonneg_right (by linarith) h_step_41466.le
    linarith

end aux_sym_10207.aux_sym_5838
