module
public import Proofs.Measure.MeasureExpLogDefs
public import Proofs.Measure.MeasureZmodPrime119
public import Proofs.Measure.MeasureMatrixDetEq12
public import Proofs.General.Nnreal39
public import Proofs.Measure.MeasureZmodDistLe54
public import Proofs.Measure.MeasureDistLogLe
public import Proofs.Measure.MeasureLogSqrtLe7
public import Proofs.Measure.MeasureZmodFilter46
public import Proofs.Measure.MeasureZmodFilter11
public import Proofs.Measure.MeasureZmodDist39
public import Proofs.Measure.MeasurableMeasureIntegralEqZero5
public import Proofs.Measure.MeasureZmodPrime68
public import Proofs.Finset.LogNnrealFinsetEq2

@[expose] public section

open MeasureTheory
open scoped NNReal BigOperators

noncomputable section

namespace aux_sym_10207.AuxNs200.AuxNs6849

open aux_sym_9833 aux_sym_4249 aux_sym_4249.aux_sym_1256 aux_sym_10020 aux_sym_10207.AuxNs207 aux_sym_10207.AuxNs829 aux_sym_10207.AuxNs200

private theorem aux_le_lem_5569 {T a b c : ℝ} (hT : 1 ≤ T) (h : a + b ≤ c) : T ^ a * T ^ b ≤ T ^ c := by
  rw [← Real.rpow_add (by linarith)]
  exact Real.rpow_le_rpow_of_exponent_le hT h

def logCardDef_11 : Prop :=
  ∃ c : ℕ, ∃ C : ℝ, ∀ {w : aux_sym_9833.AuxNs1686} {sc : AuxStruct286} {h η β : ℝ} {r : ℕ} {Φ : Type} [Fintype Φ] [DecidableEq Φ] {k₀ : ℤ}
    {Θ z lo U h_step_38513 US zc : ℝ} {aux_sym_3342 Q q₁ aux_sym_4692 : ℕ} [NeZero aux_sym_3342] [NeZero Q] [NeZero q₁] [NeZero aux_sym_4692],
    aux_sym_25 h η β r k₀ → AuxNs1240 c Θ w sc h η β r Φ k₀ z lo U h_step_38513 US zc 0 0 0 0 0 →
    4 ^ aux_sym_637 β r * (aux_sym_637 β r + 1) * sc.T ^ 10 * Q ≤ aux_sym_3342 → 4 ^ aux_sym_637 β r * (aux_sym_637 β r + 1) * sc.T ^ 10 * aux_sym_4692 ≤ q₁ →
    sc.T ^ C * aux_sym_4692 ≤ Q → 10 * sc.Y ^ sc.n * sc.T ^ 2 ≤ sc.τ * Q → h_step_38513 ≤ Real.log aux_sym_3342 → Real.log aux_sym_3342 ≤ US → zc ≤ Real.log q₁ → zc ≤ Real.log aux_sym_4692 → h_step_38513 ≤ Real.log Q → Real.log q₁ ≤ z →
    ∀ J : ∀ x : aux_sym_4585 Φ β r, w.AuxNs3805 sc aux_sym_3342 ((auxDef_11121 (β := β) h η k₀ x).aux_sym_3831 h η),
      ∀ ζ : ∀ x : aux_sym_4585 Φ β r, ZmodDistLogStruct2 w sc q₁ ((auxDef_11121 (β := β) h η k₀ x).aux_sym_3831 h η), (∀ x, aux_sym_7357.ZmodNnrealStruct (ζ x)) →
        ∀ (v : Fin 3) (B' : aux_sym_1797 → aux_sym_5838.Box fun _ : aux_sym_4585 Φ β r => Q) (Z : aux_sym_1797 → aux_sym_5838.Box fun _ : aux_sym_4585 Φ β r => aux_sym_4692),
          AuxNs2909 (fun o => (B' o, Z o)) →
            aux_sym_6129 ((aux_sym_9018 (some (auxDef_8627 v)) Q (AuxStruct302.aux_decl_151 fun x => (J x).toAuxStruct96.toAuxStruct302)).Y (fun o => zmodDef_292 (B' o) (Z o))) (aux_sym_9505 w.A.toAuxStruct53 B') ≤ C * aux_sym_7357.aux_decl_302 sc 6 ^ 2 * (Fintype.card (aux_sym_4585 Φ β r) : ℝ)

theorem aux_lem_3897 : logCardDef_11 := by
  obtain ⟨aux_sym_1123, hK⟩ := AuxNs1422.log_sqrt_le_lem_62
  refine ⟨aux_sym_1123, 10, ?_⟩
  intro w sc h η β r Φ _ _ k₀ Θ z lo U h_step_38513 US zc aux_sym_3342 Q q₁ aux_sym_4692 _ _ _ _ hN hR h_step_31429 h_step_26404 h_step_5702 h_step_30366 h_step_53032 h_step_52157 h_step_45855
    h_step_16578 h_step_46474 h_step_36632 J h_step_6073 h_step_54926 v B' Z h_step_10233
  classical
  have h_step_11954 : AuxNs2909 B' := ((aux_sym_3104 (E := B') (E' := Z)).1 h_step_10233).1
  rcases isEmpty_or_nonempty Φ with hΦ | hΦ
  ·
    have hM : Fintype.card (aux_sym_4585 Φ β r) = 0 := Fintype.card_eq_zero
    have hH : H B' = 0 := by
      rw [log_card_eq_lem_8 h_step_11954, Fintype.card_pi]
      simp
    have h2 : aux_sym_2804 (aux_sym_9505 w.A.toAuxStruct53 B') ^ 2 = H B' := aux_eq_lem_12804 h_step_11954.1
    rw [hH] at h2
    have hn : dist (aux_sym_9505 w.A.toAuxStruct53 B') 0 = 0 := (pow_eq_zero_iff two_ne_zero).1 h2
    rw [dist_eq_zero.1 hn, aux_eq_zero_lem_235, hM]
    simp
  have aux_sym_9897 : aux_sym_7357.auxDef_12108 sc := hR.env.aux_sym_4140
  have aux_sym_8951 : (10 : ℝ) ^ 5000 ≤ sc.T := aux_sym_9897.1
  have aux_sym_9572 : (1 : ℝ) ≤ sc.T := le_trans (one_le_pow₀ (by norm_num)) aux_sym_8951
  have h_step_35489 : (1000 : ℝ) ≤ sc.T := by
    refine le_trans ?_ aux_sym_8951
    calc (1000 : ℝ) = 10 ^ 3 := by norm_num
      _ ≤ 10 ^ 5000 := pow_le_pow_right₀ (by norm_num) (by norm_num)
  have h_step_47265 : (4 : ℝ) ^ (243 : ℕ) ≤ sc.T :=
    le_trans ((pow_le_pow_left₀ (by norm_num) (by norm_num : (4 : ℝ) ≤ 10) 243).trans
      (pow_le_pow_right₀ (by norm_num) (by norm_num))) aux_sym_8951
  clear aux_sym_8951
  have aux_sym_4786 : (0 : ℝ) < sc.T := lt_of_lt_of_le one_pos aux_sym_9572
  have h_step_26114 : (Fintype.card (aux_sym_4585 Φ β r) : ℝ) ≤ sc.T ^ (1 / 1000 : ℝ) := hR.env.aux_sym_2731
  have hM1 : (1 : ℝ) ≤ Fintype.card (aux_sym_4585 Φ β r) := by exact_mod_cast Fintype.card_pos
  have aux_sym_7333 : (0 : ℝ) ≤ Fintype.card (aux_sym_4585 Φ β r) := by linarith
  have h_step_17208 : (0 : ℝ) < Q := by exact_mod_cast Nat.pos_of_ne_zero (NeZero.ne Q)
  have h_step_29981 : (0 : ℝ) < aux_sym_4692 := by exact_mod_cast Nat.pos_of_ne_zero (NeZero.ne aux_sym_4692)
  have h_step_53901 : (1 : ℝ) ≤ sc.T ^ 10 := one_le_pow₀ aux_sym_9572
  have h_step_40299 : (Q : ℝ) ≤ aux_sym_3342 := by
    have h4 : (1 : ℝ) ≤ 4 ^ aux_sym_637 β r * (aux_sym_637 β r + 1) * sc.T ^ 10 := by
      have ha : (1 : ℝ) ≤ 4 ^ aux_sym_637 β r := one_le_pow₀ (by norm_num)
      have hb : (1 : ℝ) ≤ (aux_sym_637 β r : ℝ) + 1 := by linarith [(Nat.cast_nonneg (aux_sym_637 β r) : (0 : ℝ) ≤ aux_sym_637 β r)]
      exact one_le_mul_of_one_le_of_one_le (one_le_mul_of_one_le_of_one_le ha hb) h_step_53901
    calc (Q : ℝ) = 1 * Q := by ring
      _ ≤ 4 ^ aux_sym_637 β r * (aux_sym_637 β r + 1) * sc.T ^ 10 * Q := mul_le_mul_of_nonneg_right h4 h_step_17208.le
      _ ≤ aux_sym_3342 := h_step_31429
  have h_step_6843 : (aux_sym_4692 : ℝ) * sc.T ^ 10 ≤ Q := by
    have e : sc.T ^ (10 : ℝ) = sc.T ^ (10 : ℕ) := by exact_mod_cast Real.rpow_natCast sc.T 10
    have h : sc.T ^ (10 : ℝ) * aux_sym_4692 ≤ Q := h_step_5702
    rw [e] at h
    rw [mul_comm]
    exact h
  have h_step_40021 : (aux_sym_4692 : ℝ) ≤ Q := le_trans (le_mul_of_one_le_right h_step_29981.le h_step_53901) h_step_6843
  have h_step_29463 : Real.log aux_sym_3342 ≤ sc.T ^ (1 / 1000 : ℝ) := h_step_52157.trans hR.fld_2164
  have h_step_7095 : Real.log Q ≤ US := (Real.log_le_log h_step_17208 h_step_40299).trans h_step_52157
  have h_step_6634 : Real.log Q ≤ sc.T ^ (1 / 1000 : ℝ) := h_step_7095.trans hR.fld_2164
  have h_step_44031 : Real.log aux_sym_4692 ≤ US := (Real.log_le_log h_step_29981 h_step_40021).trans h_step_7095
  have h_step_46413 : 0 ≤ Real.log Q := Real.log_nonneg (by exact_mod_cast Nat.one_le_iff_ne_zero.mpr (NeZero.ne Q))
  have h_step_27748 : 10 * sc.Y ^ sc.n * sc.T ≤ sc.τ * Q := by
    rcases le_or_gt 0 (sc.Y ^ sc.n) with hY | hY
    · nlinarith [mul_nonneg hY (by nlinarith : (0 : ℝ) ≤ sc.T ^ 2 - sc.T)]
    · nlinarith [mul_neg_of_neg_of_pos hY aux_sym_4786, mul_pos sc.aux_sym_3445 h_step_17208]
  set ρ : ℝ≥0 := (aux_sym_3513 β r : ℝ≥0) with h_step_44124
  have h_step_36804 : (1 : ℝ) ≤ (ρ : ℝ) := by
    have : 1 ≤ aux_sym_3513 β r := by have := hN.fld_2639; unfold aux_sym_3513; omega
    rw [h_step_44124]
    exact_mod_cast this
  have h_step_22640 : (0 : ℝ) < (ρ : ℝ) := by linarith
  obtain ⟨aux_sym_2506, h_step_36052⟩ := hK hN (hR.mono le_rfl) h_step_53032 h_step_52157 J
  have hsup := hR.aux_sym_8401 (auxDef_8659 η r k₀) (aux_lem_19913 η r k₀)
  obtain ⟨Js⟩ := hsup.1 Q h_step_46474 h_step_7095
  obtain ⟨h_step_40858, -⟩ := hsup.2 aux_sym_4692 h_step_16578 h_step_44031
  have aux_sym_6589 : ∀ u : ℤ, (some (auxDef_8627 v) : AuxNs269) = some u → |u| ≤ 2 := by
    intro u hu
    have hu' : auxDef_8627 v = u := Option.some.inj hu
    subst hu'
    fin_cases v <;> simp [auxDef_8627]
  have h_step_17569 : ((aux_sym_637 β r : ℕ) : ℝ) + ((2 * r : ℝ≥0) : ℝ) ≤ sc.T ^ (1 / 1000 : ℝ) :=
    (AuxNs3795.aux_le_lem_433 (Φ := Φ) hN).2.trans h_step_26114
  have h_step_48140 : ∀ _ _ : aux_sym_4585 Φ β r, (3 : ℝ) ^ aux_sym_637 β r * (aux_sym_637 β r + 1) * (Q : ℝ) * sc.T ^ 10 ≤ aux_sym_3342 := by
    intro _ _
    have aux_sym_4030 : (3 : ℝ) ^ aux_sym_637 β r ≤ 4 ^ aux_sym_637 β r := pow_le_pow_left₀ (by norm_num) (by norm_num) _
    have hpos : 0 ≤ ((aux_sym_637 β r : ℝ) + 1) * sc.T ^ 10 * Q := by positivity
    nlinarith [mul_le_mul_of_nonneg_right aux_sym_4030 hpos]
  have h_step_45126 := aux_sym_86.of_log_nnreal_lem_16 (w := w) (Φ := Φ × Fin (r + 1)) (r := aux_sym_637 β r)
    (Q := fun _ => aux_sym_3342) (Q' := fun _ => Q) (g := fun x => AuxNs1422.aux_sym_8570 h η β r k₀ (x.1.2 : ℕ) (x.2 : ℕ)) aux_sym_9897
    (some (auxDef_8627 v)) aux_sym_6589 (2 * r : ℝ≥0) h_step_17569 aux_sym_2506 (fun x => (aux_sym_2506 x).aux_sym_3831) (fun x => (aux_sym_2506 x).le_one) h_step_48140
    (fun _ => h_step_27748) (fun _ => h_step_29463) h_step_26114
  have h_step_28935 : ∀ P ∈ sc.ω.S, ∀ h7 : 7 ≤ (P : ℕ), ∀ E : aux_sym_1797 → aux_sym_4585 Φ β r → ZMod ((P : ℕ) ^ sc.n), AuxNs2909 E →
      aux_sym_6129 (aux_sym_86.aux_sym_8110 (w := w) P sc.n (aux_sym_86.nnrealDef_5 (2 * r : ℝ≥0)
               (fun x : aux_sym_4585 Φ β r => AuxNs1422.aux_sym_8570 h η β r k₀ (x.1.2 : ℕ) (x.2 : ℕ))) E (some (auxDef_8627 v)))
               (aux_sym_9505 (w.core P).W' B') ≤
        (ρ : ℝ) * aux_sym_6129 (Cone.aux_decl_413 (w.sys P h7) sc.n (fun _ => (auxDef_8659 η r k₀).aux_sym_3831 h η) E)
          (aux_sym_9505 (w.core P).W' B') + 0 * aux_sym_2804 (aux_sym_9505 (w.core P).W' B') := by
    intro P _ h7 E hE
    haveI : Fact (P : ℕ).Prime := ⟨P.2⟩
    have hle : ∀ (φ : Φ × Fin (r + 1)) (i : Fin (aux_sym_637 β r + 1)) m μ,
        aux_sym_86.nnrealDef_5 (2 * r : ℝ≥0) (fun x : aux_sym_4585 Φ β r => AuxNs1422.aux_sym_8570 h η β r k₀ (x.1.2 : ℕ) (x.2 : ℕ)) φ i m μ ≤
          (ρ • (auxDef_8659 η r k₀).aux_sym_3831 h η) m μ := by
      intro φ i m μ
      have e1 := (AuxNs1422.nnreal_lem_23 hN hN.fld_2639 (φ.2 : ℕ)).1
      have e2 := (AuxNs1422.nnreal_lem_23 hN hN.fld_2639 (φ.2 : ℕ)).2
      have e : aux_sym_86.nnrealDef_5 (2 * r : ℝ≥0)
          (fun x : aux_sym_4585 Φ β r => AuxNs1422.aux_sym_8570 h η β r k₀ (x.1.2 : ℕ) (x.2 : ℕ)) φ i m μ =
          ρ * (AuxNs1422 h η β r k₀ (AuxNs259.auxDef_13334 r η k₀ (φ.2 : ℕ)) (i : ℕ)).aux_sym_3831 h η m μ := by
        rw [show aux_sym_86.nnrealDef_5 (2 * r : ℝ≥0) (fun x : aux_sym_4585 Φ β r => AuxNs1422.aux_sym_8570 h η β r k₀ (x.1.2 : ℕ) (x.2 : ℕ)) φ =
          aux_sym_86.nnrealDef_5 (Φ := Unit) (r := aux_sym_637 β r) (2 * r : ℝ≥0)
            (fun b => AuxNs1422.aux_sym_8570 h η β r k₀ (φ.2 : ℕ) (b.2 : ℕ)) () from rfl, e1, e2]
        rfl
      rw [e]
      show ρ * _ ≤ ρ * _
      refine mul_le_mul_of_nonneg_left ?_ (by positivity)
      simp only [aux_sym_2427.aux_sym_3831]
      split_ifs
      · exact aux_le_lem_8197 hN.fld_2185 hN.fld_2639 hN.fld_2681 (φ, i) m _
      · exact le_rfl
    have h_step_14909 := le_of_zmod_nnreal_lem_14 (w := w) P h7 sc.n
      (aux_sym_86.nnrealDef_5 (2 * r : ℝ≥0) (fun x : aux_sym_4585 Φ β r => AuxNs1422.aux_sym_8570 h η β r k₀ (x.1.2 : ℕ) (x.2 : ℕ)))
      (fun φ i => AuxNs5949.smul (aux_sym_2506 (φ, i)).aux_sym_3831 _) (Js.aux_sym_3831.smul ρ) hle hE (auxDef_8627 v) h_step_11954.1
    have hm : Cone.aux_decl_413 (w.sys P h7) sc.n (fun _ => ρ • (auxDef_8659 η r k₀).aux_sym_3831 h η) E =
        ρ • Cone.aux_decl_413 (w.sys P h7) sc.n (fun _ => (auxDef_8659 η r k₀).aux_sym_3831 h η) E :=
      Cone.eq_of_nnreal_lem_142 (w.sys P h7) (fun _ => Js.aux_sym_3831) ρ hE
    rw [hm, aux_sym_1725] at h_step_14909
    linarith
  have h_step_11182 : 0 ≤ aux_sym_7357.aux_decl_302 sc 5 := by unfold aux_sym_7357.aux_decl_302; exact Real.rpow_nonneg aux_sym_4786.le _
  have aux_sym_6491 : aux_sym_7357.aux_decl_302 sc 5 = sc.T ^ (-(1 / 243 : ℝ)) := by unfold aux_sym_7357.aux_decl_302; congr 1; norm_num
  have h4 : (4 : ℝ) ≤ sc.T ^ (1 / 243 : ℝ) := by
    have h1 : (4 : ℝ) ^ ((243 : ℕ) : ℝ) ≤ sc.T := by
      rw [Real.rpow_natCast]
      exact h_step_47265
    have h2 := Real.rpow_le_rpow (by positivity) h1 (by norm_num : (0 : ℝ) ≤ 1 / 243)
    rw [← Real.rpow_mul (by norm_num)] at h2
    norm_num at h2
    exact h2
  have h_step_51614 : aux_sym_7357.aux_decl_302 sc 5 ≤ 1 / 4 := by
    rw [aux_sym_6491, Real.rpow_neg aux_sym_4786.le]
    have := inv_anti₀ (by norm_num : (0 : ℝ) < 4) h4
    linarith [show (4 : ℝ)⁻¹ = 1 / 4 by norm_num]
  have hD := MeasureZmodNs3.log_sqrt_le_of_zmod_lem_3 (w := w) aux_sym_9897 h_step_26114 (fun _ : aux_sym_4585 Φ β r => Js) h_step_40858 h_step_6843 h_step_6634 h_step_30366
    h_step_45126 h_step_11182 h_step_51614 (by positivity : (0 : ℝ) ≤ (ρ : ℝ)) le_rfl h_step_10233 h_step_28935
  set X : aux_sym_1797 → aux_sym_5838.Box (fun _ : aux_sym_4585 Φ β r => Q) := fun o => zmodDef_292 (B' o) (Z o) with h_step_47152
  have hX : AuxNs2909 X := AuxNs682.of_zmod_lem_179 h_step_10233 (fun z α => ((z α).val : ZMod Q))
  set ξ := aux_sym_86.aux_sym_201 (fun _ : aux_sym_4585 Φ β r => Q) (some (auxDef_8627 v)) (2 * r : ℝ≥0) (aux_sym_86.zmodNnrealDef_29 (2 * r : ℝ≥0) aux_sym_2506)
    with hξ
  have h_step_42453 : aux_sym_7087 (aux_sym_9018 (β := β) (some (auxDef_8627 v)) Q (AuxStruct302.aux_decl_151 fun x => (J x).toAuxStruct96.toAuxStruct302)) (ξ.smul ρ⁻¹)
      ((ρ⁻¹ : ℝ≥0) * ((aux_sym_3513 β r : ℝ) * aux_sym_7357.aux_decl_302 sc 1 * Real.sqrt (Fintype.card (aux_sym_4585 Φ β r)))) :=
    aux_sym_7087.smul _ (aux_sym_86.of_zmod_nnreal_lem_5 _ _ h_step_36052)
  have hd := h_step_42453 X hX
  set F := aux_sym_9505 w.A.toAuxStruct53 B' with hF
  have hn2 : aux_sym_2804 F ^ 2 = H B' := aux_eq_lem_12804 h_step_11954.1
  have hH : H B' = Fintype.card (aux_sym_4585 Φ β r) * Real.log Q := by
    rw [log_card_eq_lem_8 h_step_11954, Fintype.card_pi, Finset.prod_const, ZMod.card, Finset.card_univ, Nat.cast_pow,
      Real.log_pow]
  have h_step_27243 : aux_sym_2804 F = Real.sqrt (Fintype.card (aux_sym_4585 Φ β r) * Real.log Q) := by
    rw [← hH, ← hn2, Real.sqrt_sq (aux_sym_6881 _)]
  have L := aux_sym_10020.dist_le_lem_5 F ((aux_sym_9018 (β := β) (some (auxDef_8627 v)) Q (AuxStruct302.aux_decl_151 fun x => (J x).toAuxStruct96.toAuxStruct302)).Y X)
    ((ξ.smul ρ⁻¹).Y X)
  rw [aux_sym_10020.aux_sym_876 F, aux_sym_10020.aux_sym_876 F] at L
  have L' := sub_le_iff_le_add'.mp L
  have hx₁ : aux_sym_6129 ((ξ.smul ρ⁻¹).Y X) F = ((ρ⁻¹ : ℝ≥0) : ℝ) * aux_sym_6129 (ξ.Y X) F := aux_sym_1725 _ _ _
  have hρr : ((ρ : ℝ≥0) : ℝ) = (aux_sym_3513 β r : ℝ) := by rw [h_step_44124]; simp
  have hdist : dist ((aux_sym_9018 (β := β) (some (auxDef_8627 v)) Q (AuxStruct302.aux_decl_151 fun x => (J x).toAuxStruct96.toAuxStruct302)).Y X)
      ((ξ.smul ρ⁻¹).Y X) ≤ aux_sym_7357.aux_decl_302 sc 1 * Real.sqrt (Fintype.card (aux_sym_4585 Φ β r)) := by
    refine hd.trans (le_of_eq ?_)
    have hr0 : (aux_sym_3513 β r : ℝ) ≠ 0 := by rw [← hρr]; linarith
    rw [NNReal.coe_inv, hρr]
    field_simp
  set S := Real.sqrt (Fintype.card (aux_sym_4585 Φ β r) * Real.log Q) with h_step_38171
  set M : ℝ := (Fintype.card (aux_sym_4585 Φ β r) : ℝ) with h_step_20107
  set u := sc.T ^ (1 / 2000 : ℝ) with hu
  clear_value S
  clear_value M u
  have hu0 : 0 ≤ u := by rw [hu]; exact Real.rpow_nonneg aux_sym_4786.le _
  have hu2 : u ^ 2 = sc.T ^ (1 / 1000 : ℝ) := by
    rw [hu, ← Real.rpow_natCast, ← Real.rpow_mul aux_sym_4786.le]
    norm_num
  have h_step_35520 : Real.sqrt M * Real.sqrt M = M := Real.mul_self_sqrt aux_sym_7333
  have h_step_35554 : 0 ≤ Real.sqrt M := Real.sqrt_nonneg _
  have h_step_37061 : 1 ≤ Real.sqrt M := by
    have h := Real.sqrt_le_sqrt hM1
    rwa [Real.sqrt_one] at h
  have h_step_7801 : Real.sqrt M ≤ M := by
    calc Real.sqrt M = Real.sqrt M * 1 := by ring
      _ ≤ Real.sqrt M * Real.sqrt M := mul_le_mul_of_nonneg_left h_step_37061 h_step_35554
      _ = M := h_step_35520
  have hS0 : 0 ≤ S := by rw [h_step_38171]; exact Real.sqrt_nonneg _
  have h_step_49971 : S ≤ Real.sqrt M * u := by
    rw [h_step_38171, ← Real.sqrt_sq hu0, ← Real.sqrt_mul aux_sym_7333]
    exact Real.sqrt_le_sqrt (mul_le_mul_of_nonneg_left (h_step_6634.trans_eq hu2.symm) aux_sym_7333)
  have h_step_53591 : aux_sym_7357.aux_decl_302 sc 6 ^ 2 = sc.T ^ (-(2 / 729 : ℝ)) := by
    unfold aux_sym_7357.aux_decl_302
    rw [← Real.rpow_natCast, ← Real.rpow_mul aux_sym_4786.le]
    congr 1
    norm_num
  have h_step_26443 : 0 ≤ aux_sym_7357.aux_decl_302 sc 6 ^ 2 := sq_nonneg _
  have f2 : aux_sym_7357.aux_decl_302 sc 5 * u ≤ aux_sym_7357.aux_decl_302 sc 6 ^ 2 := by
    rw [aux_sym_6491, hu, h_step_53591]; exact aux_le_lem_5569 aux_sym_9572 (by norm_num)
  have aux_sym_2616 : u ≤ aux_sym_7357.aux_decl_302 sc 6 ^ 2 * sc.T := by
    rw [hu, h_step_53591]
    calc sc.T ^ (1 / 2000 : ℝ) ≤ sc.T ^ (-(2 / 729 : ℝ) + 1) :=
          Real.rpow_le_rpow_of_exponent_le aux_sym_9572 (by norm_num)
      _ = sc.T ^ (-(2 / 729 : ℝ)) * sc.T := by rw [Real.rpow_add aux_sym_4786, Real.rpow_one]
  have aux_sym_4735 : aux_sym_7357.aux_decl_302 sc 1 = sc.T ^ (-(1 / 3 : ℝ)) := by unfold aux_sym_7357.aux_decl_302; congr 1; norm_num
  have h_step_4854 : 0 ≤ aux_sym_7357.aux_decl_302 sc 1 := by rw [aux_sym_4735]; exact Real.rpow_nonneg aux_sym_4786.le _
  have aux_sym_9157 : aux_sym_7357.aux_decl_302 sc 1 * u ≤ aux_sym_7357.aux_decl_302 sc 6 ^ 2 := by
    rw [aux_sym_4735, hu, h_step_53591]; exact aux_le_lem_5569 aux_sym_9572 (by norm_num)
  have aux_sym_3991 : 1000 * sc.e * sc.T ≤ aux_sym_7357.aux_decl_302 sc 6 ^ 2 := by
    have he : sc.e ≤ sc.T ^ (-20 : ℝ) := aux_sym_9897.2.2
    have h0 : 1000 * sc.e ≤ sc.T * sc.T ^ (-20 : ℝ) := mul_le_mul h_step_35489 he sc.aux_sym_1729.le aux_sym_4786.le
    have h1 : 1000 * sc.e * sc.T ≤ sc.T * sc.T ^ (-20 : ℝ) * sc.T := mul_le_mul_of_nonneg_right h0 aux_sym_4786.le
    have h2 : sc.T * sc.T ^ (-20 : ℝ) * sc.T = sc.T ^ (-18 : ℝ) := by
      rw [show sc.T * sc.T ^ (-20 : ℝ) * sc.T = sc.T ^ (1 : ℝ) * sc.T ^ (-20 : ℝ) * sc.T ^ (1 : ℝ) by
        rw [Real.rpow_one], ← Real.rpow_add aux_sym_4786, ← Real.rpow_add aux_sym_4786]
      norm_num
    rw [h_step_53591]
    exact h1.trans (h2.le.trans (Real.rpow_le_rpow_of_exponent_le aux_sym_9572 (by norm_num)))
  have a1 : ((ρ⁻¹ : ℝ≥0) : ℝ) * (aux_sym_7357.aux_decl_302 sc 5 * S) ≤ aux_sym_7357.aux_decl_302 sc 6 ^ 2 * M := by
    have hri : ((ρ⁻¹ : ℝ≥0) : ℝ) ≤ 1 := by
      rw [NNReal.coe_inv]; exact inv_le_one_of_one_le₀ h_step_36804
    have aux_sym_9087 : 0 ≤ aux_sym_7357.aux_decl_302 sc 5 * S := mul_nonneg h_step_11182 hS0
    have c1 := mul_le_mul_of_nonneg_right hri aux_sym_9087
    have aux_sym_8407 := mul_le_mul_of_nonneg_left h_step_49971 h_step_11182
    have aux_sym_6691 : Real.sqrt M * (aux_sym_7357.aux_decl_302 sc 5 * u) ≤ Real.sqrt M * aux_sym_7357.aux_decl_302 sc 6 ^ 2 :=
      mul_le_mul_of_nonneg_left f2 h_step_35554
    have aux_sym_5404 : Real.sqrt M * aux_sym_7357.aux_decl_302 sc 6 ^ 2 ≤ M * aux_sym_7357.aux_decl_302 sc 6 ^ 2 := mul_le_mul_of_nonneg_right h_step_7801 h_step_26443
    linarith
  have a2 : Real.sqrt M / sc.T * S ≤ aux_sym_7357.aux_decl_302 sc 6 ^ 2 * M := by
    rw [div_mul_eq_mul_div, div_le_iff₀ aux_sym_4786]
    have aux_sym_8407 := mul_le_mul_of_nonneg_left h_step_49971 h_step_35554
    have aux_sym_6691 : Real.sqrt M * (Real.sqrt M * u) = M * u := by rw [← mul_assoc, h_step_35520]
    have c := mul_le_mul_of_nonneg_left aux_sym_2616 aux_sym_7333
    linarith
  have a3 : 1000 * sc.e * sc.T * M ≤ aux_sym_7357.aux_decl_302 sc 6 ^ 2 * M := mul_le_mul_of_nonneg_right aux_sym_3991 aux_sym_7333
  have aux_sym_6438 : S * (aux_sym_7357.aux_decl_302 sc 1 * Real.sqrt M) ≤ aux_sym_7357.aux_decl_302 sc 6 ^ 2 * M := by
    have aux_sym_8407 : S * (aux_sym_7357.aux_decl_302 sc 1 * Real.sqrt M) ≤ Real.sqrt M * u * (aux_sym_7357.aux_decl_302 sc 1 * Real.sqrt M) :=
      mul_le_mul_of_nonneg_right h_step_49971 (mul_nonneg h_step_4854 h_step_35554)
    have aux_sym_6691 : Real.sqrt M * u * (aux_sym_7357.aux_decl_302 sc 1 * Real.sqrt M) = M * (aux_sym_7357.aux_decl_302 sc 1 * u) := by
      linear_combination (u * aux_sym_7357.aux_decl_302 sc 1) * h_step_35520
    have c := mul_le_mul_of_nonneg_left aux_sym_9157 aux_sym_7333
    linarith
  have h_step_13692 : ((ρ⁻¹ : ℝ≥0) : ℝ) * aux_sym_6129 (ξ.Y X) F ≤
      ((ρ⁻¹ : ℝ≥0) : ℝ) * (aux_sym_7357.aux_decl_302 sc 5 * S) + Real.sqrt M / sc.T * S + 1000 * sc.e * sc.T * M := by
    have h := mul_le_mul_of_nonneg_left hD (NNReal.coe_nonneg (ρ⁻¹))
    have hr : ((ρ⁻¹ : ℝ≥0) : ℝ) * (ρ : ℝ) = 1 := by rw [NNReal.coe_inv]; exact inv_mul_cancel₀ h_step_22640.ne'
    calc ((ρ⁻¹ : ℝ≥0) : ℝ) * aux_sym_6129 (ξ.Y X) F ≤ _ := h
      _ = ((ρ⁻¹ : ℝ≥0) : ℝ) * (aux_sym_7357.aux_decl_302 sc 5 * S) + (((ρ⁻¹ : ℝ≥0) : ℝ) * (ρ : ℝ)) * (Real.sqrt M / sc.T * S) +
          (((ρ⁻¹ : ℝ≥0) : ℝ) * (ρ : ℝ)) * (1000 * sc.e * sc.T * M) := by ring
      _ = _ := by rw [hr]; ring
  have h_step_23904 := mul_le_mul_of_nonneg_left hdist (aux_sym_6881 F)
  rw [h_step_27243] at h_step_23904 L'
  rw [hx₁] at L'
  have hpos := mul_nonneg h_step_26443 aux_sym_7333
  linarith

end aux_sym_10207.AuxNs200.AuxNs6849
