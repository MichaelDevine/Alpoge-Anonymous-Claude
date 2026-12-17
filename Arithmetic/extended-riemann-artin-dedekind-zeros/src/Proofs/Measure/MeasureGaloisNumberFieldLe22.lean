module
public import Proofs.Measure.MeasureGaloisNumberField120
public import Proofs.Metric.PrimeDistNnrealLe4
public import Proofs.Measure.MeasureIntegralGalois13
public import Proofs.Measure.MeasureGaloisNumberFieldLe236
public import Proofs.Measure.MeasureGaloisNumberFieldLe260
public import Proofs.Measure.MeasureGaloisNumberFieldLe83
public import Proofs.Measure.MeasureGaloisNumberFieldEq88
public import Proofs.Measure.MeasureGaloisNumberFieldLe176
public import Proofs.Galois.GaloisNumberFieldDistEqZero2
public import Proofs.Measure.MeasureGaloisNumberFieldEq97
public import Proofs.Measure.MeasureGaloisNumberFieldLe161

@[expose] public section

noncomputable section
open MeasureTheory
open scoped NNReal BigOperators NumberField
namespace aux_sym_10207.AuxNs316
open aux_sym_4249 aux_sym_4249.aux_sym_1256 aux_sym_10020 aux_sym_10033 aux_sym_9833 aux_sym_9833.Field aux_sym_9833.Field.AuxNs305

variable {L : Type} [Field L] [NumberField L] [IsGalois ℚ L]


set_option maxHeartbeats 800000 in
theorem aux_le_lem_6845 : ∃ K : ℝ, 1 ≤ K ∧ ∀ (w : AuxNs1686 L) (sc : AuxStruct286) (g : aux_sym_6503) (c : ℕ) (σ₀ : Type) [Fintype σ₀]
    [DecidableEq σ₀] (h_step_41925 h_step_39495 : Type) [Fintype h_step_41925] [DecidableEq h_step_41925] [Fintype h_step_39495] [DecidableEq h_step_39495] (N : ℕ) [NeZero N]
    (aux_sym_4014 : σ₀ ⊕ Unit → ℕ) [∀ γ, NeZero (aux_sym_4014 γ)] (C : Type) [Fintype C] [DecidableEq C] (cp : FinsetStruct w.toExt)
    (p : aux_sym_360 L) (S : AuxNs2966 w.toAuxStruct6 cp p) (Q : AuxNs4385 w sc g c σ₀ h_step_41925 h_step_39495 N aux_sym_4014 C S),
    aux_sym_6129 (S.aux_sym_27 (Q.xs Q.D.c₀)) (S.aux_sym_27 (Q.us Q.D.c₀)) ≤ aux_sym_6129 Q.auxDef_1458 Q.auxDef_2964 + K * Q.aux_sym_924 ^ K * (Q.aux_sym_10320 + sc.T⁻¹) ^ ((1 : ℝ) / 8) := by
  refine ⟨10 ^ 6, by norm_num, ?_⟩
  intro w sc g c σ₀ aux_sym_7635 aux_sym_4725 h_step_41925 h_step_39495 aux_sym_5959 aux_sym_6145 aux_sym_8537 aux_sym_9517 N aux_sym_8646 aux_sym_4014 aux_sym_8364 C aux_sym_3762 aux_sym_9909 cp p S Q
  classical
  haveI : Fact (p.1.P : ℕ).Prime := ⟨p.1.P.2⟩
  haveI : Nonempty C := ⟨Q.D.c₀⟩
  have h_step_49552 : (100 : ℝ) ≤ sc.T := sc.aux_sym_5686
  have aux_sym_9572 : (1 : ℝ) ≤ sc.T := by linarith
  have aux_sym_4786 : 0 < sc.T := by linarith
  have h_step_45916 : 0 < g.β := g.fld_2271
  have h_step_10953 : 1 ≤ g.β := by
    obtain ⟨-, ⟨⟨-, -, h3, -⟩, -⟩⟩ := Q.D.aux_sym_7415
    exact (one_le_pow₀ aux_sym_9572).trans h3
  have aux_sym_1266 : 1 ≤ Q.aux_sym_924 := Q.fld_1782
  obtain ⟨x, hx⟩ : ∃ x : ℝ, x = sc.T⁻¹ := ⟨_, rfl⟩
  have hx0 : 0 < x := by rw [hx]; exact inv_pos.2 aux_sym_4786
  have hx1 : x ≤ 1 := by rw [hx]; exact inv_le_one_of_one_le₀ aux_sym_9572
  have h_step_14262 : x * sc.T = 1 := by rw [hx]; exact inv_mul_cancel₀ aux_sym_4786.ne'
  have h_step_2415 : ∀ k : ℕ, sc.T ^ (-(k : ℤ)) = x ^ k := fun k => by
    rw [zpow_neg, zpow_natCast, hx, inv_pow]
  have hZT : Q.aux_sym_924 ≤ sc.T ^ 2 := by
    have h1 := Q.fld_2578
    have h2 : sc.T ^ ((1 : ℝ) / 10) ≤ sc.T ^ (2 : ℝ) :=
      Real.rpow_le_rpow_of_exponent_le aux_sym_9572 (by norm_num)
    rw [Real.rpow_two] at h2
    linarith
  obtain ⟨A, hA⟩ : ∃ A : ℝ, A = ((p.1.P : ℕ) : ℝ) ^ Q.b := ⟨_, rfl⟩
  obtain ⟨A', hA'⟩ : ∃ A' : ℝ, A' = ((p.1.P : ℕ) : ℝ) ^ Q.b' := ⟨_, rfl⟩
  have hP1 : (1 : ℝ) ≤ ((p.1.P : ℕ) : ℝ) := by exact_mod_cast p.1.P.2.one_lt.le
  have hA1 : 1 ≤ A := by rw [hA]; exact one_le_pow₀ hP1
  have h_step_50050 : 1 ≤ A' := by rw [hA']; exact one_le_pow₀ hP1
  have h_step_7981 : A ≤ Q.aux_sym_924 ^ 3 := by rw [hA]; exact Q.pow_le.1
  have h_step_975 : A' ≤ Q.aux_sym_924 ^ 3 := by rw [hA']; exact Q.pow_le.2
  have h_step_54585 : ((((p.1.P : ℕ) ^ Q.b : ℕ)) : ℝ) = A := by rw [hA]; push_cast; ring
  have h_step_10045 : ((((p.1.P : ℕ) ^ Q.b' : ℕ)) : ℝ) = A' := by rw [hA']; push_cast; ring
  have hnpos : 0 < (p.1.P : ℕ) ^ Q.b := pow_pos p.1.P.2.pos _
  have h_step_17074 : 0 < (p.1.P : ℕ) ^ Q.b' := pow_pos p.1.P.2.pos _
  have hcoe : ∀ Lv : ℝ≥0, ((Lv / ((((p.1.P : ℕ) ^ Q.b : ℕ)) : ℝ≥0) : ℝ≥0) : ℝ) = Lv / A := fun Lv => by
    rw [NNReal.coe_div, NNReal.coe_natCast, h_step_54585]
  have h_step_21867 : ∀ Lv : ℝ≥0, ((Lv / ((((p.1.P : ℕ) ^ Q.b' : ℕ)) : ℝ≥0) : ℝ≥0) : ℝ) = Lv / A' := fun Lv => by
    rw [NNReal.coe_div, NNReal.coe_natCast, h_step_10045]
  have h_step_50615 : ∀ s z, AuxNs4528.aux_sym_281 s (((((p.1.P : ℕ) ^ Q.b : ℕ)) : ℝ≥0) • z) Q.auxDef_1458 =
      ((((p.1.P : ℕ) ^ Q.b : ℕ)) : ℝ) * AuxNs4528.aux_sym_281 ((primeDef_6 p.1.P).up Q.b s) z Q.D.auxDef_261 := fun s z => by
    rw [(Q.aux_lem_31313 s z).1]; push_cast; ring
  have h_step_49499 : ∀ s z, AuxNs4528.aux_sym_281 s (((((p.1.P : ℕ) ^ Q.b' : ℕ)) : ℝ≥0) • z) Q.auxDef_2964 =
      ((((p.1.P : ℕ) ^ Q.b' : ℕ)) : ℝ) * AuxNs4528.aux_sym_281 ((primeDef_6 p.1.P).up Q.b' s) z Q.E.auxDef_261 := fun s z => by
    rw [(Q.aux_lem_31313 s z).2]; push_cast; ring
  have h_step_44928 := Q.D.aux_sym_4805
  have h_step_19628 := Q.D.lo_le
  have h_step_5325 := Q.D.aux_sym_6003
  have h_step_47149 := Q.E.aux_sym_4805
  have h_step_29637 := Q.E.lo_le
  have h_step_40074 := Q.E.aux_sym_6003
  obtain ⟨h_step_15029, h_step_39330⟩ : ∃ r : ℝ, r = max (A * Q.D.hi) (A' * Q.E.hi) := ⟨_, rfl⟩
  obtain ⟨h_step_19125, h_step_20853⟩ : ∃ r : ℝ, r = min (A * Q.D.lo) (A' * Q.E.lo) := ⟨_, rfl⟩
  obtain ⟨h_step_24184, h_step_31134⟩ : ∃ r : ℝ, r = g.β * min A A' := ⟨_, rfl⟩
  have h_step_50422 : 1 ≤ min A A' := le_min hA1 h_step_50050
  have h_step_3001 : min A A' ≤ A := min_le_left _ _
  have h_step_42881 : min A A' ≤ A' := min_le_right _ _
  have h_step_11065 : A * Q.D.hi ≤ h_step_15029 := h_step_39330 ▸ le_max_left _ _
  have h_step_8480 : A' * Q.E.hi ≤ h_step_15029 := h_step_39330 ▸ le_max_right _ _
  have h_step_19142 : h_step_19125 ≤ A * Q.D.lo := h_step_20853 ▸ min_le_left _ _
  have h_step_11381 : h_step_19125 ≤ A' * Q.E.lo := h_step_20853 ▸ min_le_right _ _
  have h_step_4378 : g.β * A ≤ A * Q.D.lo := by
    rw [mul_comm A]; exact mul_le_mul_of_nonneg_right h_step_44928 (by linarith)
  have h_step_2241 : g.β * A' ≤ A' * Q.E.lo := by
    rw [mul_comm A']; exact mul_le_mul_of_nonneg_right h_step_47149 (by linarith)
  have h_step_25693 : g.β ≤ h_step_19125 := by
    rw [h_step_20853]
    exact le_min ((le_mul_of_one_le_right h_step_45916.le hA1).trans h_step_4378)
      ((le_mul_of_one_le_right h_step_45916.le h_step_50050).trans h_step_2241)
  have h_step_17811 : g.β ≤ h_step_24184 := by rw [h_step_31134]; exact le_mul_of_one_le_right h_step_45916.le h_step_50422
  have h_step_16024 : h_step_24184 ≤ h_step_19125 := by
    rw [h_step_31134, h_step_20853]
    exact le_min ((mul_le_mul_of_nonneg_left h_step_3001 h_step_45916.le).trans h_step_4378)
      ((mul_le_mul_of_nonneg_left h_step_42881 h_step_45916.le).trans h_step_2241)
  have h_step_17609 : h_step_24184 ≤ g.β * A := by rw [h_step_31134]; exact mul_le_mul_of_nonneg_left h_step_3001 h_step_45916.le
  have h_step_11150 : h_step_24184 ≤ g.β * A' := by rw [h_step_31134]; exact mul_le_mul_of_nonneg_left h_step_42881 h_step_45916.le
  have h_step_55848 : h_step_15029 ≤ g.β * Q.aux_sym_924 := by
    rw [h_step_39330, hA, hA']
    exact max_le Q.fld_2477.1 Q.fld_2477.2
  have h_step_33013 : h_step_15029 ≤ g.β * sc.T ^ 2 := h_step_55848.trans (mul_le_mul_of_nonneg_left hZT h_step_45916.le)
  have h_step_10817 : h_step_15029 ≤ Fintype.card C / 2 * h_step_19125 := by
    rw [h_step_39330, h_step_20853, hA, hA']
    exact Q.wide
  have h_step_45186 : 0 < h_step_19125 := by linarith
  have h_step_43712 : 0 < h_step_15029 := lt_of_lt_of_le (mul_pos (by linarith) (by linarith)) h_step_11065
  have h_step_52179 : 0 < h_step_24184 := by linarith
  obtain ⟨HI, h_step_17295⟩ : ∃ t : ℝ≥0, (t : ℝ) = h_step_15029 := ⟨h_step_15029.toNNReal, Real.coe_toNNReal _ h_step_43712.le⟩
  obtain ⟨aux_sym_2277, h_step_2616⟩ : ∃ t : ℝ≥0, (t : ℝ) = h_step_19125 := ⟨h_step_19125.toNNReal, Real.coe_toNNReal _ h_step_45186.le⟩
  obtain ⟨a₀, h_step_13128⟩ : ∃ t : ℝ≥0, (t : ℝ) = h_step_24184 := ⟨h_step_24184.toNNReal, Real.coe_toNNReal _ h_step_52179.le⟩
  obtain ⟨δ, h_step_53108⟩ : ∃ t : ℝ≥0, (t : ℝ) = x ^ 2 := ⟨(x ^ 2).toNNReal, Real.coe_toNNReal _ (by positivity)⟩
  obtain ⟨aux_sym_3759, aux_sym_6804⟩ : ∃ r : ℝ, r = aux_sym_2804 (S.aux_sym_27 (Q.xs Q.D.c₀)) ^ 2 := ⟨_, rfl⟩
  obtain ⟨aux_sym_7338, h_step_23455⟩ : ∃ r : ℝ, r = aux_sym_2804 (S.aux_sym_27 (Q.us Q.D.c₀)) ^ 2 := ⟨_, rfl⟩
  have h_step_39539 : aux_sym_3759 ≤ Q.aux_sym_924 := aux_sym_6804 ▸ Q.aux_sym_9458.1
  have h_step_33660 : aux_sym_7338 ≤ Q.aux_sym_924 := h_step_23455 ▸ Q.aux_sym_9458.2.1
  have h_step_55042 : 0 ≤ aux_sym_2804 (S.aux_sym_27 (Q.xs Q.D.c₀)) := dist_nonneg
  have h_step_53406 : 0 ≤ aux_sym_2804 (S.aux_sym_27 (Q.us Q.D.c₀)) := dist_nonneg
  have hnx : aux_sym_2804 (S.aux_sym_27 (Q.xs Q.D.c₀)) ≤ Q.aux_sym_924 := MeasureGaloisNs206.aux_le_lem_2730 h_step_55042 Q.aux_sym_9458.1 aux_sym_1266
  have h_step_13830 : aux_sym_2804 (S.aux_sym_27 (Q.us Q.D.c₀)) ≤ Q.aux_sym_924 := MeasureGaloisNs206.aux_le_lem_2730 h_step_53406 Q.aux_sym_9458.2.1 aux_sym_1266
  obtain ⟨o, ho⟩ : ∃ r : ℝ, r = h_step_24184 * (Q.aux_sym_924 + 1) * x ^ 8 + 20 * Q.aux_sym_924 ^ 3 * g.β * x ^ 20 := ⟨_, rfl⟩
  obtain ⟨o₁, ho₁⟩ : ∃ r : ℝ, r = (Q.aux_sym_924 + 1) * x ^ 8 := ⟨_, rfl⟩
  have h_step_43265 : Q.D.o = 20 * g.β * x ^ 20 := by
    unfold aux_sym_2505.o
    rw [show (-20 : ℤ) = -((20 : ℕ) : ℤ) by norm_num, h_step_2415]
  have h_step_50586 : Q.E.o = 20 * g.β * x ^ 20 := by
    unfold aux_sym_2505.o
    rw [show (-20 : ℤ) = -((20 : ℕ) : ℤ) by norm_num, h_step_2415]
  have h_step_44833 : sc.T ^ (-8 : ℤ) = x ^ 8 := by rw [show (-8 : ℤ) = -((8 : ℕ) : ℤ) by norm_num, h_step_2415]
  have h_step_52626 : 1 ≤ Q.aux_sym_924 ^ 3 := one_le_pow₀ aux_sym_1266
  have h_step_11988 : 0 ≤ x ^ 20 := by positivity
  have h_step_23563 : 0 ≤ x ^ 8 := by positivity
  have h_step_45615 : 0 ≤ Q.D.o := by rw [h_step_43265]; positivity
  have h_step_16611 : 0 ≤ Q.E.o := by rw [h_step_50586]; positivity
  have h_step_6825 : A * Q.D.o ≤ o := by
    rw [h_step_43265, ho]
    have h1 : A * (20 * g.β * x ^ 20) ≤ Q.aux_sym_924 ^ 3 * (20 * g.β * x ^ 20) :=
      mul_le_mul_of_nonneg_right h_step_7981 (by positivity)
    have h2 : 0 ≤ h_step_24184 * (Q.aux_sym_924 + 1) * x ^ 8 := by positivity
    linarith
  have h_step_48204 : A' * Q.E.o ≤ o := by
    rw [h_step_50586, ho]
    have h1 : A' * (20 * g.β * x ^ 20) ≤ Q.aux_sym_924 ^ 3 * (20 * g.β * x ^ 20) :=
      mul_le_mul_of_nonneg_right h_step_975 (by positivity)
    have h2 : 0 ≤ h_step_24184 * (Q.aux_sym_924 + 1) * x ^ 8 := by positivity
    linarith
  have h_step_52362 : Q.D.o ≤ o := le_trans (le_mul_of_one_le_left h_step_45615 hA1) h_step_6825
  have h_step_29386 : Q.E.o ≤ o := le_trans (le_mul_of_one_le_left h_step_16611 h_step_50050) h_step_48204
  have h_step_6475 : 0 ≤ o := le_trans h_step_45615 h_step_52362
  have h_step_44402 : 0 ≤ o₁ := by rw [ho₁]; positivity
  have hh : ∀ v, Real.log (1 + NumberField.house (Q.D.ul v : L)) ≤ sc.T ^ 2 := fun v =>
    MeasureGaloisNs206.log_le_lem_355 h_step_49552 (NumberField.house_nonneg _) (Q.D.aux_sym_7599 v)
  have h_step_6368 : ∀ v v', Q.E.aux_sym_7877.τ • Q.D.ul v ≠ (Q.E.cur.cN v' : 𝓞 L) := by
    intro v v'
    have := Q.E.off v v'
    rwa [Q.aux_sym_7830] at this
  have h_step_12402 : ∀ v, Q.E.aux_sym_3073 v = Q.D.aux_sym_3073 v := fun v => by
    unfold aux_sym_2505.aux_sym_3073
    rw [Q.X_eq, Q.aux_sym_7830, Q.aux_sym_8968]
  have h_step_46867 : ∀ v, Q.E.aux_sym_7528 (fun o => (Q.E.aux_sym_3073 v o, Q.E.aux_sym_7877.T₀ o)) =
      Q.D.aux_sym_7528 (fun o => (Q.D.aux_sym_3073 v o, Q.D.aux_sym_7877.T₀ o)) := fun v => by
    show S.aux_sym_7528 _ = S.aux_sym_7528 _
    rw [h_step_12402, Q.fld_2483]
  have h_step_40983 : Q.E.aux_sym_7528 Q.E.Y = Q.D.aux_sym_7528 Q.D.Y := by
    show S.aux_sym_7528 _ = S.aux_sym_7528 _
    rw [Q.aux_sym_8968]
  obtain ⟨B, hB, h_step_19063, aux_sym_903⟩ := MeasureGaloisNs75.aux_eq_lem_2462 Q.D
  have hB' : B.Is fun o => (Q.E.aux_sym_7877.X o, Q.E.aux_sym_7877.T₀ o, Q.E.Y o) := by
    rw [Q.X_eq, Q.fld_2483, Q.aux_sym_8968]; exact hB
  choose aux_sym_8367 aux_sym_4750 using Q.aux_eq_lem_15677
  have hinj : Function.Injective fun v => ((aux_sym_8367 v : aux_sym_7243 p.1.P) : OnePoint (aux_sym_7243 p.1.P)) := by
    intro a a' h
    have h1 : Q.D.aux_sym_283 a = Q.D.aux_sym_283 a' := by rw [← (aux_sym_4750 a).1, ← (aux_sym_4750 a').1]; exact congrArg _ h
    exact Q.D.inj (OnePoint.coe_injective h1)
  obtain ⟨aux_sym_6713, hleft⟩ : ∃ aux_sym_6713 : OnePoint (aux_sym_7243 p.1.P) → C,
      ∀ v, aux_sym_6713 ((aux_sym_8367 v : aux_sym_7243 p.1.P) : OnePoint (aux_sym_7243 p.1.P)) = v :=
    ⟨Function.invFun _, Function.leftInverse_invFun hinj⟩
  obtain ⟨V, hV⟩ : ∃ V : Finset (OnePoint (aux_sym_7243 p.1.P)),
      V = Finset.univ.image fun v => ((aux_sym_8367 v : aux_sym_7243 p.1.P) : OnePoint (aux_sym_7243 p.1.P)) := ⟨_, rfl⟩
  have h_step_35401 : (OnePoint.infty : OnePoint (aux_sym_7243 p.1.P)) ∉ V := by
    rw [hV]; simp
  have hcard : V.card = Fintype.card C := by
    rw [hV, Finset.card_image_of_injective _ hinj, Finset.card_univ]
  have hq : 1 ≤ V.card := by rw [hcard]; exact Fintype.card_pos
  have h_step_35839 : (HI : ℝ) ≤ V.card * aux_sym_2277 / 2 := by
    rw [h_step_17295, h_step_2616, hcard]; linarith
  obtain ⟨Fs, h_step_31021⟩ : ∃ Fs : OnePoint (aux_sym_7243 p.1.P) → S.R.F,
      Fs = fun z => Q.D.aux_sym_7528 (fun o => (Q.D.aux_sym_3073 (aux_sym_6713 z) o, Q.D.aux_sym_7877.T₀ o)) := ⟨_, rfl⟩
  obtain ⟨Φ, h_step_48962⟩ : ∃ Φ : OnePoint (aux_sym_7243 p.1.P) → S.R.F, Φ = fun z => S.aux_sym_27 (Q.xs (aux_sym_6713 z)) := ⟨_, rfl⟩
  obtain ⟨aux_sym_10153, h_step_48471⟩ : ∃ aux_sym_10153 : OnePoint (aux_sym_7243 p.1.P) → S.R.F, aux_sym_10153 = fun z => S.aux_sym_27 (Q.us (aux_sym_6713 z)) := ⟨_, rfl⟩
  have hFs : ∀ z ∈ V, Q.D.aux_sym_7528 Q.D.Y ⊞₂ Fs z = S.aux_sym_27 (B.top w.W) := by
    intro z hz
    rw [hV] at hz
    obtain ⟨v, -, rfl⟩ := Finset.mem_image.1 hz
    simp only [h_step_31021, hleft]
    exact aux_sym_903 v
  have hΦ : ∀ z ∈ V, aux_sym_2804 (Φ z) ^ 2 = aux_sym_3759 := by
    intro z hz
    rw [hV] at hz
    obtain ⟨v, -, rfl⟩ := Finset.mem_image.1 hz
    simp only [h_step_48962, hleft, aux_sym_6804, Q.aux_sym_7192 v]
  have hu : ∀ z ∈ V, aux_sym_2804 (aux_sym_10153 z) ^ 2 = aux_sym_7338 := by
    intro z hz
    rw [hV] at hz
    obtain ⟨v, -, rfl⟩ := Finset.mem_image.1 hz
    simp only [h_step_48471, hleft, h_step_23455, Q.aux_sym_10794 v]
  have he : ∀ z ∈ V, aux_sym_6129 (S.aux_sym_27 (Q.xs Q.D.c₀)) (S.aux_sym_27 (Q.us Q.D.c₀)) ≤ aux_sym_6129 (Φ z) (aux_sym_10153 z) := by
    intro z hz
    rw [hV] at hz
    obtain ⟨v, -, rfl⟩ := Finset.mem_image.1 hz
    simp only [h_step_48962, h_step_48471, hleft]
    exact le_of_eq (Q.aux_sym_4277 v).symm
  have h_step_15142 : aux_sym_2804 Q.auxDef_1458 ^ 2 ≤ aux_sym_3759 + o₁ := by
    obtain ⟨V₀, h_step_47763, hpr, aux_sym_6778⟩ := Q.fld_833 Q.D.c₀
    have h := Q.D.le_of_number_field_log_lem_2 (Q.D.ul Q.D.c₀) (Q.D.off Q.D.c₀) (hh Q.D.c₀) V₀ h_step_47763 hpr _ aux_sym_6778
    rw [(Q.aux_eq_lem_13319 (S.aux_sym_27 (Q.xs Q.D.c₀))).1, aux_sym_6804, ho₁]
    rw [h_step_44833] at h
    have h2 : (aux_sym_2804 (S.aux_sym_27 (Q.xs Q.D.c₀)) + 1) * x ^ 8 ≤ (Q.aux_sym_924 + 1) * x ^ 8 :=
      mul_le_mul_of_nonneg_right (by linarith) h_step_23563
    linarith
  have h_step_24164 : aux_sym_2804 Q.auxDef_2964 ^ 2 ≤ aux_sym_7338 + o₁ := by
    obtain ⟨V₀, h_step_47763, hpr, aux_sym_6778⟩ := Q.fld_2148 Q.D.c₀
    have h := Q.E.le_of_number_field_log_lem_2 (Q.D.ul Q.D.c₀) (h_step_6368 Q.D.c₀) (hh Q.D.c₀) V₀ h_step_47763 hpr _ aux_sym_6778
    rw [(Q.aux_eq_lem_13319 (S.aux_sym_27 (Q.us Q.D.c₀))).2.1, h_step_23455, ho₁]
    rw [h_step_44833] at h
    have h2 : (aux_sym_2804 (S.aux_sym_27 (Q.us Q.D.c₀)) + 1) * x ^ 8 ≤ (Q.aux_sym_924 + 1) * x ^ 8 :=
      mul_le_mul_of_nonneg_right (by linarith) h_step_23563
    linarith
  have h_step_32602 : (HI : ℝ) * Q.D.aux_sym_1612 - o ≤ AuxNs4528.aux_sym_281 OnePoint.infty (HI • Q.D.aux_sym_7528 Q.D.Y) Q.auxDef_1458 - Q.auxDef_1458.aux_sym_92 := by
    have ht := hcoe HI
    rw [h_step_17295] at ht
    have h_step_45304 : 1 ≤ Q.D.hi := by linarith
    have h1 : (1 : ℝ≥0) ≤ HI / ((((p.1.P : ℕ) ^ Q.b : ℕ)) : ℝ≥0) := by
      rw [← NNReal.coe_le_coe, ht, NNReal.coe_one, le_div_iff₀ (by linarith), one_mul]
      exact (le_mul_of_one_le_right (by linarith) h_step_45304).trans h_step_11065
    have h2 : Q.D.hi ≤ ((HI / ((((p.1.P : ℕ) ^ Q.b : ℕ)) : ℝ≥0) : ℝ≥0) : ℝ) := by
      rw [ht, le_div_iff₀ (by linarith)]; linarith
    have h3 : ((HI / ((((p.1.P : ℕ) ^ Q.b : ℕ)) : ℝ≥0) : ℝ≥0) : ℝ) ≤ g.β * sc.T ^ 2 := by
      rw [ht, div_le_iff₀ (by linarith)]
      exact h_step_33013.trans (le_mul_of_one_le_right (by positivity) hA1)
    have hc := Q.D.le_of_nnreal_lem_193 _ h1 h2 h3
    have hl := MeasureGaloisNs206.le_of_nnreal_lem_174 _ hnpos _ h_step_50615 (s := OnePoint.infty) (aux_sym_9833.Field.AuxNs6869.aux_eq_lem_11389 (p.1.P : ℕ) Q.b)
      (Q.D.aux_sym_7528 Q.D.Y) HI Q.D.aux_sym_1612 (Q.D.o - Q.D.auxDef_261.aux_sym_92) (by linarith)
    rw [h_step_54585] at hl
    have aux_sym_4448 : Q.auxDef_1458.aux_sym_92 = A * Q.D.auxDef_261.aux_sym_92 := by rw [hA]; exact Q.aux_eq_lem_834.1
    rw [aux_sym_4448]
    linarith
  have h_step_14870 : (HI : ℝ) * Q.E.aux_sym_1612 - o ≤ AuxNs4528.aux_sym_281 OnePoint.infty (HI • Q.D.aux_sym_7528 Q.D.Y) Q.auxDef_2964 - Q.auxDef_2964.aux_sym_92 := by
    have ht := h_step_21867 HI
    rw [h_step_17295] at ht
    have h_step_37142 : 1 ≤ Q.E.hi := by linarith
    have h1 : (1 : ℝ≥0) ≤ HI / ((((p.1.P : ℕ) ^ Q.b' : ℕ)) : ℝ≥0) := by
      rw [← NNReal.coe_le_coe, ht, NNReal.coe_one, le_div_iff₀ (by linarith), one_mul]
      exact (le_mul_of_one_le_right (by linarith) h_step_37142).trans h_step_8480
    have h2 : Q.E.hi ≤ ((HI / ((((p.1.P : ℕ) ^ Q.b' : ℕ)) : ℝ≥0) : ℝ≥0) : ℝ) := by
      rw [ht, le_div_iff₀ (by linarith)]; linarith
    have h3 : ((HI / ((((p.1.P : ℕ) ^ Q.b' : ℕ)) : ℝ≥0) : ℝ≥0) : ℝ) ≤ g.β * sc.T ^ 2 := by
      rw [ht, div_le_iff₀ (by linarith)]
      exact h_step_33013.trans (le_mul_of_one_le_right (by positivity) h_step_50050)
    have hc := Q.E.le_of_nnreal_lem_193 _ h1 h2 h3
    rw [h_step_40983] at hc
    have hl := MeasureGaloisNs206.le_of_nnreal_lem_174 _ h_step_17074 _ h_step_49499 (s := OnePoint.infty) (aux_sym_9833.Field.AuxNs6869.aux_eq_lem_11389 (p.1.P : ℕ) Q.b')
      (Q.D.aux_sym_7528 Q.D.Y) HI Q.E.aux_sym_1612 (Q.E.o - Q.E.auxDef_261.aux_sym_92) (by linarith)
    rw [h_step_10045] at hl
    have aux_sym_4448 : Q.auxDef_2964.aux_sym_92 = A' * Q.E.auxDef_261.aux_sym_92 := by rw [hA']; exact Q.aux_eq_lem_834.2
    rw [aux_sym_4448]
    linarith
  have h_step_55036 : ∀ z ∈ V, (aux_sym_2277 : ℝ) * Q.D.aux_sym_1718 - o ≤ AuxNs4528.aux_sym_281 z (aux_sym_2277 • Fs z) Q.auxDef_1458 := by
    intro z hz
    rw [hV] at hz
    obtain ⟨v, -, rfl⟩ := Finset.mem_image.1 hz
    simp only [h_step_31021, hleft]
    have ht := hcoe aux_sym_2277
    rw [h_step_2616] at ht
    have h1 : ((aux_sym_2277 / ((((p.1.P : ℕ) ^ Q.b : ℕ)) : ℝ≥0) : ℝ≥0) : ℝ) ≤ Q.D.lo := by
      rw [ht, div_le_iff₀ (by linarith)]; linarith
    have hc := Q.D.le_of_nnreal_lem_50 v _ h1
    have hl := MeasureGaloisNs206.le_of_nnreal_lem_174 _ hnpos _ h_step_50615 (aux_sym_4750 v).1 _ aux_sym_2277 Q.D.aux_sym_1718 Q.D.o hc
    rw [h_step_54585] at hl
    linarith
  have h_step_56184 : ∀ z ∈ V, (aux_sym_2277 : ℝ) * Q.E.aux_sym_1718 - o ≤ AuxNs4528.aux_sym_281 z (aux_sym_2277 • Fs z) Q.auxDef_2964 := by
    intro z hz
    rw [hV] at hz
    obtain ⟨v, -, rfl⟩ := Finset.mem_image.1 hz
    simp only [h_step_31021, hleft]
    have ht := h_step_21867 aux_sym_2277
    rw [h_step_2616] at ht
    have h1 : ((aux_sym_2277 / ((((p.1.P : ℕ) ^ Q.b' : ℕ)) : ℝ≥0) : ℝ≥0) : ℝ) ≤ Q.E.lo := by
      rw [ht, div_le_iff₀ (by linarith)]; linarith
    have hc := Q.E.le_of_nnreal_lem_50 v _ h1
    rw [h_step_46867 v] at hc
    have hl := MeasureGaloisNs206.le_of_nnreal_lem_174 _ h_step_17074 _ h_step_49499 (aux_sym_4750 v).2 _ aux_sym_2277 Q.E.aux_sym_1718 Q.E.o hc
    rw [h_step_10045] at hl
    linarith
  have h_step_48055 : ∀ z ∈ V, ((δ * a₀ : ℝ≥0) : ℝ) * aux_sym_3759 - o ≤ AuxNs4528.aux_sym_281 z ((δ * a₀) • Φ z) Q.auxDef_1458 := by
    intro z hz
    rw [hV] at hz
    obtain ⟨v, -, rfl⟩ := Finset.mem_image.1 hz
    simp only [h_step_48962, hleft]
    obtain ⟨V₀, h_step_47763, hpr, aux_sym_6778⟩ := Q.fld_833 v
    have ht := hcoe (δ * a₀)
    have aux_sym_7163 : ((δ * a₀ : ℝ≥0) : ℝ) = x ^ 2 * h_step_24184 := by rw [NNReal.coe_mul, h_step_53108, h_step_13128]
    rw [aux_sym_7163] at ht
    have hx2 : x ^ 2 ≤ 1 := pow_le_one₀ hx0.le hx1
    have h1 : ((δ * a₀ / ((((p.1.P : ℕ) ^ Q.b : ℕ)) : ℝ≥0) : ℝ≥0) : ℝ) ≤ Q.D.aux_sym_7877.aux_sym_998 := by
      rw [ht, Q.fld_974, div_le_iff₀ (by linarith)]
      exact (mul_le_of_le_one_left h_step_52179.le hx2).trans h_step_17609
    have hc := Q.D.le_of_number_field_log_lem_3 (Q.D.ul v) (Q.D.off v) (hh v) v rfl V₀ h_step_47763 hpr (Q.xs v) aux_sym_6778 _ h1
    rw [Q.aux_sym_7192 v, h_step_44833, ← aux_sym_6804] at hc
    have hl := MeasureGaloisNs206.le_of_nnreal_lem_174 _ hnpos _ h_step_50615 (aux_sym_4750 v).1 _ (δ * a₀) aux_sym_3759
      (((δ * a₀ / ((((p.1.P : ℕ) ^ Q.b : ℕ)) : ℝ≥0) : ℝ≥0) : ℝ) * (aux_sym_2804 (S.aux_sym_27 (Q.xs Q.D.c₀)) + 1) * x ^ 8)
      (by linarith)
    rw [h_step_54585, ht, aux_sym_7163] at hl
    rw [aux_sym_7163]
    have hE : A * (x ^ 2 * h_step_24184 / A * (aux_sym_2804 (S.aux_sym_27 (Q.xs Q.D.c₀)) + 1) * x ^ 8) =
        x ^ 2 * h_step_24184 * (aux_sym_2804 (S.aux_sym_27 (Q.xs Q.D.c₀)) + 1) * x ^ 8 := by
      field_simp
    have hb : x ^ 2 * h_step_24184 * (aux_sym_2804 (S.aux_sym_27 (Q.xs Q.D.c₀)) + 1) * x ^ 8 ≤ h_step_24184 * (Q.aux_sym_924 + 1) * x ^ 8 := by
      have h5 : x ^ 2 * (aux_sym_2804 (S.aux_sym_27 (Q.xs Q.D.c₀)) + 1) ≤ Q.aux_sym_924 + 1 :=
        (mul_le_of_le_one_left (by linarith) hx2).trans (by linarith)
      have aux_sym_10106 := mul_le_mul_of_nonneg_left h5 (mul_nonneg h_step_52179.le h_step_23563)
      linarith
    have ho' : h_step_24184 * (Q.aux_sym_924 + 1) * x ^ 8 ≤ o := by
      rw [ho]
      have : 0 ≤ 20 * Q.aux_sym_924 ^ 3 * g.β * x ^ 20 := by positivity
      linarith
    linarith
  have h_step_10903 : ∀ z ∈ V, (a₀ : ℝ) * aux_sym_7338 - o ≤ AuxNs4528.aux_sym_281 z (a₀ • aux_sym_10153 z) Q.auxDef_2964 := by
    intro z hz
    rw [hV] at hz
    obtain ⟨v, -, rfl⟩ := Finset.mem_image.1 hz
    simp only [h_step_48471, hleft]
    obtain ⟨V₀, h_step_47763, hpr, aux_sym_6778⟩ := Q.fld_2148 v
    have ht := h_step_21867 a₀
    rw [h_step_13128] at ht
    have h1 : ((a₀ / ((((p.1.P : ℕ) ^ Q.b' : ℕ)) : ℝ≥0) : ℝ≥0) : ℝ) ≤ Q.E.aux_sym_7877.aux_sym_998 := by
      rw [ht, Q.fld_533, div_le_iff₀ (by linarith)]; linarith
    have hc := Q.E.le_of_number_field_log_lem_3 (Q.D.ul v) (h_step_6368 v) (hh v) v (by rw [Q.aux_sym_7830]) V₀ h_step_47763 hpr (Q.us v) aux_sym_6778 _ h1
    rw [Q.aux_sym_10794 v, h_step_44833, ← h_step_23455] at hc
    have hl := MeasureGaloisNs206.le_of_nnreal_lem_174 _ h_step_17074 _ h_step_49499 (aux_sym_4750 v).2 _ a₀ aux_sym_7338
      (((a₀ / ((((p.1.P : ℕ) ^ Q.b' : ℕ)) : ℝ≥0) : ℝ≥0) : ℝ) * (aux_sym_2804 (S.aux_sym_27 (Q.us Q.D.c₀)) + 1) * x ^ 8)
      (by linarith)
    rw [h_step_10045, ht] at hl
    have hE : A' * (h_step_24184 / A' * (aux_sym_2804 (S.aux_sym_27 (Q.us Q.D.c₀)) + 1) * x ^ 8) =
        h_step_24184 * (aux_sym_2804 (S.aux_sym_27 (Q.us Q.D.c₀)) + 1) * x ^ 8 := by
      field_simp
    have hb : h_step_24184 * (aux_sym_2804 (S.aux_sym_27 (Q.us Q.D.c₀)) + 1) * x ^ 8 ≤ h_step_24184 * (Q.aux_sym_924 + 1) * x ^ 8 := by
      have h5 : aux_sym_2804 (S.aux_sym_27 (Q.us Q.D.c₀)) + 1 ≤ Q.aux_sym_924 + 1 := by linarith
      have aux_sym_10106 := mul_le_mul_of_nonneg_left h5 (mul_nonneg h_step_52179.le h_step_23563)
      linarith
    have ho' : h_step_24184 * (Q.aux_sym_924 + 1) * x ^ 8 ≤ o := by
      rw [ho]
      have : 0 ≤ 20 * Q.aux_sym_924 ^ 3 * g.β * x ^ 20 := by positivity
      linarith
    linarith
  have h_step_20325 : ∀ m : ℝ, 0 ≤ m → h_step_15029 * (m / (g.β * sc.T ^ 2)) ≤ m := fun m hm => by
    rw [← mul_div_assoc]
    exact div_le_of_le_mul₀ (by positivity) hm (by rw [mul_comm]; exact mul_le_mul_of_nonneg_left h_step_33013 hm)
  have h_step_42460 : -(HI : ℝ) * (Q.D.aux_sym_1718 + Q.D.aux_sym_1612) - o ≤
      (HI : ℝ) * aux_sym_6129 Q.auxDef_1458 (AuxNs4528.aux_sym_2745 (primeDef_6 p.1.P) (S.aux_sym_27 (B.aux_sym_191 w.W))) := by
    have hneg := Q.D.aux_le_lem_6281 B hB
    rw [← (Q.aux_eq_lem_13319 (S.aux_sym_27 (B.aux_sym_191 w.W))).2.2.1] at hneg
    have h1 := mul_le_mul_of_nonneg_left hneg h_step_43712.le
    have h2 := h_step_20325 _ h_step_45615
    rw [h_step_17295]
    linarith
  have h_step_43579 : -(HI : ℝ) * (Q.E.aux_sym_1718 + Q.E.aux_sym_1612) - o ≤
      (HI : ℝ) * aux_sym_6129 Q.auxDef_2964 (AuxNs4528.aux_sym_2745 (primeDef_6 p.1.P) (S.aux_sym_27 (B.aux_sym_191 w.W))) := by
    have hneg := Q.E.aux_le_lem_6281 B hB'
    rw [← (Q.aux_eq_lem_13319 (S.aux_sym_27 (B.aux_sym_191 w.W))).2.2.2] at hneg
    have h1 := mul_le_mul_of_nonneg_left hneg h_step_43712.le
    have h2 := h_step_20325 _ h_step_16611
    rw [h_step_17295]
    linarith
  have h_step_5865 : 0 < aux_sym_2277 := by rw [← NNReal.coe_pos, h_step_2616]; exact h_step_45186
  have h_step_19725 : 0 < HI := by rw [← NNReal.coe_pos, h_step_17295]; exact h_step_43712
  have h_step_4630 : 0 < δ := by rw [← NNReal.coe_pos, h_step_53108]; positivity
  have hδ1 : δ ≤ 1 := by rw [← NNReal.coe_le_coe, h_step_53108, NNReal.coe_one]; exact pow_le_one₀ hx0.le hx1
  have h_step_42626 : 0 < a₀ := by rw [← NNReal.coe_pos, h_step_13128]; exact h_step_52179
  have h_step_49926 : a₀ ≤ aux_sym_2277 := by rw [← NNReal.coe_le_coe, h_step_13128, h_step_2616]; exact h_step_16024
  have key := le_of_nnreal_finset_lem_2 (K := aux_sym_7243 p.1.P) (M := S.R) (p.1.P : ℕ) V h_step_35401 hq aux_sym_2277 HI δ a₀ h_step_5865 h_step_19725 h_step_35839
    h_step_4630 hδ1 h_step_42626 h_step_49926 h_step_6475 h_step_44402 h_step_19063 Fs Φ aux_sym_10153 hFs Q.D.aux_sym_1718 Q.D.aux_sym_1612 Q.E.aux_sym_1718 Q.E.aux_sym_1612 aux_sym_3759 aux_sym_7338
    (aux_sym_6129 (S.aux_sym_27 (Q.xs Q.D.c₀)) (S.aux_sym_27 (Q.us Q.D.c₀))) hΦ hu he Q.aux_lem_3166.1 Q.aux_lem_3166.2 h_step_15142 h_step_24164
    h_step_32602 h_step_14870 h_step_55036 h_step_56184 h_step_48055 h_step_10903 h_step_42460 h_step_43579
  rw [h_step_53108, h_step_13128] at key
  rw [ho, ho₁] at key
  rw [← hx]
  have hfin := MeasureGaloisNs206.aux_lem_324 hx0 hx1 aux_sym_1266 (by rw [aux_sym_6804]; positivity) (by rw [h_step_23455]; positivity) h_step_39539 h_step_33660 h_step_45916
    h_step_17811 Q.fld_2892
  refine le_trans key ?_
  rw [add_assoc, add_assoc]
  exact add_le_add (le_of_eq rfl) (by linarith [hfin])

end aux_sym_10207.AuxNs316
