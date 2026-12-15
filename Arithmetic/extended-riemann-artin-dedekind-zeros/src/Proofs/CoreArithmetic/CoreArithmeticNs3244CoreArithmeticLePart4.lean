module
public import Proofs.CoreArithmetic.CoreArithmeticNs3244CardLePred124
public import Proofs.CoreArithmetic.ConvexMeasureNs80CoreArithmetic1222
public import Proofs.ConvexMeasure.CoreArithmeticNs2200LemmasConvexMeasureEq
public import Proofs.CombinatoricsGraph.CoreArithmeticNs3244CombinatoricsGraphLe
public import Proofs.ConvexMeasure.CoreArithmeticNs2200Mono

@[expose] public section

open scoped NNReal BigOperators

noncomputable section

namespace ArtinDedekindLSeries.CutOutInWeight.CoreArithmeticNs3244

open AnalyticZeroFree PlacedTensorLiouville PlacedTensorLiouville.MatrixLinearNs370 CoreArithmeticNs3666 ArtinDedekindLSeries.PolynomialRingsNs52 ArtinDedekindLSeries.CoreArithmeticNs2200 ArtinDedekindLSeries.TensorLiouvilleNs168 ArtinDedekindLSeries.CutOutInWeight.ConvexMeasureNs80

open Classical

private def IsCoreArithmeticLePred342 {Φ : Type} {r h₀ : ℕ} (x : ArtinGaloisNs1314 Φ (1 / 20) r × Fin (2 ^ h₀)) : Prop :=
  (((x.1.2 : ℕ) : ℝ) ≤ (1 / 20 : ℝ) * convexMeasureDef_68 (1 / 20) r / 20 ∧ ((x.2 : ℕ) : ℝ) + 1 ≤ (1 / 20 : ℝ) * 2 ^ h₀ / 70)

private def convexMeasureDef_256 (Φ : Type) (r h₀ : ℕ) :
    CoreArithmeticStruct498 Φ (1 / 20) r h₀ × Fin (r + 1) ≃ {x : ArtinGaloisNs1314 Φ (1 / 20) r × Fin (2 ^ h₀) // IsCoreArithmeticLePred342 x} where
  toFun a := ⟨(((a.1.1, Fin.rev a.2), a.1.2.1.1), a.1.2.1.2), a.1.2.2⟩
  invFun x := ((x.1.1.1.1, (⟨(x.1.1.2, x.1.2), x.2⟩ : CoreArithmeticStruct448 (1 / 20) r h₀)), Fin.rev x.1.1.1.2)
  left_inv a := by
    obtain ⟨⟨φ, ⟨⟨l, lv⟩, hk⟩⟩, s⟩ := a
    simp
  right_inv x := by
    obtain ⟨⟨⟨⟨φ, i⟩, l⟩, lv⟩, hx⟩ := x
    simp

private def coreArithmeticDef_240 (Φ : Type) (r h₀ : ℕ) :
    (CoreArithmeticStruct498 Φ (1 / 20) r h₀ × Fin (r + 1)) ⊕ {x : ArtinGaloisNs1314 Φ (1 / 20) r × Fin (2 ^ h₀) // ¬ IsCoreArithmeticLePred342 x} ≃
      ArtinGaloisNs1314 Φ (1 / 20) r × Fin (2 ^ h₀) :=
  (Equiv.sumCongr (convexMeasureDef_256 Φ r h₀) (Equiv.refl _)).trans (Equiv.sumCompl IsCoreArithmeticLePred342)

private theorem core_arithmetic_eq_lem_22858 {h η : ℝ} {r h₀ : ℕ} {Φ : Type} (hh : 0 < h) :
    (fun a => IsCoreArithmeticLePred38 h₀ (convexMeasureDef_854 (Φ := Φ) (β := 1 / 20) (r := r) h η) (coreArithmeticDef_240 Φ r h₀ (Sum.inl a))) =
      convexMeasureDef_310 r (coreArithmeticDef_1922 η (1 / 20) r h₀ (Φ := Φ)) := by
  funext a
  obtain ⟨⟨φ, x⟩, s⟩ := a
  change IsCoreArithmeticLePred38 h₀ (convexMeasureDef_854 (Φ := Φ) (β := 1 / 20) (r := r) h η) (((φ, Fin.rev s), x.1.1), x.1.2) = _
  rw [combinatorics_graph_prop_lem_1124 hh (by norm_num) (by norm_num) φ (Fin.rev s) x]
  congr 1
  simp only [coreArithmeticDef_1580, Prod.mk.injEq, true_and]
  ext
  simp only [Fin.val_rev]
  omega


private theorem card_le_lem_952 (Φ : Type) [Fintype Φ] [Nonempty Φ] {r h₀ : ℕ} (h_step_hyp_48100 : (10 : ℝ) ^ 5 ≤ 2 ^ h₀) :
    (Fintype.card (ArtinGaloisNs1314 Φ (1 / 20) r × Fin (2 ^ h₀)) : ℝ) ≤
        640000 * Fintype.card (CoreArithmeticStruct498 Φ (1 / 20) r h₀ × Fin (r + 1)) ∧
      0 < Fintype.card (CoreArithmeticStruct498 Φ (1 / 20) r h₀ × Fin (r + 1)) := by
  have hN : 100000 ≤ 2 ^ h₀ := by exact_mod_cast h_step_hyp_48100
  have hW : (convexMeasureDef_68 (1 / 20) r / 400 : ℕ) ≤ convexMeasureDef_68 (1 / 20) r := Nat.div_le_self _ _
  let f : Fin (convexMeasureDef_68 (1 / 20) r / 400 + 1) × Fin (2 ^ h₀ / 1400) → CoreArithmeticStruct448 (1 / 20) r h₀ := fun p =>
    ⟨(⟨p.1, by have := p.1.isLt; omega⟩, ⟨p.2, by have := p.2.isLt; omega⟩), by
      constructor
      · have h1 : (p.1 : ℕ) ≤ convexMeasureDef_68 (1 / 20) r / 400 := by have := p.1.isLt; omega
        calc ((p.1 : ℕ) : ℝ) ≤ ((convexMeasureDef_68 (1 / 20) r / 400 : ℕ) : ℝ) := by exact_mod_cast h1
          _ ≤ (convexMeasureDef_68 (1 / 20) r : ℝ) / 400 := Nat.cast_div_le
          _ = (1 / 20 : ℝ) * convexMeasureDef_68 (1 / 20) r / 20 := by ring
      · have h2 : (p.2 : ℕ) + 1 ≤ 2 ^ h₀ / 1400 := p.2.isLt
        calc ((p.2 : ℕ) : ℝ) + 1 = (((p.2 : ℕ) + 1 : ℕ) : ℝ) := by push_cast; ring
          _ ≤ ((2 ^ h₀ / 1400 : ℕ) : ℝ) := by exact_mod_cast h2
          _ ≤ ((2 ^ h₀ : ℕ) : ℝ) / 1400 := Nat.cast_div_le
          _ = (1 / 20 : ℝ) * 2 ^ h₀ / 70 := by push_cast; ring⟩
  have hf : Function.Injective f := by
    intro p p' hpp
    have h := congrArg (fun x : CoreArithmeticStruct448 (1 / 20) r h₀ => ((x.1.1 : ℕ), (x.1.2 : ℕ))) hpp
    simp only [f, Prod.mk.injEq] at h
    exact Prod.ext (Fin.ext h.1) (Fin.ext h.2)
  have hK := Fintype.card_le_of_injective f hf
  simp only [Fintype.card_prod, Fintype.card_fin] at hK ⊢
  have hΦ : 0 < Fintype.card Φ := Fintype.card_pos
  have hb : 71 ≤ 2 ^ h₀ / 1400 := by omega
  have ha : convexMeasureDef_68 (1 / 20) r + 1 ≤ 400 * (convexMeasureDef_68 (1 / 20) r / 400 + 1) := by omega
  have hb' : 2 ^ h₀ ≤ 1600 * (2 ^ h₀ / 1400) := by omega
  have h_eq_hyp_1326 : (convexMeasureDef_68 (1 / 20) r + 1) * 2 ^ h₀ ≤ 640000 * Fintype.card (CoreArithmeticStruct448 (1 / 20) r h₀) :=
    calc (convexMeasureDef_68 (1 / 20) r + 1) * 2 ^ h₀ ≤ (400 * (convexMeasureDef_68 (1 / 20) r / 400 + 1)) * (1600 * (2 ^ h₀ / 1400)) :=
          Nat.mul_le_mul ha hb'
      _ = 640000 * ((convexMeasureDef_68 (1 / 20) r / 400 + 1) * (2 ^ h₀ / 1400)) := by ring
      _ ≤ 640000 * Fintype.card (CoreArithmeticStruct448 (1 / 20) r h₀) := Nat.mul_le_mul_left _ hK
  have h_ideal_norm_ideal_lt_hyp_12 : 0 < Fintype.card (CoreArithmeticStruct448 (1 / 20) r h₀) :=
    lt_of_lt_of_le (Nat.mul_pos (Nat.succ_pos _) (by omega)) hK
  refine ⟨?_, by positivity⟩
  have log_height_abs_le_lem : Fintype.card Φ * (r + 1) * (convexMeasureDef_68 (1 / 20) r + 1) * 2 ^ h₀ ≤
      640000 * (Fintype.card Φ * Fintype.card (CoreArithmeticStruct448 (1 / 20) r h₀) * (r + 1)) := by
    calc Fintype.card Φ * (r + 1) * (convexMeasureDef_68 (1 / 20) r + 1) * 2 ^ h₀ =
          Fintype.card Φ * (r + 1) * ((convexMeasureDef_68 (1 / 20) r + 1) * 2 ^ h₀) := by ring
      _ ≤ Fintype.card Φ * (r + 1) * (640000 * Fintype.card (CoreArithmeticStruct448 (1 / 20) r h₀)) :=
          Nat.mul_le_mul_left _ h_eq_hyp_1326
      _ = 640000 * (Fintype.card Φ * Fintype.card (CoreArithmeticStruct448 (1 / 20) r h₀) * (r + 1)) := by ring
  exact_mod_cast log_height_abs_le_lem

private theorem core_arithmetic_le_lem_6092 {w : AnalyticZeroFree.CombinatoricsGraphNs232} {sc : CoreArithmeticNs3364} {h η : ℝ} {σ : Type} [Fintype σ] [DecidableEq σ]
    [Nonempty σ] {P : σ → AbelianHeightsNs136} {q : σ → ℕ} [∀ α, NeZero (q α)] {D R o ε : ℝ}
    (s : AbelianHeightsNs16 w sc h η P q D R o ε) : 0 ≤ ε := by
  obtain ⟨E, -, -, hE, -⟩ := PlacedTensorLiouville.MatrixLinearNs370.disjoint_exists_lem_62 (Box q) ∅
  have h1 := s.sum_ne_zero_of_abs_lem E hE
  have h2 : 0 < Real.sqrt (Fintype.card σ) := Real.sqrt_pos.mpr (by exact_mod_cast Fintype.card_pos)
  exact (mul_nonneg_iff_of_pos_right h2).mp (dist_nonneg.trans h1)

private theorem core_arithmetic_prop_of_log_lem {w : AnalyticZeroFree.CombinatoricsGraphNs232} {sc : CoreArithmeticNs3364} {h η : ℝ} {m : ℕ} {k₀ k₁ : ℤ} {lo U zc : ℝ}
    {σ : Type} [Fintype σ] [DecidableEq σ] [Nonempty σ] {P : σ → AbelianHeightsNs136} {qs : ℕ} [NeZero qs]
    {y : ConvexMeasureNs1988 w (Box fun _ : σ => qs)} {δ : ℝ}
    (hT : ConvexMeasureNs1482.IsTendstoEqPred20 sc) (hS : ConvexMeasureNs848 w sc h η m k₀ k₁ lo (U + 30 * Real.log sc.T) zc)
    (h_step_hyp_2238 : ∀ α, (P α).ConvexMeasureSitesNs2 m k₀ k₁) (h_mem_hyp_3974 : Real.log qs + 30 * Real.log sc.T ≤ U)
    (hlo : lo + 30 * Real.log sc.T ≤ U) (hA : ConvexMeasureNs1482.ArtinGaloisMemNs2 sc (convexMeasureDef_770 h η P) y lo U δ) : 0 ≤ δ := by
  have h_step_hyp_48100 : (2 : ℝ) ≤ 10 ^ 5000 :=
    calc (2 : ℝ) ≤ 10 ^ 1 := by norm_num
      _ ≤ 10 ^ 5000 := pow_le_pow_right₀ (by norm_num) (by norm_num)
  have val_fld_6406 : (2 : ℝ) ≤ sc.T := le_trans h_step_hyp_48100 hT.1
  have h_lt_hyp_1728 : 0 < sc.T := by linarith
  have h_log_height_hyp_12 : Real.log 2 ≤ Real.log sc.T := Real.log_le_log (by norm_num) val_fld_6406
  have h_log_eq_hyp_6 : 0 < Real.log 2 := Real.log_pos (by norm_num)
  have hqs : (1 : ℝ) ≤ qs := by exact_mod_cast Nat.one_le_iff_ne_zero.mpr (NeZero.ne qs)
  have hlq : 0 ≤ Real.log qs := Real.log_nonneg hqs
  set a := max lo (Real.log qs + 10 * Real.log sc.T) with ha
  have ha0 : 0 ≤ a := le_max_of_le_right (by linarith)
  have haU : a ≤ U - Real.log 2 := max_le (by linarith) (by linarith)
  have h_dvd_hyp_70 : 1 ≤ Real.exp a := Real.one_le_exp ha0
  set Q₀ : ℕ := ⌈Real.exp a⌉₊ with h_step_hyp_43780
  have h_step_hyp_9322 : Real.exp a ≤ Q₀ := Nat.le_ceil _
  have h_lt_hyp_742 : (0 : ℝ) < Q₀ := lt_of_lt_of_le (by linarith) h_step_hyp_9322
  have : NeZero Q₀ := ⟨by exact_mod_cast h_lt_hyp_742.ne'⟩
  have h_le_hyp_5894 : (Q₀ : ℝ) ≤ 2 * Real.exp a := (Nat.ceil_lt_add_one (by positivity)).le.trans (by linarith)
  have val_fld_1682 : a ≤ Real.log Q₀ := by
    rw [← Real.log_exp a]; exact Real.log_le_log (Real.exp_pos a) h_step_hyp_9322
  have polynomial_rings_mem_of_mvpoly_poly_lem_170 : Real.log Q₀ ≤ U := by
    calc Real.log Q₀ ≤ Real.log (2 * Real.exp a) := Real.log_le_log h_lt_hyp_742 h_le_hyp_5894
      _ = Real.log 2 + a := by rw [Real.log_mul (by norm_num) (Real.exp_pos a).ne', Real.log_exp]
      _ ≤ U := by linarith
  have h_eq_hyp_6070 : (qs : ℝ) * sc.T ^ 10 ≤ Q₀ := by
    have hpos : 0 < (qs : ℝ) * sc.T ^ 10 := by positivity
    have diff_on_diff_exists_lem_8 : Real.log ((qs : ℝ) * sc.T ^ 10) ≤ a := by
      rw [Real.log_mul (by positivity) (by positivity), Real.log_pow]
      push_cast
      exact le_max_right _ _
    calc (qs : ℝ) * sc.T ^ 10 = Real.exp (Real.log ((qs : ℝ) * sc.T ^ 10)) := (Real.exp_log hpos).symm
      _ ≤ Real.exp a := Real.exp_le_exp.mpr diff_on_diff_exists_lem_8
      _ ≤ Q₀ := h_step_hyp_9322
  have h_step_hyp_56588 : lo ≤ Real.log Q₀ := (le_max_left _ _).trans val_fld_1682
  have hU' : Real.log Q₀ ≤ U + 30 * Real.log sc.T := by linarith
  have J : ∀ α, w.ConvexMeasureNs1206 sc Q₀ (convexMeasureDef_770 h η P α) := fun α =>
    Classical.choice ((hS (P α) (h_step_hyp_2238 α)).1 Q₀ h_step_hyp_56588 hU')
  have h_step_hyp_41426 := hA (fun _ => Q₀) (fun _ => h_eq_hyp_6070) (fun _ => ⟨h_step_hyp_56588, polynomial_rings_mem_of_mvpoly_poly_lem_170⟩) J
  obtain ⟨E, -, -, hE, -⟩ := PlacedTensorLiouville.MatrixLinearNs370.disjoint_exists_lem_62 ((Box fun _ : σ => Q₀) × Box fun _ : σ => qs) ∅
  have h1 := h_step_hyp_41426.2 (fun o => (E o).1) (fun o => (E o).2) hE
  have h2 : 0 < Real.sqrt (Fintype.card σ) := Real.sqrt_pos.mpr (by exact_mod_cast Fintype.card_pos)
  exact (mul_nonneg_iff_of_pos_right h2).mp (dist_nonneg.trans h1)

theorem log_le_lem_1256 : ∃ c : ℕ, ∀ {w : AnalyticZeroFree.CombinatoricsGraphNs232} {sc : CoreArithmeticNs3364} {h η : ℝ} {k₀ k₁ : ℤ} {lo U zc z : ℝ}
    {r h₀ : ℕ} {Φ : Type} [Fintype Φ] [DecidableEq Φ] [Nonempty Φ] {qs : ℕ} [NeZero qs]
    {D R o ε S S₁ h_step_hyp_30626 : ℝ},
    ConvexMeasureNs1482.IsTendstoEqPred20 sc → sc.e ≤ (sc.T ^ c)⁻¹ → ConvexMeasureNs848 w sc h η r k₀ k₁ lo (U + 30 * Real.log sc.T) zc →
    (∀ α, (IsCoreArithmeticLePred38 h₀ (convexMeasureDef_854 (Φ := Φ) (β := 1 / 20) (r := r) h η) α).ConvexMeasureSitesNs2 r k₀ k₁) →
    0 < h → 1 ≤ r → (10 : ℝ) ^ 5 ≤ 2 ^ h₀ →
    zc ≤ Real.log qs → Real.log qs ≤ z → 1 ≤ z → zc ≤ lo →
    (Fintype.card (ArtinGaloisNs1314 Φ (1 / 20) r × Fin (2 ^ h₀)) : ℝ) * z ≤ sc.T ^ (1 / 1000 : ℝ) →
    PolynomialRingsNs52.ConvexMeasureStruct30 S S₁ h_step_hyp_30626 → R ≤ S₁ / 2 →
    (Fintype.card (ArtinGaloisNs1314 Φ (1 / 20) r × Fin (2 ^ h₀)) : ℝ) * z ≤ S₁ → D ≤ S / 10 ^ 10 →
    Real.log qs + 30 * Real.log sc.T ≤ U → lo + (c + 60 + 30 * h₀) * Real.log sc.T ≤ U →
    U + 30 * Real.log sc.T ≤ sc.T ^ (1 / 1000 : ℝ) →
    ∀ s : AbelianHeightsNs16 w sc h η (IsCoreArithmeticLePred38 h₀ (convexMeasureDef_854 (Φ := Φ) (β := 1 / 20) (r := r) h η)) (fun _ => qs) D R o ε,
      ∃ s' : AbelianHeightsNs16 w sc h η (convexMeasureDef_310 r (coreArithmeticDef_1922 η (1 / 20) r h₀ (Φ := Φ))) (fun _ => qs)
          (D + S₁ ^ 6 * Real.log S) (R + h_step_hyp_30626) (o + 2 * h_step_hyp_30626) (800 * ε + o₁ sc),
        ∀ δ : ℝ, ConvexMeasureNs1482.ArtinGaloisMemNs2 sc (convexMeasureDef_770 h η (IsCoreArithmeticLePred38 h₀ (convexMeasureDef_854 (Φ := Φ) (β := 1 / 20) (r := r) h η))) s.y lo U δ →
          ConvexMeasureNs1482.ArtinGaloisMemNs2 sc (convexMeasureDef_884 h η r (coreArithmeticDef_1922 η (1 / 20) r h₀ (Φ := Φ))) s'.y lo (U - 10 * Real.log sc.T)
            (800 * δ + o₁ sc) := by
  obtain ⟨c, hc⟩ := ArtinDedekindLSeries.CoreArithmeticNs2200.log_le_lem_1134
  refine ⟨c, ?_⟩
  intro w sc h η k₀ k₁ lo U zc z r h₀ Φ _ _ _ qs _ D R o ε S S₁ h_step_hyp_30626 hT he hS h_step_hyp_2238 hh hr h_step_hyp_48100 deriv_card_coeff_prop_lem hqz hz h_le_hyp_6780 hcard
    h_eq_hyp_1778 hR h_mem_hyp_1054 hD h_mem_hyp_3974 prop_fld_2134 hUT s
  have val_fld_5822 : (1 : ℝ) ≤ sc.T := le_trans (one_le_pow₀ (by norm_num)) hT.1
  have h_log_height_hyp_12 : 0 ≤ Real.log sc.T := Real.log_nonneg val_fld_5822
  have h_step_hyp_32024 : (0 : ℝ) ≤ c := Nat.cast_nonneg c
  have hloc : lo + ((c : ℝ) + 30) * Real.log sc.T ≤ U := by
    have hc' : (c : ℝ) + 30 ≤ (c : ℝ) + 60 + 30 * (h₀ : ℝ) := by
      have h_step_hyp_37458 : (0 : ℝ) ≤ h₀ := Nat.cast_nonneg h₀
      linarith
    linarith [mul_le_mul_of_nonneg_right hc' h_log_height_hyp_12]
  have hlo : lo + 30 * Real.log sc.T ≤ U := by
    linarith [mul_le_mul_of_nonneg_right (by linarith : (30 : ℝ) ≤ (c : ℝ) + 30) h_log_height_hyp_12]
  obtain ⟨h_step_hyp_34028, hpos⟩ := card_le_lem_952 Φ (r := r) h_step_hyp_48100
  obtain ⟨s₁, -, h_step_hyp_14898⟩ := hc (coreArithmeticDef_240 Φ r h₀) hT he hS h_step_hyp_2238 (fun _ => deriv_card_coeff_prop_lem) (fun _ => hqz) hz hcard h_eq_hyp_1778 hR
    h_mem_hyp_1054 hD (fun _ => h_mem_hyp_3974) hloc h_le_hyp_6780 hUT hpos s
  have hsq : Real.sqrt ((Fintype.card (ArtinGaloisNs1314 Φ (1 / 20) r × Fin (2 ^ h₀)) : ℝ) /
      Fintype.card (CoreArithmeticStruct498 Φ (1 / 20) r h₀ × Fin (r + 1))) ≤ 800 := by
    have hp : (0 : ℝ) < Fintype.card (CoreArithmeticStruct498 Φ (1 / 20) r h₀ × Fin (r + 1)) := by exact_mod_cast hpos
    calc _ ≤ Real.sqrt 640000 := Real.sqrt_le_sqrt ((div_le_iff₀ hp).mpr h_step_hyp_34028)
      _ = 800 := by rw [show (640000 : ℝ) = 800 ^ 2 by norm_num]; exact Real.sqrt_sq (by norm_num)
  have hε : 0 ≤ ε := core_arithmetic_le_lem_6092 s
  obtain ⟨s₂, hy₂⟩ := AbelianHeightsNs16.convex_measure_eq_lem_6832 (core_arithmetic_eq_lem_22858 (η := η) (h₀ := h₀) (Φ := Φ) hh) s₁
  obtain ⟨s₃, h_ne_zero_hyp_1500⟩ := AbelianHeightsNs16.mono (ε' := 800 * ε + o₁ sc) le_rfl le_rfl le_rfl
    (by nlinarith [Real.sqrt_nonneg ((Fintype.card (ArtinGaloisNs1314 Φ (1 / 20) r × Fin (2 ^ h₀)) : ℝ) /
      Fintype.card (CoreArithmeticStruct498 Φ (1 / 20) r h₀ × Fin (r + 1)))]) s₂
  refine ⟨s₃, fun δ hδ => ?_⟩
  have prop_fld_1244 : 0 ≤ δ := core_arithmetic_prop_of_log_lem hT hS h_step_hyp_2238 h_mem_hyp_3974 hlo hδ
  have h1 := h_step_hyp_14898 δ hδ
  rw [h_ne_zero_hyp_1500, hy₂]
  have hst : convexMeasureDef_770 h η (fun a => IsCoreArithmeticLePred38 h₀ (convexMeasureDef_854 (Φ := Φ) (β := 1 / 20) (r := r) h η)
      (coreArithmeticDef_240 Φ r h₀ (Sum.inl a))) = convexMeasureDef_884 h η r (coreArithmeticDef_1922 η (1 / 20) r h₀ (Φ := Φ)) := by
    rw [core_arithmetic_eq_lem_22858 hh]; rfl
  rw [hst] at h1
  exact convex_measure_prop_lem_32 le_rfl (by nlinarith [Real.sqrt_nonneg ((Fintype.card (ArtinGaloisNs1314 Φ (1 / 20) r × Fin (2 ^ h₀)) : ℝ) /
                         Fintype.card (CoreArithmeticStruct498 Φ (1 / 20) r h₀ × Fin (r + 1)))]) h1

end ArtinDedekindLSeries.CutOutInWeight.CoreArithmeticNs3244
