module
public import Proofs.Measure.MeasureExpLogDefs
public import Proofs.Measure.MeasureMatrixZmodEq17
public import Proofs.Measure.MeasureDistSqrt2
public import Proofs.Measure.MeasureDistNnreal2
public import Proofs.Measure.MeasureDistNnreal16
public import Proofs.Measure.MeasureZmodDistDefs
public import Proofs.Measure.MeasureLogNnreal3
public import Proofs.Measure.MeasureLogNnreal12
public import Proofs.Measure.MeasureDistExp
public import Proofs.Measure.MeasureZmodDist40
public import Proofs.Metric.DistNnrealFinset13
public import Proofs.Measure.MeasurableMeasureIntegrableLe53
public import Proofs.Metric.DistNnrealFinsetEq11
public import Proofs.Measure.MeasureZmodLog11
public import Proofs.Measure.MeasureLogNnreal16

@[expose] public section

open MeasureTheory
open scoped NNReal BigOperators

noncomputable section

namespace aux_sym_10207.AuxNs200.AuxNs2300

open aux_sym_9833 aux_sym_4249 aux_sym_4249.aux_sym_1256 aux_sym_10020 aux_sym_10207.AuxNs207 aux_sym_10207.AuxNs829 aux_sym_10207.AuxNs200 aux_sym_10207.aux_sym_1917

def logSqrtCardDef_5 : Prop :=
  ∃ c : ℕ, ∃ C : ℝ, ∀ {w : aux_sym_9833.AuxNs1686} {sc : AuxStruct286} {h η β : ℝ} {r : ℕ} {Φ : Type} [Fintype Φ] [DecidableEq Φ] {k₀ : ℤ}
    {Θ z lo U h_step_38513 US zc : ℝ} {aux_sym_3342 Q Q₂ : ℕ} [NeZero aux_sym_3342] [NeZero Q] [NeZero Q₂] {R₀ : ℕ},
    aux_sym_25 h η β r k₀ → AuxNs1240 c Θ w sc h η β r Φ k₀ z lo U h_step_38513 US zc 0 0 0 0 0 →
    4 ^ aux_sym_637 β r * (aux_sym_637 β r + 1) * sc.T ^ 10 * Q ≤ aux_sym_3342 → h * sc.T ^ 2 * Q₂ ≤ Q → h_step_38513 ≤ Real.log aux_sym_3342 →
    Real.log aux_sym_3342 ≤ US → 2 * Real.log aux_sym_3342 ≤ sc.T ^ (1 / 1000 : ℝ) → zc ≤ Real.log Q₂ → h_step_38513 ≤ Real.log Q₂ → Real.log Q₂ ≤ US →
    aux_sym_9400 h * aux_sym_3513 β r * sc.G ^ 2 + 2 ≤ R₀ → (R₀ : ℝ) ≤ sc.G ^ 4 →
    ∀ J : ∀ x : aux_sym_4585 Φ β r, w.AuxNs3805 sc aux_sym_3342 ((auxDef_11121 (β := β) h η k₀ x).aux_sym_3831 h η),
      Le zmodDef_292 (auxDef_9483 h Q R₀ (AuxStruct302.aux_decl_151 fun x => (J x).toAuxStruct96.toAuxStruct302))
        (AuxStruct302.aux_sym_8746 1 : AuxStruct302 w (aux_sym_5838.Box fun _ : aux_sym_4585 Φ β r => Q₂)) (C * aux_sym_7357.aux_decl_302 sc 5 * Real.sqrt (Fintype.card (aux_sym_4585 Φ β r))) ∧
      Le (fun a d => zmodDef_292 a (-d)) (auxDef_9483 h Q R₀ (AuxStruct302.aux_decl_151 fun x => (J x).toAuxStruct96.toAuxStruct302))
        (AuxStruct302.aux_sym_8746 1 : AuxStruct302 w (aux_sym_5838.Box fun _ : aux_sym_4585 Φ β r => Q₂)) (C * aux_sym_7357.aux_decl_302 sc 5 * Real.sqrt (Fintype.card (aux_sym_4585 Φ β r)))

section Aux

variable {w : aux_sym_9833.AuxNs1686}

private theorem aux_lem_13624 {Γ Δ : Type} [Fintype Γ] [Fintype Δ] {act act' : Γ → Δ → Γ} {ξ : AuxStruct302 w Γ}
    {y y' : AuxStruct302 w Δ} {δ δ' : ℝ} (h : Le act ξ y δ) (hact : act = act') (hy : ∀ X, y.Y X = y'.Y X)
    (hδ : δ ≤ δ') : Le act' ξ y' δ' := by
  subst hact
  obtain ⟨h1, h2⟩ := h
  refine ⟨h1, fun A X h_step_34477 => ?_⟩
  rw [← hy X]
  exact (h2 A X h_step_34477).trans hδ

private theorem aux_lem_2041 {σ : Type} [Fintype σ] [DecidableEq σ] [IsEmpty σ] {Q q : σ → ℕ}
    [∀ α, NeZero (Q α)] [∀ α, NeZero (q α)]
    {act : aux_sym_5838.Box Q → aux_sym_5838.Box q → aux_sym_5838.Box Q} {ξ : AuxStruct302 w (aux_sym_5838.Box Q)} {y : AuxStruct302 w (aux_sym_5838.Box q)} :
    Le act ξ y 0 := by
  refine ⟨fun d => ⟨fun a b _ => Subsingleton.elim a b, fun b => ⟨b, Subsingleton.elim _ _⟩⟩,
    fun A X _ => ?_⟩
  have hA : (fun o => act (A o) (X o)) = A := funext fun o => Subsingleton.elim _ _
  rw [hA, dist_self]

private theorem aux_lem_6015 {Γ : Type} [Fintype Γ] {y y' : AuxStruct302 w Γ} {R R' o o' : ℝ} (h : AuxNs5581 y R o)
    (hy : ∀ X, y.Y X = y'.Y X) (hR : R ≤ R') (ho : o ≤ o') : AuxNs5581 y' R' o' := by
  intro X hX
  obtain ⟨u, hu, hd⟩ := h X hX
  exact ⟨u, hu.mono hR, by rw [← hy X]; exact hd.trans ho⟩

private theorem aux_lem_17498 {Γ : Type} [Fintype Γ] : AuxNs243 (AuxNs207.aux_sym_256 : AuxStruct302 w Γ) 0 0 0 :=
  fun _ _ => ⟨0, IsRat.aux_sym_256 w.aux_sym_8186, by simp [AuxNs207.aux_sym_256]⟩


private theorem of_log_card_lem_5 {sc : AuxStruct286} (aux_sym_9897 : aux_sym_7357.auxDef_12108 sc) {Φ : Type} [Fintype Φ] [DecidableEq Φ] {β : ℝ}
    {r : ℕ} {q Q Q₂ : ℕ} [NeZero q] [NeZero Q] [NeZero Q₂] (v : AuxNs269) (h_step_22640 : 0 < aux_sym_3513 β r)
    (Y : AuxStruct302 w (aux_sym_5838.Box fun _ : aux_sym_4585 Φ β r => q))
    (g : aux_sym_5838.Box (fun _ : aux_sym_4585 Φ β r => Q₂) → aux_sym_5838.Box (fun _ : aux_sym_4585 Φ β r => Q₂))
    (hg : Function.Injective g) (hρ : (aux_sym_637 β r : ℝ) + 2 * r ≤ sc.T) (hQ : (Q₂ : ℝ) * sc.T ^ 4 ≤ Q)
    (hq : Real.log (∏ _α : aux_sym_4585 Φ β r, (q : ℝ)) + Real.log (∏ _α : aux_sym_4585 Φ β r, (Q : ℝ)) ≤
      sc.T ^ (1 / 100 : ℝ))
    (hΓ : Real.log (Fintype.card (aux_sym_5838.Box fun _ : aux_sym_4585 Φ β r => Q₂)) ≤ sc.T ^ (1 / 100 : ℝ))
    (hnm : (Fintype.card (aux_sym_4585 Φ β r) : ℝ) ≤ sc.T ^ (1 / 1000 : ℝ)) :
    Le (fun a d => zmodDef_292 a (g d)) (aux_sym_9018 (β := β) v Q Y)
      (AuxStruct302.aux_sym_8746 1 : AuxStruct302 w (aux_sym_5838.Box fun _ : aux_sym_4585 Φ β r => Q₂)) (aux_sym_7357.aux_decl_302 sc 5) := by
  have aux_sym_2708 : (0 : ℝ) ≤ sc.T ^ 4 := by have := sc.aux_sym_5686; positivity
  have hE := aux_sym_86.nnreal_of_zmod_log_lem_2 (w := w) (q := fun _ : aux_sym_4585 Φ β r => q) (q' := fun _ => Q) aux_sym_9897 v
    (2 * r : ℝ≥0) (by push_cast; exact hρ) (AuxStruct302.smul (aux_sym_3513 β r : ℝ≥0) Y) (fun γ => aux_sym_86.lift (g γ))
    (fun γ α => by
      have aux_sym_6589 : ((g γ α).val : ℝ) ≤ Q₂ := by exact_mod_cast (ZMod.val_lt (g γ α)).le
      have habs : (|(aux_sym_86.lift (g γ) α : ℤ)| : ℝ) = ((g γ α).val : ℝ) := by
        unfold aux_sym_86.lift
        rw [Int.cast_natCast]
        exact abs_of_nonneg (Nat.cast_nonneg _)
      rw [habs]
      exact le_trans (mul_le_mul_of_nonneg_right aux_sym_6589 aux_sym_2708) hQ) hq hΓ hnm
  have hS := aux_lem_6993 hE ((aux_sym_3513 β r : ℝ≥0)⁻¹)
  have he : 0 ≤ aux_sym_7357.aux_decl_302 sc 5 := Real.rpow_nonneg (by linarith [sc.aux_sym_5686]) _
  refine aux_lem_13624 hS ?_ ?_ ?_
  · funext a d
    funext α
    simp [aux_sym_86.zmodDef_66, aux_sym_86.lift, zmodDef_292]
  · intro X
    have hinj : Function.Injective fun γ => aux_sym_86.lift (g γ) := by
      intro a b hab
      apply hg
      funext α
      have h1 := congrFun hab α
      simp only [aux_sym_86.lift, Nat.cast_inj] at h1
      exact ZMod.val_injective _ h1
    have hF : aux_sym_9505 w.A.toAuxStruct53 (fun o => aux_sym_86.lift (g (X o))) = aux_sym_9505 w.A.toAuxStruct53 X :=
      aux_eq_lem_12077 (fun ω ω' h => by show aux_sym_86.lift (g (X ω)) = aux_sym_86.lift (g (X ω')); rw [h]) (fun ω ω' h => hinj h)
    show ((aux_sym_3513 β r : ℝ≥0)⁻¹) • ((((aux_sym_637 β r : ℕ) : ℝ≥0) + 2 * (r : ℝ≥0)) •
      aux_sym_9505 w.A.toAuxStruct53 fun o => aux_sym_86.lift (g (X o))) = (1 : ℝ≥0) • aux_sym_9505 w.A.toAuxStruct53 X
    rw [smul_smul, hF]
    congr 1
    have aux_sym_8036 : (aux_sym_3513 β r : ℝ≥0) ≠ 0 := by exact_mod_cast h_step_22640.ne'
    rw [show ((aux_sym_637 β r : ℕ) : ℝ≥0) + 2 * (r : ℝ≥0) = (aux_sym_3513 β r : ℝ≥0) by simp [aux_sym_3513]]
    exact inv_mul_cancel₀ aux_sym_8036
  · have h_step_36804 : ((aux_sym_3513 β r : ℝ≥0)⁻¹ : ℝ) ≤ 1 := by
      have : (1 : ℝ) ≤ aux_sym_3513 β r := by exact_mod_cast h_step_22640
      push_cast
      exact inv_le_one_of_one_le₀ this
    calc (((aux_sym_3513 β r : ℝ≥0)⁻¹ : ℝ≥0) : ℝ) * aux_sym_7357.aux_decl_302 sc 5 ≤ 1 * aux_sym_7357.aux_decl_302 sc 5 :=
          mul_le_mul_of_nonneg_right h_step_36804 he
      _ = aux_sym_7357.aux_decl_302 sc 5 := one_mul _

end Aux


set_option maxHeartbeats 800000 in
theorem aux_lem_29858 : logSqrtCardDef_5 := by
  refine ⟨4000, 300, ?_⟩
  intro w sc h η β r Φ _ _ k₀ Θ z lo U h_step_38513 US zc aux_sym_3342 Q Q₂ _ _ _ R₀ hN hR h_step_31429 hQ h_step_1110 h_step_43926 h_step_29819 aux_sym_1439 h_step_43851 h_step_3156
    hR₁ hR₂ J
  by_cases aux_sym_7333 : Fintype.card (aux_sym_4585 Φ β r) = 0
  · have : IsEmpty (aux_sym_4585 Φ β r) := Fintype.card_eq_zero_iff.mp aux_sym_7333
    rw [aux_sym_7333, Nat.cast_zero, Real.sqrt_zero, mul_zero]
    refine ⟨?_, ?_⟩
    · exact aux_lem_2041 (σ := aux_sym_4585 Φ β r) (Q := fun _ => Q) (q := fun _ => Q₂)
    · exact aux_lem_2041 (σ := aux_sym_4585 Φ β r) (Q := fun _ => Q) (q := fun _ => Q₂)
        (act := fun a d => zmodDef_292 a (-d))
  have hM1 : (1 : ℝ) ≤ Fintype.card (aux_sym_4585 Φ β r) := by
    exact_mod_cast Nat.one_le_iff_ne_zero.mpr aux_sym_7333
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
  have h_step_29463 : Real.log aux_sym_3342 ≤ u := h_step_43926.trans hR.fld_2164
  have h_step_44939 : Real.log Q₂ ≤ u := h_step_3156.trans hR.fld_2164
  have h_step_18664 : (0 : ℝ) < Q := Nat.cast_pos.mpr (NeZero.pos Q)
  have h_step_40299 : (Q : ℝ) ≤ aux_sym_3342 := by
    have hF : (1 : ℝ) ≤ 4 ^ aux_sym_637 β r * (aux_sym_637 β r + 1) * sc.T ^ 10 := by
      have h1 : (1 : ℝ) ≤ 4 ^ aux_sym_637 β r := one_le_pow₀ (by norm_num)
      have h2 : (1 : ℝ) ≤ aux_sym_637 β r + 1 := by linarith only [Nat.cast_nonneg (α := ℝ) (aux_sym_637 β r)]
      have h3 : (1 : ℝ) ≤ sc.T ^ 10 := one_le_pow₀ aux_sym_9572
      exact one_le_mul_of_one_le_of_one_le (one_le_mul_of_one_le_of_one_le h1 h2) h3
    calc (Q : ℝ) = 1 * Q := (one_mul _).symm
      _ ≤ 4 ^ aux_sym_637 β r * (aux_sym_637 β r + 1) * sc.T ^ 10 * Q := mul_le_mul_of_nonneg_right hF h_step_18664.le
      _ ≤ aux_sym_3342 := h_step_31429
  have h_step_6634 : Real.log Q ≤ u := (Real.log_le_log h_step_18664 h_step_40299).trans h_step_29463
  have hcard : Real.log (Fintype.card (aux_sym_5838.Box fun _ : aux_sym_4585 Φ β r => Q₂)) = M * Real.log Q₂ := by
    rw [show Fintype.card (aux_sym_5838.Box fun _ : aux_sym_4585 Φ β r => Q₂) = Q₂ ^ Fintype.card (aux_sym_4585 Φ β r) by
      simp [aux_sym_5838.Box, Fintype.card_pi, ZMod.card, Finset.prod_const]]
    rw [Nat.cast_pow, Real.log_pow]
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
  have hQ₂ : (Q₂ : ℝ) * sc.T ^ 4 ≤ Q :=
    calc (Q₂ : ℝ) * sc.T ^ 4 = sc.T ^ 2 * (sc.T ^ 2 * Q₂) := by ring
      _ ≤ h * (sc.T ^ 2 * Q₂) := mul_le_mul_of_nonneg_right h_step_29533 (by positivity)
      _ = h * sc.T ^ 2 * Q₂ := by ring
      _ ≤ Q := hQ
  have hq : Real.log (∏ _α : aux_sym_4585 Φ β r, (aux_sym_3342 : ℝ)) + Real.log (∏ _α : aux_sym_4585 Φ β r, (Q : ℝ)) ≤
      sc.T ^ (1 / 100 : ℝ) := by
    rw [aux_sym_8200, aux_sym_8200, h_step_6040]
    linarith only [h_step_11176 h_step_29463, h_step_11176 h_step_6634, h_step_22072]
  have hΓ : Real.log (Fintype.card (aux_sym_5838.Box fun _ : aux_sym_4585 Φ β r => Q₂)) ≤ sc.T ^ (1 / 100 : ℝ) := by
    rw [hcard, h_step_6040]
    linarith only [h_step_11176 h_step_44939, h_step_22072, mul_nonneg hu0 hu0]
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
  have h_step_2225 : ∀ i : Fin 3, AuxNs5581 (aux_sym_9018 (β := β) (some (auxDef_8627 i)) Q (AuxStruct302.aux_decl_151 fun x => (J x).toAuxStruct96.toAuxStruct302))
      (R₀ / t) (3 * aux_sym_7357.aux_decl_302 sc 5) := by
    intro i
    have hH : Real.log (∏ _α : aux_sym_4585 Φ β r, (aux_sym_3342 : ℝ)) ≤ sc.T ^ 2 := by
      rw [aux_sym_8200]; exact (h_step_11176 h_step_29463).trans h_step_40948
    have hl := aux_sym_10207.AuxNs200.MeasureLogNs3.log_of_prod_lem hr (some (auxDef_8627 i)) Q (Y := AuxStruct302.aux_decl_151 fun x => (J x).toAuxStruct96.toAuxStruct302)
      (σ := sc.T) hN.fld_2639 aux_sym_9572 h_step_29897 hH (h_step_6880.trans h_step_29897) h_step_9485 h_step_53794 h_step_15992 hpi
    exact aux_lem_6015 (aux_sym_10207.aux_sym_5838.aux_lem_11380 hl) (fun _ => rfl) (h_step_27003.trans h_step_17170)
      (by linarith only [h_step_6430, h_step_1013])
  have h_step_10874 : AuxNs5581 (AuxStruct302.aux_sym_8746 1 : AuxStruct302 w (aux_sym_5838.Box fun _ : aux_sym_4585 Φ β r => Q₂)) (R₀ / t) (3 * aux_sym_7357.aux_decl_302 sc 5) := by
    have hH : ∀ X : aux_sym_1797 → aux_sym_5838.Box (fun _ : aux_sym_4585 Φ β r => Q₂), AuxNs2909 X →
        H (fun o => id (X o)) ≤ sc.T ^ 2 := by
      intro X hX
      have h1 : H X ≤ Real.log (Fintype.card (aux_sym_5838.Box fun _ : aux_sym_4585 Φ β r => Q₂)) := aux_sym_4249.AuxNs1028.AuxNs1232.log_card_le_lem_12 hX.1
      rw [hcard] at h1
      exact h1.trans ((h_step_11176 h_step_44939).trans h_step_40948)
    have hz := AuxNs207.log_of_nnreal_lem_4 hr (1 : ℝ≥0) (by simp only [NNReal.coe_one]; exact one_le_pow₀ aux_sym_4939)
      (id : aux_sym_5838.Box (fun _ : aux_sym_4585 Φ β r => Q₂) → _) aux_sym_9572 h_step_29897 hH (by positivity) (by positivity)
      (aux_lem_17498 (w := w))
    refine aux_lem_6015 (aux_sym_10207.aux_sym_5838.aux_lem_11380 hz) (fun X => aux_sym_3680 _) ?_ ?_
    · have := h_step_30985.trans h_step_17170
      simp only [NNReal.coe_one]
      linarith only [this]
    · simp only [NNReal.coe_one]
      linarith only [h_step_5150, h_step_1013]
  have he : 0 ≤ aux_sym_7357.aux_decl_302 sc 5 := Real.rpow_nonneg aux_sym_4786.le _
  have key : ∀ g : aux_sym_5838.Box (fun _ : aux_sym_4585 Φ β r => Q₂) → aux_sym_5838.Box (fun _ : aux_sym_4585 Φ β r => Q₂),
      Function.Injective g →
      Le (fun a d => zmodDef_292 a (g d)) (auxDef_9483 h Q R₀ (AuxStruct302.aux_decl_151 fun x => (J x).toAuxStruct96.toAuxStruct302))
        (AuxStruct302.aux_sym_8746 1 : AuxStruct302 w (aux_sym_5838.Box fun _ : aux_sym_4585 Φ β r => Q₂))
        (300 * aux_sym_7357.aux_decl_302 sc 5 * Real.sqrt (Fintype.card (aux_sym_4585 Φ β r))) := by
    intro g hg
    have h_step_3829 : ∀ i : Fin 3, Le (fun a d => zmodDef_292 a (g d))
        (aux_sym_9018 (β := β) (some (auxDef_8627 i)) Q (AuxStruct302.aux_decl_151 fun x => (J x).toAuxStruct96.toAuxStruct302))
        (AuxStruct302.aux_sym_8746 1 : AuxStruct302 w (aux_sym_5838.Box fun _ : aux_sym_4585 Φ β r => Q₂)) (aux_sym_7357.aux_decl_302 sc 5) := fun i =>
      of_log_card_lem_5 hE.aux_sym_4140 _ h_step_22640 _ g hg h_step_17569 hQ₂ hq hΓ hE.aux_sym_2731
    have hc := of_nnreal_lem_162 aux_injective_lem_52 aux_lem_33314 (by norm_num) ht (R := R₀) (R' := R₀)
      (ξ := fun i => aux_sym_9018 (β := β) (some (auxDef_8627 i)) Q (AuxStruct302.aux_decl_151 fun x => (J x).toAuxStruct96.toAuxStruct302))
      (y := fun _ => (AuxStruct302.aux_sym_8746 1 : AuxStruct302 w (aux_sym_5838.Box fun _ : aux_sym_4585 Φ β r => Q₂))) h_step_3829 h_step_2225 (fun _ => h_step_10874)
    have hn := of_nnreal_lem_450 aux_injective_lem_52 aux_lem_33314 (by norm_num) ht
      (R := R₀) (AuxStruct302.aux_sym_8746 1 : AuxStruct302 w (aux_sym_5838.Box fun _ : aux_sym_4585 Φ β r => Q₂)) h_step_10874
    have hfin := aux_lem_32163 hc hn
    refine aux_lem_29511 hfin ?_
    have hsq : 1 ≤ Real.sqrt (Fintype.card (aux_sym_4585 Φ β r)) := by
      rw [show (1 : ℝ) = Real.sqrt 1 by simp]
      exact Real.sqrt_le_sqrt hM1
    have h_step_40367 : (100 : ℝ) / t ≤ 100 * aux_sym_7357.aux_decl_302 sc 5 := by
      rw [div_eq_mul_one_div]; exact mul_le_mul_of_nonneg_left htT (by norm_num)
    have h_step_11716 : (22 : ℝ) / t ≤ 22 * aux_sym_7357.aux_decl_302 sc 5 := by
      rw [div_eq_mul_one_div]; exact mul_le_mul_of_nonneg_left htT (by norm_num)
    calc aux_sym_7357.aux_decl_302 sc 5 + 20 * (3 * aux_sym_7357.aux_decl_302 sc 5) + 100 / (t : ℝ) + 2 * (2 * (3 * aux_sym_7357.aux_decl_302 sc 5) + 22 / (t : ℝ))
        ≤ 300 * aux_sym_7357.aux_decl_302 sc 5 * 1 := by linarith
      _ ≤ 300 * aux_sym_7357.aux_decl_302 sc 5 * Real.sqrt (Fintype.card (aux_sym_4585 Φ β r)) := by gcongr
  exact ⟨key id Function.injective_id, key (fun d => -d) neg_injective⟩

end aux_sym_10207.AuxNs200.AuxNs2300
