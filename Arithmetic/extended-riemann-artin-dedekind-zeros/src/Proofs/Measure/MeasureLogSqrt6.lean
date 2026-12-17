module
public import Proofs.Measure.MeasureExpLogDefs
public import Proofs.Measure.MeasureLogNnreal15
public import Proofs.Measure.MeasureDistLogLe4
public import Proofs.Measure.MeasureZmodFilter45
public import Proofs.Measure.MeasureDistNnreal2
public import Proofs.Measure.MeasureDistSqrt2
public import Proofs.Measure.MeasureLogNnreal12
public import Proofs.Measure.MeasureLogSqrt16
public import Proofs.Measure.MeasureNnrealLe2
public import Proofs.Measure.MeasureSqrtNnrealLe
public import Proofs.Measure.MeasureNnreal4

@[expose] public section

open MeasureTheory
open scoped NNReal BigOperators

noncomputable section

namespace aux_sym_10207.AuxNs200.AuxNs1923

open aux_sym_9833 aux_sym_4249 aux_sym_4249.aux_sym_1256 aux_sym_10020 aux_sym_10207.AuxNs207 aux_sym_10207.AuxNs829 aux_sym_10207.AuxNs200
open aux_sym_4249.aux_sym_1256.aux_sym_1069 aux_sym_10207.AuxNs2329

def logSqrtCardDef_14 : Prop :=
  ∃ c : ℕ, ∃ C₀ : ℝ, ∀ C : ℝ, C₀ ≤ C → ∀ {w : aux_sym_9833.AuxNs1686} {sc : AuxStruct286} {h η β : ℝ} {r : ℕ} {Φ : Type}
    [Fintype Φ] [DecidableEq Φ] {q q₁ q' q₁' aux_sym_4692 : ℕ} [NeZero q] [NeZero q₁] [NeZero q'] [NeZero q₁'] [NeZero aux_sym_4692]
    {h_step_51540 : Φ × Fin (r + 1) → aux_sym_2427} {k₀ : ℤ} {D R o ν lo U δ δ₁ S Λ e aux_sym_1409 S₁ h_step_27043 z : ℝ} {R₀ R' : ℕ}
    {Θ h_step_38513 US zc : ℝ},
    aux_sym_25 h η β r k₀ → aux_sym_7357.auxDef_12108 sc →
    ∀ s : AuxNs259.AuxNs5245 w sc h η β r Φ q q₁ h_step_51540 k₀ D R o ν lo U δ δ₁ S Λ e,
    4 ^ aux_sym_637 β r * (aux_sym_637 β r + 1) * sc.T ^ 10 * q' ≤ q → sc.T ^ C ≤ q' →
    AuxNs207.AuxStruct74 aux_sym_1409 S₁ h_step_27043 → Real.log q ≤ z → 1 ≤ z →
    aux_sym_9400 h * aux_sym_3513 β r * (C * (R + 1 + Real.sqrt (Fintype.card (Φ × Fin (r + 1)) * z + 1) * Real.log S₁) * (aux_sym_637 β r + 1) + C * Real.sqrt (aux_sym_637 β r + 1) * (o + 1)) + 2 ≤ R₀ → (R₀ : ℝ) ≤ h * sc.T →
    C * aux_sym_3513 β r * (R + 1 + Real.sqrt (Fintype.card (Φ × Fin (r + 1)) * z + 1) * Real.log S₁) * (aux_sym_637 β r + 1) ≤ S₁ → aux_sym_3513 β r * (aux_sym_637 β r + 1) ^ 2 * D ≤ aux_sym_1409 / 10 ^ 10 →
    AuxNs1240 c Θ w sc h η β r Φ k₀ z lo U h_step_38513 US zc δ δ₁ o e Λ →
    (aux_sym_4692 : ℝ) * sc.T ^ 4 ≤ q' → 4 ^ aux_sym_637 β r * (aux_sym_637 β r + 1) * sc.T ^ 10 * aux_sym_4692 ≤ q₁' → (q₁' : ℝ) ≤ q →
    Real.log (∏ _x : aux_sym_4585 Φ β r, (q : ℝ)) ≤ S →
    Real.log (∏ _x : aux_sym_4585 Φ β r, (q : ℝ)) ≤ sc.T ^ (1 / 2000 : ℝ) →
    aux_sym_9400 h * aux_sym_3513 β r * sc.G ^ 2 + 2 ≤ R' → (R' : ℝ) ≤ sc.G ^ 4 →
    ∀ h_step_48389 : ∀ x : aux_sym_4585 Φ β r, ZmodDistLogStruct2 w sc q₁' ((auxDef_11121 (β := β) h η k₀ x).aux_sym_3831 h η), (∀ x, aux_sym_7357.ZmodNnrealStruct (h_step_48389 x)) →
    ∀ ε : ℝ, Le zmodDef_292 (aux_decl_291 (β := β) s.y) (AuxStruct302.aux_decl_151 fun x => (h_step_48389 x).toAuxStruct302) ε →
      Le zmodDef_292 (auxDef_9483 h q' R₀ (aux_decl_291 (β := β) s.y)) (auxDef_9483 h aux_sym_4692 R' (AuxStruct302.aux_decl_151 fun x => (h_step_48389 x).toAuxStruct302))
        (ε + (C₀ * aux_sym_7357.aux_decl_302 sc 8 + C₀ * Real.sqrt (aux_sym_637 β r + 1) * o + C₀ * h_step_27043 +
          C₀ * (aux_sym_637 β r + 1) * (e + Λ * aux_sym_9833.aux_sym_406 (sc.T ^ (-3 : ℝ)) S)) * Real.sqrt (Fintype.card (aux_sym_4585 Φ β r)))

set_option maxHeartbeats 800000 in
theorem aux_sym_10363 : logSqrtCardDef_14 := by
  obtain ⟨aux_sym_10311, hA⟩ := log_nnreal_le_lem_19
  obtain ⟨aux_sym_5538, h_step_36503, aux_sym_7773⟩ := AuxNs6707.log_sqrt_le_lem_89
  refine ⟨max aux_sym_10311 2, 20 * aux_sym_5538 + 200, ?_⟩
  intro C hC w sc h η β r Φ _ _ q q₁ q' q₁' aux_sym_4692 _ _ _ _ _ h_step_51540 k₀ D R o ν lo U δ δ₁ S Λ e aux_sym_1409 S₁ h_step_27043 z R₀ R'
    Θ h_step_38513 US zc hN hT s hq h_step_5398 h_step_10213 hz aux_sym_10234 hR₀ h_step_52922 hS₁ hD h_step_51115 h_step_49821 h_step_24518 h_step_16838 h_step_36126 h_step_6243 h_step_25986 h_step_29233 h_step_48389 h_step_21185
    ε hε
  have env := h_step_51115.env
  have aux_sym_9572 : (1 : ℝ) ≤ sc.T := le_trans (one_le_pow₀ (by norm_num) : (1 : ℝ) ≤ 10 ^ 5000) hT.1
  have aux_sym_4786 : (0 : ℝ) < sc.T := by linarith
  by_cases aux_sym_7333 : Fintype.card (aux_sym_4585 Φ β r) = 0
  · have hE : IsEmpty (aux_sym_4585 Φ β r) := Fintype.card_eq_zero_iff.mp aux_sym_7333
    rw [aux_sym_7333, Nat.cast_zero, Real.sqrt_zero, mul_zero, add_zero]
    have hsub : ∀ {m : ℕ} (a b : aux_sym_5838.Box fun _ : aux_sym_4585 Φ β r => m), a = b := fun a b =>
      funext fun x => hE.elim x
    refine ⟨fun d => ⟨fun a b _ => hsub a b, fun b => ⟨b, hsub _ _⟩⟩, fun A X h_step_34477 => ?_⟩
    have hA' : (fun o => zmodDef_292 (A o) (X o)) = A := funext fun o => hsub _ _
    rw [hA', dist_self]
    let E : (aux_sym_5838.Box (fun _ : aux_sym_4585 Φ β r => q') × aux_sym_5838.Box (fun _ : aux_sym_4585 Φ β r => aux_sym_4692)) ≃
        (aux_sym_5838.Box (fun _ : aux_sym_4585 Φ β r => q) × aux_sym_5838.Box (fun _ : aux_sym_4585 Φ β r => q₁')) :=
      { toFun := fun _ => (fun x => hE.elim x, fun x => hE.elim x)
        invFun := fun _ => (fun x => hE.elim x, fun x => hE.elim x)
        left_inv := fun p => Prod.ext (hsub _ _) (hsub _ _)
        right_inv := fun p => Prod.ext (hsub _ _) (hsub _ _) }
    have hU := aux_lem_17925 h_step_34477 E
    have h0 := hε.2 (fun o => (E (A o, X o)).1) (fun o => (E (A o, X o)).2) hU
    exact le_trans dist_nonneg h0
  have hM1 : (1 : ℝ) ≤ Fintype.card (aux_sym_4585 Φ β r) := by exact_mod_cast Nat.one_le_iff_ne_zero.mpr aux_sym_7333
  have aux_sym_514 : 2 ≤ max aux_sym_10311 2 := le_max_right _ _
  have h_step_45916 := hN.fld_2271
  have h_step_10953 : β ≤ 1 := by linarith [hN.fld_1526]
  have h_step_42797 : (20 : ℝ) ≤ Θ := by
    have : (20 : ℝ) ≤ 1 / β := by rw [le_div_iff₀ h_step_45916]; linarith [hN.fld_1526]
    linarith [h_step_51115.fld_472]
  have h_step_13744 : Θ ^ 2 ≤ sc.T :=
    le_trans (pow_le_pow_right₀ (by linarith) aux_sym_514) env.fld_1300
  have h_step_54183 : Θ ≤ Θ ^ 2 := le_self_pow₀ (by linarith) (by norm_num)
  have h_step_37268 : 2 * Θ ≤ Θ ^ 2 := by
    have h1 : 2 * Θ ≤ Θ * Θ := mul_le_mul_of_nonneg_right (by linarith) (by linarith)
    have h2 : Θ ^ 2 = Θ * Θ := by ring
    linarith
  have h_step_6216 : sc.T ≤ h := le_trans (le_self_pow₀ aux_sym_9572 (by omega)) env.aux_sym_10381
  have hr1 : (1 : ℝ) ≤ r := by exact_mod_cast hN.fld_2639
  have hr0 : (0 : ℝ) ≤ r := by linarith
  have h_step_27763 : 2 * (r : ℝ) ≤ aux_sym_637 β r := by
    have h1 : 60 * (r : ℝ) / β ≤ (aux_sym_637 β r : ℝ) := by unfold aux_sym_637; exact Nat.le_ceil _
    have h2 : 60 * (r : ℝ) ≤ 60 * (r : ℝ) / β := by
      rw [le_div_iff₀ h_step_45916]
      have := mul_le_mul_of_nonneg_left h_step_10953 (by linarith : (0 : ℝ) ≤ 60 * r)
      linarith
    linarith
  have hρ : (aux_sym_3513 β r : ℝ) = aux_sym_637 β r + 2 * r := by simp [aux_sym_3513]
  have h_step_36804 : (1 : ℝ) ≤ aux_sym_3513 β r := by rw [hρ]; linarith
  have h_step_17569 : (aux_sym_637 β r : ℝ) + 2 * r ≤ sc.T := by linarith [h_step_51115.fld_2346]
  have h_step_23892 : (0 : ℝ) ≤ (aux_sym_637 β r : ℝ) := Nat.cast_nonneg _
  have h_step_37184 : aux_sym_9400 h = 7 / 5 * h := rfl
  have h_step_37854 : 0 < aux_sym_9400 h * (aux_sym_3513 β r : ℝ) := by
    rw [h_step_37184]; have := hN.h_pos; positivity
  have ht := Real.coe_toNNReal (aux_sym_9400 h * (aux_sym_3513 β r : ℝ)) h_step_37854.le
  obtain ⟨t, h_step_40009⟩ : ∃ t : ℝ≥0, t = Real.toNNReal (aux_sym_9400 h * (aux_sym_3513 β r : ℝ)) := ⟨_, rfl⟩
  rw [← h_step_40009] at ht
  have h_step_23726 : sc.T ≤ (t : ℝ) := by
    rw [ht, h_step_37184]
    have h1 := mul_le_mul_of_nonneg_left h_step_36804 hN.h_pos.le
    have h2 : 0 ≤ h * (aux_sym_3513 β r : ℝ) := mul_nonneg hN.h_pos.le (by linarith)
    linarith
  have aux_sym_9449 : (0 : ℝ) < (t : ℝ) := by linarith
  have h_step_47576 : 0 < t := by exact_mod_cast aux_sym_9449
  have h_step_53183 : (0 : ℝ) < q' := Nat.cast_pos.mpr (Nat.pos_of_ne_zero (NeZero.ne q'))
  have h_step_52796 : (0 : ℝ) < q₁' := Nat.cast_pos.mpr (Nat.pos_of_ne_zero (NeZero.ne q₁'))
  have h_step_22689 : (q' : ℝ) ≤ q := by
    have h1 : (1 : ℝ) ≤ 4 ^ aux_sym_637 β r * ((aux_sym_637 β r : ℝ) + 1) * sc.T ^ 10 :=
      one_le_mul_of_one_le_of_one_le (one_le_mul_of_one_le_of_one_le (one_le_pow₀ (by norm_num))
        (by linarith)) (one_le_pow₀ aux_sym_9572)
    have h2 := mul_le_mul_of_nonneg_right h1 h_step_53183.le
    linarith
  have hq3 : 3 ^ aux_sym_637 β r * ((aux_sym_637 β r : ℝ) + 1) * (aux_sym_4692 : ℝ) * sc.T ^ 4 ≤ q₁' := by
    have aux_sym_4030 : (3 : ℝ) ^ aux_sym_637 β r ≤ 4 ^ aux_sym_637 β r := pow_le_pow_left₀ (by norm_num) (by norm_num) _
    have h_step_47569 : sc.T ^ 4 ≤ sc.T ^ 10 := pow_le_pow_right₀ aux_sym_9572 (by norm_num)
    have h_step_29981 : (0 : ℝ) ≤ aux_sym_4692 := Nat.cast_nonneg _
    calc 3 ^ aux_sym_637 β r * ((aux_sym_637 β r : ℝ) + 1) * (aux_sym_4692 : ℝ) * sc.T ^ 4
        ≤ 4 ^ aux_sym_637 β r * ((aux_sym_637 β r : ℝ) + 1) * (aux_sym_4692 : ℝ) * sc.T ^ 10 := by gcongr
      _ = 4 ^ aux_sym_637 β r * ((aux_sym_637 β r : ℝ) + 1) * sc.T ^ 10 * aux_sym_4692 := by ring
      _ ≤ q₁' := h_step_24518
  have h_step_660 : Real.log (∏ _x : aux_sym_4585 Φ β r, (q' : ℝ)) ≤ Real.log (∏ _x : aux_sym_4585 Φ β r, (q : ℝ)) :=
    Real.log_le_log (by simp only [Finset.prod_const]; positivity)
      (by simp only [Finset.prod_const]; exact pow_le_pow_left₀ h_step_53183.le h_step_22689 _)
  have aux_sym_5417 := aux_le_lem_5787 hT h_step_660 h_step_6243
  have h_step_7959 : Real.log q ≤ sc.T := by linarith [h_step_51115.aux_sym_7790]
  have h_step_3058 : Real.log q₁' ≤ sc.T := le_trans (Real.log_le_log h_step_52796 h_step_16838) h_step_7959
  have hMod := aux_lem_26590 (β := β) h_step_51115.fld_2153 h_step_51115.aux_sym_3324 s.mod
  have aux_sym_6589 : ∀ i : Fin 3, ∀ u : ℤ, some (auxDef_8627 i) = some u → |u| ≤ 2 := by
    intro i u hu
    cases Option.some.inj hu
    fin_cases i <;> simp [auxDef_8627]
  have h_step_2225 : ∀ i : Fin 3, Le zmodDef_292 (aux_sym_9018 (β := β) (some (auxDef_8627 i)) q' (aux_decl_291 (β := β) s.y))
      (aux_sym_9018 (β := β) (some (auxDef_8627 i)) aux_sym_4692 (AuxStruct302.aux_decl_151 fun x => (h_step_48389 x).toAuxStruct302))
      (ε + ((aux_sym_637 β r : ℝ) + 1) * e + ((aux_sym_637 β r : ℝ) + 1) * Λ * aux_sym_9833.aux_sym_406 (sc.T ^ (-3 : ℝ)) S +
        aux_sym_7357.aux_decl_302 sc 5) := fun i =>
    of_log_card_lem hT hN.fld_2639 h_step_17569 _ _ hε hMod h_step_36126 h_step_49821 hq3 aux_sym_5417 env.aux_sym_2731 _ (aux_sym_6589 i)
  have h_step_43769 : aux_sym_5538 ≤ C := by linarith
  have h_step_6475 := h_step_51115.fld_2075
  have h_step_45509 : (0 : ℝ) ≤ S₁ := by linarith [h_step_10213.fld_2679]
  have h_step_15909 := aux_le_lem_9985 h_step_36503 h_step_43769 (by linarith) (by linarith) h_step_45509 hS₁
  have hy0 : 0 ≤ C * Real.sqrt ((aux_sym_637 β r : ℝ) + 1) * (o + 1) := by
    have : 0 ≤ C := by linarith
    positivity
  have h_step_30779 : aux_sym_9400 h * (aux_sym_3513 β r : ℝ) *
      (C * (R + 1 + Real.sqrt (Fintype.card (Φ × Fin (r + 1)) * z + 1) * Real.log S₁) *
        ((aux_sym_637 β r : ℝ) + 1) + C * Real.sqrt ((aux_sym_637 β r : ℝ) + 1) * (o + 1)) + 2 ≤ R₀ := hR₀
  have h_step_10943 := aux_le_lem_6982 h_step_36503 h_step_43769 h_step_37854 (by linarith) hy0 (Nat.cast_nonneg R₀) h_step_30779
  rw [← ht] at h_step_10943
  have h_step_52098 : 0 ≤ h_step_27043 := le_trans (by have := h_step_10213.fld_2679; positivity) h_step_10213.fld_1423
  have h_step_55164 : 0 ≤ aux_sym_5538 * (Real.sqrt ((aux_sym_637 β r : ℝ) + 1) * (o + h_step_27043)) := by positivity
  have h_step_49540 : 0 ≤ aux_sym_7357.aux_decl_302 sc 6 := Real.rpow_nonneg aux_sym_4786.le _
  have h_step_25288 : ∀ i : Fin 3, AuxNs5581 (aux_sym_9018 (β := β) (some (auxDef_8627 i)) q' (aux_decl_291 (β := β) s.y))
      ((R₀ : ℝ) / (t : ℝ)) (aux_sym_5538 * (Real.sqrt ((aux_sym_637 β r : ℝ) + 1) * (o + h_step_27043)) + aux_sym_7357.aux_decl_302 sc 6) := fun i =>
    aux_lem_21713 (aux_sym_7773 hN s.rat h_step_6475 h_step_10213 hz aux_sym_10234 h_step_15909 hD h_step_10943 i) (le_add_of_nonneg_right h_step_49540)
  have aux_sym_7803 : sc.G ^ 2 ≤ (R' : ℝ) / (t : ℝ) := by
    rw [le_div_iff₀ aux_sym_9449, ht]
    have h1 : sc.G ^ 2 * (aux_sym_9400 h * (aux_sym_3513 β r : ℝ)) = aux_sym_9400 h * (aux_sym_3513 β r : ℝ) * sc.G ^ 2 := by ring
    linarith
  have hyR : ∀ i : Fin 3, AuxNs5581 (aux_sym_9018 (β := β) (some (auxDef_8627 i)) aux_sym_4692 (AuxStruct302.aux_decl_151 fun x => (h_step_48389 x).toAuxStruct302))
      ((R' : ℝ) / (t : ℝ)) (aux_sym_5538 * (Real.sqrt ((aux_sym_637 β r : ℝ) + 1) * (o + h_step_27043)) + aux_sym_7357.aux_decl_302 sc 6) := fun i =>
    aux_lem_21713 (MeasureNnrealNs5.aux_lem_6665 (hA hN (h_step_51115.mono (le_max_left _ _)) h_step_3058 h_step_48389 h_step_21185 i) aux_sym_7803)
      (le_add_of_nonneg_left h_step_55164)
  have h_step_25907 := AuxNs207.of_nnreal_lem_162 aux_injective_lem_52 aux_lem_33314 (by norm_num) h_step_47576 h_step_2225 h_step_25288 hyR
  have hcard : (Fintype.card (aux_sym_4585 Φ β r) : ℝ) =
      Fintype.card (Φ × Fin (r + 1)) * ((aux_sym_637 β r : ℝ) + 1) := by
    simp [aux_sym_4585, Fintype.card_prod, Fintype.card_fin]
  have hm1 : 1 ≤ Real.sqrt (Fintype.card (aux_sym_4585 Φ β r)) := by
    rw [show (1 : ℝ) = Real.sqrt 1 from Real.sqrt_one.symm]
    exact Real.sqrt_le_sqrt hM1
  have hΦ : (1 : ℝ) ≤ Fintype.card (Φ × Fin (r + 1)) := by
    have h0 : Fintype.card (Φ × Fin (r + 1)) ≠ 0 := by
      intro h0
      have : (Fintype.card (aux_sym_4585 Φ β r) : ℝ) = 0 := by rw [hcard, h0]; simp
      exact aux_sym_7333 (by exact_mod_cast this)
    exact_mod_cast Nat.one_le_iff_ne_zero.mpr h0
  have h_step_37784 : Real.sqrt ((aux_sym_637 β r : ℝ) + 1) ≤ Real.sqrt (Fintype.card (aux_sym_4585 Φ β r)) := by
    apply Real.sqrt_le_sqrt
    rw [hcard]
    have := mul_le_mul_of_nonneg_right hΦ (by linarith : (0 : ℝ) ≤ (aux_sym_637 β r : ℝ) + 1)
    linarith
  have h_step_37699 : ∀ k, k ≤ 8 → aux_sym_7357.aux_decl_302 sc k ≤ aux_sym_7357.aux_decl_302 sc 8 := by
    intro k hk
    unfold aux_sym_7357.aux_decl_302
    apply Real.rpow_le_rpow_of_exponent_le aux_sym_9572
    have : ((1 : ℝ) / 3) ^ 8 ≤ (1 / 3) ^ k := pow_le_pow_of_le_one (by norm_num) (by norm_num) hk
    linarith
  have h_step_43133 : 1 / (t : ℝ) ≤ aux_sym_7357.aux_decl_302 sc 8 := by
    have h1 := aux_le_lem_4255 hT (le_refl (1 : ℝ)) (Real.one_le_rpow aux_sym_9572 (by norm_num)) h_step_23726
    have h2 : 0 ≤ aux_sym_9833.aux_sym_406 (1 * sc.T ^ (-10 : ℝ)) (sc.T ^ (1 / 2000 : ℝ)) := Real.sqrt_nonneg _
    have h3 : 2 / (t : ℝ) = 2 * (1 / (t : ℝ)) := by ring
    linarith
  have hfin := aux_le_lem_5197 (ε := ε) (κ := aux_sym_9833.aux_sym_406 (sc.T ^ (-3 : ℝ)) S) (r₁ := (aux_sym_637 β r : ℝ) + 1)
    (sq := Real.sqrt ((aux_sym_637 β r : ℝ) + 1)) (m := Real.sqrt (Fintype.card (aux_sym_4585 Φ β r))) (o := o) (h_step_27043 := h_step_27043)
    (t := (t : ℝ)) h_step_36503 h_step_51115.aux_sym_3324 h_step_51115.fld_2153
    (Real.sqrt_nonneg _) (h_step_37699 5 (by norm_num)) (h_step_37699 6 (by norm_num)) h_step_43133
    (Real.rpow_nonneg aux_sym_4786.le _) (by linarith) (Real.sqrt_nonneg _) h_step_6475 h_step_52098 hm1 h_step_37784
  subst h_step_40009
  unfold auxDef_9483
  exact AuxNs207.aux_lem_29511 h_step_25907 hfin

end aux_sym_10207.AuxNs200.AuxNs1923
