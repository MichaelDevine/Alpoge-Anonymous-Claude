module
public import Proofs.Measure.MeasureZmodDist48
public import Proofs.Measure.MeasureExpLog20
public import Proofs.Measure.MeasureLogNnreal12
public import Proofs.Measure.MeasureDistNnrealLe5
public import Proofs.Measure.MeasureDistSqrt2
public import Proofs.Measure.MeasureLogSqrt6
public import Proofs.Measure.MeasureNnrealLe3
public import Proofs.Measure.MeasureZmodNnrealLe5
public import Proofs.Measure.MeasureSqrtNnrealLe
public import Proofs.Measure.MeasureZmodExp7

@[expose] public section

open MeasureTheory
open scoped NNReal BigOperators

noncomputable section

namespace aux_sym_10207.AuxNs200

open aux_sym_9833 aux_sym_4249 aux_sym_4249.aux_sym_1256 aux_sym_10020 aux_sym_10207.AuxNs207 aux_sym_10207.AuxNs829

def logSqrtCardDef_8 : Prop :=
  ∃ c : ℕ, ∃ C : ℝ, ∀ {w : aux_sym_9833.AuxNs1686} {sc : AuxStruct286} {h η β : ℝ} {r : ℕ} {Φ : Type} [Fintype Φ] [DecidableEq Φ]
    {q q₁ q' : ℕ} [NeZero q] [NeZero q₁] [NeZero q'] {h_step_51540 : Φ × Fin (r + 1) → aux_sym_2427} {k₀ : ℤ}
    {D R o ν lo U δ δ₁ S Λ e aux_sym_1409 S₁ h_step_27043 z : ℝ} {R₀ : ℕ} {Θ h_step_38513 US zc : ℝ} {q₂ : ℕ} [NeZero q₂],
    aux_sym_25 h η β r k₀ → aux_sym_7357.auxDef_12108 sc →
    ∀ s : AuxNs259.AuxNs5245 w sc h η β r Φ q q₁ h_step_51540 k₀ D R o ν lo U δ δ₁ S Λ e,
    4 ^ aux_sym_637 β r * (aux_sym_637 β r + 1) * sc.T ^ 10 * q' ≤ q → sc.T ^ C ≤ q' →
    AuxNs207.AuxStruct74 aux_sym_1409 S₁ h_step_27043 → Real.log q ≤ z → 1 ≤ z →
    aux_sym_9400 h * aux_sym_3513 β r * (C * (R + 1 + Real.sqrt (Fintype.card (Φ × Fin (r + 1)) * z + 1) * Real.log S₁) * (aux_sym_637 β r + 1) + C * Real.sqrt (aux_sym_637 β r + 1) * (o + 1)) + 2 ≤ R₀ → (R₀ : ℝ) ≤ h * sc.T →
    C * aux_sym_3513 β r * (R + 1 + Real.sqrt (Fintype.card (Φ × Fin (r + 1)) * z + 1) * Real.log S₁) * (aux_sym_637 β r + 1) ≤ S₁ → aux_sym_3513 β r * (aux_sym_637 β r + 1) ^ 2 * D ≤ aux_sym_1409 / 10 ^ 10 →
    AuxNs1240 c Θ w sc h η β r Φ k₀ z lo U h_step_38513 US zc δ δ₁ o e Λ →
    zc ≤ Real.log q₂ → 4 ^ aux_sym_637 β r * sc.T ^ c * q₂ ≤ q₁ → (q₂ : ℝ) * sc.T ^ 20 ≤ q' →
    Real.log (∏ _x : aux_sym_4585 Φ β r, (q : ℝ)) ≤ S →
    Real.log (∏ _x : aux_sym_4585 Φ β r, (q : ℝ)) ≤ sc.T ^ (1 / 2000 : ℝ) →
    ∀ ζ : ∀ x : aux_sym_4585 Φ β r, ZmodDistLogStruct2 w sc q₂ ((auxDef_1082 (β := β) h η k₀ x).aux_sym_3831 h η), (∀ x, aux_sym_7357.ZmodNnrealStruct (ζ x)) →
      Le zmodDef_292 (auxDef_9483 h q' R₀ (aux_decl_291 (β := β) s.y)) (AuxStruct302.aux_decl_151 fun x => (ζ x).toAuxStruct302)
        ((8 * δ₁ + C * aux_sym_7357.aux_decl_302 sc 8 + C * η * Real.sqrt (r * Θ) + C * Real.sqrt (aux_sym_637 β r + 1) * o + C * h_step_27043 +
          C * (aux_sym_637 β r + 1) * (e + Λ * aux_sym_9833.aux_sym_406 (sc.T ^ (-3 : ℝ)) S)) * Real.sqrt (Fintype.card (aux_sym_4585 Φ β r)))

theorem aux_lem_31190 : logSqrtCardDef_8 := by
  obtain ⟨aux_sym_3954, aux_sym_4221, hW⟩ := AuxNs1923.aux_lem_13622
  obtain ⟨aux_sym_9065, aux_sym_5538, hL⟩ := AuxNs1923.aux_sym_10363
  obtain ⟨h_step_24890, aux_sym_7765, hU⟩ := aux_lem_18474
  obtain ⟨c, hc₀, h_step_455⟩ := AuxNs1923.aux_le_lem_1224 (max 1 (max aux_sym_3954 (max aux_sym_9065 h_step_24890)))
  obtain ⟨K, hK⟩ : ∃ K : ℝ, K = |aux_sym_4221| + |aux_sym_5538| + |aux_sym_7765| + 1 := ⟨_, rfl⟩
  have hKW : aux_sym_4221 ≤ K := by linarith [le_abs_self aux_sym_4221, abs_nonneg aux_sym_5538, abs_nonneg aux_sym_7765]
  have hKL : aux_sym_5538 ≤ K := by linarith [le_abs_self aux_sym_5538, abs_nonneg aux_sym_4221, abs_nonneg aux_sym_7765]
  have hKU : aux_sym_7765 ≤ K := by linarith [le_abs_self aux_sym_7765, abs_nonneg aux_sym_5538, abs_nonneg aux_sym_4221]
  have hK1 : 1 ≤ K := by linarith [abs_nonneg aux_sym_7765, abs_nonneg aux_sym_5538, abs_nonneg aux_sym_4221]
  refine ⟨c, max aux_sym_5538 (8 * K), ?_⟩
  intro w sc h η β r Φ _ _ q q₁ q' _ _ _ h_step_51540 k₀ D R o ν lo U δ δ₁ S Λ e aux_sym_1409 S₁ h_step_27043 z R₀ Θ h_step_38513 US zc q₂ _
    hN hT s hq h_step_5398 h_step_10213 hz aux_sym_10234 hR₀ h_step_52922 hS₁ hD h_step_51115 aux_sym_1439 hq₂ h_step_15235 h_step_36126 h_step_6243 ζ hζ
  have aux_sym_9572 : (1 : ℝ) ≤ sc.T := le_trans (one_le_pow₀ (by norm_num) : (1 : ℝ) ≤ 10 ^ 5000) hT.1
  have aux_sym_4786 : (0 : ℝ) < sc.T := by linarith
  have h_step_37944 : aux_sym_3954 ≤ c := le_trans (le_trans (le_max_left _ _) (le_max_right _ _)) hc₀
  have aux_sym_10160 : aux_sym_9065 ≤ c :=
    le_trans (le_trans (le_trans (le_max_left _ _) (le_max_right _ _)) (le_max_right _ _)) hc₀
  have hcU : h_step_24890 ≤ c :=
    le_trans (le_trans (le_trans (le_max_right _ _) (le_max_right _ _)) (le_max_right _ _)) hc₀
  have hc1 : 1 ≤ c := le_trans (le_max_left _ _) hc₀
  obtain ⟨aux_sym_4692, q₁', R', h_step_29981, h_step_52796, h_step_49376, h_step_33125, h_step_3494, h_step_20977, h_step_54290, h_step_25986, h_step_29233⟩ :=
    h_step_455 hN h_step_51115 (Nat.pos_of_ne_zero (NeZero.ne q₂)) hq₂ h_step_15235
  haveI : NeZero aux_sym_4692 := ⟨h_step_29981.ne'⟩
  haveI : NeZero q₁' := ⟨h_step_52796.ne'⟩
  have h_step_28865 := h_step_51115.mono h_step_37944
  have h_step_18731 := h_step_51115.mono aux_sym_10160
  have h_step_39263 := h_step_51115.mono hcU
  have h_step_47397 : AuxNs1240 h_step_24890 Θ w sc h η β r Φ k₀ z lo U h_step_38513 US zc 0 0 0 0 0 :=
    { env := h_step_39263.env, fld_2346 := h_step_39263.fld_2346, aux_sym_7790 := h_step_39263.aux_sym_7790, aux_sym_4968 := h_step_39263.aux_sym_4968,
      fld_472 := h_step_39263.fld_472, r_le := h_step_39263.r_le, aux_sym_8401 := h_step_39263.aux_sym_8401, fld_746 := h_step_39263.fld_746,
      fld_1666 := h_step_39263.fld_1666, log_fld_14 := h_step_39263.log_fld_14, fld_2164 := h_step_39263.fld_2164, aux_sym_9825 := h_step_39263.aux_sym_9825,
      aux_sym_1510 := h_step_39263.aux_sym_1510, log_fld_60 := h_step_39263.log_fld_60, card_le := h_step_39263.card_le, fld_2373 := h_step_39263.fld_2373,
      fld_2500 := le_rfl, fld_2953 := le_rfl, fld_2075 := le_rfl, aux_sym_3324 := le_rfl, fld_2153 := le_rfl }
  have h_step_23292 : (0 : ℝ) < q₂ := Nat.cast_pos.mpr (Nat.pos_of_ne_zero (NeZero.ne q₂))
  have h_step_54871 : (0 : ℝ) < q₁' := Nat.cast_pos.mpr h_step_52796
  have h_step_25629 : (0 : ℝ) < aux_sym_4692 := Nat.cast_pos.mpr h_step_29981
  have h_step_8144 : (q₁' : ℝ) ≤ q₁ :=
    le_trans (le_mul_of_one_le_right (Nat.cast_nonneg _) (one_le_pow₀ aux_sym_9572)) h_step_20977
  have h_step_10218 : (q₁ : ℝ) ≤ q := le_trans (le_mul_of_one_le_right (Nat.cast_nonneg _) (one_le_pow₀ aux_sym_9572)) s.fld_1934
  have h_step_16838 : (q₁' : ℝ) ≤ q := le_trans h_step_8144 h_step_10218
  have h_step_38597 : (q₁' : ℝ) * sc.T ^ aux_sym_3954 ≤ q₁ :=
    le_trans (mul_le_mul_of_nonneg_left (pow_le_pow_right₀ aux_sym_9572
      (le_trans (le_max_left _ _) (le_max_right _ _))) (Nat.cast_nonneg _)) h_step_20977
  have h_step_31522 : zc ≤ Real.log q₁' := le_trans aux_sym_1439 (Real.log_le_log h_step_23292 h_step_54290)
  have h_step_3058 : Real.log q₁' ≤ z := le_trans (Real.log_le_log h_step_54871 h_step_16838) hz
  have h_step_40995 : Real.log q₁' ≤ US := by
    have h1 := h_step_51115.log_fld_14
    have h2 := h_step_51115.aux_sym_9825
    have h3 : 0 ≤ Real.log sc.T := Real.log_nonneg aux_sym_9572
    have h4 := Real.rpow_nonneg aux_sym_4786.le (1 / 2000 : ℝ)
    linarith
  have h_step_29410 : ∀ x : aux_sym_4585 Φ β r,
      ∃ ζ' : ZmodDistLogStruct2 w sc q₁' ((auxDef_11121 (β := β) h η k₀ x).aux_sym_3831 h η), aux_sym_7357.ZmodNnrealStruct ζ' := fun x =>
    (h_step_51115.aux_sym_8401 (auxDef_11121 (β := β) h η k₀ x) (aux_lem_5028 hN _ (Nat.lt_succ_iff.mp x.2.isLt))).2 q₁' h_step_31522 h_step_40995
  choose h_step_48389 h_step_21185 using h_step_29410
  by_cases aux_sym_7333 : Fintype.card (aux_sym_4585 Φ β r) = 0
  · haveI : IsEmpty (aux_sym_4585 Φ β r) := Fintype.card_eq_zero_iff.mp aux_sym_7333
    have hsub : ∀ a b : (∀ _x : aux_sym_4585 Φ β r, ZMod q'), a = b := fun a b => funext fun x => isEmptyElim x
    rw [aux_sym_7333, Nat.cast_zero, Real.sqrt_zero, mul_zero]
    unfold Le
    refine ⟨fun d => ⟨fun a b _ => hsub a b, fun b => ⟨b, hsub _ _⟩⟩, fun A X _ => ?_⟩
    have hA : (fun o => zmodDef_292 (A o) (X o)) = A := funext fun o => hsub _ _
    simp [hA]
  have h_step_32225 := hW hN s h_step_28865 hz h_step_38597 h_step_31522 h_step_36126 h_step_48389 h_step_21185
  have h_step_36174 := hL (max aux_sym_5538 (8 * K)) (le_max_left _ _) hN hT s hq h_step_5398 h_step_10213 hz aux_sym_10234 hR₀ h_step_52922 hS₁ hD h_step_18731 h_step_33125
    h_step_3494 h_step_16838 h_step_36126 h_step_6243 h_step_25986 h_step_29233 h_step_48389 h_step_21185 _ h_step_32225
  have hUle := hU hN h_step_47397 h_step_3494 h_step_49376 h_step_31522 aux_sym_1439 h_step_3058 h_step_25986 h_step_29233 h_step_48389 h_step_21185 ζ hζ
  have hbij : ∀ d : (∀ _x : aux_sym_4585 Φ β r, ZMod q₂),
      Function.Bijective fun a : (∀ _x : aux_sym_4585 Φ β r, ZMod q') => zmodDef_292 a d := by
    intro d
    have hf : (fun a : (∀ _x : aux_sym_4585 Φ β r, ZMod q') => zmodDef_292 a d) =
        fun a => a + fun x => ((d x).val : ZMod q') := by
      funext a x
      rfl
    rw [hf]
    exact (Equiv.addRight _).bijective
  have hM1 : (1 : ℝ) ≤ Fintype.card (aux_sym_4585 Φ β r) := by exact_mod_cast Nat.one_le_iff_ne_zero.mpr aux_sym_7333
  have h_step_35219 : (Fintype.card (aux_sym_4585 Φ β r) : ℝ) ≤ sc.T ^ (1 / 1000 : ℝ) := h_step_51115.env.aux_sym_2731
  have h_step_53901 : sc.T ^ (-10 : ℝ) = (sc.T ^ 10)⁻¹ := by
    rw [Real.rpow_neg aux_sym_4786.le, show (10 : ℝ) = ((10 : ℕ) : ℝ) by norm_num, Real.rpow_natCast]
  have h_step_31128 : (0 : ℝ) ≤ Fintype.card (aux_sym_4585 Φ β r) * sc.T ^ (-10 : ℝ) :=
    mul_nonneg (Nat.cast_nonneg _) (Real.rpow_nonneg aux_sym_4786.le _)
  have hτ1 : (Fintype.card (aux_sym_4585 Φ β r) : ℝ) * sc.T ^ (-10 : ℝ) ≤ 1 :=
    calc (Fintype.card (aux_sym_4585 Φ β r) : ℝ) * sc.T ^ (-10 : ℝ)
        ≤ sc.T ^ (1 / 1000 : ℝ) * sc.T ^ (-10 : ℝ) :=
          mul_le_mul_of_nonneg_right h_step_35219 (Real.rpow_nonneg aux_sym_4786.le _)
      _ = sc.T ^ ((1 / 1000 : ℝ) + (-10)) := (Real.rpow_add aux_sym_4786 _ _).symm
      _ ≤ 1 := Real.rpow_le_one_of_one_le_of_nonpos aux_sym_9572 (by norm_num)
  have hsum : (∑ _x : aux_sym_4585 Φ β r, (q₂ : ℝ) / aux_sym_4692) ≤ Fintype.card (aux_sym_4585 Φ β r) * sc.T ^ (-10 : ℝ) := by
    rw [Finset.sum_const, Finset.card_univ, nsmul_eq_mul]
    refine mul_le_mul_of_nonneg_left ?_ (Nat.cast_nonneg _)
    rw [h_step_53901, div_le_iff₀ h_step_25629, inv_mul_eq_div, le_div_iff₀ (pow_pos aux_sym_4786 10)]
    exact h_step_49376
  have hs := AuxNs1923.zmod_finset_le_lem_12 (σ := aux_sym_4585 Φ β r) (Q := fun _ => q') (q := fun _ => aux_sym_4692) (p := fun _ => q₂)
  have hMod := of_log_prod_lem (q' := q') hN.h_pos hN.fld_2639 R₀ (aux_decl_291 (β := β) s.y) h_step_6243
  have hτ : ((Finset.univ.filter fun p : (∀ _x : aux_sym_4585 Φ β r, ZMod q') × (∀ _x : aux_sym_4585 Φ β r, ZMod aux_sym_4692) ×
        (∀ _x : aux_sym_4585 Φ β r, ZMod q₂) =>
        zmodDef_292 (zmodDef_292 p.1 p.2.2) p.2.1 ≠ zmodDef_292 p.1 (zmodDef_292 p.2.1 p.2.2)).card : ℝ) ≤
      ((Fintype.card (aux_sym_4585 Φ β r) : ℝ) * sc.T ^ (-10 : ℝ)) *
        (Fintype.card (∀ _x : aux_sym_4585 Φ β r, ZMod q') * Fintype.card (∀ _x : aux_sym_4585 Φ β r, ZMod aux_sym_4692) *
          Fintype.card (∀ _x : aux_sym_4585 Φ β r, ZMod q₂)) := by
    have h' := le_trans hs (mul_le_mul_of_nonneg_right hsum (by positivity))
    first
    | exact h'
    | (convert h' using 3 <;> simp)
  have hch := AuxNs207.aux_lem_18612 (h_step_36454 := zmodDef_292) (τ := (Fintype.card (aux_sym_4585 Φ β r) : ℝ) * sc.T ^ (-10 : ℝ))
    h_step_36174 hUle hbij h_step_31128 hτ1 (by
      convert hτ using 3 <;>
        first
        | exact Finset.filter_congr_decidable _ _ _
        | exact Fintype.card_congr' rfl
        | (congr; done)
        | simp) hMod
  refine AuxNs207.aux_lem_29511 hch ?_
  have h_step_6216 : sc.T ≤ h := le_trans (le_self_pow₀ aux_sym_9572 (by omega)) h_step_51115.env.aux_sym_10381
  have h_step_36804 : (1 : ℝ) ≤ aux_sym_3513 β r := by
    have : 1 ≤ aux_sym_3513 β r := by
      unfold aux_sym_3513
      have := hN.fld_2639
      omega
    exact_mod_cast this
  have h_step_31216 : sc.T ≤ aux_sym_9400 h * aux_sym_3513 β r := by
    have := mul_le_mul_of_nonneg_left h_step_36804 (le_trans aux_sym_4786.le h_step_6216)
    unfold aux_sym_9400
    linarith
  have h_step_41736 := AuxNs1923.aux_le_lem_4255 hT hM1 h_step_35219 h_step_31216
  set m := Real.sqrt (Fintype.card (aux_sym_4585 Φ β r)) with hm
  have hm1 : 1 ≤ m := by
    rw [hm, show (1 : ℝ) = Real.sqrt 1 from Real.sqrt_one.symm]
    exact Real.sqrt_le_sqrt hM1
  set a := aux_sym_7357.aux_decl_302 sc 8 with ha
  have ha0 : 0 ≤ a := Real.rpow_nonneg aux_sym_4786.le _
  have aux_sym_989 : 0 ≤ η * Real.sqrt (r * Θ) := mul_nonneg hN.fld_2681.le (Real.sqrt_nonneg _)
  have h_step_6475 : 0 ≤ Real.sqrt (aux_sym_637 β r + 1) * o := mul_nonneg (Real.sqrt_nonneg _) h_step_51115.fld_2075
  have aux_sym_6653 : 0 ≤ h_step_27043 := le_trans (by have := h_step_10213.fld_2679; positivity) h_step_10213.fld_1423
  have aux_sym_706 : 0 ≤ ((aux_sym_637 β r : ℝ) + 1) * (e + Λ * aux_sym_9833.aux_sym_406 (sc.T ^ (-3 : ℝ)) S) :=
    mul_nonneg (by positivity) (add_nonneg h_step_51115.aux_sym_3324 (mul_nonneg h_step_51115.fld_2153 (Real.sqrt_nonneg _)))
  have hδ₁ : 0 ≤ δ₁ * m := mul_nonneg h_step_51115.fld_2953 (by linarith)
  have aux_sym_6470 : 0 ≤ a * m := mul_nonneg ha0 (by linarith)
  have aux_sym_1948 : 0 ≤ η * Real.sqrt (r * Θ) * m := mul_nonneg aux_sym_989 (by linarith)
  have h_step_15089 : 0 ≤ Real.sqrt (aux_sym_637 β r + 1) * o * m := mul_nonneg h_step_6475 (by linarith)
  have aux_sym_8498 : 0 ≤ h_step_27043 * m := mul_nonneg aux_sym_6653 (by linarith)
  have aux_sym_410 : 0 ≤ ((aux_sym_637 β r : ℝ) + 1) * (e + Λ * aux_sym_9833.aux_sym_406 (sc.T ^ (-3 : ℝ)) S) * m := mul_nonneg aux_sym_706 (by linarith)
  have h_step_3777 : 8 * K ≤ max aux_sym_5538 (8 * K) := le_max_right _ _
  have hX : ∀ X Y t : ℝ, X ≤ Y → 0 ≤ t → X * t ≤ Y * t := fun X Y t h ht => mul_le_mul_of_nonneg_right h ht
  have aux_sym_4595 : a ≤ a * m := le_mul_of_one_le_right ha0 hm1
  linarith [hX _ _ _ hKW aux_sym_6470, hX _ _ _ hKW aux_sym_410, hX _ _ _ hKL aux_sym_6470, hX _ _ _ hKL h_step_15089, hX _ _ _ hKL aux_sym_8498,
    hX _ _ _ hKL aux_sym_410, hX _ _ _ hKU aux_sym_6470, hX _ _ _ hKU aux_sym_1948, hX _ _ _ h_step_3777 aux_sym_6470, hX _ _ _ h_step_3777 aux_sym_1948, hX _ _ _ h_step_3777 h_step_15089,
    hX _ _ _ h_step_3777 aux_sym_8498, hX _ _ _ h_step_3777 aux_sym_410, hX _ _ _ hK1 aux_sym_6470, hX _ _ _ hK1 aux_sym_1948, hX _ _ _ hK1 h_step_15089, hX _ _ _ hK1 aux_sym_8498,
    hX _ _ _ hK1 aux_sym_410]

end aux_sym_10207.AuxNs200
