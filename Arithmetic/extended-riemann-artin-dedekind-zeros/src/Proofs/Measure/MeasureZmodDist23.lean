module

public import Proofs.Measure.MeasureZmodLog14
public import Proofs.Measure.MeasureMatrixDet16
public import Proofs.Measure.MeasureZmodDist39
public import Proofs.Measure.MeasureZmodDist8
public import Proofs.Measure.MeasureZmodDist60
public import Proofs.Measure.MeasureZmodDistLe22
public import Proofs.Measure.MeasureZmodDistLe63
public import Proofs.Measure.MeasureZmodDist29
public import Proofs.Measure.MeasureZmodDistLe31
public import Proofs.Measure.MeasureZmodNnrealEq7
public import Proofs.Measure.MeasureDistSqrtEq3
import Proofs.Measure.MeasurePrimeFilterLe12

@[expose] public section

open MeasureTheory
open scoped NNReal BigOperators

noncomputable section

namespace aux_sym_10207.aux_sym_7357.AuxNs1884

open aux_sym_9833 aux_sym_4249 aux_sym_4249.aux_sym_1256 aux_sym_10020 aux_sym_10207.AuxNs207

variable {w : aux_sym_9833.AuxNs1686}

theorem zmod_lem_152 (q q' : ℕ) [NeZero q] [NeZero q'] :
    AuxNs234 (fun p : ZMod q × ZMod q' => p.1 + ((p.2.val : ℕ) : ZMod q)) := by
  intro c
  let e : {p : ZMod q × ZMod q' // p.1 + ((p.2.val : ℕ) : ZMod q) = c} ≃ ZMod q' :=
    { toFun := fun p => p.1.2
      invFun := fun x => ⟨(c - ((x.val : ℕ) : ZMod q), x), by simp⟩
      left_inv := by
        rintro ⟨⟨z, x⟩, hp⟩
        subst hp
        exact Subtype.ext (Prod.ext (by simp) rfl)
      right_inv := fun x => rfl }
  rw [(Nat.card_congr e).trans Nat.card_eq_fintype_card, Fintype.card_prod, mul_comm]

theorem aux_le_lem_4530 {sc : AuxStruct286} (hT : auxDef_12108 sc) {dA d D' : ℝ} (h_step_8017 : dA ≤ 2 * aux_decl_302 sc 2) (aux_sym_6653 : 0 ≤ d)
    (h_step_485 : 0 ≤ D') (hD' : D' ≤ sc.T ^ (1 / 100 : ℝ))
    (hd : d ^ 2 ≤ sc.T ^ (1 / 100 : ℝ) * aux_decl_302 sc 2 +
      4 * aux_decl_302 sc 2 * √(D' ^ 2 + sc.T ^ (1 / 100 : ℝ) * aux_decl_302 sc 2) + 4 * aux_decl_302 sc 2 ^ 2) :
    dA + d ≤ aux_decl_302 sc 3 := by
  have aux_sym_4786 : (10 : ℝ) ^ 5000 ≤ sc.T := hT.1
  have h_step_41466 : 0 < sc.T := lt_of_lt_of_le (by positivity) aux_sym_4786
  have aux_sym_9572 : (1 : ℝ) ≤ sc.T := le_trans (one_le_pow₀ (by norm_num)) aux_sym_4786
  set u : ℝ := sc.T ^ (1 / 5400 : ℝ) with hu
  have hu1 : 1 ≤ u := Real.one_le_rpow aux_sym_9572 (by norm_num)
  have hu0 : 0 < u := by linarith
  have aux_sym_5406 : ∀ k : ℕ, sc.T ^ ((k : ℝ) / 5400) = u ^ k := fun k => by
    rw [hu, ← Real.rpow_natCast, ← Real.rpow_mul h_step_41466.le]
    congr 1
    ring
  have hε : aux_decl_302 sc 2 = (u ^ 600)⁻¹ := by
    rw [← aux_sym_5406, ← Real.rpow_neg h_step_41466.le]
    unfold aux_decl_302
    norm_num
  have h_step_11661 : aux_decl_302 sc 3 = (u ^ 200)⁻¹ := by
    rw [← aux_sym_5406, ← Real.rpow_neg h_step_41466.le]
    unfold aux_decl_302
    norm_num
  have h_step_40367 : sc.T ^ (1 / 100 : ℝ) = u ^ 54 := by
    rw [← aux_sym_5406]
    norm_num
  have h_step_73 : sc.T = u ^ 5400 := by
    rw [← aux_sym_5406]
    norm_num
  have aux_sym_10106 : (6 : ℝ) ≤ u ^ 73 := by
    by_contra hlt
    push_neg at hlt
    have h1 : (u ^ 73) ^ 74 ≤ 6 ^ 74 := pow_le_pow_left₀ (by positivity) hlt.le 74
    have h2 : u ^ 5400 ≤ (u ^ 73) ^ 74 := by
      rw [← pow_mul]
      exact pow_le_pow_right₀ hu1 (by norm_num)
    have h3 : (6 : ℝ) ^ 74 < 10 ^ 5000 :=
      lt_of_lt_of_le (pow_lt_pow_left₀ (by norm_num) (by norm_num) (by norm_num))
        (pow_le_pow_right₀ (by norm_num) (by norm_num))
    have h_step_23329 : sc.T < sc.T :=
      calc sc.T = u ^ 5400 := h_step_73
        _ ≤ (u ^ 73) ^ 74 := h2
        _ ≤ 6 ^ 74 := h1
        _ < 10 ^ 5000 := h3
        _ ≤ sc.T := aux_sym_4786
    exact lt_irrefl _ h_step_23329
  have h_step_10653 : 6 * (u ^ 273)⁻¹ ≤ aux_decl_302 sc 3 := by
    rw [h_step_11661, show u ^ 273 = u ^ 200 * u ^ 73 by ring, mul_inv]
    have ha : 0 < (u ^ 200)⁻¹ := by positivity
    have hb : u ^ 73 * (u ^ 73)⁻¹ = 1 := mul_inv_cancel₀ (by positivity)
    have aux_sym_989 : 0 < (u ^ 73)⁻¹ := by positivity
    have h_step_33173 : 6 * (u ^ 73)⁻¹ ≤ 1 := by nlinarith [mul_le_mul_of_nonneg_right aux_sym_10106 aux_sym_989.le]
    nlinarith [mul_le_mul_of_nonneg_left h_step_33173 ha.le]
  set ε := aux_decl_302 sc 2 with h_step_14735
  set k : ℝ := (u ^ 273)⁻¹ with hk
  have aux_sym_6142 : 0 < k := by positivity
  have aux_sym_6640 : k ≤ 1 := inv_le_one_of_one_le₀ (one_le_pow₀ hu1)
  have hε0 : 0 ≤ ε := by rw [hε]; positivity
  have h_step_55071 : 1 ≤ u ^ 54 := one_le_pow₀ hu1
  have hs : sc.T ^ (1 / 100 : ℝ) * ε = k ^ 2 := by
    rw [h_step_40367, hε, hk]
    field_simp
  have h_step_55641 : ε * u ^ 54 = k ^ 2 := by rw [← hs, h_step_40367, mul_comm]
  have h_step_53579 : ε ≤ k ^ 2 := by
    rw [← h_step_55641]
    exact le_mul_of_one_le_right hε0 h_step_55071
  have aux_sym_969 : k ^ 2 ≤ 1 := by nlinarith
  have hsq : √(D' ^ 2 + sc.T ^ (1 / 100 : ℝ) * ε) ≤ 2 * u ^ 54 := by
    have aux_sym_8433 : D' ^ 2 ≤ (u ^ 54) ^ 2 := pow_le_pow_left₀ h_step_485 (by rwa [h_step_40367] at hD') 2
    calc √(D' ^ 2 + sc.T ^ (1 / 100 : ℝ) * ε) ≤ √((2 * u ^ 54) ^ 2) := by
          apply Real.sqrt_le_sqrt
          rw [hs]
          nlinarith [mul_le_mul h_step_55071 h_step_55071 zero_le_one (by linarith)]
      _ = 2 * u ^ 54 := Real.sqrt_sq (by positivity)
  have h4 : 4 * ε * √(D' ^ 2 + sc.T ^ (1 / 100 : ℝ) * ε) ≤ 8 * k ^ 2 := by
    have := mul_le_mul_of_nonneg_left hsq (by positivity : (0 : ℝ) ≤ 4 * ε)
    nlinarith [this, h_step_55641]
  have hε2 : ε ^ 2 ≤ k ^ 2 := by nlinarith
  have h_step_34598 : d ^ 2 ≤ (4 * k) ^ 2 := by
    have e1 : (4 * k) ^ 2 = 16 * k ^ 2 := by ring
    rw [e1]
    linarith [hd, h4, hε2, hs]
  have h_step_44035 : d ≤ 4 * k := (pow_le_pow_iff_left₀ aux_sym_6653 (by positivity) two_ne_zero).mp h_step_34598
  have h_step_3248 : k ^ 2 ≤ k := by nlinarith
  linarith

theorem zmod_dist_le_of_log_lem_16 {sc : AuxStruct286} {q q' Q Q₂ : ℕ} [NeZero q] [NeZero q'] [NeZero Q] [NeZero Q₂]
    {a : ℕ → ℝ → ℝ≥0} {θ : ℝ≥0} (hθ : sc.T⁻¹ ≤ θ) (h_step_37396 : θ ≤ 1) (hT : auxDef_12108 sc)
    (hq : (q' : ℝ) * sc.T ^ 4 ≤ q) (hQ : (q : ℝ) * sc.T ^ 10 ≤ Q) (h_step_49029 : Real.log Q ≤ sc.T ^ (1 / 1000 : ℝ))
    (hQ₂ : (Q : ℝ) * sc.T ^ 10 ≤ Q₂) (h_step_24580 : Real.log Q₂ ≤ sc.T ^ (1 / 1000 : ℝ))
    (aux_sym_2264 : w.AuxNs3805 sc Q a) (aux_sym_5531 : w.AuxNs3805 sc Q fun m μ => min (a m μ) θ)
    (h_step_14245 : w.AuxNs3805 sc Q fun m μ => a m μ - θ) (h_step_45576 : w.AuxNs3805 sc Q ((1 / 2 : ℝ≥0) • a))
    (h_step_3779 : w.AuxNs3805 sc Q ((1 / 2 : ℝ≥0) • (a + fun m μ => min (a m μ) θ)))
    (h_step_44451 : w.AuxNs3805 sc Q ((1 / 2 : ℝ≥0) • (a + fun m μ => a m μ - θ)))
    (h_step_37345 : w.AuxNs3805 sc Q₂ fun m μ => min (a m μ) θ)
    {ζ : ZmodDistLogStruct2 w sc q a} {h_step_49150 : ZmodDistLogStruct2 w sc q fun m μ => min (a m μ) θ}
    {h_step_44586 : ZmodDistLogStruct2 w sc q' fun m μ => a m μ - θ} {h_step_33576 : ZmodDistLogStruct2 w sc q fun m μ => a m μ - θ}
    {h_step_39718 : ZmodDistLogStruct2 w sc q ((1 / 2 : ℝ≥0) • a)}
    {h_step_14729 : ZmodDistLogStruct2 w sc q ((1 / 2 : ℝ≥0) • (a + fun m μ => min (a m μ) θ))}
    {h_step_43552 : ZmodDistLogStruct2 w sc q ((1 / 2 : ℝ≥0) • (a + fun m μ => a m μ - θ))}
    (hζ : ZmodNnrealStruct ζ) (h_step_6966 : ZmodNnrealStruct h_step_49150) (h_step_25168 : ZmodNnrealStruct h_step_44586) (h_step_38405 : ZmodNnrealStruct h_step_33576) (h_step_22581 : ZmodNnrealStruct h_step_39718)
    (h_step_43173 : ZmodNnrealStruct h_step_14729) (h_step_45621 : ZmodNnrealStruct h_step_43552) {Z : aux_sym_1797 → ZMod q} {X' : aux_sym_1797 → ZMod q'}
    (h_step_24688 : AuxNs2909 fun o => (Z o, X' o)) :
    dist (aux_decl_921 Z (aux_sym_23 w.A.toAuxStruct53 2
        (ζ.Y (fun o => Z o + ((X' o).val : ZMod q)) ⊞₂ θ • aux_sym_9505 w.A.toAuxStruct53 X' ⊞₂
          (2 : ℝ≥0) • aux_sym_9505 w.A.toAuxStruct53 Z ⊞₂ (2 : ℝ≥0) • aux_sym_9505 w.A.toAuxStruct53 X'))) (h_step_49150.Y Z) ≤
      aux_decl_302 sc 3 := by
  have hU : ∀ V : aux_sym_1797 → ZMod q × ZMod q', AuxNs2909 V →
      AuxNs2909 fun o => (V o).1 + (((V o).2.val : ℕ) : ZMod q) :=
    aux_lem_24513 (zmod_lem_152 q q')
  have hF : ∀ V : aux_sym_1797 → ZMod q × ZMod q', AuxNs2909 V → AuxNs2909 fun o => (V o).1 :=
    aux_lem_24513 aux_lem_22755
  have hS : ∀ V : aux_sym_1797 → ZMod q × ZMod q', AuxNs2909 V → AuxNs2909 fun o => (V o).2 :=
    aux_lem_24513 aux_lem_22134
  let sh : ZMod q × ZMod q' → ZMod q := fun p => p.1 + ((p.2.val : ℕ) : ZMod q)
  let y₀ : AuxStruct302 w (ZMod q × ZMod q') := nnreal_aux θ Prod.snd (ζ.toAuxStruct302.aux_sym_254 sh hU)
  let y₁ : AuxStruct302 w (ZMod q × ZMod q') := nnreal_aux θ Prod.snd (h_step_49150.toAuxStruct302.aux_sym_254 sh hU)
  let y₂ : AuxStruct302 w (ZMod q × ZMod q') := h_step_33576.toAuxStruct302.aux_sym_254 sh hU
  let h_step_11537 : AuxStruct302 w (ZMod q × ZMod q') := nnreal_aux θ Prod.snd (h_step_49150.toAuxStruct302.aux_sym_254 Prod.fst hF)
  let y₂' : AuxStruct302 w (ZMod q × ZMod q') := h_step_44586.toAuxStruct302.aux_sym_254 Prod.snd hS
  have hsum : aux_sym_7087 y₀ (add y₁ y₂) (2 * aux_decl_302 sc 2) := fun W hW =>
    AuxNs3855.zmod_dist_le_of_log_lem (Z := fun o => (W o).1) (X' := fun o => (W o).2) hT hQ h_step_49029 hq aux_sym_2264 aux_sym_5531 h_step_14245 h_step_45576
      h_step_3779 h_step_44451 hζ h_step_6966 h_step_38405 h_step_22581 h_step_43173 h_step_45621 hW
  have hg₁ : aux_sym_7087 (aux_sym_314 1 Prod.fst Prod.snd y₁) h_step_11537 (aux_decl_302 sc 2) := fun W hW =>
    AuxNs3855.zmod_dist_le_of_log_lem_3 (Z := fun o => (W o).1) (X' := fun o => (W o).2) h_step_37396 hT hQ h_step_49029 hq aux_sym_5531 hQ₂
      h_step_24580 h_step_37345 h_step_6966 hW
  have hg₂ : aux_sym_7087 (aux_sym_314 1 Prod.fst Prod.snd y₂) y₂' (aux_decl_302 sc 2) := fun W hW =>
    AuxNs3855.zmod_dist_le_of_log_lem_4 (Z := fun o => (W o).1) (X' := fun o => (W o).2) hT hQ h_step_49029 hq h_step_14245 h_step_38405 h_step_25168 hW
  have hd : dist (y₁.Y fun o => (Z o, X' o)) (y₂.Y fun o => (Z o, X' o)) ^ 2 ≤
      dist (h_step_11537.Y fun o => (Z o, X' o)) (y₂'.Y fun o => (Z o, X' o)) ^ 2 +
        sc.T ^ (1 / 100 : ℝ) * aux_decl_302 sc 2 :=
    AuxNs3855.zmod_dist_le_of_log_lem_5 hθ h_step_37396 hT hQ h_step_49029 hq aux_sym_2264 aux_sym_5531 h_step_14245 h_step_45576 hQ₂ h_step_24580 h_step_37345 h_step_6966 h_step_38405 h_step_25168 h_step_22581 h_step_24688
  have aux_sym_2965 : dist (h_step_11537.Y fun o => (Z o, X' o)) (y₂'.Y fun o => (Z o, X' o)) ≤ sc.T ^ (1 / 100 : ℝ) :=
    AuxNs3855.dist_le_of_zmod_log_lem_13 h_step_37396 hT hQ h_step_49029 hq aux_sym_5531 h_step_14245 h_step_6966 h_step_25168 h_step_24688
  have h_step_30236 : 0 ≤ sc.T := le_trans (by positivity) hT.1
  have h_step_45179 : 0 ≤ aux_decl_302 sc 2 := Real.rpow_nonneg h_step_30236 _
  have hs0 : 0 ≤ sc.T ^ (1 / 100 : ℝ) * aux_decl_302 sc 2 := mul_nonneg (Real.rpow_nonneg h_step_30236 _) h_step_45179
  have hmid := AuxNs2771.dist_le_lem_379 h_step_45179 hs0 hg₁ hg₂ h_step_24688 hd
  have hA := aux_sym_7087.aux_sym_314 2 Prod.fst Prod.snd hsum _ h_step_24688
  have h_step_27571 : aux_decl_921 Z ((add h_step_11537 y₂').Y fun o => (Z o, X' o)) = h_step_49150.Y Z :=
    AuxNs3855.eq_of_zmod_lem_128 (θ := θ) h_step_49150 h_step_44586 h_step_24688
  have hnum := aux_le_lem_4530 hT hA dist_nonneg dist_nonneg aux_sym_2965 hmid
  have hlip := AuxNs1721.dist_le_lem_83 Z ((aux_sym_314 2 Prod.fst Prod.snd y₀).Y fun o => (Z o, X' o))
    ((add h_step_11537 y₂').Y fun o => (Z o, X' o))
  rw [h_step_27571] at hlip
  exact hlip.trans ((dist_triangle _ _ _).trans hnum)

end aux_sym_10207.aux_sym_7357.AuxNs1884

namespace aux_sym_10207.aux_sym_7357

open aux_sym_9833 aux_sym_4249 aux_sym_4249.aux_sym_1256 aux_sym_10020 aux_sym_10207.AuxNs207

theorem log_nnreal_le_lem_21 : ∀ {w : aux_sym_9833.AuxNs1686} {sc : AuxStruct286} {σ : Type} [Fintype σ] [DecidableEq σ]
    {q q' Q : σ → ℕ} [∀ α, NeZero (q α)] [∀ α, NeZero (q' α)] [∀ α, NeZero (Q α)]
    {a : σ → ℕ → ℝ → ℝ≥0} {θ : ℝ≥0}, (sc.T)⁻¹ ≤ θ → θ ≤ 1 → auxDef_12108 sc → (Fintype.card σ : ℝ) ≤ sc.T ^ (1 / 1000 : ℝ) →
    ∀ (ζ : ∀ α, ZmodDistLogStruct2 w sc (q α) (a α)) (h_step_49150 : ∀ α, ZmodDistLogStruct2 w sc (q α) fun m μ => min (a α m μ) θ)
      (h_step_44586 : ∀ α, ZmodDistLogStruct2 w sc (q' α) fun m μ => a α m μ - θ)
      (h_step_33576 : ∀ α, ZmodDistLogStruct2 w sc (q α) fun m μ => a α m μ - θ),
    (∀ α, ZmodNnrealStruct (ζ α)) → (∀ α, ZmodNnrealStruct (h_step_49150 α)) → (∀ α, ZmodNnrealStruct (h_step_44586 α)) → (∀ α, ZmodNnrealStruct (h_step_33576 α)) →
    ∀ (h_step_39718 : ∀ α, ZmodDistLogStruct2 w sc (q α) ((1 / 2 : ℝ≥0) • a α))
      (h_step_14729 : ∀ α, ZmodDistLogStruct2 w sc (q α) ((1 / 2 : ℝ≥0) • (a α + fun m μ => min (a α m μ) θ)))
      (h_step_43552 : ∀ α, ZmodDistLogStruct2 w sc (q α) ((1 / 2 : ℝ≥0) • (a α + fun m μ => a α m μ - θ))),
    (∀ α, ZmodNnrealStruct (h_step_39718 α)) → (∀ α, ZmodNnrealStruct (h_step_14729 α)) → (∀ α, ZmodNnrealStruct (h_step_43552 α)) →
    (∀ α, (q' α : ℝ) * sc.T ^ 4 ≤ q α) → (∀ α, (q α : ℝ) * sc.T ^ 10 ≤ Q α) →
    (∀ α, Real.log (Q α) ≤ sc.T ^ (1 / 1000 : ℝ)) →
    (∀ α, Nonempty (w.AuxNs3805 sc (Q α) (a α)) ∧ Nonempty (w.AuxNs3805 sc (Q α) fun m μ => min (a α m μ) θ) ∧
      Nonempty (w.AuxNs3805 sc (Q α) fun m μ => a α m μ - θ)) →
    (∀ α, Nonempty (w.AuxNs3805 sc (Q α) ((1 / 2 : ℝ≥0) • a α)) ∧
      Nonempty (w.AuxNs3805 sc (Q α) ((1 / 2 : ℝ≥0) • (a α + fun m μ => min (a α m μ) θ))) ∧
      Nonempty (w.AuxNs3805 sc (Q α) ((1 / 2 : ℝ≥0) • (a α + fun m μ => a α m μ - θ)))) →
    ∀ (Q₂ : σ → ℕ) [∀ α, NeZero (Q₂ α)], (∀ α, (Q α : ℝ) * sc.T ^ 10 ≤ Q₂ α) →
    (∀ α, Real.log (Q₂ α) ≤ sc.T ^ (1 / 1000 : ℝ)) → (∀ α, Nonempty (w.AuxNs3805 sc (Q₂ α) fun m μ => min (a α m μ) θ)) →
    aux_sym_7087 (zmod_nnreal_aux_2 θ q' (AuxStruct302.aux_decl_151 fun α => (ζ α).toAuxStruct302)) (AuxStruct302.aux_decl_151 fun α => (h_step_49150 α).toAuxStruct302)
      (aux_decl_302 sc 3 * √(Fintype.card σ)) := by
  intro w sc σ _ _ q q' Q _ _ _ a θ hθ h_step_37396 hT _ ζ h_step_49150 h_step_44586 h_step_33576 hζ h_step_6966 h_step_25168 h_step_38405 h_step_39718 h_step_14729 h_step_43552 h_step_22581 h_step_43173 h_step_45621
    hq hQ h_step_49029 aux_sym_5952 h_step_22564 Q₂ _ hQ₂ h_step_24580 h_step_38028
  have h_step_13672 : 0 ≤ aux_decl_302 sc 3 := Real.rpow_nonneg (le_trans (by positivity) hT.1) _
  have h_step_7688 : aux_sym_7087 (zmod_nnreal_aux_2 θ q' (AuxStruct302.aux_decl_151 fun α => (ζ α).toAuxStruct302)) (AuxStruct302.aux_decl_151 fun α => (h_step_49150 α).toAuxStruct302)
      (√(∑ _α : σ, aux_decl_302 sc 3 ^ 2)) := by
    refine AuxNs3855.sum_of_zmod_dist_lem_4 θ (e := fun _ => aux_decl_302 sc 3) (fun _ => h_step_13672) (fun α Z X' h_step_24688 => ?_)
    obtain ⟨aux_sym_2264, aux_sym_5531, h_step_14245⟩ := aux_sym_5952 α
    obtain ⟨h_step_45576, h_step_3779, h_step_44451⟩ := h_step_22564 α
    exact AuxNs1884.zmod_dist_le_of_log_lem_16 hθ h_step_37396 hT (hq α) (hQ α) (h_step_49029 α) (hQ₂ α) (h_step_24580 α) aux_sym_2264.some aux_sym_5531.some h_step_14245.some
      h_step_45576.some h_step_3779.some h_step_44451.some (h_step_38028 α).some (hζ α) (h_step_6966 α) (h_step_25168 α) (h_step_38405 α) (h_step_22581 α) (h_step_43173 α)
      (h_step_45621 α) h_step_24688
  intro X hX
  refine (h_step_7688 X hX).trans (le_of_eq ?_)
  rw [Finset.sum_const, Finset.card_univ, nsmul_eq_mul, Real.sqrt_mul (Nat.cast_nonneg _),
    Real.sqrt_sq h_step_13672]
  ring

end aux_sym_10207.aux_sym_7357
