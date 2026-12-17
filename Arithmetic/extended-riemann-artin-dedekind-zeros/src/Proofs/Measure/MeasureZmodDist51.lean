module

public import Proofs.Measure.MeasureZmodLog14
public import Proofs.Measure.MeasureMatrixDet16
public import Proofs.Measure.MeasureNnrealProdEq
public import Proofs.Measure.MeasureZmodDist39
public import Proofs.Measure.MeasureZmodDistLe33
public import Proofs.Measure.MeasureZmodDistLe35
public import Proofs.Measure.MeasureZmodDistEq8
public import Proofs.Measure.MeasureDistSqrtEq3
public import Proofs.Measure.MeasureZmodNnrealLe13

@[expose] public section

open MeasureTheory
open scoped NNReal BigOperators

noncomputable section

namespace aux_sym_10207.aux_sym_7357

open aux_sym_9833 aux_sym_4249 aux_sym_4249.aux_sym_1256 aux_sym_10020 aux_sym_10207.AuxNs207 aux_sym_4249.aux_sym_1256.aux_sym_1069

variable {w : aux_sym_9833.AuxNs1686} {sc : AuxStruct286} {q Q : ℕ} [NeZero q] [NeZero Q] {a b : ℕ → ℝ → ℝ≥0}

namespace AuxNs5031

theorem aux_lem_16356 {Θ R : Type} [Fintype Θ] [AddGroup Θ] [Fintype R] (h : R → Θ) {Y : aux_sym_1797 → Θ × R}
    (hY : AuxNs2909 Y) : AuxNs2909 fun o => (Y o).1 + h (Y o).2 := by
  have hp : AuxNs2909 (aux_sym_352 (fun o => (Y o).1) (fun o => (Y o).2)) := hY
  have := (Indep.aux_sym_4519 (aux_sym_9113 hp) (aux_sym_3104.1 hp).2.2 fun c => Equiv.addRight (h c)).1
  simpa using this

theorem aux_lem_25148 {Θ R : Type} [Fintype Θ] [Fintype R] {Y : aux_sym_1797 → Θ × R} (hY : AuxNs2909 Y) :
    AuxNs2909 fun o => (Y o).2 :=
  aux_sym_10511 (E := fun o => (Y o).1) (E' := fun o => (Y o).2) hY

theorem aux_lem_2441 {Θ R : Type} [Fintype Θ] [Fintype R] {Y : aux_sym_1797 → Θ × R} (hY : AuxNs2909 Y) :
    AuxNs2909 fun o => (Y o).1 :=
  aux_sym_9113 (E := fun o => (Y o).1) (E' := fun o => (Y o).2) hY

end AuxNs5031

theorem zmod_dist_le_of_log_lem_10 {g : ℕ → ℝ → ℝ≥0} (h_step_30175 : ∀ m μ, a m μ ≤ g m μ) (hQ : (q : ℝ) * sc.T ^ 10 ≤ Q)
    (h_step_49029 : Real.log Q ≤ sc.T ^ (1 / 1000 : ℝ)) (hT : auxDef_12108 sc) (aux_sym_2264 : w.AuxNs3805 sc Q a) (aux_sym_8064 : w.AuxNs3805 sc Q g)
    {Q' : ℕ} [NeZero Q'] (hQ' : (Q : ℝ) * sc.T ^ 10 ≤ Q') (h_step_50461 : Real.log Q' ≤ sc.T ^ (1 / 1000 : ℝ)) (h_step_20490 : w.AuxNs3805 sc Q' a) {ζ : ZmodDistLogStruct2 w sc q a}
    (hζ : ZmodNnrealStruct ζ) {B : aux_sym_1797 → ZMod Q} {X : aux_sym_1797 → ZMod q} (hBX : AuxNs2909 fun o => (B o, X o)) :
    dist (ζ.Y X ⊞₂ aux_sym_8064.Y B) (aux_sym_2264.Y (fun o => B o + ((X o).val : ZMod Q)) ⊞₂ aux_sym_8064.Y B) ≤ aux_decl_302 sc 1 := by
  classical
  have h_step_44833 : (8 : ℝ) ^ 24 ≤ sc.T :=
    ((pow_le_pow_left₀ (by norm_num) (by norm_num : (8 : ℝ) ≤ 10) 24).trans
      (pow_le_pow_right₀ (by norm_num : (1 : ℝ) ≤ 10) (by norm_num : 24 ≤ 5000))).trans hT.1
  have aux_sym_9572 : (1 : ℝ) ≤ sc.T := le_trans (by norm_num) h_step_44833
  have aux_sym_4786 : 0 < sc.T := by linarith only [aux_sym_9572]
  obtain ⟨W, h_step_29740, h_step_34015⟩ := aux_lem_9289 (ZMod Q') hBX.1
  have h_step_50514 : AuxNs2909 fun o => (W o, (B o, X o)) := aux_sym_3104.2 ⟨h_step_29740, hBX, h_step_34015⟩
  have aux_sym_6147 : ∀ Y : aux_sym_1797 → ZMod Q' × (ZMod Q × ZMod q), AuxNs2909 Y →
      AuxNs2909 fun o => (Y o).1 + (((Y o).2.2).val : ZMod Q') + (((Y o).2.1).val : ZMod Q') := by
    intro Y hY
    have h := AuxNs5031.aux_lem_16356 (fun r : ZMod Q × ZMod q => ((r.2.val : ZMod Q') + (r.1.val : ZMod Q'))) hY
    simpa only [add_assoc] using h
  have uH : ∀ Y : aux_sym_1797 → ZMod Q' × (ZMod Q × ZMod q), AuxNs2909 Y →
      AuxNs2909 fun o => (Y o).1 + (((Y o).2.2).val : ZMod Q') := fun Y hY =>
    AuxNs5031.aux_lem_16356 (fun r : ZMod Q × ZMod q => (r.2.val : ZMod Q')) hY
  have h_step_25398 : ∀ Y : aux_sym_1797 → ZMod Q' × (ZMod Q × ZMod q), AuxNs2909 Y →
      AuxNs2909 fun o => (Y o).2.1 + (((Y o).2.2).val : ZMod Q) := fun Y hY =>
    AuxNs5031.aux_lem_16356 (fun x : ZMod q => (x.val : ZMod Q)) (AuxNs5031.aux_lem_25148 hY)
  have h_step_22128 : ∀ Y : aux_sym_1797 → ZMod Q' × (ZMod Q × ZMod q), AuxNs2909 Y → AuxNs2909 fun o => (Y o).2.1 := fun Y hY =>
    AuxNs5031.aux_lem_2441 (AuxNs5031.aux_lem_25148 hY)
  have h_step_17011 : ∀ Y : aux_sym_1797 → ZMod Q' × (ZMod Q × ZMod q), AuxNs2909 Y → AuxNs2909 fun o => (Y o).2.2 := fun Y hY =>
    AuxNs5031.aux_lem_25148 (AuxNs5031.aux_lem_25148 hY)
  let aux_sym_5369 : AuxStruct302 w (ZMod Q' × (ZMod Q × ZMod q)) := h_step_20490.toAuxStruct96.toAuxStruct302.aux_sym_254
    (fun y => y.1 + ((y.2.2).val : ZMod Q') + ((y.2.1).val : ZMod Q')) aux_sym_6147
  let H1 : AuxStruct302 w (ZMod Q' × (ZMod Q × ZMod q)) := h_step_20490.toAuxStruct96.toAuxStruct302.aux_sym_254
    (fun y => y.1 + ((y.2.2).val : ZMod Q')) uH
  let h_step_40827 : AuxStruct302 w (ZMod Q' × (ZMod Q × ZMod q)) := aux_sym_2264.toAuxStruct96.toAuxStruct302.aux_sym_254
    (fun y => y.2.1 + ((y.2.2).val : ZMod Q)) h_step_25398
  let aux_sym_10825 : AuxStruct302 w (ZMod Q' × (ZMod Q × ZMod q)) := aux_sym_8064.toAuxStruct96.toAuxStruct302.aux_sym_254 (fun y => y.2.1) h_step_22128
  let aux_sym_10725 : AuxStruct302 w (ZMod Q' × (ZMod Q × ZMod q)) := ζ.toAuxStruct302.aux_sym_254 (fun y => y.2.2) h_step_17011
  have h_step_13266 : ∀ (ρ : ℝ≥0) (y : AuxStruct302 w (ZMod Q' × (ZMod Q × ZMod q)))
      (Y : aux_sym_1797 → ZMod Q' × (ZMod Q × ZMod q)),
      AuxNs2909 Y → aux_sym_34 (fun o => (Y o).2) (y.Y Y) → (aux_sym_314 ρ Prod.fst Prod.snd y).Y Y = y.Y Y := by
    intro ρ y Y hY hfix
    have hp : AuxNs2909 (aux_sym_352 (fun o => (Y o).1) (fun o => (Y o).2)) := hY
    exact eq_of_nnreal_lem_395 ρ (fun u v h => Prod.ext (congrArg Prod.fst h) (congrArg Prod.snd h)) y Y hY
      (aux_sym_3104.1 hp).2.2 (aux_lem_18798 _) hfix aux_eq_zero_lem_312 (y.mean Y hY) (aux_sym_3680 _).symm
  have h_step_24912 : ∀ Y : aux_sym_1797 → ZMod Q' × (ZMod Q × ZMod q), AuxNs2909 Y → aux_sym_34 (fun o => (Y o).2) (h_step_40827.Y Y) :=
    fun Y hY => aux_sym_34.mono (aux_sym_2264.fix _ (h_step_25398 Y hY)) (aux_lem_24822 _ (fun r : ZMod Q × ZMod q => r.1 + (r.2.val : ZMod Q)))
  have h_step_28431 : ∀ Y : aux_sym_1797 → ZMod Q' × (ZMod Q × ZMod q), AuxNs2909 Y → aux_sym_34 (fun o => (Y o).2) (aux_sym_10825.Y Y) :=
    fun Y hY => aux_sym_34.mono (aux_sym_8064.fix _ (h_step_22128 Y hY)) (aux_lem_24822 _ (fun r : ZMod Q × ZMod q => r.1))
  have h_step_31991 : ∀ Y : aux_sym_1797 → ZMod Q' × (ZMod Q × ZMod q), AuxNs2909 Y → aux_sym_34 (fun o => (Y o).2) (aux_sym_10725.Y Y) :=
    fun Y hY => aux_sym_34.mono (ζ.fix _ (h_step_17011 Y hY)) (aux_lem_24822 _ (fun r : ZMod Q × ZMod q => r.2))
  have h_step_53037 : (2 : ℝ) ≤ √sc.T := (Real.le_sqrt (by norm_num) aux_sym_4786.le).2 (by nlinarith only [h_step_44833])
  have h_step_4624 : Real.log Q' ≤ sc.T / 2 := by
    have h1 : sc.T ^ (1 / 1000 : ℝ) ≤ sc.T ^ (1 / 2 : ℝ) :=
      Real.rpow_le_rpow_of_exponent_le aux_sym_9572 (by norm_num)
    rw [← Real.sqrt_eq_rpow] at h1
    nlinarith only [h_step_50461, h1, h_step_53037, Real.mul_self_sqrt aux_sym_4786.le]
  have h_step_43537 : (q : ℝ) * sc.T ^ 10 ≤ Q' :=
    hQ.trans (le_trans (le_mul_of_one_le_right (Nat.cast_nonneg _) (one_le_pow₀ aux_sym_9572)) hQ')
  have hA1 : aux_sym_7087 (nnreal_aux 1 Prod.fst aux_sym_5369) (nnreal_aux 1 Prod.fst h_step_40827) (2 / sc.T) := by
    intro Y hY
    have h := AuxNs2771.zmod_dist_le_of_log_lem_11 hQ hQ' h_step_50461 hT aux_sym_2264 h_step_20490 (W := fun o => (Y o).1)
      (B := fun o => (Y o).2.1) (X := fun o => (Y o).2.2) hY
    show dist (aux_sym_5369.Y Y ⊞₂ (1 : ℝ≥0) • aux_sym_9505 w.A.toAuxStruct53 fun o => (Y o).1)
      (h_step_40827.Y Y ⊞₂ (1 : ℝ≥0) • aux_sym_9505 w.A.toAuxStruct53 fun o => (Y o).1) ≤ 2 / sc.T
    rw [one_smul]
    exact h
  have hN1 : aux_sym_7087 (aux_sym_314 1 Prod.fst Prod.snd aux_sym_5369) h_step_40827 (2 / sc.T) := by
    intro Y hY
    have h := aux_sym_7087.aux_sym_1960 1 (aux_sym_7087.nnreal_aux 1 Prod.snd hA1) Y hY
    rw [← h_step_13266 1 h_step_40827 Y hY (h_step_24912 Y hY)]
    exact h
  have hN2 : aux_sym_7087 (aux_sym_314 1 Prod.fst Prod.snd aux_sym_10825) aux_sym_10825 (2 / sc.T) := by
    intro Y hY
    rw [h_step_13266 1 aux_sym_10825 Y hY (h_step_28431 Y hY), dist_self]
    positivity
  have aux_sym_5044 : aux_sym_7087 (nnreal_aux 1 Prod.fst H1) (nnreal_aux 1 Prod.fst aux_sym_10725) (1 / sc.T) := by
    intro Y hY
    have hp : AuxNs2909 (aux_sym_352 (fun o => (Y o).1) (fun o => (Y o).2)) := hY
    have h_step_50407 : AuxNs2909 fun o => ((Y o).1, (Y o).2.2) :=
      aux_sym_3104.2 ⟨AuxNs5031.aux_lem_2441 hY, h_step_17011 Y hY, Indep.mono (aux_sym_3104.1 hp).2.2 (aux_lem_22342 _)
        (aux_lem_24822 _ (fun r : ZMod Q × ZMod q => r.2))⟩
    have h := ζ.cell Q' h_step_43537 h_step_4624 h_step_20490 (fun o => (Y o).1) (fun o => (Y o).2.2) h_step_50407
    have h_step_45126 : aux_sym_76 (fun o => (Y o).1) (aux_sym_1850 fun o => (Y o).2.2) = fun o => (Y o).1 + (((Y o).2.2).val : ZMod Q') := by
      funext o
      simp [aux_sym_76, aux_sym_1850]
    rw [h_step_45126] at h
    show dist (H1.Y Y ⊞₂ (1 : ℝ≥0) • aux_sym_9505 w.A.toAuxStruct53 fun o => (Y o).1)
      (aux_sym_10725.Y Y ⊞₂ (1 : ℝ≥0) • aux_sym_9505 w.A.toAuxStruct53 fun o => (Y o).1) ≤ 1 / sc.T
    rw [one_smul]
    exact h
  have aux_sym_4271 : aux_sym_7087 (aux_sym_314 1 Prod.fst Prod.snd H1) aux_sym_10725 (2 / sc.T) := by
    intro Y hY
    have h := aux_sym_7087.aux_sym_1960 1 (aux_sym_7087.nnreal_aux 1 Prod.snd aux_sym_5044) Y hY
    rw [← h_step_13266 1 aux_sym_10725 Y hY (h_step_31991 Y hY)]
    exact h.trans (div_le_div_of_nonneg_right (by norm_num) aux_sym_4786.le)
  have aux_sym_9796 : aux_sym_7087 (add aux_sym_5369 aux_sym_10825) (add H1 aux_sym_10825) (100 / sc.T) := fun Y hY =>
    AuxNs2771.zmod_dist_le_lem_31 h_step_30175 hQ' hT h_step_20490 aux_sym_8064 (W := fun o => (Y o).1) (B := fun o => (Y o).2.1)
      (X := fun o => (Y o).2.2) hY
  have hM1 := AuxNs2771.dist_le_lem_379 (y₁ := aux_sym_5369) (y₂ := aux_sym_10825) (h_step_11537 := h_step_40827) (y₂' := aux_sym_10825)
    (ε := 2 / sc.T) (s := sc.T ^ (-(3 / 4 : ℝ))) (by positivity) (by positivity) hN1 hN2 h_step_50514
    (AuxNs2771.zmod_dist_le_of_log_lem_2 h_step_30175 hQ h_step_49029 hT aux_sym_2264 aux_sym_8064 hQ' h_step_50461 h_step_20490 hζ h_step_50514)
  have hM2 := AuxNs2771.dist_le_lem_379 (y₁ := H1) (y₂ := aux_sym_10825) (h_step_11537 := aux_sym_10725) (y₂' := aux_sym_10825)
    (ε := 2 / sc.T) (s := sc.T ^ (-(3 / 4 : ℝ))) (by positivity) (by positivity) aux_sym_4271 hN2 h_step_50514
    (AuxNs2771.zmod_dist_le_of_log_lem_9 h_step_43537 h_step_50461 hT aux_sym_8064 h_step_20490 hζ h_step_50514)
  have hS := aux_sym_7087.aux_sym_314 2 Prod.fst Prod.snd aux_sym_9796 _ h_step_50514
  have h_step_3430 : aux_sym_2804 (h_step_40827.Y fun o => (W o, (B o, X o))) ^ 2 ≤ 2 * sc.T ^ (1 / 1000 : ℝ) :=
    AuxNs2771.le_of_zmod_lem_71 hT aux_sym_2264 (h_step_25398 _ h_step_50514)
  have h_step_2443 : aux_sym_2804 (aux_sym_10825.Y fun o => (W o, (B o, X o))) ^ 2 ≤ 2 * sc.T ^ (1 / 1000 : ℝ) :=
    AuxNs2771.le_of_zmod_lem_71 hT aux_sym_8064 (h_step_22128 _ h_step_50514)
  have h_step_54634 : aux_sym_2804 (aux_sym_10725.Y fun o => (W o, (B o, X o))) ^ 2 ≤ 2 * sc.T ^ (1 / 1000 : ℝ) :=
    AuxNs2771.le_of_zmod_lem_68 hT aux_sym_2264 hζ (h_step_17011 _ h_step_50514)
  have hdn : ∀ x y : w.A.M.F, dist x y ^ 2 ≤ 2 * (aux_sym_2804 x ^ 2 + aux_sym_2804 y ^ 2) := by
    intro x y
    have h1 := dist_triangle x 0 y
    have h2 : dist (0 : w.A.M.F) y = aux_sym_2804 y := dist_comm _ _
    have h0 : dist x 0 = aux_sym_2804 x := rfl
    have hx : 0 ≤ aux_sym_2804 x := dist_nonneg
    have hy : 0 ≤ aux_sym_2804 y := dist_nonneg
    have hd : 0 ≤ dist x y := dist_nonneg
    nlinarith [sq_nonneg (aux_sym_2804 x - aux_sym_2804 y)]
  set N : ℝ := sc.T ^ (1 / 1000 : ℝ) with h_step_50861
  set u : ℝ := sc.T ^ (-(1 / 24 : ℝ)) with hu
  have hu0 : 0 < u := Real.rpow_pos_of_pos aux_sym_4786 _
  have h_step_33229 : ∀ k : ℕ, u ^ k = sc.T ^ (-(1 / 24 : ℝ) * k) := fun k => by
    rw [hu, ← Real.rpow_natCast, ← Real.rpow_mul aux_sym_4786.le]
  have h_step_49920 : u ^ 24 = sc.T⁻¹ := by rw [h_step_33229]; norm_num; exact Real.rpow_neg_one _
  have h_step_12862 : u ^ 18 = sc.T ^ (-(3 / 4 : ℝ)) := by rw [h_step_33229]; norm_num
  have h_step_52225 : u ^ 8 = aux_decl_302 sc 1 := by rw [h_step_33229, aux_decl_302, pow_one]; norm_num
  have hN1 : 1 ≤ N := Real.one_le_rpow aux_sym_9572 (by norm_num)
  have h_step_3933 : N * u ≤ 1 := by
    rw [h_step_50861, hu, ← Real.rpow_add aux_sym_4786]
    exact Real.rpow_le_one_of_one_le_of_nonpos aux_sym_9572 (by norm_num)
  have h_step_20821 : u ≤ 1 / 8 := by
    by_contra h
    push_neg at h
    have h1 := pow_lt_pow_left₀ h (by norm_num) (by norm_num : (24 : ℕ) ≠ 0)
    rw [h_step_49920] at h1
    have h2 : sc.T⁻¹ ≤ ((8 : ℝ) ^ 24)⁻¹ := inv_anti₀ (by positivity) h_step_44833
    have h3 : ((1 : ℝ) / 8) ^ 24 = ((8 : ℝ) ^ 24)⁻¹ := by norm_num
    linarith only [h1, h2, h3]
  have hε : 2 / sc.T = 2 * u ^ 24 := by rw [h_step_49920, div_eq_mul_inv]
  have h_step_8421 : u ^ 5 ≤ 1 / 24 := (pow_le_pow_left₀ hu0.le h_step_20821 5).trans (by norm_num)
  have h_step_12963 : u ^ 30 ≤ 1 / 16 := (pow_le_pow_left₀ hu0.le h_step_20821 30).trans (by norm_num)
  have h_step_54343 : u ^ 16 ≤ 1 / 200 := (pow_le_pow_left₀ hu0.le h_step_20821 16).trans (by norm_num)
  have h_step_50118 : u ^ 18 ≤ N := le_trans (pow_le_one₀ hu0.le (h_step_20821.trans (by norm_num))) hN1
  have key : ∀ d D : ℝ, 0 ≤ d → D ^ 2 ≤ 8 * N →
      d ^ 2 ≤ sc.T ^ (-(3 / 4 : ℝ)) + 4 * (2 / sc.T) * √(D ^ 2 + sc.T ^ (-(3 / 4 : ℝ))) + 4 * (2 / sc.T) ^ 2 →
      d ≤ 2 * u ^ 9 := by
    intro d D hd hD h
    rw [← h_step_12862, hε] at h
    have hsq : √(D ^ 2 + u ^ 18) ≤ 3 * N := by
      calc √(D ^ 2 + u ^ 18) ≤ √((3 * N) ^ 2) := Real.sqrt_le_sqrt (by nlinarith only [hD, h_step_50118, hN1])
        _ = 3 * N := Real.sqrt_sq (by positivity)
    have e1 : 4 * (2 * u ^ 24) * √(D ^ 2 + u ^ 18) ≤ u ^ 18 := by
      calc 4 * (2 * u ^ 24) * √(D ^ 2 + u ^ 18) ≤ 4 * (2 * u ^ 24) * (3 * N) := by gcongr
        _ = 24 * u ^ 5 * u ^ 18 * (N * u) := by ring
        _ ≤ 24 * (1 / 24) * u ^ 18 * 1 := by gcongr
        _ = u ^ 18 := by ring
    have e2 : 4 * (2 * u ^ 24) ^ 2 ≤ u ^ 18 := by
      calc 4 * (2 * u ^ 24) ^ 2 = 16 * u ^ 30 * u ^ 18 := by ring
        _ ≤ 16 * (1 / 16) * u ^ 18 := by gcongr
        _ = u ^ 18 := by ring
    have h3 : d ^ 2 ≤ (2 * u ^ 9) ^ 2 := by nlinarith only [h, e1, e2, pow_pos hu0 18]
    exact (pow_le_pow_iff_left₀ hd (by positivity) two_ne_zero).1 h3
  have hD1 : dist (h_step_40827.Y fun o => (W o, (B o, X o))) (aux_sym_10825.Y fun o => (W o, (B o, X o))) ^ 2 ≤ 8 * N := by
    have := hdn (h_step_40827.Y fun o => (W o, (B o, X o))) (aux_sym_10825.Y fun o => (W o, (B o, X o)))
    linarith only [this, h_step_3430, h_step_2443]
  have aux_sym_8433 : dist (aux_sym_10725.Y fun o => (W o, (B o, X o))) (aux_sym_10825.Y fun o => (W o, (B o, X o))) ^ 2 ≤ 8 * N := by
    have := hdn (aux_sym_10725.Y fun o => (W o, (B o, X o))) (aux_sym_10825.Y fun o => (W o, (B o, X o)))
    linarith only [this, h_step_54634, h_step_2443]
  have aux_sym_5336 := key _ _ dist_nonneg hD1 hM1
  have aux_sym_5555 := key _ _ dist_nonneg aux_sym_8433 hM2
  change dist ((add aux_sym_10725 aux_sym_10825).Y fun o => (W o, (B o, X o))) ((add h_step_40827 aux_sym_10825).Y fun o => (W o, (B o, X o))) ≤ aux_decl_302 sc 1
  rw [← h_step_52225]
  have hS' : dist ((aux_sym_314 2 Prod.fst Prod.snd (add H1 aux_sym_10825)).Y fun o => (W o, (B o, X o)))
      ((aux_sym_314 2 Prod.fst Prod.snd (add aux_sym_5369 aux_sym_10825)).Y fun o => (W o, (B o, X o))) ≤ 100 * u ^ 24 := by
    rw [dist_comm, h_step_49920, ← div_eq_mul_inv]
    exact hS
  have aux_sym_1630 := aux_sym_5555
  rw [dist_comm] at aux_sym_1630
  calc _ ≤ _ := dist_triangle4 _ ((aux_sym_314 2 Prod.fst Prod.snd (add H1 aux_sym_10825)).Y fun o => (W o, (B o, X o)))
        ((aux_sym_314 2 Prod.fst Prod.snd (add aux_sym_5369 aux_sym_10825)).Y fun o => (W o, (B o, X o))) _
    _ ≤ 2 * u ^ 9 + 100 * u ^ 24 + 2 * u ^ 9 := by gcongr
    _ = u ^ 8 * (4 * u + 100 * u ^ 16) := by ring
    _ ≤ u ^ 8 * 1 := by
        gcongr
        nlinarith only [h_step_20821, h_step_54343]
    _ = u ^ 8 := by ring

end aux_sym_10207.aux_sym_7357
