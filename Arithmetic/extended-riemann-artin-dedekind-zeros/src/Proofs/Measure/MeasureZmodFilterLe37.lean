module
public import Proofs.Measure.MeasureZmodFilter25
import Proofs.Measure.MeasureZmodNnrealEq3
import Proofs.Measure.MeasureDistLogLe9
import Proofs.Metric.DistSqrtNnrealLe
import Proofs.Measure.MeasureFinsetCard2

@[expose] public section

open MeasureTheory
open scoped NNReal BigOperators
noncomputable section
namespace aux_sym_10207.aux_sym_142
open aux_sym_9833 aux_sym_4249 aux_sym_4249.aux_sym_1256 aux_sym_10020 AuxNs355 aux_sym_10207.AuxNs829 aux_sym_10207.Filter

variable {w : aux_sym_9833.AuxNs1686} {sc : AuxStruct286} {σ : Type} [Fintype σ] [DecidableEq σ] {Q q : σ → ℕ} [∀ α, NeZero (Q α)]
  [∀ α, NeZero (q α)]

theorem dist_log_le_lem_24 (ω : AuxNs26) {a b : w.A.M.F} {G o : ℝ} (hG : 100 ≤ G) (hΛ : G ^ 10 ≤ ω.Λ)
    (ha : w.aux_sym_49 a G G o) (hb : w.aux_sym_49 b G G o) :
    w.aux_sym_49 (a ⊞₂ b) (G + G + 1 / G) (G + G + 10 ^ 4 * (G + G + 1) * Real.log G) (2 * o + 1 / G) ∧
      ω.AuxNs6603 (1 / G) fun P => dist (w.A.auxDef_6224 P (a ⊞₂ b)) (w.A.auxDef_6224 P a ⊞₂ w.A.auxDef_6224 P b) ≤ 4 * o + 2 / G := by
  obtain ⟨u, hu, hua⟩ := ha
  obtain ⟨v, aux_sym_6589, hvb⟩ := hb
  have h_step_41509 : 0 < G := by linarith
  have hδ1 : 1 / G ≤ 1 := by rw [div_le_one h_step_41509]; linarith
  obtain ⟨z, hz, h_step_43703, h_step_9658⟩ :=
    dist_log_le_lem_26 w.aux_sym_8186 ω hG le_rfl hδ1 le_rfl le_rfl le_rfl le_rfl hΛ hu aux_sym_6589
  have aux_sym_903 : dist (u ⊞₂ v) (a ⊞₂ b) ≤ o + o := (dist_lem_19 u v a b).trans (add_le_add hua hvb)
  have hd : dist z (a ⊞₂ b) ≤ 2 * o + 1 / G := by
    have := dist_triangle z (u ⊞₂ v) (a ⊞₂ b)
    linarith
  refine ⟨⟨z, hz, hd⟩, AuxNs26.AuxNs6603.mono ω h_step_9658 le_rfl fun P _ hP => ?_⟩
  have h1 : dist (w.A.auxDef_6224 P (a ⊞₂ b)) (w.A.auxDef_6224 P z) ≤ 2 * o + 1 / G := by
    rw [dist_comm]; exact (w.dist_le_lem_162 P z (a ⊞₂ b)).trans hd
  have h2 : dist (w.A.auxDef_6224 P u ⊞₂ w.A.auxDef_6224 P v) (w.A.auxDef_6224 P a ⊞₂ w.A.auxDef_6224 P b) ≤ o + o :=
    (dist_lem_19 _ _ _ _).trans (add_le_add ((w.dist_le_lem_162 P u a).trans hua) ((w.dist_le_lem_162 P v b).trans hvb))
  have h3 := dist_triangle4 (w.A.auxDef_6224 P (a ⊞₂ b)) (w.A.auxDef_6224 P z) (w.A.auxDef_6224 P u ⊞₂ w.A.auxDef_6224 P v)
    (w.A.auxDef_6224 P a ⊞₂ w.A.auxDef_6224 P b)
  have e2 : 2 / G = 2 * (1 / G) := by ring
  linarith [hP.1]

theorem log_lt_lem_21 {G Λ ε : ℝ} (hG : 100 ≤ G) (hΛ : G ^ 20 ≤ Λ) (hε : ε ≤ 1 / 10) :
    1 / 4 + ε + ε + ε + 1 / G + 1 / G +
        ((G + G + 10 ^ 4 * (G + G + 1) * Real.log G) + (G + G + 10 ^ 4 * (G + G + 1) * Real.log G) +
            2000 * G ^ 2 * (2 * G ^ 2 / (1 / G))) / (1 / (8 * G ^ 4) * Λ) < 1 := by
  have h_step_41509 : 0 < G := by linarith
  have aux_sym_5417 : Real.log G ≤ G := (Real.log_le_sub_one_of_pos h_step_41509).trans (by linarith)
  have h_step_46413 : 0 ≤ Real.log G := Real.log_nonneg (by linarith)
  have aux_sym_7114 : (10 : ℝ) ^ 6 ≤ G ^ 3 := by
    have : (100 : ℝ) ^ 3 ≤ G ^ 3 := pow_le_pow_left₀ (by norm_num) hG 3
    norm_num at this ⊢; linarith
  have hB : (G + G + 10 ^ 4 * (G + G + 1) * Real.log G) ≤ 10 ^ 5 * G ^ 2 := by
    have : 10 ^ 4 * (G + G + 1) * Real.log G ≤ 10 ^ 4 * (G + G + 1) * G :=
      mul_le_mul_of_nonneg_left aux_sym_5417 (by positivity)
    nlinarith
  have hnum : (G + G + 10 ^ 4 * (G + G + 1) * Real.log G) + (G + G + 10 ^ 4 * (G + G + 1) * Real.log G) +
      2000 * G ^ 2 * (2 * G ^ 2 / (1 / G)) ≤ 5000 * G ^ 5 := by
    have e1 : 2000 * G ^ 2 * (2 * G ^ 2 / (1 / G)) = 4000 * G ^ 5 := by field_simp; ring
    have e2 : 2 * (10 ^ 5 * G ^ 2) ≤ 1000 * G ^ 5 := by
      have : G ^ 5 = G ^ 2 * G ^ 3 := by ring
      rw [this]; nlinarith [pow_pos h_step_41509 2]
    rw [e1]; linarith
  have h_step_3348 : (10 : ℝ) ^ 22 ≤ G ^ 11 := by
    have : (100 : ℝ) ^ 11 ≤ G ^ 11 := pow_le_pow_left₀ (by norm_num) hG 11
    norm_num at this ⊢; linarith
  have h_step_24673 : 0 < Λ := lt_of_lt_of_le (by positivity) hΛ
  have hden : 0 < 1 / (8 * G ^ 4) * Λ := by positivity
  have h_step_43002 : ((G + G + 10 ^ 4 * (G + G + 1) * Real.log G) + (G + G + 10 ^ 4 * (G + G + 1) * Real.log G) +
      2000 * G ^ 2 * (2 * G ^ 2 / (1 / G))) / (1 / (8 * G ^ 4) * Λ) ≤ 1 / 100 := by
    rw [div_le_iff₀ hden]
    have : 5000 * G ^ 5 ≤ 1 / 100 * (1 / (8 * G ^ 4) * Λ) := by
      rw [show 1 / 100 * (1 / (8 * G ^ 4) * Λ) = Λ / (800 * G ^ 4) by field_simp <;> norm_num]
      rw [le_div_iff₀ (by positivity)]
      have : 5000 * G ^ 5 * (800 * G ^ 4) = 4000000 * G ^ 9 := by ring
      rw [this]
      have h_step_41701 : G ^ 20 = G ^ 9 * G ^ 11 := by ring
      have : 4000000 * G ^ 9 ≤ G ^ 9 * G ^ 11 := by nlinarith [pow_pos h_step_41509 9]
      linarith
    linarith
  have h_step_28050 : 1 / G ≤ 1 / 100 := by
    rw [div_le_div_iff₀ h_step_41509 (by norm_num)]; linarith
  linarith

theorem aux_le_lem_715 {T G o : ℝ} (hT : (10 : ℝ) ^ 12 ≤ T) (h_step_41943 : T ≤ G) (ho : o ≤ T ^ (-(1 / 2 : ℝ))) :
    12 * o + 17 / G ≤ T ^ (-((1 / 3 : ℝ) ^ 1)) := by
  have aux_sym_4786 : 0 < T := lt_of_lt_of_le (by positivity) hT
  have hs : (100 : ℝ) ≤ T ^ (1 / 6 : ℝ) := by
    have h := Real.rpow_le_rpow (by positivity) hT (show (0 : ℝ) ≤ 1 / 6 by norm_num)
    have e : ((10 : ℝ) ^ 12) ^ (1 / 6 : ℝ) = 100 := by
      rw [show ((10 : ℝ) ^ 12) = (100 : ℝ) ^ (6 : ℝ) by norm_num, ← Real.rpow_mul (by norm_num)]
      norm_num
    linarith
  set t := T ^ (-(1 / 3 : ℝ)) with ht
  have aux_sym_9449 : 0 < t := Real.rpow_pos_of_pos aux_sym_4786 _
  have h12 : T ^ (-(1 / 2 : ℝ)) = t * (T ^ (1 / 6 : ℝ))⁻¹ := by
    rw [ht, ← Real.rpow_neg aux_sym_4786.le, ← Real.rpow_add aux_sym_4786]; norm_num
  have h1 : (T ^ (1 / 6 : ℝ))⁻¹ ≤ 1 / 100 := by
    rw [inv_eq_one_div, div_le_div_iff₀ (by positivity) (by norm_num)]; linarith
  have hG : 1 / G ≤ t * (1 / 100) := by
    have hTi : T⁻¹ = t * (T ^ (2 / 3 : ℝ))⁻¹ := by
      rw [ht, ← Real.rpow_neg aux_sym_4786.le, ← Real.rpow_add aux_sym_4786, ← Real.rpow_neg_one]; norm_num
    have h23 : (100 : ℝ) ≤ T ^ (2 / 3 : ℝ) := by
      have : T ^ (2 / 3 : ℝ) = (T ^ (1 / 6 : ℝ)) ^ (4 : ℕ) := by
        rw [← Real.rpow_natCast, ← Real.rpow_mul aux_sym_4786.le]; norm_num
      rw [this]; nlinarith [pow_le_pow_left₀ (by norm_num) hs 4]
    have : 1 / G ≤ T⁻¹ := by
      rw [one_div]; exact inv_anti₀ aux_sym_4786 h_step_41943
    rw [hTi] at this
    have h2 : (T ^ (2 / 3 : ℝ))⁻¹ ≤ 1 / 100 := by
      rw [inv_eq_one_div, div_le_div_iff₀ (by positivity) (by norm_num)]; linarith
    nlinarith
  have ho' : o ≤ t * (1 / 100) := ho.trans (by rw [h12]; exact mul_le_mul_of_nonneg_left h1 aux_sym_9449.le)
  rw [pow_one]
  have : 17 / G = 17 * (1 / G) := by ring
  rw [this]; nlinarith

theorem of_zmod_log_lem (hT : aux_sym_7357.auxDef_12108 sc) {τ' : ℝ} (hτ : 0 < τ') (h_step_52148 : τ' ≤ sc.τ)
    (h_step_34771 : (Fintype.card σ : ℝ) ≤ sc.T ^ (1 / 1000 : ℝ)) (hq : ∀ α, 10 * sc.Y ^ sc.n ≤ τ' * q α)
    (hlq : ∀ α, Real.log (q α) ≤ sc.T ^ (1 / 1000 : ℝ))
    (hQ : ∀ α, (q α : ℝ) ≤ τ' * Q α) (h_step_28002 : ∀ α, Real.log (Q α) ≤ sc.T ^ (1 / 1000 : ℝ))
    {ξ : AuxStruct302 w (∀ α, ZMod (Q α))} {y : AuxStruct302 w (∀ α, ZMod (q α))} {δ ε : ℝ} (hε : ε ≤ 1 / 10)
    {o : ℝ} (ho : o ≤ sc.T ^ (-(1 / 2 : ℝ))) (h_step_25288 : AuxNs207.AuxNs243 ξ sc.G sc.G o) (hyR : AuxNs207.AuxNs243 y sc.G sc.G o)
    {h_step_31493 yp : ∀ P : Nat.Primes, (aux_sym_1797 → σ → ZMod ((P : ℕ) ^ sc.n)) → (w.core P).W'.M.F}
    (h_step_45840 : ∀ P, Eqv (h_step_31493 P)) (h_step_40408 : ∀ P, Eqv (yp P)) (hξ : auxDef_258 sc τ' ξ h_step_31493 ε) (hy : auxDef_258 sc τ' y yp ε)
    (hD : sc.ω.AuxNs6603 (1 / 4) fun P => distDef_23 δ (h_step_31493 P) (yp P)) :
    Le zmodDef_292 ξ y (δ + 4 * ε + 4 * o + aux_sym_7357.aux_decl_302 sc 1) := by
  have hG : 100 ≤ sc.G := sc.aux_sym_5686.trans sc.aux_sym_10381
  have h_step_41509 : 0 < sc.G := by linarith
  have h_step_12536 : (10 : ℝ) ^ 12 ≤ sc.T := le_trans (pow_le_pow_right₀ (by norm_num) (by norm_num)) hT.1
  have he1 : sc.e ≤ 1 := sc.aux_sym_2272.trans (by rw [div_le_one (by linarith [sc.aux_sym_5686])]; linarith [sc.aux_sym_5686])
  have h_step_52029 : sc.G ^ 20 ≤ sc.ω.Λ := by
    refine le_trans (pow_le_pow_left₀ h_step_41509.le ?_ 20) sc.fld_1990
    rw [le_div_iff₀ sc.aux_sym_1729]; nlinarith [mul_le_mul_of_nonneg_left he1 h_step_41509.le]
  have h_step_7955 : sc.G ^ 10 ≤ sc.ω.Λ :=
    le_trans (pow_le_pow_right₀ (by linarith) (by norm_num)) h_step_52029
  have hτ1 : τ' ≤ 1 := by
    refine h_step_52148.trans (le_trans sc.fld_2523 (pow_le_one₀ (div_nonneg sc.aux_sym_1729.le (by linarith [sc.aux_sym_5686])) ?_))
    rw [div_le_one (by linarith [sc.aux_sym_5686])]; linarith [sc.aux_sym_5686]
  refine ⟨fun d => ?_, fun A X h_step_34477 => ?_⟩
  · have : (fun a : ∀ α, ZMod (Q α) => zmodDef_292 a d) = fun a => a + fun α => ((d α).val : ZMod (Q α)) := by
      funext a; rfl
    rw [this]
    exact (Equiv.addRight _).bijective
  ·
    let sh : (∀ α, ZMod (Q α)) × (∀ α, ZMod (q α)) ≃ (∀ α, ZMod (Q α)) × (∀ α, ZMod (q α)) :=
      { toFun := fun p => (zmodDef_292 p.1 p.2, p.2)
        invFun := fun p => (p.1 - fun α => ((p.2 α).val : ZMod (Q α)), p.2)
        left_inv := fun p => Prod.ext (funext fun α => by simp [zmodDef_292]) rfl
        right_inv := fun p => Prod.ext (funext fun α => by simp [zmodDef_292]) rfl }
    have h_step_335 : AuxNs2909 (aux_sym_352 (fun o => zmodDef_292 (A o) (X o)) X) := aux_sym_1069.aux_lem_17925 h_step_34477 sh
    have hA : AuxNs2909 A := aux_sym_1069.aux_sym_9113 h_step_34477
    have hX : AuxNs2909 X := aux_sym_1069.aux_sym_10511 h_step_34477
    have hAs : AuxNs2909 fun o => zmodDef_292 (A o) (X o) := aux_sym_1069.aux_sym_9113 h_step_335
    obtain ⟨hx, h_step_54988⟩ := dist_log_le_lem_24 sc.ω hG h_step_7955 (h_step_25288 A hA) (hyR X hX)
    obtain ⟨hx', h_step_6846⟩ := dist_log_le_lem_24 sc.ω hG h_step_7955 (h_step_25288 _ hAs) (hyR X hX)
    have h1 := AuxNs26.AuxNs6603.aux_decl_400 sc.ω hD (hξ A hA)
    have h2 := AuxNs26.AuxNs6603.aux_decl_400 sc.ω h1 (hξ _ hAs)
    have h3 := AuxNs26.AuxNs6603.aux_decl_400 sc.ω h2 (hy X hX)
    have h4 := AuxNs26.AuxNs6603.aux_decl_400 sc.ω h3 h_step_54988
    have aux_sym_3246 := AuxNs26.AuxNs6603.aux_decl_400 sc.ω h4 h_step_6846
    have h_step_23599 : sc.ω.AuxNs6603 (1 / 4 + ε + ε + ε + 1 / sc.G + 1 / sc.G) fun P =>
        dist (w.A.auxDef_6224 P (ξ.Y A ⊞₂ y.Y X)) (w.A.auxDef_6224 P (ξ.Y (fun o => zmodDef_292 (A o) (X o)) ⊞₂ y.Y X)) ≤
          δ + 4 * ε + 8 * o + 4 / sc.G := by
      refine AuxNs26.AuxNs6603.mono sc.ω aux_sym_3246 le_rfl fun P hP h => ?_
      obtain ⟨⟨⟨⟨⟨h_step_36575, hsA⟩, h_step_42302⟩, h_step_18188⟩, hr0⟩, hr1⟩ := h
      have h_step_43370 : ((P : ℕ) : ℝ) ^ sc.n ≤ sc.Y ^ sc.n :=
        pow_le_pow_left₀ (Nat.cast_nonneg _) (sc.aux_sym_7862 P hP).2 _
      have hm : ∀ α, 10 * (((P : ℕ) ^ sc.n : ℕ) : ℝ) ≤ τ' * q α := fun α => by
        push_cast; linarith [hq α]
      obtain ⟨E, E', h_step_266, h_step_7257, h_step_37732, h_step_39188⟩ := MeasureZmodNs91.zmod_le_lem_38 h_step_34477 hτ1 hm hQ
      have h_step_50981 : AuxNs2909 E := aux_sym_1069.aux_sym_9113 h_step_266
      have h_step_44198 : AuxNs2909 E' := aux_sym_1069.aux_sym_10511 h_step_266
      let pl : (σ → ZMod ((P : ℕ) ^ sc.n)) × (σ → ZMod ((P : ℕ) ^ sc.n)) ≃
          (σ → ZMod ((P : ℕ) ^ sc.n)) × (σ → ZMod ((P : ℕ) ^ sc.n)) :=
        { toFun := fun p => (p.1 + p.2, p.2)
          invFun := fun p => (p.1 - p.2, p.2)
          left_inv := fun p => Prod.ext (by simp) rfl
          right_inv := fun p => Prod.ext (by simp) rfl }
      have h_step_28021 : AuxNs2909 (aux_sym_352 (fun o => E o + E' o) E') := aux_sym_1069.aux_lem_17925 h_step_266 pl
      have h_step_13458 : AuxNs2909 fun o => E o + E' o := aux_sym_1069.aux_sym_9113 h_step_28021
      have d1 := hsA E h_step_50981 h_step_7257
      have d2 := h_step_18188 E' h_step_44198 h_step_37732
      have d3 := h_step_42302 (fun o => E o + E' o) h_step_13458 h_step_39188
      have aux_sym_5663 := h_step_36575 E E' h_step_266
      have aux_sym_572 : dist (w.A.auxDef_6224 P (ξ.Y A) ⊞₂ w.A.auxDef_6224 P (y.Y X))
          ((w.core P).aux_decl_62 (h_step_31493 P E ⊞₂ yp P E')) ≤ ε + ε := by
        rw [(w.core P).aux_eq_lem_1073]; exact (dist_lem_19 _ _ _ _).trans (add_le_add d1 d2)
      have aux_sym_3338 : dist (w.A.auxDef_6224 P (ξ.Y (fun o => zmodDef_292 (A o) (X o))) ⊞₂ w.A.auxDef_6224 P (y.Y X))
          ((w.core P).aux_decl_62 (h_step_31493 P (fun o => E o + E' o) ⊞₂ yp P E')) ≤ ε + ε := by
        rw [(w.core P).aux_eq_lem_1073]; exact (dist_lem_19 _ _ _ _).trans (add_le_add d3 d2)
      have aux_sym_7769 : dist ((w.core P).aux_decl_62 (h_step_31493 P E ⊞₂ yp P E'))
          ((w.core P).aux_decl_62 (h_step_31493 P (fun o => E o + E' o) ⊞₂ yp P E')) ≤ δ := by
        rw [(w.core P).aux_lem_6748.dist_eq, dist_comm]; exact aux_sym_5663
      have t1 := dist_triangle4 (w.A.auxDef_6224 P (ξ.Y A ⊞₂ y.Y X)) (w.A.auxDef_6224 P (ξ.Y A) ⊞₂ w.A.auxDef_6224 P (y.Y X))
        ((w.core P).aux_decl_62 (h_step_31493 P E ⊞₂ yp P E')) ((w.core P).aux_decl_62 (h_step_31493 P (fun o => E o + E' o) ⊞₂ yp P E'))
      have h_step_15750 := (dist_comm _ _).le.trans aux_sym_3338
      have h_step_39528 := (dist_comm _ _).le.trans hr1
      have t2 := dist_triangle ((w.core P).aux_decl_62 (h_step_31493 P (fun o => E o + E' o) ⊞₂ yp P E'))
        (w.A.auxDef_6224 P (ξ.Y (fun o => zmodDef_292 (A o) (X o))) ⊞₂ w.A.auxDef_6224 P (y.Y X))
        (w.A.auxDef_6224 P (ξ.Y (fun o => zmodDef_292 (A o) (X o)) ⊞₂ y.Y X))
      have aux_sym_9222 := dist_triangle (w.A.auxDef_6224 P (ξ.Y A ⊞₂ y.Y X))
        ((w.core P).aux_decl_62 (h_step_31493 P (fun o => E o + E' o) ⊞₂ yp P E'))
        (w.A.auxDef_6224 P (ξ.Y (fun o => zmodDef_292 (A o) (X o)) ⊞₂ y.Y X))
      have e2 : 2 / sc.G = 2 * (1 / sc.G) := by ring
      have aux_sym_755 : 4 / sc.G = 4 * (1 / sc.G) := by ring
      linarith
    have hS : sc.G + sc.G + 1 / sc.G + 2 * (1 / sc.G) ≤ sc.G ^ 2 := by
      have : 1 / sc.G ≤ 1 := by rw [div_le_one h_step_41509]; linarith
      nlinarith
    have key := w.dist_sqrt_le_lem_4 (δ := 1 / sc.G) (S := sc.G ^ 2) (K := 1 / (8 * sc.G ^ 4)) hx hx'
      (by positivity) hS hS (by positivity) sc.ω h_step_23599 (log_lt_lem_21 hG h_step_52029 hε)
    have hsq : Real.sqrt (8 * sc.G ^ 2 * (1 / (8 * sc.G ^ 4))) = 1 / sc.G := by
      rw [show 8 * sc.G ^ 2 * (1 / (8 * sc.G ^ 4)) = (1 / sc.G) ^ 2 by field_simp]
      exact Real.sqrt_sq (by positivity)
    have h_step_1806 := aux_le_lem_715 h_step_12536 sc.aux_sym_10381 ho
    have : aux_sym_7357.aux_decl_302 sc 1 = sc.T ^ (-((1 / 3 : ℝ) ^ 1)) := rfl
    rw [hsq] at key
    rw [this]
    have aux_sym_755 : 4 / sc.G = 4 * (1 / sc.G) := by ring
    have h_step_37892 : 17 / sc.G = 17 * (1 / sc.G) := by ring
    linarith

end aux_sym_10207.aux_sym_142
