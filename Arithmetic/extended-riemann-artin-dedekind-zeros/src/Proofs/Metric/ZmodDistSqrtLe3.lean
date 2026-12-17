module

public import Proofs.Matrix.MatrixZmodNnreal4

@[expose] public section

open scoped NNReal

noncomputable section

namespace aux_sym_10207.AuxNs3105

open aux_sym_9833 aux_sym_4249 aux_sym_4249.aux_sym_1256 aux_sym_10020 aux_sym_10207.AuxNs207 aux_sym_10207.aux_sym_5838 aux_sym_10207.aux_sym_5838.RingHomZmodNs


theorem zmod_dist_le_of_nnreal_lem_14 {w : aux_sym_9833.AuxNs1686} {sc : AuxStruct286} {q q' : ℕ} [NeZero q] [NeZero q'] (hq : q = q')
    {s s' : ℕ → ℝ → ℝ≥0} (hs : s' = s) (J : w.AuxNs3805 sc q s) (J' : w.AuxNs3805 sc q' s') {W : aux_sym_1797 → ZMod q'}
    (hW : AuxNs2909 W) : dist (J.toAuxStruct96.toAuxStruct302.Y fun o => ((W o).val : ZMod q)) (J'.toAuxStruct96.toAuxStruct302.Y W) ≤ 20 * sc.e := by
  subst hq
  subst hs
  have hX : (fun o => ((W o).val : ZMod q)) = W := funext fun o => ZMod.natCast_zmod_val (W o)
  rw [hX]
  show dist (J.Y W) (J'.Y W) ≤ 20 * sc.e
  refine J.dist_le_of_nnreal_lem_51 w J' hW hW ?_
  have : (fun ω => aux_sym_1850 W ω ≠ aux_sym_1850 W ω) = fun _ => False := funext fun ω => by simp
  rw [this]
  have hτ := sc.aux_sym_3445
  simp [aux_sym_297]
  positivity

theorem sqrt_le_lem_102 (P I : ℕ) (hP : 1 ≤ P) {e t aux_sym_5656 : ℝ} (he : 0 ≤ e) (ht : 0 < t) (aux_sym_3326 : 54 * e ≤ aux_sym_5656) :
    (4 * e + 22 / t) * (P + I) + Real.sqrt P * (28 * e + 4 / t) + Real.sqrt I * (22 * e + 22 / t) ≤
      (2 * P + I) * (aux_sym_5656 + 30 / t) := by
  set p := Real.sqrt (P : ℝ) with h_step_12248
  set s := Real.sqrt (I : ℝ) with h_step_2211
  have hP0 : (0 : ℝ) ≤ P := Nat.cast_nonneg P
  have hI0 : (0 : ℝ) ≤ I := Nat.cast_nonneg I
  have hP1 : (1 : ℝ) ≤ P := by exact_mod_cast hP
  have hp2 : p ^ 2 = P := Real.sq_sqrt hP0
  have aux_sym_4074 : s ^ 2 = I := Real.sq_sqrt hI0
  have hp0 : 0 ≤ p := Real.sqrt_nonneg _
  have hs0 : 0 ≤ s := Real.sqrt_nonneg _
  have hp1 : 1 ≤ p := by rw [h_step_12248]; exact Real.one_le_sqrt.mpr hP1
  have hpP : p ≤ P := by nlinarith
  have h_step_52889 : s ≤ I := by
    rcases Nat.eq_zero_or_pos I with h | h
    · subst h; simp [h_step_2211]
    · have : (1 : ℝ) ≤ I := by exact_mod_cast h
      have : 1 ≤ s := by rw [h_step_2211]; exact Real.one_le_sqrt.mpr this
      nlinarith
  have h_step_17147 : 22 * s ≤ 8 * I + 34 := by nlinarith [sq_nonneg (s - 11 / 8)]
  set u := 1 / t with hu
  have hu0 : 0 < u := by positivity
  have h_step_11716 : 22 / t = 22 * u := by rw [hu]; ring
  have h4 : 4 / t = 4 * u := by rw [hu]; ring
  have h_step_38790 : 30 / t = 30 * u := by rw [hu]; ring
  rw [h_step_11716, h4, h_step_38790]
  have aux_sym_5336 : p * (28 * e + 4 * u) ≤ P * (28 * e + 4 * u) := mul_le_mul_of_nonneg_right hpP (by positivity)
  have aux_sym_5555 : s * (22 * e) ≤ I * (22 * e) := mul_le_mul_of_nonneg_right h_step_52889 (by positivity)
  have aux_sym_3657 : (22 * s) * u ≤ (8 * I + 34) * u := mul_le_mul_of_nonneg_right h_step_17147 hu0.le
  have aux_sym_9236 : 34 * u ≤ 34 * P * u := by nlinarith
  have aux_sym_4183 : (2 * P + I) * (54 * e) ≤ (2 * P + I) * aux_sym_5656 := mul_le_mul_of_nonneg_left aux_sym_3326 (by positivity)
  have aux_sym_7150 : 0 ≤ e * P := by positivity
  have aux_sym_9378 : 0 ≤ e * I := by positivity
  nlinarith

theorem sqrt_le_lem_36 {P I A C : ℝ} (hP : 0 ≤ P) (hI : 0 ≤ I) (hA : 0 ≤ A) (hC : 0 ≤ C) :
    Real.sqrt (P * A ^ 2 + I * C ^ 2) ≤ Real.sqrt P * A + Real.sqrt I * C := by
  apply Real.sqrt_le_iff.mpr
  refine ⟨by positivity, ?_⟩
  have h1 := Real.sq_sqrt hP
  have h2 := Real.sq_sqrt hI
  have h3 : 0 ≤ Real.sqrt P * A * (Real.sqrt I * C) := by positivity
  have : (Real.sqrt P * A + Real.sqrt I * C) ^ 2 =
      Real.sqrt P ^ 2 * A ^ 2 + Real.sqrt I ^ 2 * C ^ 2 + 2 * (Real.sqrt P * A * (Real.sqrt I * C)) := by ring
  rw [this, h1, h2]
  linarith

theorem aux_le_lem_1735 {sc : AuxStruct286} (hT : aux_sym_7357.auxDef_12108 sc) (he : sc.e ≤ (sc.T ^ 1)⁻¹) : 54 * sc.e ≤ aux_sym_7357.aux_decl_302 sc 1 := by
  have aux_sym_9572 : (10 : ℝ) ^ 5000 ≤ sc.T := hT.1
  have h_step_41466 : 0 < sc.T := lt_of_lt_of_le (by positivity) aux_sym_9572
  have h4 : (2916 : ℝ) ≤ 10 ^ 4 := by norm_num
  have h_step_13364 : (10 : ℝ) ^ 4 ≤ 10 ^ 5000 := pow_le_pow_right₀ (by norm_num) (by norm_num)
  have h_step_36546 : (2916 : ℝ) ≤ sc.T := le_trans (le_trans h4 h_step_13364) aux_sym_9572
  have h_step_50869 : (1 : ℝ) ≤ sc.T := le_trans (by norm_num) h_step_36546
  unfold aux_sym_7357.aux_decl_302
  rw [pow_one] at he
  have hsq : (54 : ℝ) ≤ Real.sqrt sc.T := by
    rw [Real.le_sqrt (by norm_num) h_step_41466.le]
    calc (54 : ℝ) ^ 2 = 2916 := by norm_num
      _ ≤ sc.T := h_step_36546
  have h23 : Real.sqrt sc.T ≤ sc.T ^ (2 / 3 : ℝ) := by
    rw [Real.sqrt_eq_rpow]
    exact Real.rpow_le_rpow_of_exponent_le h_step_50869 (by norm_num)
  have hmul : sc.T ^ (-((1 / 3 : ℝ) ^ 1)) * sc.T = sc.T ^ (2 / 3 : ℝ) := by
    have := Real.rpow_add h_step_41466 (-((1 / 3 : ℝ) ^ 1)) 1
    rw [Real.rpow_one] at this
    rw [← this]; norm_num
  have hpos : 0 < sc.T ^ (-((1 / 3 : ℝ) ^ 1)) := Real.rpow_pos_of_pos h_step_41466 _
  have h1 : 54 * sc.e ≤ 54 * sc.T⁻¹ := by linarith
  have h2 : 54 * sc.T⁻¹ ≤ sc.T ^ (-((1 / 3 : ℝ) ^ 1)) := by
    rw [← div_eq_mul_inv, div_le_iff₀ h_step_41466, hmul]; linarith
  linarith


theorem aux_eq_lem_9321 {w : aux_sym_9833.AuxNs1686} {Γ : Type} [Fintype Γ] {y y' : AuxStruct302 w Γ} (h : y.Y = y'.Y) : y = y' := by
  cases y; cases y'; cases h; rfl

theorem aux_eq_zero_lem_1623 {w : aux_sym_9833.AuxNs1686} {Γ : Type} [Subsingleton Γ] {Z : aux_sym_1797 → Γ} {y : w.A.M.F}
    (hf : aux_sym_34 Z y) (hm : y.aux_sym_181 = 0) : y = 0 := by
  have hinv : aux_sym_6945 y := fun g => hf g (funext fun _ => Subsingleton.elim _ _)
  have hN : AuxNs3846 y := aux_lem_17726 hm
  have h1 : aux_sym_6129 y y ≤ 0 := hN y hinv
  rw [aux_sym_2604] at h1
  have h2 : aux_sym_2804 y = 0 := by nlinarith [aux_sym_6881 y]
  exact aux_iff_lem_479.mp h2

theorem sqrt_card_of_nnreal_lem_2 {w : aux_sym_9833.AuxNs1686} {sc : AuxStruct286} {σ Pl h_step_43816 : Type} [Fintype σ] [DecidableEq σ]
    [Fintype Pl] [DecidableEq Pl] [Fintype h_step_43816] [IsEmpty Pl] (e : aux_sym_6449 Pl h_step_43816 σ)
    {Q : σ → ℕ} [∀ α, NeZero (Q α)] {a : ℕ} [∀ α, NeZero (e.aux_sym_4055 a Q α)] (ha : e.AuxNs1035 a Q) (hT : aux_sym_7357.auxDef_12108 sc)
    {k : ℕ} {ν : Fin k → ℤ} (hν : Function.Injective ν) (hk : 3 ≤ k) (wi : ℤ)
    (aux_sym_2202 : ∀ v, (a : ℤ) * (wi - ν v) + 1 ≠ 0) (t : ℝ≥0) (ht : 1 ≤ t) (R : ℕ)
    (hR : (Fintype.card σ : ℝ) * ((t : ℝ) * (2 * sc.G + 1) + 4) ≤ R)
    {st st' : σ → ℕ → ℝ → ℝ≥0} (hst : ∀ i, st' (e (Sum.inr i)) = st (e (Sum.inr i)))
    (h_step_20908 : ∀ α, w.AuxNs3805 sc (Q α) (st α)) (J' : ∀ α, w.AuxNs3805 sc (e.aux_sym_4055 a Q α) (st' α))
    (h_step_42737 : ∀ π, w.AuxNs3805 sc (Q (e.lo π)) (st' (e.lo π))) (δ₀ : ℝ) (he : 54 * sc.e ≤ aux_sym_7357.aux_decl_302 sc 1) :
    aux_sym_7087 (aux_sym_254 (e.ex a wi) (e.aux_lem_5235 ha wi)
             (aux_sym_5632 hν ((a : ℤ) * wi + 1, (a : ℤ)) t R fun v =>
               aux_sym_254 (e.aux_sym_4519 (ν v)) (e.aux_lem_9120 (ν v)) (AuxStruct302.aux_decl_151 fun α => (h_step_20908 α).toAuxStruct96.toAuxStruct302)))
        (aux_sym_7421 e ha (fun α => (J' α).toAuxStruct96.toAuxStruct302) (fun π => (h_step_42737 π).toAuxStruct96.toAuxStruct302))
        (Real.sqrt (Fintype.card Pl) * (δ₀ + o₁ sc + 30 / t) + Fintype.card σ * (aux_sym_7357.aux_decl_302 sc 1 + 30 / t)) := by
  classical
  set aux_sym_4195 : ∀ α, AuxStruct302 w (ZMod (Q α)) := fun α => (h_step_20908 α).toAuxStruct96.toAuxStruct302 with h_step_49881
  have h_step_55647 : Fintype.card Pl = 0 := Fintype.card_eq_zero
  have hσ : Fintype.card σ = Fintype.card h_step_43816 := by
    rw [← Fintype.card_congr e]; simp [Fintype.card_sum]
  have h_step_45126 : ∀ v : ℤ, ∀ X : Box Q, e.aux_sym_4519 v X = X := by
    intro v X; funext α
    exact e.aux_eq_lem_869 v X α (fun ⟨π, _⟩ => isEmptyElim π)
  have hz : (fun v => aux_sym_254 (e.aux_sym_4519 (ν v)) (e.aux_lem_9120 (ν v)) (AuxStruct302.aux_decl_151 aux_sym_4195)) = fun _ => AuxStruct302.aux_decl_151 aux_sym_4195 := by
    funext v
    apply aux_eq_lem_9321
    funext X
    show (AuxStruct302.aux_decl_151 aux_sym_4195).Y (fun o => e.aux_sym_4519 (ν v) (X o)) = (AuxStruct302.aux_decl_151 aux_sym_4195).Y X
    simp only [h_step_45126]
  rw [hz]
  intro X' hX'
  have h_step_36642 : Real.sqrt (Fintype.card Pl) * (δ₀ + o₁ sc + 30 / t) = 0 := by simp
  rw [h_step_36642, zero_add]
  rcases Nat.eq_zero_or_pos (Fintype.card h_step_43816) with hI | hI
  ·
    have h_step_41279 : Fintype.card σ = 0 := by rw [hσ, hI]
    have : IsEmpty σ := Fintype.card_eq_zero_iff.mp h_step_41279
    have aux_sym_10234 := aux_eq_zero_lem_1623 (Z := X')
      ((aux_sym_254 (e.ex a wi) (e.aux_lem_5235 ha wi) (aux_sym_5632 hν ((a : ℤ) * wi + 1, (a : ℤ)) t R fun _ => AuxStruct302.aux_decl_151 aux_sym_4195)).fix X' hX')
      ((aux_sym_254 (e.ex a wi) (e.aux_lem_5235 ha wi) (aux_sym_5632 hν ((a : ℤ) * wi + 1, (a : ℤ)) t R fun _ => AuxStruct302.aux_decl_151 aux_sym_4195)).mean X' hX')
    have hz2 := aux_eq_zero_lem_1623 (Z := X')
      ((aux_sym_7421 e ha (fun α => (J' α).toAuxStruct96.toAuxStruct302) (fun π => (h_step_42737 π).toAuxStruct96.toAuxStruct302)).fix X' hX')
      ((aux_sym_7421 e ha (fun α => (J' α).toAuxStruct96.toAuxStruct302) (fun π => (h_step_42737 π).toAuxStruct96.toAuxStruct302)).mean X' hX')
    rw [aux_sym_10234, hz2, dist_self, h_step_41279]; simp
  · have aux_sym_6142 : 0 < k := by omega
    have aux_sym_9449 : (0 : ℝ≥0) < t := lt_of_lt_of_le zero_lt_one ht
    have h_step_41314 : (0 : ℝ) < t := by exact_mod_cast aux_sym_9449
    have hG : 0 ≤ sc.G := le_trans (by linarith [sc.aux_sym_5686]) sc.aux_sym_10381
    have h_step_21433 : (Fintype.card σ : ℝ) * ((t : ℝ) * sc.G + 2) ≤ R := by
      refine le_trans ?_ hR
      apply mul_le_mul_of_nonneg_left _ (Nat.cast_nonneg _)
      nlinarith
    have h_step_2299 : AuxNs5581 (AuxStruct302.aux_decl_151 aux_sym_4195) (R / t) (Fintype.card σ * sc.e) :=
      DistNnrealNs2.card_of_nnreal_lem_5           h_step_20908 (⇑(Equiv.refl (Box Q))) (AuxNs207.aux_lem_18682 _) aux_sym_9449 h_step_21433
    have h_step_32494 : auxDef_4804 ν ((a : ℤ) * wi + 1, (a : ℤ)) := by
      refine ⟨?_, fun v => ?_⟩
      · exact Int.isCoprime_iff_gcd_eq_one.mp ⟨1, -wi, by ring⟩
      · have := aux_sym_2202 v
        intro h
        apply this
        simp only at h
        linarith
    have hX : AuxNs2909 (fun o => e.ex a wi (X' o)) := aux_lem_24513 (e.aux_lem_5235 ha wi) X' hX'
    have h1 := of_nnreal_lem_450          hν h_step_32494 aux_sym_6142 aux_sym_9449 (AuxStruct302.aux_decl_151 aux_sym_4195) h_step_2299 _ hX
    have h2 : dist ((AuxStruct302.aux_decl_151 aux_sym_4195).Y fun o => e.ex a wi (X' o))
        ((aux_sym_7421 e ha (fun α   => (J' α).toAuxStruct96.toAuxStruct302) (fun π => (h_step_42737 π).toAuxStruct96.toAuxStruct302)).Y X') ≤
        20 * sc.e * Real.sqrt   (Fintype.card h_step_43816) := by
      rw [eq_of_zmod_lem_254 e aux_sym_4195 _ hX, eq_of_zmod_lem_112 e ha _ _ X' hX']
      have h_step_43301 : AuxNs2909 fun o => zmodDef_241 e a Q (X' o) :=
        aux_lem_24513                 (AuxNs207.aux_lem_18682 (zmodDef_122 e a Q)) X' hX'
      have hU : AuxNs2909 fun o => aux_sym_175 e Q (e.ex a wi (X' o)) :=
        aux_lem_24513                 (AuxNs207.aux_lem_18682 (zmodDef_12 e Q)) _ hX
      obtain ⟨h_step_49548, h_step_9325⟩ := aux_iff_lem_1763.mp h_step_43301
      obtain ⟨hUc, -⟩ := aux_iff_lem_1763.mp hU
      set aux_sym_2504 := zmodDef_96 e ha (fun α => (J' α).toAuxStruct96.toAuxStruct302) (fun π => (h_step_42737 π).toAuxStruct96.toAuxStruct302) with h_step_34781
      have hx : ∀ β, aux_sym_34 (fun o => zmodDef_241 e a Q (X' o) β)
          ((zmodDef_284 e aux_sym_4195 β).Y fun o => aux_sym_175 e Q (e.ex a wi (X' o)) β) ∧
          ((zmodDef_284 e aux_sym_4195 β).Y fun o => aux_sym_175 e Q (e.ex a wi (X' o)) β).aux_sym_181 = 0 := by
        rintro (π | i)
        · exact isEmptyElim π
        · refine ⟨((zmodDef_284 e aux_sym_4195 (.inr i)).fix _ (hUc _)).mono fun ω ω' h => ?_, (zmodDef_284 e aux_sym_4195 (.inr i)).mean _ (hUc _)⟩
          show aux_sym_175 e Q (e.ex a wi (X' ω)) (.inr i) = aux_sym_175 e Q (e.ex a wi (X' ω')) (.inr i)
          have h' : zmodDef_241 e a Q (X' ω) (.inr i) = zmodDef_241 e a Q (X' ω') (.inr i) := h
          rw [zmod_lem_104, zmod_lem_104, h']
      have hx' : ∀ β, aux_sym_34 (fun o => zmodDef_241 e a Q (X' o) β) ((aux_sym_2504 β).Y fun o => zmodDef_241 e a Q (X' o) β) ∧
          ((aux_sym_2504 β).Y fun o => zmodDef_241 e a Q (X' o) β).aux_sym_181 = 0 :=
        fun β => ⟨(aux_sym_2504 β).fix _ (h_step_49548 β), (aux_sym_2504 β).mean _ (h_step_49548 β)⟩
      obtain ⟨hd, -, -⟩ := aux_sym_9833.dist_finset_eq_lem_2 w.A h_step_9325 hx hx'
      have h_step_12338 : ∀ β, dist ((zmodDef_284 e aux_sym_4195 β).Y fun o => aux_sym_175 e Q (e.ex a wi (X' o)) β)
          ((aux_sym_2504 β).Y fun o => zmodDef_241 e a Q (X' o) β) ^ 2 ≤ (20 * sc.e) ^ 2 := by
        rintro (π | i)
        · exact isEmptyElim π
        · have hq : Q (e (Sum.inr i)) = e.aux_sym_4055 a Q (e (Sum.inr i)) := by
            simp [aux_sym_6449.aux_sym_4055]
          have hW : AuxNs2909 fun o => (zmodDef_241 e a Q (X' o) (.inr i) : ZMod (e.aux_sym_4055 a Q (e (Sum.inr i)))) := h_step_49548 (.inr i)
          have aux_sym_1538 := zmod_dist_le_of_nnreal_lem_14 hq (hst i) (h_step_20908 (e (Sum.inr i))) (J' (e (Sum.inr i))) hW
          have h_step_55675 : (fun o => aux_sym_175 e Q (e.ex a wi (X' o)) (.inr i)) =
              fun o => (((zmodDef_241 e a Q (X' o) (.inr i) : ZMod (e.aux_sym_4055 a Q (e (Sum.inr i))))).val :
                ZMod (Q (e (Sum.inr i)))) := funext fun o => zmod_lem_104 e Q a wi (X' o) i
          have h0 := dist_nonneg (x := (zmodDef_284 e aux_sym_4195 (.inr i)).Y fun o => aux_sym_175 e Q (e.ex a wi (X' o)) (.inr i))
            (y := (aux_sym_2504 (.inr i)).Y fun o => zmodDef_241 e a Q (X' o) (.inr i))
          have hle : dist ((zmodDef_284 e aux_sym_4195 (.inr i)).Y fun o => aux_sym_175 e Q (e.ex a wi (X' o)) (.inr i))
              ((aux_sym_2504 (.inr i)).Y fun o => zmodDef_241 e a Q (X' o) (.inr i)) ≤ 20 * sc.e := by
            show dist ((h_step_20908 (e (Sum.inr i))).toAuxStruct96.toAuxStruct302.Y fun o => aux_sym_175 e Q (e.ex a wi (X' o)) (.inr i))
              ((J' (e (Sum.inr i))).toAuxStruct96.toAuxStruct302.Y fun o => zmodDef_241 e a Q (X' o) (.inr i)) ≤ 20 * sc.e
            rw [h_step_55675]
            exact aux_sym_1538
          exact pow_le_pow_left₀ h0 hle 2
      have hsum : dist ((AuxStruct302.aux_decl_151 (zmodDef_284 e aux_sym_4195)).Y fun o => aux_sym_175 e Q (e.ex a wi (X' o)))
          ((AuxStruct302.aux_decl_151 aux_sym_2504).Y fun o => zmodDef_241 e a Q (X' o)) ^ 2 ≤ Fintype.card h_step_43816 * (20 * sc.e) ^ 2 := by
        calc _ = _ := hd
          _ ≤ ∑ _β : Pl ⊕ h_step_43816, (20 * sc.e) ^ 2 := Finset.sum_le_sum fun β _ => h_step_12338 β
          _ = _ := by simp [Fintype.card_sum]
      have hnn : 0 ≤ 20 * sc.e * Real.sqrt (Fintype.card h_step_43816) := by
        have := sc.aux_sym_1729; positivity
      rw [← Real.sqrt_sq dist_nonneg (x := _), show 20 * sc.e * Real.sqrt (Fintype.card h_step_43816) =
        Real.sqrt (Fintype.card h_step_43816 * (20 * sc.e) ^ 2) by
          rw [Real.sqrt_mul (Nat.cast_nonneg _), Real.sqrt_sq (by have := sc.aux_sym_1729; positivity)]; ring]
      exact Real.sqrt_le_sqrt hsum
    have hn1 : (1 : ℝ) ≤ Fintype.card h_step_43816 := by exact_mod_cast hI
    have hsn : Real.sqrt (Fintype.card h_step_43816) ≤ Fintype.card h_step_43816 := by
      have h0 := Real.sq_sqrt (Nat.cast_nonneg (α := ℝ) (Fintype.card h_step_43816))
      have h_step_48525 : 1 ≤ Real.sqrt (Fintype.card h_step_43816) := Real.one_le_sqrt.mpr hn1
      nlinarith
    have he0 : 0 ≤ sc.e := sc.aux_sym_1729.le
    calc dist _ _ ≤ dist ((aux_sym_5632 hν ((a : ℤ) * wi + 1, (a : ℤ)) t R fun _ => AuxStruct302.aux_decl_151 aux_sym_4195).Y fun o => e.ex a wi (X' o))
            ((AuxStruct302.aux_decl_151 aux_sym_4195).Y fun o => e.ex a wi (X' o)) +
          dist ((AuxStruct302.aux_decl_151 aux_sym_4195).Y fun o => e.ex a wi (X' o))
            ((aux_sym_7421 e ha (fun α => (J' α).toAuxStruct96.toAuxStruct302) (fun π => (h_step_42737 π).toAuxStruct96.toAuxStruct302)).Y X') :=
          dist_triangle _ _ _
      _ ≤ (2 * (Fintype.card σ * sc.e) + 22 / t) + 20 * sc.e * Real.sqrt (Fintype.card h_step_43816) := add_le_add h1 h2
      _ ≤ Fintype.card σ * (aux_sym_7357.aux_decl_302 sc 1 + 30 / t) := by
        rw [hσ]
        set n : ℝ := (Fintype.card h_step_43816 : ℝ)
        have aux_sym_5336 : 20 * sc.e * Real.sqrt n ≤ 20 * sc.e * n := mul_le_mul_of_nonneg_left hsn (by positivity)
        have aux_sym_5555 : n * (54 * sc.e) ≤ n * aux_sym_7357.aux_decl_302 sc 1 := mul_le_mul_of_nonneg_left he (by positivity)
        have aux_sym_3657 : 22 / (t : ℝ) ≤ n * (30 / t) := by
          rw [← mul_div_assoc, div_le_div_iff_of_pos_right h_step_41314]; nlinarith
        nlinarith [mul_nonneg he0 (by positivity : (0 : ℝ) ≤ n)]


end aux_sym_10207.AuxNs3105
