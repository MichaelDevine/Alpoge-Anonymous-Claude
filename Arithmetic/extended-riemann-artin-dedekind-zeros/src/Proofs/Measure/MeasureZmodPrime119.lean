module
public import Proofs.Measure.MeasureZmodDistLe9
public import Proofs.Measure.MeasureZmodFilter25
public import Proofs.Measure.MeasureZmodLog14
public import Proofs.Measure.MeasureZmodDistLe48
public import Proofs.Measure.MeasureZmodDistLe54
public import Proofs.Measure.MeasurableMeasureIntegralEqZero5
public import Proofs.Measure.MeasureSubgroupZmodEq
public import Proofs.Finset.LogNnrealFinsetEq2

@[expose] public section

open MeasureTheory
open scoped NNReal BigOperators

noncomputable section

namespace aux_sym_10207.AuxNs200.MeasureZmodNs3

open aux_sym_9833 aux_sym_9833.Cone aux_sym_4249 aux_sym_4249.aux_sym_1256 aux_sym_4249.AuxNs4096 aux_sym_10020 AuxNs355

def aux_decl_792 (sc : AuxStruct286) : AuxStruct286 :=
  { sc with
    τ := sc.τ / sc.T
    aux_sym_3445 := div_pos sc.aux_sym_3445 (by linarith [sc.aux_sym_5686])
    fld_2523 := (div_le_self sc.aux_sym_3445.le (by linarith [sc.aux_sym_5686])).trans sc.fld_2523 }

theorem log_sqrt_le_of_zmod_lem_3 {w : aux_sym_9833.AuxNs1686} {sc : AuxStruct286} (aux_sym_9897 : aux_sym_7357.auxDef_12108 sc) {σ : Type} [Fintype σ]
    [DecidableEq σ] (hσ : (Fintype.card σ : ℝ) ≤ sc.T ^ (1 / 1000 : ℝ)) {Q aux_sym_4692 : ℕ} [NeZero Q] [NeZero aux_sym_4692]
    {s : ℕ → ℝ → ℝ≥0} (J : σ → w.AuxNs3805 sc Q s) (ζ : ZmodDistLogStruct2 w sc aux_sym_4692 s)
    (h_step_49821 : (aux_sym_4692 : ℝ) * sc.T ^ 10 ≤ Q) (h_step_6634 : Real.log Q ≤ sc.T ^ (1 / 1000 : ℝ))
    (hQ : 10 * sc.Y ^ sc.n * sc.T ^ 2 ≤ sc.τ * Q) {ξ : AuxStruct302 w (∀ _ : σ, ZMod Q)}
    {yp : ∀ P : Nat.Primes, (aux_sym_1797 → σ → ZMod ((P : ℕ) ^ sc.n)) → (w.core P).W'.M.F} {ε : ℝ}
    (h_step_45126 : aux_sym_142.auxDef_258 sc (sc.τ / sc.T) ξ yp ε) (hε0 : 0 ≤ ε) (hε : ε ≤ 1 / 4) {A δ : ℝ} (hA : 0 ≤ A)
    (hδ : 0 ≤ δ) {B : aux_sym_1797 → σ → ZMod Q} {Z : aux_sym_1797 → σ → ZMod aux_sym_4692} (h_step_10233 : AuxNs2909 fun o => (B o, Z o))
    (hP : ∀ P ∈ sc.ω.S, ∀ h7 : 7 ≤ (P : ℕ), ∀ E : aux_sym_1797 → σ → ZMod ((P : ℕ) ^ sc.n), AuxNs2909 E →
      aux_sym_6129 (yp P E) (aux_sym_9505 (w.core P).W' B) ≤
        A * aux_sym_6129 (Cone.aux_decl_413 (w.sys P h7) sc.n (fun _ => s) E) (aux_sym_9505 (w.core P).W' B) +
          δ * aux_sym_2804 (aux_sym_9505 (w.core P).W' B)) :
    aux_sym_6129 (ξ.Y fun o => zmodDef_292 (B o) (Z o)) (aux_sym_9505 w.A.toAuxStruct53 B) ≤
      (ε + δ + A * Real.sqrt (Fintype.card σ) / sc.T) * Real.sqrt (Fintype.card σ * Real.log Q) +
        1000 * A * sc.e * sc.T * Fintype.card σ := by
  classical
  have hT : 100 ≤ sc.T := sc.aux_sym_5686
  have aux_sym_4786 : 0 < sc.T := by linarith
  have h_step_18664 : (0 : ℝ) < Q := by exact_mod_cast Nat.pos_of_ne_zero (NeZero.ne Q)
  have h_step_8187 : (1 : ℝ) ≤ Q := by exact_mod_cast Nat.one_le_iff_ne_zero.mpr (NeZero.ne Q)
  have h_step_46413 : 0 ≤ Real.log Q := Real.log_nonneg h_step_8187
  have aux_sym_6804 : (0 : ℝ) ≤ Fintype.card σ := Nat.cast_nonneg _
  have h_step_39874 : Real.sqrt sc.T * Real.sqrt sc.T = sc.T := Real.mul_self_sqrt aux_sym_4786.le
  have h_step_37202 : (10 : ℝ) ≤ Real.sqrt sc.T := by
    have h := Real.sqrt_le_sqrt hT
    rwa [show (100 : ℝ) = 10 ^ 2 by norm_num, Real.sqrt_sq (by norm_num)] at h
  have hrp : sc.T ^ (1 / 1000 : ℝ) ≤ Real.sqrt sc.T := by
    rw [Real.sqrt_eq_rpow]
    exact Real.rpow_le_rpow_of_exponent_le (by linarith) (by norm_num)
  have h_step_53037 : Real.sqrt sc.T ≤ sc.T / 10 := by nlinarith
  have hN : (Fintype.card σ : ℝ) ≤ Real.sqrt sc.T := hσ.trans hrp
  have hL : Real.log Q ≤ Real.sqrt sc.T := h_step_6634.trans hrp
  have h_step_53770 : AuxNs2909 B := ((aux_sym_3104 (E := B) (E' := Z)).1 h_step_10233).1
  have h_step_12468 : Loc B := h_step_53770.1
  have hH : H B = Fintype.card σ * Real.log Q := by
    rw [log_card_eq_lem_8 h_step_53770, Fintype.card_fun, ZMod.card, Nat.cast_pow, Real.log_pow]
  have hHT : H B ≤ sc.T := by
    rw [hH, ← h_step_39874]
    exact mul_le_mul hN hL h_step_46413 (Real.sqrt_nonneg _)
  have aux_sym_1930 : 0 ≤ aux_sym_2804 (aux_sym_9505 w.A.toAuxStruct53 B) := aux_sym_6881 _
  have h_step_27243 : aux_sym_2804 (aux_sym_9505 w.A.toAuxStruct53 B) = Real.sqrt (Fintype.card σ * Real.log Q) := by
    have h2 : aux_sym_2804 (aux_sym_9505 w.A.toAuxStruct53 B) ^ 2 = H B := aux_eq_lem_12804 h_step_12468
    rw [← hH, ← h2, Real.sqrt_sq aux_sym_1930]
  have aux_sym_903 : 10 * (aux_decl_792 sc).Y ^ (aux_decl_792 sc).n ≤ (aux_decl_792 sc).τ * Q := by
    show 10 * sc.Y ^ sc.n ≤ sc.τ / sc.T * Q
    rw [div_mul_eq_mul_div, le_div_iff₀ aux_sym_4786]
    rcases le_or_gt 0 (sc.Y ^ sc.n) with hY | hY
    · nlinarith [mul_nonneg hY (by nlinarith : (0 : ℝ) ≤ sc.T ^ 2 - sc.T)]
    · nlinarith [mul_neg_of_neg_of_pos hY aux_sym_4786, mul_pos sc.aux_sym_3445 h_step_18664]
  have hres : ∀ α, ∃ J' : w.AuxNs3805 (aux_decl_792 sc) Q s, J'.Y = (J α).Y := fun α =>
    AuxNs1686.AuxNs3805.aux_decl_337 w (J α) rfl rfl rfl rfl le_rfl le_rfl le_rfl
      (div_le_self sc.aux_sym_3445.le (by linarith)) aux_sym_903
  choose J' hJ' using hres
  obtain ⟨X, hX⟩ : ∃ X : σ → aux_sym_1797 → ZMod Q, X = fun α o => zmodDef_292 (B o) (Z o) α := ⟨_, rfl⟩
  have h_step_45997 : AuxNs2909 fun o α => X α o := by
    have h := AuxNs6849.AuxNs682.of_zmod_lem_179 h_step_10233 (fun z α => ((z α).val : ZMod Q))
    rw [hX]
    exact h
  have hq' : ∀ _α : σ, (Fintype.card σ : ℝ) * (10 * (aux_decl_792 sc).Y ^ (aux_decl_792 sc).n / Q) ≤ (aux_decl_792 sc).τ / 4 := by
    intro _
    show (Fintype.card σ : ℝ) * (10 * sc.Y ^ sc.n / Q) ≤ sc.τ / sc.T / 4
    have h1 : 10 * sc.Y ^ sc.n / Q ≤ sc.τ / sc.T ^ 2 := by
      rw [div_le_div_iff₀ h_step_18664 (by positivity)]
      linarith
    have h2 : (Fintype.card σ : ℝ) * (sc.τ / sc.T ^ 2) ≤ sc.τ / sc.T / 4 := by
      rw [show sc.τ / sc.T / 4 = (sc.T / 4) * (sc.τ / sc.T ^ 2) by field_simp]
      exact mul_le_mul_of_nonneg_right (by linarith) (by have := sc.aux_sym_3445; positivity)
    exact (mul_le_mul_of_nonneg_left h1 aux_sym_6804).trans h2
  have hN' : 10 * (Fintype.card σ : ℝ) ≤ (aux_decl_792 sc).T := by
    show 10 * (Fintype.card σ : ℝ) ≤ sc.T
    linarith
  have aux_sym_5513 : 0 ≤ (ε + δ) * aux_sym_2804 (aux_sym_9505 w.A.toAuxStruct53 B) := by positivity
  have key := aux_sym_10207.AuxNs204.card_le_of_zmod_nnreal_lem_7 w (sc := aux_decl_792 sc) (q := fun _ => Q) (s := fun _ => s) J' (B := X) h_step_45997 hq'
    hN' h_step_12468 hHT (ξ.Y fun o => zmodDef_292 (B o) (Z o)) hA aux_sym_5513 ?_
  swap
  · refine AuxNs26.AuxNs6603.mono sc.ω (h_step_45126 _ (by rw [hX] at h_step_45997; exact h_step_45997)) hε ?_
    intro P h_step_32314 h_step_29349 E h_step_50981 h_step_42209
    haveI : Fact (P : ℕ).Prime := ⟨P.2⟩
    have h7 : 7 ≤ (P : ℕ) := sc.ω.aux_sym_9979 P h_step_32314
    have hd : dist (w.A.auxDef_6224 P (ξ.Y fun o => zmodDef_292 (B o) (Z o))) ((w.core P).aux_decl_62 (yp P fun o α => E α o)) ≤ ε :=
      h_step_29349 (fun o α => E α o) h_step_50981 fun α => by rw [hX] at h_step_42209; exact h_step_42209 α
    have hyp := hP P h_step_32314 h7 (fun o α => E α o) h_step_50981
    have hrf : w.A.auxDef_6224 P (aux_sym_9505 w.A.toAuxStruct53 B) = aux_sym_9505 (w.A.res P) B := aux_eq_lem_6944 P h_step_12468
    have h_step_38524 : aux_sym_2804 (aux_sym_9505 (w.A.res P) B) = aux_sym_2804 (aux_sym_9505 w.A.toAuxStruct53 B) := by
      rw [← hrf, aux_sym_279.aux_eq_lem_7953]
    have h_step_48380 : aux_sym_2804 (aux_sym_9505 (w.core P).W' B) = aux_sym_2804 (aux_sym_9505 w.A.toAuxStruct53 B) := by
      have h1 : aux_sym_2804 (aux_sym_9505 (w.core P).W' B) ^ 2 = H B := aux_eq_lem_12804 h_step_12468
      have h2 : aux_sym_2804 (aux_sym_9505 w.A.toAuxStruct53 B) ^ 2 = H B := aux_eq_lem_12804 h_step_12468
      rw [← Real.sqrt_sq (aux_sym_6881 (aux_sym_9505 (w.core P).W' B)), ← Real.sqrt_sq aux_sym_1930, h1, h2]
    have h_step_13127 : (aux_sym_4518 Finset.univ fun α => w.aux_decl_194 P sc.n s (E α)) =
        (w.core P).aux_decl_62 (aux_decl_413 (w.sys P h7) sc.n (fun _ => s) fun ω β => E β ω) := by
      simp only [AuxNs1686.aux_decl_194, dif_pos h7, aux_decl_413, aux_sym_9833.eq_of_finset_lem_235]
    have hi1 : aux_sym_6129 ((w.core P).aux_decl_62 (yp P fun o α => E α o)) (aux_sym_9505 (w.A.res P) B) =
        aux_sym_6129 (yp P fun o α => E α o) (aux_sym_9505 (w.core P).W' B) := by
      rw [← (w.core P).aux_eq_lem_12468 h_step_12468, ((w.core P).aux_eq_lem_14581 _ _).1]
    have aux_sym_3241 : aux_sym_6129 (aux_sym_4518 Finset.univ fun α => w.aux_decl_194 P sc.n s (E α)) (aux_sym_9505 (w.A.res P) B) =
        aux_sym_6129 (aux_decl_413 (w.sys P h7) sc.n (fun _ => s) fun ω β => E β ω) (aux_sym_9505 (w.core P).W' B) := by
      rw [h_step_13127, ← (w.core P).aux_eq_lem_12468 h_step_12468, ((w.core P).aux_eq_lem_14581 _ _).1]
    have L := aux_sym_10020.dist_le_lem_5 (aux_sym_9505 (w.A.res P) B) (w.A.auxDef_6224 P (ξ.Y fun o => zmodDef_292 (B o) (Z o)))
      ((w.core P).aux_decl_62 (yp P fun o α => E α o))
    rw [aux_sym_10020.aux_sym_876 (aux_sym_9505 (w.A.res P) B), aux_sym_10020.aux_sym_876 (aux_sym_9505 (w.A.res P) B)] at L
    have L' := sub_le_iff_le_add'.mp L
    rw [h_step_38524] at L'
    have m := mul_le_mul_of_nonneg_left hd aux_sym_1930
    show aux_sym_6129 (w.A.auxDef_6224 P (ξ.Y fun o => zmodDef_292 (B o) (Z o))) (aux_sym_9505 (w.A.res P) B) ≤
      A * aux_sym_6129 (aux_sym_4518 Finset.univ fun α => w.aux_decl_194 P sc.n s (E α)) (aux_sym_9505 (w.A.res P) B) +
        (ε + δ) * aux_sym_2804 (aux_sym_9505 w.A.toAuxStruct53 B)
    rw [aux_sym_3241]
    rw [hi1] at L'
    rw [h_step_48380] at hyp
    nlinarith [L', hyp, m]
  have h_step_20499 : w.nnrealFinsetDef J' X = w.nnrealFinsetDef (q := fun _ => Q) (a := fun _ => s) J
      (fun α o => B o α + ((Z o α).val : ZMod Q)) := by
    simp only [AuxNs1686.nnrealFinsetDef, hJ', hX]
    rfl
  have h_step_14648 : Real.log Q ≤ sc.T / 2 := by linarith
  have hpp := AuxNs6849.zmod_sqrt_le_of_log_lem h_step_49821 h_step_14648 J ζ h_step_10233
  rw [h_step_20499] at key
  have hm := mul_le_mul_of_nonneg_left hpp hA
  have he : (aux_decl_792 sc).e = sc.e := rfl
  have h_step_23329 : (aux_decl_792 sc).T = sc.T := rfl
  rw [he, h_step_23329] at key
  rw [h_step_27243] at key hm
  have aux_sym_2075 : A * (Real.sqrt (Fintype.card σ) / sc.T * Real.sqrt (Fintype.card σ * Real.log Q)) =
      A * Real.sqrt (Fintype.card σ) / sc.T * Real.sqrt (Fintype.card σ * Real.log Q) := by ring
  nlinarith [key, hm, aux_sym_2075]

end aux_sym_10207.AuxNs200.MeasureZmodNs3
