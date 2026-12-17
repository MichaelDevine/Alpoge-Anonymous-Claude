module
public import Proofs.Measure.MeasureGaloisNumberFieldDefs13
public import Proofs.General.LogLe59
public import Proofs.Prime.PrimeLogNnrealEq2
public import Proofs.General.AuxEqLemmas43
public import Proofs.Measure.MeasureMatrixDetNeZero2
public import Proofs.Ideal.IdealRingHomNnrealEq
public import Proofs.Measure.MeasureIntegralPolyEq3
public import Proofs.Measure.MeasureIntegrableIntegralLe35
public import Proofs.Measure.MeasureIntegralMatrix9
public import Proofs.Measure.MeasureFilterDistEqZero4
public import Proofs.Metric.DistNnrealEq8

namespace aux_sym_4249.aux_sym_6157
end aux_sym_4249.aux_sym_6157
open aux_sym_4249.aux_sym_6157

@[expose] public section

open MeasureTheory
open scoped NNReal BigOperators NumberField
noncomputable section
namespace aux_sym_9833.Field.AuxNs305.AuxNs3091
open aux_sym_4249 aux_sym_4249.aux_sym_1256 aux_sym_10020 aux_sym_9833.Field

variable {L : Type} [Field L] [NumberField L] [IsGalois ℚ L]

set_option maxHeartbeats 800000 in
open Classical in
theorem dist_log_eq_zero_of_number_field_lem (w : AuxNs1686 L) (ω : AuxNs26) {S δ : ℝ} (hS : 100 ≤ S) (hω : w.AuxStruct101 ω)
    (hc : w.aux_sym_9065 ≤ S) (hδ : 1 / S ≤ δ) (hδ₁ : δ ≤ 1) {k : ℕ}
    (aux_sym_9587 : Fin k → Matrix (Fin 2) (Fin 2) (𝓞 L)) (aux_sym_6395 : ∀ v, (aux_sym_9587 v).det = 1)
    (hap : Pairwise fun v v' => aux_sym_9587 v 0 0 * aux_sym_9587 v' 0 1 - aux_sym_9587 v 0 1 * aux_sym_9587 v' 0 0 ≠ 0) {Hn : ℕ}
    (hH : ∀ v i j, NumberField.house ((aux_sym_9587 v i j : 𝓞 L) : L) ≤ Hn) {p : ℤ × ℤ} (hp : IsCoprime p.1 p.2)
    (hoff : ∀ v, aux_sym_9587 v 0 0 * (p.1 : 𝓞 L) + aux_sym_9587 v 0 1 * (p.2 : 𝓞 L) ≠ 0)
    (h_step_38948 : 1 ≤ Hn) (aux_sym_5417 : Real.log Hn ≤ S) (h_step_43670 : ht p ≤ Real.log Hn) {y : Fin k → w.W.M.F} {R : ℝ}
    {B : Fin k → ℝ} (hy : ∀ v, w.IsRat (y v) R (B v)) (hρ : (k : ℝ) * (R + 3) ≤ S) (hB : ∑ v, B v ≤ S)
    (hΛ : S ^ 20 ≤ ω.Λ) :
    ∃ x, w.IsRat x (k * (R + 3) + 2 * k)
        (∑ v, B v + 4 * w.aux_sym_9065 * (k * (R + 3)) ^ 2 * Real.log (2 * Hn * (k * (R + 3)))) ∧
      ω.AuxNs6603 δ fun P => ∀ hP : P ∈ w.aux_sym_5458, ∀ nd : Fin k → OnePoint (aux_sym_7243 P), Function.Injective nd →
        (∀ v, w.ι P hP (aux_sym_9587 v 0 0) * (aux_sym_10033.aux_sym_283 (nd v)).1 + w.ι P hP (aux_sym_9587 v 0 1) * (aux_sym_10033.aux_sym_283 (nd v)).2 = 0) → ∀ s : OnePoint (aux_sym_7243 P), s ∉ Set.range nd →
        (aux_sym_10033.aux_sym_283 s).1 * (p.2 : aux_sym_7243 P) = (aux_sym_10033.aux_sym_283 s).2 * (p.1 : aux_sym_7243 P) → ∀ z : OnePoint (aux_sym_7243 P) → (w.A.res P).M.F,
          dist (w.aux_sym_27 P x) (aux_sym_10283 (P : ℕ) (Finset.univ.image nd) z s) ≤
            ∑ v, dist (w.aux_sym_27 P (y v)) (z (nd v)) + 2 * k + δ + |∑ v, (z (nd v)).aux_sym_181| := by
  classical
  have h_step_42243 : aux_sym_127 (w.W.M.Sub Unit) = 1 := AuxNs57.aux_sym_1852 w.W
  have h_step_35407 : (0 : ℝ) ≤ w.aux_sym_9065 := by linarith [w.fld_2853.hundred]
  have h_step_48447 : ∀ (K : Type) [Field K], (p.1 : K) ≠ 0 ∨ (p.2 : K) ≠ 0 := by
    intro K _
    obtain ⟨u₀, u₁, huv⟩ := id hp
    by_contra hc
    push_neg at hc
    have h1 : ((u₀ * p.1 + u₁ * p.2 : ℤ) : K) = 0 := by push_cast; rw [hc.1, hc.2]; ring
    rw [huv] at h1
    simp at h1
  set R' : ℕ := ⌈R⌉₊ + 2 with hR'
  have h_step_52766 : (k : ℝ) * R' ≤ k * (R + 3) := by
    rcases Nat.eq_zero_or_pos k with hk | hk
    · simp [hk]
    · have h_step_12408 : 0 ≤ R := (hy ⟨0, hk⟩).range.aux_le_lem_111 h_step_42243
      have h1 : (R' : ℝ) ≤ R + 3 := by
        have := Nat.ceil_lt_add_one h_step_12408
        rw [hR']; push_cast; linarith
      exact mul_le_mul_of_nonneg_left h1 (Nat.cast_nonneg k)
  have h_step_43166 : ∀ v, ∃ u : w.W.M.F, w.AuxNs1526 u ∧ auxDef_4865 u 1 (R' : ℝ) ∧ w.aux_decl_136 u ≤ B v ∧ dist u (y v) ≤ 2 ∧
      |u.aux_sym_181| ≤ 2 := by
    intro v
    obtain ⟨u, h1, h2, h3, h4, h5⟩ := Ext.IsRat.aux_decl_82 (hy v) (δ := 1) (R' := (R' : ℝ)) one_pos
      (by rw [hR']; push_cast; have := Nat.le_ceil R; linarith)
    exact ⟨u, h1, h2, h3, by linarith, by linarith⟩
  choose aux_sym_5312 h_step_44836 h_step_25219 h_step_37703 h_step_246 h_step_49294 using h_step_43166
  have h_step_36467 : ∀ {K : Type} [Field K] {M : aux_sym_3844.{0} K} (u : M.F), auxDef_4865 u 1 (R' : ℝ) → aux_sym_10033.AuxNs2652 u R' := by
    intro K _ M u hu
    obtain ⟨hs, hr⟩ := hu
    refine ⟨fun a => by simpa using hs a, hr.1, ?_⟩
    simpa using hr.2 ((R' : ℝ) + 1) (by linarith)
  have hint : ∀ v, aux_sym_10033.AuxNs2652 (aux_sym_5312 v) R' := fun v => h_step_36467 _ (h_step_25219 v)
  have h_step_46286 : ∀ v, (toF (𝔽 := L) (aux_sym_9587 v)).det = 1 := by
    intro v
    have h1 := (algebraMap (𝓞 L) L).map_det (aux_sym_9587 v)
    rw [RingHom.mapMatrix_apply, aux_sym_6395 v, map_one] at h1
    simpa [toF] using h1.symm
  obtain ⟨E, h_step_4522, h_step_34242, h_step_15213, h_step_6700, h_step_6029⟩ : ∃ E : w.AuxNs4061 k, (∀ v, E.z v = aux_sym_5312 v) ∧ E.aux_sym_9587 = aux_sym_9587 ∧
      E.H = Hn ∧ (∀ v, E.R v = R') ∧ ∀ v, E.g v = toF (𝔽 := L) (aux_sym_9587 v) :=
    ⟨{ g := fun v => toF (𝔽 := L) (aux_sym_9587 v)
       det := fun v => by rw [h_step_46286 v]; exact one_ne_zero
       aux_sym_6434 := fun v v' hvw h => hap hvw (by
         have h2 : (((aux_sym_9587 v 0 0 * aux_sym_9587 v' 0 1 - aux_sym_9587 v 0 1 * aux_sym_9587 v' 0 0 : 𝓞 L)) : L) = 0 := by
           simp only [toF, Matrix.map_apply] at h
           push_cast
           rw [h]; ring
         exact_mod_cast h2)
       z := aux_sym_5312
       R := fun _ => R'
       int := hint
       aux_sym_9587 := aux_sym_9587
       cast := fun _ => rfl
       one := aux_sym_6395
       fin := h_step_44836
       H := Hn
       one_le := h_step_38948
       bound := hH }, fun _ => rfl, rfl, rfl, fun _ => rfl, fun _ => rfl⟩
  set q : L × L := ((p.1 : L), (p.2 : L)) with hq
  have aux_sym_2439 : q ≠ 0 := by
    intro h0
    simp only [hq, Prod.ext_iff, Prod.fst_zero, Prod.snd_zero] at h0
    rcases h_step_48447 L with h | h
    · exact h h0.1
    · exact h h0.2
  have h_step_17753 : E.aux_sym_10349 q := by
    refine ⟨aux_sym_2439, fun v => ?_⟩
    intro h0
    apply hoff v
    have h2 : ((aux_sym_9587 v 0 0 * (p.1 : 𝓞 L) + aux_sym_9587 v 0 1 * (p.2 : 𝓞 L) : 𝓞 L) : L) = 0 := by
      push_cast
      simpa [aux_sym_10033.AuxStruct29.aux_sym_378, h_step_6029, toF, hq] using h0
    exact_mod_cast h2
  obtain ⟨h_step_30989, h_step_10328⟩ := (w.fld_2853.aux_sym_6848 E).2 p hp h_step_17753
  set F := E.aux_sym_347 q with hF
  have h_step_32818 : E.aux_sym_228.aux_sym_347 q = F := aux_eq_lem_8785 E.toAuxStruct29 h_step_17753
  have h_step_19478 : aux_sym_740 F E.aux_sym_5734 := by
    rw [← h_step_32818]; exact aux_lem_5951 (aux_sym_10033.AuxStruct29.aux_lem_3719 E.toAuxStruct29 aux_sym_2439)
  have h_step_10805 : F.aux_sym_181 = ∑ v, (aux_sym_5312 v).aux_sym_181 := by
    rw [← h_step_32818, aux_sym_10033.AuxStruct29.sum_eq_lem_765 E.toAuxStruct29 aux_sym_2439]; simp only [h_step_4522]
  have h_step_10213 : (E.aux_sym_5734 : ℝ) = k * R' := by simp [aux_sym_10033.AuxStruct29.aux_sym_5734, h_step_6700]
  have h_step_20247 : |F.aux_sym_181| ≤ 2 * k := by
    rw [h_step_10805]
    calc |∑ v, (aux_sym_5312 v).aux_sym_181| ≤ ∑ v, |(aux_sym_5312 v).aux_sym_181| := Finset.abs_sum_le_sum_abs _ _
      _ ≤ ∑ _v : Fin k, (2 : ℝ) := Finset.sum_le_sum fun v _ => h_step_49294 v
      _ = 2 * k := by simp [mul_comm]
  have h_step_35767 : ∑ v, w.aux_decl_136 (E.z v) ≤ ∑ v, B v := Finset.sum_le_sum fun v _ => by rw [h_step_4522 v]; exact h_step_37703 v
  have h_step_47087 : (0 : ℝ) ≤ E.aux_sym_5734 := Nat.cast_nonneg _
  have h_step_8833 : (E.aux_sym_5734 : ℝ) ≤ S := by rw [h_step_10213]; linarith
  have hw := Ext.IsRat.aux_sym_2728 h_step_30989 h_step_19478
  have h_step_6971 : (1 : ℝ) ≤ Hn := by exact_mod_cast h_step_38948
  have h_step_13691 : w.aux_decl_136 F ≤
      ∑ v, B v + 4 * w.aux_sym_9065 * (k * (R + 3)) ^ 2 * Real.log (2 * Hn * (k * (R + 3))) := by
    rw [h_step_15213] at h_step_10328
    rcases Nat.eq_zero_or_pos k with hk | hk
    · subst hk
      have h0 : (E.aux_sym_5734 : ℝ) = 0 := by rw [h_step_10213]; simp
      rw [h0] at h_step_10328
      simp only [Finset.univ_eq_empty, Finset.sum_empty, Nat.cast_zero, zero_mul, ne_eq,
        OfNat.ofNat_ne_zero, not_false_eq_true, zero_pow, mul_zero, add_zero, zero_add] at h_step_10328 ⊢
      linarith
    · have h_step_12408 : 0 ≤ R := (hy ⟨0, hk⟩).range.aux_le_lem_111 h_step_42243
      have aux_sym_6640 : (1 : ℝ) ≤ k := by exact_mod_cast hk
      have h_step_33815 : (3 : ℝ) ≤ k * (R + 3) := by nlinarith only [aux_sym_6640, h_step_12408]
      have h_step_12587 : (E.aux_sym_5734 : ℝ) ≤ k * (R + 3) := by rw [h_step_10213]; exact h_step_52766
      have h_step_40671 : 0 ≤ ht p := by unfold ht; exact Real.log_natCast_nonneg _
      have hT := log_le_lem_259 h_step_35407 h_step_47087 h_step_12587 h_step_33815 h_step_6971 h_step_40671 h_step_43670
      linarith only [h_step_10328, h_step_35767, hT]
  refine ⟨F.aux_sym_2728, Ext.IsRat.mono hw (by rw [h_step_10213]; linarith) h_step_13691, ?_⟩
  obtain ⟨aux_sym_3986, h_step_10247, h_step_21717, h_step_33927⟩ := w.fld_2853.goodReduction E
  have aux_sym_6035 : 0 < δ := lt_of_lt_of_le (by positivity) hδ
  set X : ℝ := 2 * E.aux_sym_5734 * (∑ v, w.aux_decl_136 (E.z v) + w.aux_sym_9065 * E.aux_sym_5734 ^ 2 * Real.log (2 * E.H * E.aux_sym_5734)) with hX
  set aux_sym_4684 : ℝ := (Fintype.card w.D : ℝ) with h_step_12493
  have h_step_10968 : 0 < aux_sym_4684 := by
    haveI := w.ω.index_nonempty
    rw [h_step_12493]; exact_mod_cast Fintype.card_pos
  have h_step_34695 : aux_sym_4684 ≤ S := le_trans w.fld_2853.aux_sym_2988 hc
  have h_step_20085 : aux_sym_4684 * X ≤ 2 * S ^ 2 * (S + 3 * S ^ 4) := by
    have hr1 : (E.aux_sym_5734 : ℝ) = 0 ∨ 1 ≤ (E.aux_sym_5734 : ℝ) := by
      rcases Nat.eq_zero_or_pos E.aux_sym_5734 with h | h
      · left; exact_mod_cast h
      · right; exact_mod_cast h
    have h_step_6656 : (1 : ℝ) ≤ E.H := by rw [h_step_15213]; exact h_step_6971
    have hlH : Real.log (E.H : ℝ) ≤ S := by rw [h_step_15213]; exact aux_sym_5417
    exact aux_le_lem_1310 hS hc h_step_10968.le h_step_34695 h_step_47087 hr1 h_step_8833 (h_step_35767.trans hB) h_step_6656 hlH
  let f : aux_sym_360 L → ℝ := fun r => 16 * E.aux_sym_5734 * aux_sym_3986 r / δ ^ 2
  let g : Nat.Primes → ℝ := fun P => if hP : P ∈ w.aux_sym_5458 then f (w.auxDef_7721 P hP) else 0
  have hg0 : ∀ P, 0 ≤ g P := fun P => by
    simp only [g]
    split_ifs
    · have := h_step_10247 (w.auxDef_7721 P ‹_›); positivity
    · exact le_rfl
  have h_step_2441 : ∑ P ∈ ω.S, g P * Real.log P ≤ 16 * E.aux_sym_5734 * (aux_sym_4684 * X) / δ ^ 2 := by
    let pa : ω.S → aux_sym_360 L := fun P => w.auxDef_7721 P.1 (hω (Finset.mem_coe.2 P.2))
    have hpa : Function.Injective pa := by
      intro a b hab
      have : (pa a).1.P = (pa b).1.P := by rw [hab]
      exact Subtype.ext this
    have key : ∀ P ∈ ω.S.attach, g P.1 * Real.log P.1 = aux_sym_4684 * (f (pa P) * w.logCardDef_9 (pa P)) := by
      intro P _
      have hP : P.1 ∈ w.aux_sym_5458 := hω (Finset.mem_coe.2 P.2)
      have hwt : w.logCardDef_9 (pa P) = Real.log (P.1 : ℕ) / aux_sym_4684 := rfl
      have h_step_12339 : g P.1 = f (pa P) := by simp only [g, dif_pos hP]; rfl
      rw [hwt, h_step_12339, mul_comm aux_sym_4684, mul_assoc, div_mul_cancel₀ _ h_step_10968.ne']
    calc ∑ P ∈ ω.S, g P * Real.log P = ∑ P ∈ ω.S.attach, g P.1 * Real.log P.1 :=
          (Finset.sum_attach ω.S (fun P => g P * Real.log P)).symm
      _ = ∑ P ∈ ω.S.attach, aux_sym_4684 * (f (pa P) * w.logCardDef_9 (pa P)) := Finset.sum_congr rfl key
      _ = aux_sym_4684 * ∑ r ∈ ω.S.attach.image pa, f r * w.logCardDef_9 r := by
          rw [← Finset.mul_sum, Finset.sum_image (fun a _ b _ h => hpa h)]
      _ = aux_sym_4684 * (16 * E.aux_sym_5734 / δ ^ 2 * ∑ r ∈ ω.S.attach.image pa, aux_sym_3986 r * w.logCardDef_9 r) := by
          congr 1
          rw [Finset.mul_sum]
          refine Finset.sum_congr rfl fun r _ => ?_
          simp only [f]
          ring
      _ ≤ aux_sym_4684 * (16 * E.aux_sym_5734 / δ ^ 2 * X) := by
          gcongr
          exact h_step_21717 _
      _ = 16 * E.aux_sym_5734 * (aux_sym_4684 * X) / δ ^ 2 := by ring
  refine AuxNs26.AuxNs6603.mono ω (AuxNs26.lt_of_log_sum_lem ω g hg0 (K := 1) one_pos h_step_2441)
    (aux_le_lem_5309 hS hδ h_step_47087 h_step_8833 h_step_20085 hΛ) ?_
  intro P _ h_step_12339 hP nd hinj hnd s hs aux_sym_8119 z
  set pr := w.auxDef_7721 P hP
  have hfP : 16 * (E.aux_sym_5734 : ℝ) * aux_sym_3986 pr / δ ^ 2 < 1 := by
    have := h_step_12339
    simp only [g, dif_pos hP] at this
    exact this
  have h_step_12800 : 4 * (E.aux_sym_5734 : ℝ) * aux_sym_3986 pr < (δ / 2) ^ 2 := by
    have h1 : 16 * (E.aux_sym_5734 : ℝ) * aux_sym_3986 pr < δ ^ 2 := by
      rwa [div_lt_one (by positivity)] at hfP
    have h2 : (δ / 2) ^ 2 = δ ^ 2 / 4 := by ring
    rw [h2]
    linarith only [h1]
  have h_step_23599 : ∀ u : w.W.M.F, w.aux_sym_27 P u = w.auxDef_6224 pr u := fun u => by
    unfold AuxNs1686.aux_sym_27; rw [dif_pos hP]; rfl
  have aux_sym_10077 : ∀ v, w.ι P hP (aux_sym_9587 v 0 0) ≠ 0 ∨ w.ι P hP (aux_sym_9587 v 0 1) ≠ 0 := by
    intro v
    by_contra hc
    push_neg at hc
    have h1 := congrArg (w.ι P hP) ((Matrix.det_fin_two (aux_sym_9587 v)).symm.trans (aux_sym_6395 v))
    simp [hc.1, hc.2] at h1
  obtain ⟨c, hc0, hcs⟩ := aux_ne_zero_lem_933 (h_step_48447 (aux_sym_7243 P)) aux_sym_8119
  have h_step_34563 : ∀ v, w.ι P hP (aux_sym_9587 v 0 0) * (p.1 : aux_sym_7243 P) + w.ι P hP (aux_sym_9587 v 0 1) * (p.2 : aux_sym_7243 P) ≠ 0 := by
    intro v h0
    apply hs
    refine ⟨v, aux_eq_lem_15342 (aux_sym_10077 v) (hnd v) ?_⟩
    rw [hcs]
    simp only [Prod.smul_mk, smul_eq_mul]
    linear_combination c * h0
  have h_step_4405 : Pairwise fun v v' => w.ι P hP (aux_sym_9587 v 0 0) * w.ι P hP (aux_sym_9587 v' 0 1) ≠
      w.ι P hP (aux_sym_9587 v 0 1) * w.ι P hP (aux_sym_9587 v' 0 0) := by
    intro v v' hvw hm
    apply hvw
    apply hinj
    apply aux_eq_lem_15342 (aux_sym_10077 v) (hnd v)
    have hw := hnd v'
    rcases aux_sym_10077 v' with ha | hb
    · apply mul_left_cancel₀ ha
      linear_combination w.ι P hP (aux_sym_9587 v 0 0) * hw - (aux_sym_10033.aux_sym_283 (nd v')).2 * hm
    · apply mul_left_cancel₀ hb
      linear_combination (aux_sym_10033.aux_sym_283 (nd v')).1 * hm + w.ι P hP (aux_sym_9587 v 0 1) * hw
  have h_step_51398 : ∀ v, ((aux_sym_9587 v).map (w.ι P hP)).det = 1 := by
    intro v
    have h1 := (w.ι P hP).map_det (aux_sym_9587 v)
    rw [RingHom.mapMatrix_apply, aux_sym_6395 v, map_one] at h1
    exact h1.symm
  let E' : aux_sym_10033.AuxStruct29 (w.A.res P).M k :=
    { g := fun v => (aux_sym_9587 v).map (w.ι P hP)
      det := fun v => by rw [h_step_51398 v]; exact one_ne_zero
      aux_sym_6434 := h_step_4405
      z := fun v => w.auxDef_6224 pr (aux_sym_5312 v)
      R := fun _ => R'
      int := fun v => h_step_36467 _ ((AuxStruct6.aux_lem_19495 w.toAuxStruct6 pr).2 (h_step_25219 v)) }
  have h_step_42058 : E.AuxNs3959 pr E' := by
    refine ⟨fun v => ?_, fun v => ?_, ?_⟩
    · show (aux_sym_9587 v).map (w.ι P hP) = (E.aux_sym_9587 v).map (w.ι P hP)
      rw [h_step_34242]
    · show w.auxDef_6224 pr (aux_sym_5312 v) = w.auxDef_6224 pr (E.z v)
      rw [h_step_4522 v]
    · funext v
      exact (h_step_6700 v).symm
  have h_step_30187 : E'.aux_sym_10349 ((p.1 : aux_sym_7243 P), (p.2 : aux_sym_7243 P)) := by
    refine ⟨?_, fun v => ?_⟩
    · intro h0
      simp only [Prod.ext_iff, Prod.fst_zero, Prod.snd_zero] at h0
      rcases h_step_48447 (aux_sym_7243 P) with h | h
      · exact h h0.1
      · exact h h0.2
    · exact h_step_34563 v
  have h_step_12246 : E'.aux_sym_10349 (pr.1.ι (p.1 : 𝓞 L), pr.1.ι (p.2 : 𝓞 L)) := by
    have e1 : pr.1.ι (p.1 : 𝓞 L) = (p.1 : aux_sym_7243 P) := map_intCast _ _
    have e2 : pr.1.ι (p.2 : 𝓞 L) = (p.2 : aux_sym_7243 P) := map_intCast _ _
    rw [e1, e2]; exact h_step_30187
  have h_step_4924 : dist (w.auxDef_6224 pr F) (E'.aux_sym_347 ((p.1 : aux_sym_7243 P), (p.2 : aux_sym_7243 P))) < δ / 2 := by
    have h := (h_step_33927 pr E' h_step_42058).2 ((p.1 : 𝓞 L), (p.2 : 𝓞 L)) h_step_12246
    have e1 : pr.1.ι (p.1 : 𝓞 L) = (p.1 : aux_sym_7243 P) := map_intCast _ _
    have e2 : pr.1.ι (p.2 : 𝓞 L) = (p.2 : aux_sym_7243 P) := map_intCast _ _
    have aux_sym_7858 : (((p.1 : 𝓞 L)) : L) = (p.1 : L) := by push_cast; rfl
    have aux_sym_755 : (((p.2 : 𝓞 L)) : L) = (p.2 : L) := by push_cast; rfl
    have h' : dist (w.auxDef_6224 pr F) (E'.aux_sym_347 ((p.1 : aux_sym_7243 P), (p.2 : aux_sym_7243 P))) ^ 2 ≤ 4 * E.aux_sym_5734 * aux_sym_3986 pr := by
      rw [hF, hq, ← e1, ← e2, ← aux_sym_7858, ← aux_sym_755]; exact h
    have h0 := dist_nonneg (x := w.auxDef_6224 pr F) (y := E'.aux_sym_347 ((p.1 : aux_sym_7243 P), (p.2 : aux_sym_7243 P)))
    nlinarith only [h', h0, h_step_12800, aux_sym_6035]
  let z' : OnePoint (aux_sym_7243 P) → (w.A.res P).M.F := fun u =>
    if h : ∃ v, nd v = u then w.auxDef_6224 pr (aux_sym_5312 h.choose) else 0
  have hz' : ∀ v, z' (nd v) = w.aux_sym_27 P (aux_sym_5312 v) := by
    intro v
    have h : ∃ v', nd v' = nd v := ⟨v, rfl⟩
    show (if h : ∃ v', nd v' = nd v then w.auxDef_6224 pr (aux_sym_5312 h.choose) else 0) = _
    rw [dif_pos h, hinj h.choose_spec, h_step_23599]
  have h_step_47210 : aux_sym_10283 (P : ℕ) (Finset.univ.image nd) z' s = E'.aux_sym_347 ((p.1 : aux_sym_7243 P), (p.2 : aux_sym_7243 P)) := by
    rw [aux_eq_lem_16461 (p := (P : ℕ)) (N := Finset.univ.image nd) (z := z') (s := s) E' nd
      (fun u => by simp) (fun v => ?_) (fun v => ?_)]
    · rw [hcs, aux_eq_lem_576 E' _ hc0, aux_eq_lem_8785 E' h_step_30187]
    · exact hnd v
    · exact ((hz' v).trans (h_step_23599 _)).symm
  have h_step_7890 : aux_sym_127 ((w.A.res P).M.Sub Unit) = 1 := AuxNs57.aux_sym_1852 (w.A.res P)
  have hGH : dist (w.aux_sym_27 P F) (aux_sym_10283 (P : ℕ) (Finset.univ.image nd) z s) ≤
      δ / 2 + ∑ v, (dist (w.aux_sym_27 P (y v)) (z (nd v)) + 2) := by
    calc dist (w.aux_sym_27 P F) (aux_sym_10283 (P : ℕ) (Finset.univ.image nd) z s)
        ≤ dist (w.aux_sym_27 P F) (aux_sym_10283 (P : ℕ) (Finset.univ.image nd) z' s) +
          dist (aux_sym_10283 (P : ℕ) (Finset.univ.image nd) z' s) (aux_sym_10283 (P : ℕ) (Finset.univ.image nd) z s) :=
          dist_triangle _ _ _
      _ ≤ δ / 2 + ∑ u ∈ Finset.univ.image nd, dist (z' u) (z u) := by
          gcongr
          · rw [h_step_47210, h_step_23599]; exact h_step_4924.le
          · exact dist_sum_le_lem_6 (p := (P : ℕ)) (N := Finset.univ.image nd) (z := z') (z' := z) (s := s)
      _ = δ / 2 + ∑ v, dist (w.aux_sym_27 P (aux_sym_5312 v)) (z (nd v)) := by
          rw [Finset.sum_image (fun a _ b _ h => hinj h)]
          exact congrArg (δ / 2 + ·) (Finset.sum_congr rfl fun v _ => by rw [hz' v])
      _ ≤ δ / 2 + ∑ v, (dist (w.aux_sym_27 P (y v)) (z (nd v)) + 2) := by
          refine add_le_add_right (Finset.sum_le_sum fun (v : Fin k) _ => ?_) (δ / 2)
          have h1 : dist (w.aux_sym_27 P (aux_sym_5312 v)) (w.aux_sym_27 P (y v)) ≤ 2 := by
            rw [h_step_23599, h_step_23599]; exact (AuxStruct6.aux_lem_20003 w.toAuxStruct6 pr _ _).trans (h_step_246 v)
          have h2 := dist_triangle (w.aux_sym_27 P (aux_sym_5312 v)) (w.aux_sym_27 P (y v)) (z (nd v))
          linarith
  have h_step_19254 : (aux_sym_10283 (P : ℕ) (Finset.univ.image nd) z s).aux_sym_181 = ∑ v, (z (nd v)).aux_sym_181 := by
    rw [sum_eq_lem_879 (p := (P : ℕ)) (N := Finset.univ.image nd) (z := z) (s := s),
      Finset.sum_image (fun a _ b _ h => hinj h)]
  have h_step_46732 : dist (w.aux_sym_27 P F).aux_sym_2728 (aux_sym_10283 (P : ℕ) (Finset.univ.image nd) z s) ≤
      dist (w.aux_sym_27 P F) (aux_sym_10283 (P : ℕ) (Finset.univ.image nd) z s) +
        |(aux_sym_10283 (P : ℕ) (Finset.univ.image nd) z s).aux_sym_181| := by
    set G := w.aux_sym_27 P F
    set H := aux_sym_10283 (P : ℕ) (Finset.univ.image nd) z s
    have h1 := aux_sym_6440.dist_eq_lem_100 h_step_7890 G.aux_sym_2728 H
    rw [aux_sym_6440.aux_eq_lem_9342 h_step_7890, aux_sym_6440.aux_eq_zero_lem_991 h_step_7890] at h1
    have h2 := aux_sym_6440.dist_le_lem_184 h_step_7890 G H
    have h3 := dist_nonneg (x := G.aux_sym_2728) (y := H.aux_sym_2728)
    have h4 := dist_nonneg (x := G.aux_sym_2728) (y := H)
    have h5 := dist_nonneg (x := G) (y := H)
    have aux_sym_10106 := abs_nonneg H.aux_sym_181
    have h7 := sq_abs H.aux_sym_181
    have hb2 : dist G.aux_sym_2728 H.aux_sym_2728 ^ 2 ≤ dist G H ^ 2 := by nlinarith only [h2, h3]
    have aux_sym_2090 : dist G.aux_sym_2728 H ^ 2 ≤ (dist G H + |H.aux_sym_181|) ^ 2 := by nlinarith only [h1, hb2, h7, h5, aux_sym_10106]
    nlinarith only [aux_sym_2090, h4, h5, aux_sym_10106]
  have h_step_30877 : w.aux_sym_27 P F.aux_sym_2728 = (w.aux_sym_27 P F).aux_sym_2728 := by
    rw [h_step_23599, h_step_23599]; exact aux_sym_5890.aux_eq_lem_12875 (Z := w.res pr) (y := F)
  calc dist (w.aux_sym_27 P F.aux_sym_2728) (aux_sym_10283 (P : ℕ) (Finset.univ.image nd) z s)
      = dist (w.aux_sym_27 P F).aux_sym_2728 (aux_sym_10283 (P : ℕ) (Finset.univ.image nd) z s) := by rw [h_step_30877]
    _ ≤ dist (w.aux_sym_27 P F) (aux_sym_10283 (P : ℕ) (Finset.univ.image nd) z s) +
        |(aux_sym_10283 (P : ℕ) (Finset.univ.image nd) z s).aux_sym_181| := h_step_46732
    _ ≤ δ / 2 + ∑ v, (dist (w.aux_sym_27 P (y v)) (z (nd v)) + 2) + |∑ v, (z (nd v)).aux_sym_181| := by
        rw [h_step_19254] at *
        linarith
    _ ≤ ∑ v, dist (w.aux_sym_27 P (y v)) (z (nd v)) + 2 * k + δ + |∑ v, (z (nd v)).aux_sym_181| := by
        rw [Finset.sum_add_distrib]
        simp only [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
        linarith

end aux_sym_9833.Field.AuxNs305.AuxNs3091
