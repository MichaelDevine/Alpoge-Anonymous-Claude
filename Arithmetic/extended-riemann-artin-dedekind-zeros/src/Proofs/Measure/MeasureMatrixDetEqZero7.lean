module

public import Proofs.Measure.MeasureZmodExp8
public import Proofs.Measure.MeasureMatrixDetEqZero5
import Proofs.General.AuxEqLemmas43
import Proofs.Measure.MeasureIntegralPolyEq3
import Proofs.Measure.MeasurePolySubmoduleLe
import Proofs.Measure.MeasurePolyMatrixMono2
import Proofs.Measure.MeasureIntegrableIntegralLe35
import Proofs.Matrix.MatrixDetFinsetEq7
import Proofs.Measure.MeasureIntegralMatrix9
import Proofs.Measure.MeasureMatrixDet33
import Proofs.Metric.DistNnrealEq8
import Proofs.Measure.MeasurableMeasureIntegralIff3
import Proofs.Measure.MeasureFilterDist32
import Proofs.Measure.MeasureFilterDistEqZero4
import Proofs.Measure.MeasureIntegralFilterMem
import Proofs.Measure.MeasurableMeasureIntegrableEq50

@[expose] public section

open MeasureTheory
open scoped NNReal BigOperators

noncomputable section

namespace aux_sym_10207.MeasureMatrixNs38

open aux_sym_9833 aux_sym_4249 aux_sym_4249.aux_sym_1256 aux_sym_10020 aux_sym_10207.AuxNs207

variable {w : aux_sym_9833.AuxNs1686}

open Classical in
theorem dist_log_eq_zero_of_matrix_lem {A : aux_sym_279} {d : AuxNs273 A} (hA : d.aux_decl_646 2000) (ω : AuxNs26) {S δ : ℝ}
    (hS : 100 ≤ S) (hδ : 1 / S ≤ δ) (hδ₁ : δ ≤ 1)
    {k : ℕ} (aux_sym_9587 : Fin k → Matrix (Fin 2) (Fin 2) ℤ) (aux_sym_6395 : ∀ v, (aux_sym_9587 v).det = 1)
    (hap : Pairwise fun v v' => aux_sym_9587 v 0 0 * aux_sym_9587 v' 0 1 - aux_sym_9587 v 0 1 * aux_sym_9587 v' 0 0 ≠ 0) {Hn : ℕ}
    (hH : ∀ v, aux_sym_109 (aux_sym_9587 v) ≤ Hn) {p : ℤ × ℤ} (hp : IsCoprime p.1 p.2)
    (hoff : ∀ v, aux_sym_9587 v 0 0 * p.1 + aux_sym_9587 v 0 1 * p.2 ≠ 0)
    (h_step_38948 : 1 ≤ Hn) (aux_sym_5417 : Real.log Hn ≤ S) {aux_sym_10578 : Fin k → A.M.F} {R : ℕ}
    (hint : ∀ v, aux_sym_10033.AuxNs2652 (aux_sym_10578 v) R) (hfin : ∀ v, A.AuxNs1526 (aux_sym_10578 v)) (hρ : (k : ℝ) * R ≤ S)
    (hB : ∑ v, d.D (aux_sym_10578 v) ≤ S) (hΛ : S ^ 20 ≤ ω.Λ) :
    A.AuxNs1526 ((matrixDetDef_15 aux_sym_9587 aux_sym_6395 hap aux_sym_10578 R hint).aux_sym_347 (aux_sym_154 p)) ∧
      aux_sym_740 ((matrixDetDef_15 aux_sym_9587 aux_sym_6395 hap aux_sym_10578 R hint).aux_sym_347 (aux_sym_154 p)) ((k : ℝ) * R) ∧
      ((matrixDetDef_15 aux_sym_9587 aux_sym_6395 hap aux_sym_10578 R hint).aux_sym_347 (aux_sym_154 p)).aux_sym_181 = ∑ v, (aux_sym_10578 v).aux_sym_181 ∧
      d.D ((matrixDetDef_15 aux_sym_9587 aux_sym_6395 hap aux_sym_10578 R hint).aux_sym_347 (aux_sym_154 p)) ≤ ∑ v, d.D (aux_sym_10578 v) + ((k : ℝ) * R) ^ 2 * ht p +
        2000 * ((k : ℝ) * R) ^ 2 * Real.log (2 * Hn * k * R) ∧
      ω.AuxNs6603 δ fun P => ∀ nd : Fin k → OnePoint (aux_sym_7243 P), Function.Injective nd →
        (∀ v, aux_sym_4479 (aux_sym_9587 v) (aux_sym_10033.aux_sym_283 (nd v)) = 0) → ∀ s : OnePoint (aux_sym_7243 P), s ∉ Set.range nd →
        (aux_sym_10033.aux_sym_283 s).1 * (p.2 : aux_sym_7243 P) = (aux_sym_10033.aux_sym_283 s).2 * (p.1 : aux_sym_7243 P) → ∀ z : OnePoint (aux_sym_7243 P) → (A.res P).M.F,
          dist (A.auxDef_6224 P ((matrixDetDef_15 aux_sym_9587 aux_sym_6395 hap aux_sym_10578 R hint).aux_sym_347 (aux_sym_154 p)).aux_sym_2728)
              (aux_sym_10283 (P : ℕ) (Finset.univ.image nd) z s) ≤
            ∑ v, dist (A.auxDef_6224 P (aux_sym_10578 v)) (z (nd v)) + δ + |∑ v, (z (nd v)).aux_sym_181| := by
  classical
  obtain ⟨u₀, u₁, huv⟩ := id hp
  have h_step_48447 : ∀ (K : Type) [Field K], (p.1 : K) ≠ 0 ∨ (p.2 : K) ≠ 0 := by
    intro K _
    by_contra hc
    push_neg at hc
    have h1 : ((u₀ * p.1 + u₁ * p.2 : ℤ) : K) = 0 := by push_cast; rw [hc.1, hc.2]; ring
    rw [huv] at h1
    simp at h1
  set E : aux_sym_279.AuxNs3693 A k := matrixDetDef_37 aux_sym_9587 aux_sym_6395 hap aux_sym_10578 R hint hfin Hn hH with hE
  have hFE : (matrixDetDef_15 aux_sym_9587 aux_sym_6395 hap aux_sym_10578 R hint).aux_sym_347 (aux_sym_154 p) = E.aux_sym_347 (aux_sym_154 p) := rfl
  rw [hFE]
  have h_step_35253 : E.aux_sym_10349 (aux_sym_154 p) := of_matrix_det_lem_11 aux_sym_6395 hap hp hoff aux_sym_10578 R hint
  set F := E.aux_sym_347 (aux_sym_154 p) with hF
  have h_step_10213 : (E.aux_sym_5734 : ℝ) = k * R := eq_of_matrix_det_lem_13 aux_sym_9587 aux_sym_6395 hap aux_sym_10578 R hint
  have h_step_31382 : (0 : ℝ) < Hn := by exact_mod_cast h_step_38948
  have h_step_6971 : (1 : ℝ) ≤ Hn := by exact_mod_cast h_step_38948
  have h_step_47087 : (0 : ℝ) ≤ E.aux_sym_5734 := Nat.cast_nonneg _
  have h_step_8833 : (E.aux_sym_5734 : ℝ) ≤ S := by rw [h_step_10213]; exact hρ
  have h_step_35767 : ∑ v, d.D (E.z v) ≤ S := hB
  refine ⟨aux_sym_279.aux_lem_29929 E.toAuxStruct29 hfin (aux_sym_154 p), ?_, AuxNs4796.sum_eq_lem_765 E h_step_35253, ?_, ?_⟩
  · have h := Lift.aux_lem_5951 (AuxNs4796.aux_lem_3719 E h_step_35253)
    rw [h_step_10213] at h
    exact h
  · refine (hA.fld_2069 E p hp h_step_35253).trans (le_of_eq ?_)
    have e2 : (E.H : ℝ) = Hn := rfl
    have aux_sym_7858 : (∑ v, d.D (E.z v)) = ∑ v, d.D (aux_sym_10578 v) := rfl
    rw [h_step_10213, e2, aux_sym_7858]
    ring_nf
  obtain ⟨aux_sym_3986, h_step_10247, h_step_21717, h_step_33927⟩ := hA.goodReduction E
  have hS0 : 0 < S := by linarith
  have aux_sym_6035 : 0 < δ := lt_of_lt_of_le (by positivity) hδ
  set X : ℝ := 2 * E.aux_sym_5734 * (∑ v, d.D (E.z v) + 2000 * E.aux_sym_5734 ^ 2 * Real.log (2 * E.H * E.aux_sym_5734)) with hX
  have h_step_20085 : X ≤ 2 * S * (S + 6000 * S ^ 3) := by
    have h_step_7720 : Real.log (2 * E.H * E.aux_sym_5734) ≤ 3 * S := by
      rcases eq_or_lt_of_le h_step_47087 with h0 | h0
      · rw [← h0]; simp; linarith
      · have h2 : Real.log (2 * E.H * E.aux_sym_5734) = Real.log 2 + Real.log E.H + Real.log E.aux_sym_5734 := by
          have h_step_8519 : (0 : ℝ) < E.H := h_step_31382
          rw [Real.log_mul (by positivity) h0.ne', Real.log_mul (by norm_num) h_step_8519.ne']
        have h3 : Real.log 2 < 1 := by have := Real.log_two_lt_d9; linarith
        have h4 : Real.log E.aux_sym_5734 ≤ E.aux_sym_5734 - 1 := Real.log_le_sub_one_of_pos h0
        have h5 : Real.log (E.H : ℝ) ≤ S := aux_sym_5417
        linarith
    have h_step_46413 : 0 ≤ Real.log (2 * E.H * E.aux_sym_5734) := by
      rcases eq_or_lt_of_le h_step_47087 with h0 | h0
      · rw [← h0]; simp
      · apply Real.log_nonneg
        have h1 : (1 : ℝ) ≤ E.aux_sym_5734 := by
          have : 0 < E.aux_sym_5734 := by exact_mod_cast h0
          exact_mod_cast this
        have h2 : (1 : ℝ) ≤ E.H := h_step_6971
        nlinarith
    have aux_sym_7472 : ∑ v, d.D (E.z v) + 2000 * E.aux_sym_5734 ^ 2 * Real.log (2 * E.H * E.aux_sym_5734) ≤ S + 6000 * S ^ 3 := by
      have h1 : (E.aux_sym_5734 : ℝ) ^ 2 ≤ S ^ 2 := pow_le_pow_left₀ h_step_47087 h_step_8833 2
      have h2 : (E.aux_sym_5734 : ℝ) ^ 2 * Real.log (2 * E.H * E.aux_sym_5734) ≤ S ^ 2 * (3 * S) :=
        mul_le_mul h1 h_step_7720 h_step_46413 (sq_nonneg _)
      have h3 : S ^ 2 * (3 * S) = 3 * S ^ 3 := by ring
      linarith only [h_step_35767, h2, h3]
    calc X = 2 * E.aux_sym_5734 * (∑ v, d.D (E.z v) + 2000 * E.aux_sym_5734 ^ 2 * Real.log (2 * E.H * E.aux_sym_5734)) := rfl
      _ ≤ 2 * E.aux_sym_5734 * (S + 6000 * S ^ 3) := mul_le_mul_of_nonneg_left aux_sym_7472 (by positivity)
      _ ≤ 2 * S * (S + 6000 * S ^ 3) := by gcongr
  let f : Nat.Primes → ℝ := fun P => 16 * E.aux_sym_5734 * aux_sym_3986 P / δ ^ 2
  have aux_sym_706 : ∀ P, 0 ≤ f P := fun P => by have := h_step_10247 P; positivity
  have h_step_36914 : ∑ P ∈ ω.S, f P * Real.log P ≤ 16 * E.aux_sym_5734 * X / δ ^ 2 := by
    calc ∑ P ∈ ω.S, f P * Real.log P = 16 * E.aux_sym_5734 / δ ^ 2 * ∑ P ∈ ω.S, aux_sym_3986 P * Real.log P := by
          rw [Finset.mul_sum]
          refine Finset.sum_congr rfl fun P _ => ?_
          simp only [f]
          ring
      _ ≤ 16 * E.aux_sym_5734 / δ ^ 2 * X := mul_le_mul_of_nonneg_left (h_step_21717 ω.S) (by positivity)
      _ = 16 * E.aux_sym_5734 * X / δ ^ 2 := by ring
  refine AuxNs26.AuxNs6603.mono ω (AuxNs26.lt_of_log_sum_lem ω f aux_sym_706 (K := 1) one_pos h_step_36914)
    (aux_le_lem_6154 hS hδ h_step_47087 h_step_8833 h_step_20085 hΛ) ?_
  intro P _ hfP nd hinj hnd s hs aux_sym_8119 z
  have h_step_12800 : 4 * (E.aux_sym_5734 : ℝ) * aux_sym_3986 P < (δ / 2) ^ 2 := by
    have h1 : 16 * (E.aux_sym_5734 : ℝ) * aux_sym_3986 P < δ ^ 2 := by
      have := hfP
      simp only [f] at this
      rwa [div_lt_one (by positivity)] at this
    have h2 : (δ / 2) ^ 2 = δ ^ 2 / 4 := by ring
    rw [h2]
    linarith only [h1]
  have aux_sym_10077 : ∀ v, ((aux_sym_9587 v 0 0 : ℤ) : aux_sym_7243 P) ≠ 0 ∨ ((aux_sym_9587 v 0 1 : ℤ) : aux_sym_7243 P) ≠ 0 := by
    intro v
    by_contra hc
    push_neg at hc
    have h1 := congrArg (fun x : ℤ => (x : aux_sym_7243 P)) ((Matrix.det_fin_two (aux_sym_9587 v)).symm.trans (aux_sym_6395 v))
    simp [hc.1, hc.2] at h1
  obtain ⟨c, hc0, hcs⟩ := aux_ne_zero_lem_933 (h_step_48447 (aux_sym_7243 P)) aux_sym_8119
  have h_step_34563 : ∀ v, aux_sym_4479 (aux_sym_9587 v) ((p.1 : aux_sym_7243 P), (p.2 : aux_sym_7243 P)) ≠ 0 := by
    intro v h0
    apply hs
    refine ⟨v, aux_eq_lem_15342 (aux_sym_10077 v) (hnd v) ?_⟩
    rw [hcs]
    simp only [aux_sym_4479, Prod.smul_mk, smul_eq_mul] at h0 ⊢
    linear_combination c * h0
  have h_step_4405 : Pairwise fun v v' => ¬ ((P : ℕ) : ℤ) ∣ aux_sym_9587 v 0 0 * aux_sym_9587 v' 0 1 - aux_sym_9587 v 0 1 * aux_sym_9587 v' 0 0 := by
    intro v v' hvw hdvd
    apply hvw
    apply hinj
    have hm : ((aux_sym_9587 v 0 0 * aux_sym_9587 v' 0 1 - aux_sym_9587 v 0 1 * aux_sym_9587 v' 0 0 : ℤ) : aux_sym_7243 P) = 0 :=
      (CharP.intCast_eq_zero_iff (aux_sym_7243 P) P _).2 hdvd
    push_cast at hm
    apply aux_eq_lem_15342 (aux_sym_10077 v) (hnd v)
    have hw := hnd v'
    simp only [aux_sym_4479] at hw
    rcases aux_sym_10077 v' with ha | hb
    · apply mul_left_cancel₀ ha
      linear_combination ((aux_sym_9587 v 0 0 : ℤ) : aux_sym_7243 P) * hw - (aux_sym_10033.aux_sym_283 (nd v')).2 * hm
    · apply mul_left_cancel₀ hb
      linear_combination (aux_sym_10033.aux_sym_283 (nd v')).1 * hm + ((aux_sym_9587 v 0 1 : ℤ) : aux_sym_7243 P) * hw
  obtain ⟨E', h_step_42058⟩ := E.aux_exists_lem_289 P h_step_4405
  have h_step_30187 : E'.aux_sym_10349 ((p.1 : aux_sym_7243 P), (p.2 : aux_sym_7243 P)) := by
    refine ⟨?_, fun v => ?_⟩
    · intro h0
      simp only [Prod.ext_iff, Prod.fst_zero, Prod.snd_zero] at h0
      rcases h_step_48447 (aux_sym_7243 P) with h | h
      · exact h h0.1
      · exact h h0.2
    · have hg' : ∀ v, E'.g v = aux_sym_9362 (aux_sym_7243 P) (aux_sym_9587 v) := h_step_42058.1
      have := h_step_34563 v
      simpa [aux_sym_10033.AuxStruct29.aux_sym_378, hg' v, aux_sym_9362, aux_sym_4479] using this
  have h_step_4924 : dist (A.auxDef_6224 P F) (E'.aux_sym_347 ((p.1 : aux_sym_7243 P), (p.2 : aux_sym_7243 P))) < δ / 2 := by
    have h := (h_step_33927 P E' h_step_42058).2 p h_step_30187
    have h0 := dist_nonneg (x := A.auxDef_6224 P F) (y := E'.aux_sym_347 ((p.1 : aux_sym_7243 P), (p.2 : aux_sym_7243 P)))
    nlinarith only [h, h0, h_step_12800, aux_sym_6035]
  let z' : OnePoint (aux_sym_7243 P) → (A.res P).M.F := fun u =>
    if h : ∃ v, nd v = u then A.auxDef_6224 P (aux_sym_10578 h.choose) else 0
  have hz' : ∀ v, z' (nd v) = A.auxDef_6224 P (aux_sym_10578 v) := by
    intro v
    have h : ∃ v', nd v' = nd v := ⟨v, rfl⟩
    simp only [z', dif_pos h]
    rw [hinj h.choose_spec]
  have h_step_47210 : aux_sym_10283 (P : ℕ) (Finset.univ.image nd) z' s = E'.aux_sym_347 ((p.1 : aux_sym_7243 P), (p.2 : aux_sym_7243 P)) := by
    have hg' : ∀ v, E'.g v = aux_sym_9362 (aux_sym_7243 P) (aux_sym_9587 v) := h_step_42058.1
    rw [aux_eq_lem_16461 (p := (P : ℕ)) (N := Finset.univ.image nd) (z := z') (s := s) E' nd
      (fun u => by simp) (fun v => ?_) (fun v => ?_)]
    · rw [hcs, aux_eq_lem_576 E' _ hc0, aux_eq_lem_8785 E' h_step_30187]
    · have := hnd v
      simpa [aux_sym_10033.AuxStruct29.aux_sym_378, hg' v, aux_sym_9362, aux_sym_4479] using this
    · rw [h_step_42058.2.1 v, hz' v]
      rfl
  have h_step_7890 : aux_sym_127 ((A.res P).M.Sub Unit) = 1 := AuxNs57.aux_sym_1852 (A.res P)
  have hGH : dist (A.auxDef_6224 P F) (aux_sym_10283 (P : ℕ) (Finset.univ.image nd) z s) ≤
      δ / 2 + ∑ v, dist (A.auxDef_6224 P (aux_sym_10578 v)) (z (nd v)) := by
    calc dist (A.auxDef_6224 P F) (aux_sym_10283 (P : ℕ) (Finset.univ.image nd) z s)
        ≤ dist (A.auxDef_6224 P F) (aux_sym_10283 (P : ℕ) (Finset.univ.image nd) z' s) +
          dist (aux_sym_10283 (P : ℕ) (Finset.univ.image nd) z' s) (aux_sym_10283 (P : ℕ) (Finset.univ.image nd) z s) :=
          dist_triangle _ _ _
      _ ≤ δ / 2 + ∑ u ∈ Finset.univ.image nd, dist (z' u) (z u) := by
          gcongr
          · rw [h_step_47210]; exact h_step_4924.le
          · exact dist_sum_le_lem_6 (p := (P : ℕ)) (N := Finset.univ.image nd) (z := z') (z' := z) (s := s)
      _ = δ / 2 + ∑ v, dist (A.auxDef_6224 P (aux_sym_10578 v)) (z (nd v)) := by
          rw [Finset.sum_image (fun a _ b _ h => hinj h)]
          simp only [hz']
  have h_step_19254 : (aux_sym_10283 (P : ℕ) (Finset.univ.image nd) z s).aux_sym_181 = ∑ v, (z (nd v)).aux_sym_181 := by
    rw [sum_eq_lem_879 (p := (P : ℕ)) (N := Finset.univ.image nd) (z := z) (s := s),
      Finset.sum_image (fun a _ b _ h => hinj h)]
  have h_step_46732 : dist (A.auxDef_6224 P F).aux_sym_2728 (aux_sym_10283 (P : ℕ) (Finset.univ.image nd) z s) ≤
      dist (A.auxDef_6224 P F) (aux_sym_10283 (P : ℕ) (Finset.univ.image nd) z s) +
        |(aux_sym_10283 (P : ℕ) (Finset.univ.image nd) z s).aux_sym_181| := by
    set G := A.auxDef_6224 P F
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
  calc dist (A.auxDef_6224 P F.aux_sym_2728) (aux_sym_10283 (P : ℕ) (Finset.univ.image nd) z s)
      = dist (A.auxDef_6224 P F).aux_sym_2728 (aux_sym_10283 (P : ℕ) (Finset.univ.image nd) z s) := by rw [Lift.aux_eq_lem_12875]
    _ ≤ dist (A.auxDef_6224 P F) (aux_sym_10283 (P : ℕ) (Finset.univ.image nd) z s) +
        |(aux_sym_10283 (P : ℕ) (Finset.univ.image nd) z s).aux_sym_181| := h_step_46732
    _ ≤ δ / 2 + ∑ v, dist (A.auxDef_6224 P (aux_sym_10578 v)) (z (nd v)) + |∑ v, (z (nd v)).aux_sym_181| := by
        rw [h_step_19254] at *
        linarith
    _ ≤ ∑ v, dist (A.auxDef_6224 P (aux_sym_10578 v)) (z (nd v)) + δ + |∑ v, (z (nd v)).aux_sym_181| := by linarith

theorem dist_le_lem_78 {x q : w.A.M.F} {A : ℕ} (hq : aux_sym_740 q (A : ℝ)) {e : ℝ}
    (h : dist x q ≤ e) : dist (aux_sym_10033.aux_decl_664 A x) q ≤ e + 1 := by
  have hm : aux_sym_127 (w.A.M.Sub Unit) = 1 := aux_eq_lem_4943 w.A
  have h1 : dist (x.aux_decl_133 (A : ℝ≥0)) (aux_sym_10033.aux_decl_664 A x) ≤ 1 := by
    have h1 := aux_sym_6440.dist_le_lem_299 (δ := 1) (θ := 0) one_pos (x.aux_decl_133 (A : ℝ≥0))
    rw [hm, Real.sqrt_one, mul_one] at h1
    exact h1
  have hq' : aux_sym_740 q ((A : ℝ≥0) : ℝ) := by simpa using hq
  have hc : q.aux_decl_133 (A : ℝ≥0) = q := aux_sym_740.aux_eq_lem_10710 hq'
  have h2 : dist (x.aux_decl_133 (A : ℝ≥0)) q ≤ dist x q := by
    calc dist (x.aux_decl_133 (A : ℝ≥0)) q = dist (x.aux_decl_133 (A : ℝ≥0)) (q.aux_decl_133 (A : ℝ≥0)) := by rw [hc]
      _ ≤ dist x q := by simpa using (aux_sym_6440.of_nnreal_lem_366 (A : ℝ≥0)).dist_le_mul x q
  calc dist (aux_sym_10033.aux_decl_664 A x) q ≤ dist (aux_sym_10033.aux_decl_664 A x) (x.aux_decl_133 (A : ℝ≥0)) + dist (x.aux_decl_133 (A : ℝ≥0)) q :=
        dist_triangle _ _ _
    _ ≤ e + 1 := by rw [dist_comm (aux_sym_10033.aux_decl_664 A x)]; linarith

end aux_sym_10207.MeasureMatrixNs38
