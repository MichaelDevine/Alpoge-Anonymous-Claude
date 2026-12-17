module

public import Proofs.Measure.MeasureZmodFilter11
public import Proofs.Measure.MeasureMatrixDetEqZero5
public import Proofs.Measure.MeasureMatrixDet24
public import Proofs.General.AuxEqLemmas43
public import Proofs.Matrix.MatrixLogNnreal
public import Proofs.Measure.MeasureIntegralPolyEq3
public import Proofs.Measure.MeasureIntegrableIntegralLe35
public import Proofs.Measure.MeasurePolyDet3
public import Proofs.Matrix.MatrixDetFinsetEq7
public import Proofs.Measure.MeasureMatrixDet33
public import Proofs.Metric.DistNnrealEq8
public import Proofs.Measure.MeasureFilterDist32
public import Proofs.Measure.MeasureFilterDistEqZero4
public import Proofs.Measure.MeasureIntegralFilterMem
public import Proofs.Measure.MeasureIntegrableIntegralLe42
public import Proofs.Measure.MeasurableMeasureIntegrableLe61
public import Proofs.Measure.MeasurableMeasureIntegrableEq43
public import Proofs.Measure.MeasurableMeasureIntegrableEq50
public import Proofs.Measure.MeasureFilterEnnrealLe7

@[expose] public section

open MeasureTheory
open scoped NNReal BigOperators

noncomputable section

namespace aux_sym_10207.AuxNs6590

open aux_sym_9833 aux_sym_4249 aux_sym_4249.aux_sym_1256 aux_sym_10020 aux_sym_10207.AuxNs207

set_option maxHeartbeats 800000 in
open Classical in
theorem dist_finset_eq_zero_of_matrix_lem_2 {A : aux_sym_279} {d : AuxNs273 A} (hA : d.aux_decl_646 2000) (ω : AuxNs26) {δ ε : ℝ}
    (aux_sym_6035 : 0 < δ) {k : ℕ} (aux_sym_9587 : Fin k → Matrix (Fin 2) (Fin 2) ℤ) (aux_sym_6395 : ∀ v, (aux_sym_9587 v).det = 1)
    (hap : Pairwise fun v w => aux_sym_9587 v 0 0 * aux_sym_9587 w 0 1 - aux_sym_9587 v 0 1 * aux_sym_9587 w 0 0 ≠ 0) {Hn : ℕ} (h_step_38948 : 1 ≤ Hn)
    (hH : ∀ v, aux_sym_109 (aux_sym_9587 v) ≤ Hn) {p : ℤ × ℤ} (hp : IsCoprime p.1 p.2)
    (hoff : ∀ v, aux_sym_9587 v 0 0 * p.1 + aux_sym_9587 v 0 1 * p.2 ≠ 0) (y : Fin k → A.M.F) {R : ℕ}
    (hint : ∀ v, aux_sym_10033.AuxNs2652 (y v) R) (hfin : ∀ v, A.AuxNs1526 (y v)) {B : ℝ} (hB : ∑ v, d.D (y v) ≤ B)
    (h_step_29987 : 16 * ((k : ℝ) * R) * (2 * ((k : ℝ) * R) * (B + 2000 * ((k : ℝ) * R) ^ 2 *
      Real.log (2 * Hn * ((k : ℝ) * R)))) / δ ^ 2 / (1 * ω.Λ) ≤ ε) :
    ω.AuxNs6603 ε fun P => ∀ nd : Fin k → OnePoint (aux_sym_7243 P), Function.Injective nd →
      (∀ v, aux_sym_4479 (aux_sym_9587 v) (aux_sym_10033.aux_sym_283 (nd v)) = 0) → ∀ s : OnePoint (aux_sym_7243 P), s ∉ Set.range nd →
      (aux_sym_10033.aux_sym_283 s).1 * (p.2 : aux_sym_7243 P) = (aux_sym_10033.aux_sym_283 s).2 * (p.1 : aux_sym_7243 P) → ∀ z : OnePoint (aux_sym_7243 P) → (A.res P).M.F,
        dist (A.auxDef_6224 P ((matrixDetDef_15 aux_sym_9587 aux_sym_6395 hap y R hint).aux_sym_228.aux_sym_347 ((p.1 : ℚ), (p.2 : ℚ))))
          (aux_sym_10283 (P : ℕ) (Finset.univ.image nd) z s) ≤ δ / 2 + ∑ v, dist (A.auxDef_6224 P (y v)) (z (nd v)) := by
  classical
  have h_step_48447 : ∀ (K : Type) [Field K], (p.1 : K) ≠ 0 ∨ (p.2 : K) ≠ 0 := by
    intro K _
    obtain ⟨u₀, u₁, huv⟩ := id hp
    by_contra hc
    push Not at hc
    have h1 : ((u₀ * p.1 + u₁ * p.2 : ℤ) : K) = 0 := by push_cast; rw [hc.1, hc.2]; ring
    rw [huv] at h1
    simp at h1
  set E := matrixDetDef_37 aux_sym_9587 aux_sym_6395 hap y R hint hfin Hn hH with hE
  have hEF : (matrixDetDef_15 aux_sym_9587 aux_sym_6395 hap y R hint).aux_sym_228.aux_sym_347 ((p.1 : ℚ), (p.2 : ℚ)) = E.aux_sym_347 (aux_sym_154 p) :=
    aux_eq_lem_7153 _ (aux_ne_zero_lem_1058 0 zero_ne_one hp) (of_matrix_det_lem_11 aux_sym_6395 hap hp hoff y R hint) (by simp only [aux_sym_154]; ring)
  have h_step_10213 : (E.aux_sym_5734 : ℝ) = k * R := eq_of_matrix_det_lem_13 aux_sym_9587 aux_sym_6395 hap y R hint
  have h_step_4522 : ∀ v, E.z v = y v := fun _ => rfl
  have h_step_34242 : E.aux_sym_9587 = aux_sym_9587 := rfl
  have h_step_15213 : E.H = Hn := rfl
  obtain ⟨aux_sym_3986, h_step_10247, h_step_21717, h_step_33927⟩ := hA.goodReduction E
  have h_step_47087 : (0 : ℝ) ≤ k * R := by positivity
  have h_step_46413 : 0 ≤ Real.log (2 * Hn * ((k : ℝ) * R)) := by
    rcases eq_or_lt_of_le h_step_47087 with h0 | h0
    · rw [← h0]; simp
    · apply Real.log_nonneg
      have h1 : (1 : ℝ) ≤ k * R := by
        have h2 : 0 < k * R := by exact_mod_cast (show (0 : ℝ) < ((k * R : ℕ) : ℝ) by push_cast; exact h0)
        exact_mod_cast h2
      have h2 : (1 : ℝ) ≤ Hn := by exact_mod_cast h_step_38948
      nlinarith
  set X : ℝ := 2 * ((k : ℝ) * R) * (B + 2000 * ((k : ℝ) * R) ^ 2 * Real.log (2 * Hn * ((k : ℝ) * R))) with hX
  let f : Nat.Primes → ℝ := fun P => 16 * E.aux_sym_5734 * aux_sym_3986 P / δ ^ 2
  have aux_sym_706 : ∀ P, 0 ≤ f P := fun P => by have := h_step_10247 P; positivity
  have h_step_36914 : ∑ P ∈ ω.S, f P * Real.log P ≤ 16 * ((k : ℝ) * R) * X / δ ^ 2 := by
    have hS := h_step_21717 ω.S
    have hXE : 2 * (E.aux_sym_5734 : ℝ) * (∑ v, d.D (E.z v) + 2000 * (E.aux_sym_5734 : ℝ) ^ 2 * Real.log (2 * E.H * E.aux_sym_5734)) ≤ X := by
      rw [h_step_10213, hX]
      simp only [h_step_4522, h_step_15213]
      have : (2 * (Hn : ℝ) * (k * R)) = 2 * Hn * ((k : ℝ) * R) := rfl
      gcongr
    calc ∑ P ∈ ω.S, f P * Real.log P = 16 * E.aux_sym_5734 / δ ^ 2 * ∑ P ∈ ω.S, aux_sym_3986 P * Real.log P := by
          rw [Finset.mul_sum]
          refine Finset.sum_congr rfl fun P _ => ?_
          simp only [f]
          ring
      _ ≤ 16 * E.aux_sym_5734 / δ ^ 2 * X := mul_le_mul_of_nonneg_left (hS.trans hXE) (by positivity)
      _ = 16 * ((k : ℝ) * R) * X / δ ^ 2 := by rw [h_step_10213]; ring
  refine AuxNs26.AuxNs6603.mono ω (AuxNs26.lt_of_log_sum_lem ω f aux_sym_706 (K := 1) one_pos h_step_36914) h_step_29987 ?_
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
    push Not at hc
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
  have h_step_4405 : Pairwise fun v w => ¬ ((P : ℕ) : ℤ) ∣ aux_sym_9587 v 0 0 * aux_sym_9587 w 0 1 - aux_sym_9587 v 0 1 * aux_sym_9587 w 0 0 := by
    intro v w hvw hdvd
    apply hvw
    apply hinj
    have hm : ((aux_sym_9587 v 0 0 * aux_sym_9587 w 0 1 - aux_sym_9587 v 0 1 * aux_sym_9587 w 0 0 : ℤ) : aux_sym_7243 P) = 0 :=
      (CharP.intCast_eq_zero_iff (aux_sym_7243 P) P _).2 hdvd
    push_cast at hm
    apply aux_eq_lem_15342 (aux_sym_10077 v) (hnd v)
    have hw := hnd w
    simp only [aux_sym_4479] at hw
    rcases aux_sym_10077 w with ha | hb
    · apply mul_left_cancel₀ ha
      linear_combination ((aux_sym_9587 v 0 0 : ℤ) : aux_sym_7243 P) * hw - (aux_sym_10033.aux_sym_283 (nd w)).2 * hm
    · apply mul_left_cancel₀ hb
      linear_combination (aux_sym_10033.aux_sym_283 (nd w)).1 * hm + ((aux_sym_9587 v 0 1 : ℤ) : aux_sym_7243 P) * hw
  obtain ⟨E', h_step_42058⟩ := E.aux_exists_lem_289 P (by rw [h_step_34242]; exact h_step_4405)
  have h_step_30187 : E'.aux_sym_10349 ((p.1 : aux_sym_7243 P), (p.2 : aux_sym_7243 P)) := by
    refine ⟨?_, fun v => ?_⟩
    · intro h0
      simp only [Prod.ext_iff, Prod.fst_zero, Prod.snd_zero] at h0
      rcases h_step_48447 (aux_sym_7243 P) with h | h
      · exact h h0.1
      · exact h h0.2
    · have := h_step_34563 v
      simpa [aux_sym_10033.AuxStruct29.aux_sym_378, h_step_42058.1 v, h_step_34242, aux_sym_9362, aux_sym_4479] using this
  have h_step_4924 : dist (A.auxDef_6224 P (E.aux_sym_347 (aux_sym_154 p))) (E'.aux_sym_347 ((p.1 : aux_sym_7243 P), (p.2 : aux_sym_7243 P))) < δ / 2 := by
    have h := (h_step_33927 P E' h_step_42058).2 p h_step_30187
    have h0 := dist_nonneg (x := A.auxDef_6224 P (E.aux_sym_347 (aux_sym_154 p))) (y := E'.aux_sym_347 ((p.1 : aux_sym_7243 P), (p.2 : aux_sym_7243 P)))
    nlinarith only [h, h0, h_step_12800, aux_sym_6035]
  let z' : OnePoint (aux_sym_7243 P) → (A.res P).M.F := fun u =>
    if h : ∃ v, nd v = u then A.auxDef_6224 P (y h.choose) else 0
  have hz' : ∀ v, z' (nd v) = A.auxDef_6224 P (y v) := by
    intro v
    have h : ∃ w, nd w = nd v := ⟨v, rfl⟩
    simp only [z', dif_pos h]
    rw [hinj h.choose_spec]
  have h_step_47210 : aux_sym_10283 (P : ℕ) (Finset.univ.image nd) z' s = E'.aux_sym_347 ((p.1 : aux_sym_7243 P), (p.2 : aux_sym_7243 P)) := by
    rw [aux_eq_lem_16461 (p := (P : ℕ)) (N := Finset.univ.image nd) (z := z') (s := s) E' nd
      (fun u => by simp) (fun v => ?_) (fun v => ?_)]
    · rw [hcs, aux_eq_lem_576 E' _ hc0, aux_eq_lem_8785 E' h_step_30187]
    · have := hnd v
      simpa [aux_sym_10033.AuxStruct29.aux_sym_378, h_step_42058.1 v, h_step_34242, aux_sym_9362, aux_sym_4479] using this
    · rw [h_step_42058.2.1 v, hz' v, h_step_4522 v]
  rw [hEF]
  calc dist (A.auxDef_6224 P (E.aux_sym_347 (aux_sym_154 p))) (aux_sym_10283 (P : ℕ) (Finset.univ.image nd) z s)
      ≤ dist (A.auxDef_6224 P (E.aux_sym_347 (aux_sym_154 p))) (aux_sym_10283 (P : ℕ) (Finset.univ.image nd) z' s) +
        dist (aux_sym_10283 (P : ℕ) (Finset.univ.image nd) z' s) (aux_sym_10283 (P : ℕ) (Finset.univ.image nd) z s) :=
        dist_triangle _ _ _
    _ ≤ δ / 2 + ∑ u ∈ Finset.univ.image nd, dist (z' u) (z u) := by
        gcongr
        · rw [h_step_47210]; exact h_step_4924.le
        · exact dist_sum_le_lem_6 (p := (P : ℕ)) (N := Finset.univ.image nd) (z := z') (z' := z) (s := s)
    _ = δ / 2 + ∑ v, dist (A.auxDef_6224 P (y v)) (z (nd v)) := by
        rw [Finset.sum_image (fun a _ b _ h => hinj h)]
        simp only [hz']

theorem aux_ne_lem_68 (ω : AuxNs26) {k : ℕ} {ν : Fin k → ℤ} (hν : Function.Injective ν) {pt : ℤ × ℤ}
    (aux_sym_2202 : auxDef_4804 ν pt) {H : ℝ} (h_step_6656 : 1 ≤ H) (h_step_6777 : (k : ℝ) ≤ H) (h_step_11153 : ∀ v, (|ν v| : ℝ) ≤ H)
    (hp1 : (|pt.1| : ℝ) ≤ H) (hp2 : (|pt.2| : ℝ) ≤ H) :
    ω.AuxNs6603 (4 * H ^ 3 / ω.Λ) fun P =>
      (∀ v v', v ≠ v' → ¬ ((P : ℕ) : ℤ) ∣ ν v - ν v') ∧ ∀ v, ¬ ((P : ℕ) : ℤ) ∣ pt.1 - ν v * pt.2 := by
  classical
  set N₁ : ℤ := ∏ v, (pt.1 - ν v * pt.2) with hN₁
  set N₂ : ℤ := ∏ v, ∏ v' ∈ Finset.univ.erase v, (ν v - ν v') with hN₂
  have h1 : ∀ v, pt.1 - ν v * pt.2 ≠ 0 := aux_sym_2202.2
  have h2 : ∀ v, ∀ v' ∈ Finset.univ.erase v, ν v - ν v' ≠ 0 := by
    intro v v' hv' h0
    exact (Finset.ne_of_mem_erase hv') (hν (sub_eq_zero.1 h0)).symm
  have h_step_46961 : N₁ ≠ 0 := Finset.prod_ne_zero_iff.2 fun v _ => h1 v
  have h_step_24163 : N₂ ≠ 0 := Finset.prod_ne_zero_iff.2 fun v _ => Finset.prod_ne_zero_iff.2 (h2 v)
  have aux_sym_6804 : N₁ * N₂ ≠ 0 := mul_ne_zero h_step_46961 h_step_24163
  have h_step_39531 : ∀ a : ℤ, a ≠ 0 → Real.log |(a : ℝ)| ≤ |(a : ℝ)| := by
    intro a ha
    have hpos : 0 < |(a : ℝ)| := abs_pos.2 (by exact_mod_cast ha)
    linarith [Real.log_le_sub_one_of_pos hpos]
  have h_step_28299 : Real.log |(N₁ : ℝ)| ≤ ∑ v, |((pt.1 - ν v * pt.2 : ℤ) : ℝ)| := by
    rw [hN₁, Int.cast_prod, Finset.abs_prod, Real.log_prod (fun v _ => by
      have : ((pt.1 - ν v * pt.2 : ℤ) : ℝ) ≠ 0 := by exact_mod_cast h1 v
      exact abs_ne_zero.2 this)]
    exact Finset.sum_le_sum fun v _ => h_step_39531 _ (h1 v)
  have h_step_11388 : Real.log |(N₂ : ℝ)| ≤ ∑ v, ∑ v' ∈ Finset.univ.erase v, |((ν v - ν v' : ℤ) : ℝ)| := by
    rw [hN₂, Int.cast_prod, Finset.abs_prod, Real.log_prod (fun v _ => by
      rw [Int.cast_prod, Finset.abs_prod]
      exact Finset.prod_ne_zero_iff.2 fun v' hv' => abs_ne_zero.2 (by exact_mod_cast h2 v v' hv'))]
    refine Finset.sum_le_sum fun v _ => ?_
    rw [Int.cast_prod, Finset.abs_prod, Real.log_prod (fun v' hv' => abs_ne_zero.2 (by exact_mod_cast h2 v v' hv'))]
    exact Finset.sum_le_sum fun v' hv' => h_step_39531 _ (h2 v v' hv')
  have hb1 : ∀ v, |((pt.1 - ν v * pt.2 : ℤ) : ℝ)| ≤ 2 * H ^ 2 := by
    intro v
    push_cast
    calc |(pt.1 : ℝ) - ν v * pt.2| ≤ |(pt.1 : ℝ)| + |(ν v : ℝ)| * |(pt.2 : ℝ)| := by
          rw [← abs_mul]; exact abs_sub _ _
      _ ≤ H + H * H := by gcongr; exact h_step_11153 v
      _ ≤ 2 * H ^ 2 := by nlinarith
  have hb2 : ∀ v v', |((ν v - ν v' : ℤ) : ℝ)| ≤ 2 * H := by
    intro v v'
    push_cast
    calc |(ν v : ℝ) - ν v'| ≤ |(ν v : ℝ)| + |(ν v' : ℝ)| := abs_sub _ _
      _ ≤ H + H := add_le_add (h_step_11153 v) (h_step_11153 v')
      _ = 2 * H := by ring
  have h_step_33088 : Real.log |((N₁ * N₂ : ℤ) : ℝ)| ≤ 4 * H ^ 3 := by
    push_cast
    rw [abs_mul, Real.log_mul (abs_ne_zero.2 (by exact_mod_cast h_step_46961)) (abs_ne_zero.2 (by exact_mod_cast h_step_24163))]
    have s1 : ∑ v, |((pt.1 - ν v * pt.2 : ℤ) : ℝ)| ≤ k * (2 * H ^ 2) := by
      calc _ ≤ ∑ _v : Fin k, 2 * H ^ 2 := Finset.sum_le_sum fun v _ => hb1 v
        _ = k * (2 * H ^ 2) := by simp
    have s2 : ∑ v, ∑ v' ∈ Finset.univ.erase v, |((ν v - ν v' : ℤ) : ℝ)| ≤ k * (k * (2 * H)) := by
      calc _ ≤ ∑ _v : Fin k, ∑ h_step_28480 : Fin k, 2 * H := by
            refine Finset.sum_le_sum fun v _ => ?_
            calc ∑ v' ∈ Finset.univ.erase v, |((ν v - ν v' : ℤ) : ℝ)|
                ≤ ∑ v' ∈ Finset.univ.erase v, 2 * H := Finset.sum_le_sum fun v' _ => hb2 v v'
              _ ≤ ∑ h_step_28480 : Fin k, 2 * H := Finset.sum_le_sum_of_subset_of_nonneg (Finset.erase_subset _ _)
                  (fun _ _ _ => by linarith)
        _ = k * (k * (2 * H)) := by simp
    have aux_sym_6142 : (0 : ℝ) ≤ k := Nat.cast_nonneg k
    have e1 : (k : ℝ) * (2 * H ^ 2) ≤ 2 * H ^ 3 := by nlinarith
    have e2 : (k : ℝ) * (k * (2 * H)) ≤ 2 * H ^ 3 := by
      have : (k : ℝ) * k ≤ H * H := mul_le_mul h_step_6777 h_step_6777 aux_sym_6142 (by linarith)
      nlinarith
    linarith
  have hM := MatrixLogNs2.aux_lem_7048 ω aux_sym_6804
  have h_step_24673 : 0 < ω.Λ := ω.fld_258
  refine AuxNs26.AuxNs6603.mono ω hM (div_le_div_of_nonneg_right h_step_33088 h_step_24673.le) ?_
  intro P _ hP
  refine ⟨fun v v' hvv' hd => hP ?_, fun v hd => hP ?_⟩
  · refine dvd_mul_of_dvd_right (hd.trans ?_) _
    exact (Finset.dvd_prod_of_mem _ (Finset.mem_erase.2 ⟨hvv'.symm, Finset.mem_univ _⟩)).trans
      (Finset.dvd_prod_of_mem (fun v => ∏ v' ∈ Finset.univ.erase v, (ν v - ν v')) (Finset.mem_univ v))
  · exact dvd_mul_of_dvd_left (hd.trans (Finset.dvd_prod_of_mem (fun v => pt.1 - ν v * pt.2) (Finset.mem_univ v))) _

theorem aux_le_lem_6610 {G T Λ Q B L : ℝ} (hT : 100 ≤ T) (h_step_41943 : T ≤ G) (hΛ : G ^ 100 ≤ Λ) (h_step_17208 : 0 ≤ Q)
    (hQ : Q ≤ 4 * G ^ 5) (hB : B ≤ G ^ 22) (hL : L ≤ 16 * G ^ 6) :
    16 * Q * (2 * Q * (B + 2000 * Q ^ 2 * L)) / (1 / (2 * T)) ^ 2 / (1 * Λ) ≤ 1 / (2 * T) := by
  have hG : 100 ≤ G := hT.trans h_step_41943
  have h_step_41509 : 0 < G := by linarith
  have aux_sym_4786 : 0 < T := by linarith
  have aux_sym_4939 : 1 ≤ G := by linarith
  have h_step_15045 : ∀ n : ℕ, 0 < G ^ n := fun n => pow_pos h_step_41509 n
  have h_step_24673 : 0 < Λ := lt_of_lt_of_le (h_step_15045 100) hΛ
  have h_step_21208 : Q ^ 2 ≤ 16 * G ^ 10 := by
    have := pow_le_pow_left₀ h_step_17208 hQ 2
    calc Q ^ 2 ≤ (4 * G ^ 5) ^ 2 := this
      _ = 16 * G ^ 10 := by ring
  have h_step_45969 : 0 ≤ Q ^ 2 := sq_nonneg Q
  have aux_sym_10106 : (512000 : ℝ) ≤ G ^ 6 := by
    have := pow_le_pow_left₀ (by norm_num : (0 : ℝ) ≤ 100) hG 6
    norm_num at this
    linarith
  have aux_sym_7472 : B + 2000 * Q ^ 2 * L ≤ 2 * G ^ 22 := by
    have h1 : 2000 * Q ^ 2 * L ≤ 2000 * (16 * G ^ 10) * (16 * G ^ 6) := by
      rcases le_or_gt L 0 with h_step_14704 | h_step_14704
      · have : 2000 * Q ^ 2 * L ≤ 0 := by
          have := mul_nonpos_of_nonneg_of_nonpos (mul_nonneg (by norm_num : (0 : ℝ) ≤ 2000) h_step_45969) h_step_14704
          linarith
        have : 0 ≤ 2000 * (16 * G ^ 10) * (16 * G ^ 6) := by positivity
        linarith
      · calc 2000 * Q ^ 2 * L ≤ 2000 * (16 * G ^ 10) * L := by gcongr
          _ ≤ 2000 * (16 * G ^ 10) * (16 * G ^ 6) := by gcongr
    have h2 : 2000 * (16 * G ^ 10) * (16 * G ^ 6) = 512000 * G ^ 16 := by ring
    have h3 : 512000 * G ^ 16 ≤ G ^ 6 * G ^ 16 := by
      have := h_step_15045 16
      nlinarith
    have h4 : G ^ 6 * G ^ 16 = G ^ 22 := by ring
    linarith
  have hN : 16 * Q * (2 * Q * (B + 2000 * Q ^ 2 * L)) ≤ 1024 * G ^ 32 := by
    have e : 16 * Q * (2 * Q * (B + 2000 * Q ^ 2 * L)) = 32 * Q ^ 2 * (B + 2000 * Q ^ 2 * L) := by ring
    rw [e]
    rcases le_or_gt (B + 2000 * Q ^ 2 * L) 0 with hs | hs
    · have : 32 * Q ^ 2 * (B + 2000 * Q ^ 2 * L) ≤ 0 :=
        mul_nonpos_of_nonneg_of_nonpos (by positivity) hs
      have : (0 : ℝ) ≤ 1024 * G ^ 32 := by positivity
      linarith
    · calc 32 * Q ^ 2 * (B + 2000 * Q ^ 2 * L) ≤ 32 * (16 * G ^ 10) * (2 * G ^ 22) := by gcongr
        _ = 1024 * G ^ 32 := by ring
  have e1 : 16 * Q * (2 * Q * (B + 2000 * Q ^ 2 * L)) / (1 / (2 * T)) ^ 2 / (1 * Λ) =
      16 * Q * (2 * Q * (B + 2000 * Q ^ 2 * L)) * (4 * T ^ 2) / Λ := by
    field_simp
    ring
  rw [e1, div_le_div_iff₀ h_step_24673 (by positivity)]
  have aux_sym_10464 : T ^ 2 ≤ G ^ 2 := pow_le_pow_left₀ aux_sym_4786.le h_step_41943 2
  have aux_sym_9572 : 2 * T ≤ 2 * G := by linarith
  have h_step_4553 : (8192 : ℝ) ≤ G ^ 65 := by
    have := pow_le_pow_left₀ (by norm_num : (0 : ℝ) ≤ 100) hG 65
    have h_step_40367 : (8192 : ℝ) ≤ 100 ^ 65 := by norm_num
    linarith
  calc 16 * Q * (2 * Q * (B + 2000 * Q ^ 2 * L)) * (4 * T ^ 2) * (2 * T)
      ≤ 1024 * G ^ 32 * (4 * G ^ 2) * (2 * G) := by
        have h4 : 0 ≤ 4 * T ^ 2 := by positivity
        have h5 : 0 ≤ 2 * T := by positivity
        calc 16 * Q * (2 * Q * (B + 2000 * Q ^ 2 * L)) * (4 * T ^ 2) * (2 * T)
            ≤ 1024 * G ^ 32 * (4 * T ^ 2) * (2 * T) := by
              apply mul_le_mul_of_nonneg_right _ h5
              exact mul_le_mul_of_nonneg_right hN h4
          _ ≤ 1024 * G ^ 32 * (4 * G ^ 2) * (2 * G) := by gcongr
    _ = 8192 * G ^ 35 := by ring
    _ ≤ G ^ 65 * G ^ 35 := by have := h_step_15045 35; nlinarith
    _ = G ^ 100 := by ring
    _ ≤ 1 * Λ := by linarith

theorem aux_le_lem_3337 {G T Λ H : ℝ} (hT : 100 ≤ T) (h_step_41943 : T ≤ G) (hΛ : G ^ 100 ≤ Λ) (h_step_8519 : 0 ≤ H)
    (hH : H ≤ T) : 4 * H ^ 3 / Λ ≤ 1 / (2 * T) := by
  have hG : 100 ≤ G := hT.trans h_step_41943
  have h_step_41509 : 0 < G := by linarith
  have aux_sym_4786 : 0 < T := by linarith
  have h_step_24673 : 0 < Λ := lt_of_lt_of_le (pow_pos h_step_41509 100) hΛ
  rw [div_le_div_iff₀ h_step_24673 (by positivity)]
  have h_step_2822 : H ^ 3 ≤ G ^ 3 := pow_le_pow_left₀ h_step_8519 (hH.trans h_step_41943) 3
  have h_step_44847 : (8 : ℝ) ≤ G ^ 96 := by
    have := pow_le_pow_left₀ (by norm_num : (0 : ℝ) ≤ 100) hG 96
    have h_step_40367 : (8 : ℝ) ≤ 100 ^ 96 := by norm_num
    linarith
  calc 4 * H ^ 3 * (2 * T) ≤ 4 * G ^ 3 * (2 * G) := by gcongr
    _ = 8 * G ^ 4 := by ring
    _ ≤ G ^ 96 * G ^ 4 := by have := pow_pos h_step_41509 4; nlinarith
    _ = G ^ 100 := by ring
    _ ≤ 1 * Λ := by linarith


end aux_sym_10207.AuxNs6590
