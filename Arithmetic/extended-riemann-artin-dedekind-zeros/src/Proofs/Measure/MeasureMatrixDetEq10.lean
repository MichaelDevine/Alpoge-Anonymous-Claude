module

public import Proofs.Measure.MeasureZmodDist39
public import Proofs.Measure.MeasureDistNnrealLe10
public import Proofs.Measure.MeasureMatrixDet24
public import Proofs.Measure.MeasureIntegrableIntegralLe35
public import Proofs.Measure.MeasurePolySubmodule2
public import Proofs.Measure.MeasureFilterDistEqZero4
public import Proofs.Measure.MeasurableMeasureIntegrableDefs4
public import Proofs.Measure.MeasurableMeasureIntegrableEq50
public import Proofs.Measure.MeasureFilterEnnrealLe7
public import Proofs.Measure.MeasureFilterContinuousEq3
public import Proofs.Measure.MeasureFilterDist32
public import Proofs.Measure.MeasurableMeasureIntegralIff3
public import Proofs.Measure.MeasureIntegralEventually2
public import Proofs.Measure.MeasureMatrixDet14
public import Proofs.Measure.MeasureMatrixFilterDefs8

@[expose] public section

open MeasureTheory
open scoped NNReal BigOperators

noncomputable section

namespace aux_sym_10207.AuxNs1306.MeasureMatrixNs26

open aux_sym_9833 aux_sym_4249 aux_sym_4249.aux_sym_1256 aux_sym_10020
open AuxNs207

variable {w : aux_sym_9833.AuxNs1686}

theorem aux_eq_lem_15159 (g : auxDef_4947) (R : ℕ) (y : w.A.M.F) : g • aux_sym_10033.aux_decl_664 R y = aux_sym_10033.aux_decl_664 R (g • y) := by
  have e : ∀ u : w.A.M.F, g • u = w.A.aux_sym_192 g u := fun _ => rfl
  apply aux_sym_6440.ext
  funext a
  rw [e, e, AuxStruct53.aux_sym_4406]
  simp only [aux_sym_10033.aux_decl_664, aux_sym_6440.aux_eq_lem_12189, aux_sym_6440.aux_sym_7525]
  split_ifs
  · exact (w.A.act.hom g).aux_eq_lem_15408
  · rw [AuxStruct53.aux_sym_4406]
  · exact (w.A.act.hom g).aux_sym_7875

theorem aux_lem_24703 {Γ : Type} {Z : aux_sym_1797 → Γ} {y : w.A.M.F} (h : aux_sym_34 Z y) (R : ℕ) : aux_sym_34 Z (aux_sym_10033.aux_decl_664 R y) :=
  fun g hg => by rw [aux_eq_lem_15159, h g hg]

theorem of_nnreal_lem_70 {Γ : Type} {Z : aux_sym_1797 → Γ} {y : w.A.M.F} (h : aux_sym_34 Z y) (c : ℝ≥0) : aux_sym_34 Z (c • y) :=
  (aux_lem_5172 Z).1.smul c y h

theorem aux_eq_lem_4237 (x y : w.A.M.F) : (x ⊞₂ y).aux_sym_2728 = x.aux_sym_2728 ⊞₂ y.aux_sym_2728 := by
  have hm : aux_sym_127 (w.A.M.Sub Unit) = 1 := aux_eq_lem_4943 w.A
  simp only [aux_sym_6440.aux_sym_2728]
  rw [aux_sym_6440.aux_eq_lem_2289, neg_add, ← aux_sym_6440.aux_eq_lem_752, ← aux_sym_6440.aux_eq_lem_14433, aux_sym_7494, ← aux_sym_6440.aux_eq_lem_14433,
    aux_sym_7494]

theorem eq_of_finset_lem_275 {σ : Type} (s : Finset σ) (u : σ → w.A.M.F) : (aux_sym_4518 s u).aux_sym_2728 = aux_sym_4518 s fun i => (u i).aux_sym_2728 := by
  have hm : aux_sym_127 (w.A.M.Sub Unit) = 1 := aux_eq_lem_4943 w.A
  unfold aux_sym_4518
  induction s.toList with
  | nil => simpa using aux_sym_6440.aux_eq_zero_lem_1335
  | cons a l ih => simp only [List.map_cons, List.foldr_cons, aux_eq_lem_4237, ih]

theorem eq_zero_of_matrix_det_lem_13 {k : ℕ} {aux_sym_9587 : Fin k → Matrix (Fin 2) (Fin 2) ℤ} (aux_sym_6395 : ∀ v, (aux_sym_9587 v).det = 1)
    (hap : Pairwise fun v w => aux_sym_9587 v 0 0 * aux_sym_9587 w 0 1 - aux_sym_9587 v 0 1 * aux_sym_9587 w 0 0 ≠ 0) (R : ℕ)
    (h : ∀ v, aux_sym_10033.AuxNs2652 ((fun _ => (0 : w.A.M.F)) v) R) {p : ℚ × ℚ} (hp : p ≠ 0) :
    (matrixDetDef_15 aux_sym_9587 aux_sym_6395 hap (fun _ => (0 : w.A.M.F)) R h).aux_sym_228.aux_sym_347 p = 0 := by
  have hm : aux_sym_127 (w.A.M.Sub Unit) = 1 := aux_eq_lem_4943 w.A
  set aux_sym_1531 := matrixDetDef_15 aux_sym_9587 aux_sym_6395 hap (fun _ => (0 : w.A.M.F)) 0 (fun _ => aux_sym_10033.AuxNs2652.aux_sym_256) with hD0
  have h1 := aux_sym_10033.dist_sum_le_lem_20 (matrixDetDef_15 aux_sym_9587 aux_sym_6395 hap (fun _ => (0 : w.A.M.F)) R h) aux_sym_1531 rfl p hp
  have h_step_48525 : dist ((matrixDetDef_15 aux_sym_9587 aux_sym_6395 hap (fun _ => (0 : w.A.M.F)) R h).aux_sym_228.aux_sym_347 p) (aux_sym_1531.aux_sym_228.aux_sym_347 p) ≤ 0 := by
    refine h1.trans (le_of_eq ?_)
    simp [hD0, matrixDetDef_15]
  have h2 := aux_sym_10033.AuxStruct29.aux_lem_3719 aux_sym_1531 hp
  have h_step_10213 : aux_sym_1531.aux_sym_5734 = 0 := by simp [hD0, matrixDetDef_15, aux_sym_10033.AuxStruct29.aux_sym_5734]
  rw [h_step_10213] at h2
  have h2' := aux_sym_9833.aux_lem_5951 h2
  rw [Nat.cast_zero] at h2'
  have h3 := AuxNs6519.aux_le_lem_1753 hm le_rfl h2'
  have h4 : aux_sym_1531.aux_sym_228.aux_sym_347 p = 0 := by
    rw [← aux_iff_lem_479]
    exact le_antisymm (by exact_mod_cast h3) (dist_nonneg)
  have h5 := dist_le_zero.1 h_step_48525
  rw [h5, h4]

theorem of_nnreal_lem_69 {u : w.A.M.F} {t : ℝ≥0} (ht : 0 < t) {R : ℕ} (hu : aux_sym_740 u (R / t)) :
    aux_sym_740 (t • u) R := by
  have aux_sym_9449 : (0 : ℝ) < t := by exact_mod_cast ht
  obtain ⟨h1, h2⟩ := hu
  refine ⟨?_, fun a ha => ?_⟩
  · rw [aux_sym_6440.aux_sym_10291 (ne_of_gt ht)]
    convert h1 using 2
    field_simp
  · rw [aux_sym_6440.aux_sym_10291 (ne_of_gt ht)]
    apply h2
    exact (lt_div_iff₀ aux_sym_9449).2 (by rw [div_mul_cancel₀ _ aux_sym_9449.ne']; exact ha)

theorem dist_le_of_nnreal_lem_56 {a u : w.A.M.F} {t : ℝ≥0} (ht : 0 < t) {R : ℕ} {o : ℝ} (hu : aux_sym_740 u (R / t))
    (hd : dist u a ≤ o) : dist (t • a) (aux_sym_10033.aux_decl_664 R (t • a)) ≤ 2 * (t * o) + 1 := by
  have hm : aux_sym_127 (w.A.M.Sub Unit) = 1 := aux_eq_lem_4943 w.A
  have hc : (t • u).aux_decl_133 (R : ℝ≥0) = t • u := aux_sym_740.aux_eq_lem_10710 (by exact_mod_cast of_nnreal_lem_69 ht hu)
  have h1 : dist (t • a) (t • u) ≤ t * o := by
    rw [aux_sym_4249.aux_sym_10020.dist_eq_of_nnreal_lem, dist_comm]
    exact mul_le_mul_of_nonneg_left hd t.2
  have h2 : dist (t • u) ((t • a).aux_decl_133 (R : ℝ≥0)) ≤ t * o := by
    have h := (aux_sym_6440.of_nnreal_lem_366 (R : ℝ≥0)).dist_le_mul (t • u) (t • a)
    rw [hc] at h
    simp only [NNReal.coe_one, one_mul] at h
    exact h.trans (by rw [dist_comm]; exact h1)
  have h3 : dist ((t • a).aux_decl_133 (R : ℝ≥0)) (aux_sym_10033.aux_decl_664 R (t • a)) ≤ 1 := by
    have h := aux_sym_6440.dist_le_lem_299 (δ := 1) (θ := 0) one_pos ((t • a).aux_decl_133 (R : ℝ≥0))
    rw [hm, Real.sqrt_one, mul_one] at h
    exact h
  have := dist_triangle4 (t • a) (t • u) ((t • a).aux_decl_133 (R : ℝ≥0)) (aux_sym_10033.aux_decl_664 R (t • a))
  linarith

theorem card_of_finset_lem_14 {σ : Type} (s : Finset σ) {u : σ → w.A.M.F} {R : ℕ} (hu : ∀ α, aux_sym_10033.AuxNs2652 (u α) R) :
    aux_sym_10033.AuxNs2652 (aux_sym_4518 s u) (s.card * R) := by
  unfold aux_sym_4518
  rw [← Finset.length_toList]
  induction s.toList with
  | nil => simpa using aux_sym_10033.AuxNs2652.aux_sym_256
  | cons a l ih =>
    simp only [List.map_cons, List.foldr_cons, List.length_cons]
    have := (hu a).box ih
    convert this using 1
    ring


theorem dist_card_le_of_nnreal_lem_5 {σ : Type} (s : Finset σ) {a u : σ → w.A.M.F} {t : ℝ≥0} (ht : 0 < t) {R R' : ℕ}
    (h_step_10213 : s.card * R' ≤ R) {o : ℝ} (hu : ∀ α, aux_sym_740 (u α) (R' / t))
    (hd : ∀ α, dist (u α) (a α) ≤ o) :
    dist (aux_sym_10033.aux_decl_664 R (t • aux_sym_4518 s a)) (aux_sym_4518 s fun α => aux_sym_10033.aux_decl_664 R' (t • a α)) ≤
      s.card * (2 * (t * o) + 3) := by
  have hm : aux_sym_127 (w.A.M.Sub Unit) = 1 := aux_eq_lem_4943 w.A
  rcases s.eq_empty_or_nonempty with rfl | hs
  · have h0 : aux_sym_10033.aux_decl_664 R (0 : w.A.M.F) = 0 := (aux_sym_10033.AuxNs2652.aux_sym_256.mono (Nat.zero_le R)).aux_decl_664
    simp [aux_sym_8059, aux_sym_10020.eq_zero_of_nnreal_lem, h0]
  · set S := aux_sym_4518 s fun α => aux_sym_10033.aux_decl_664 R' (t • a α) with h_step_38171
    set X := t • aux_sym_4518 s a with hX
    have hS : aux_sym_10033.AuxNs2652 S R := (card_of_finset_lem_14 s fun α => aux_sym_10033.aux_lem_6400 R' _).mono h_step_10213
    have h_step_38964 : aux_sym_10033.aux_decl_664 R S = S := hS.aux_decl_664
    have e1 : dist (aux_sym_10033.aux_decl_664 R X) (X.aux_decl_133 (R : ℝ≥0)) ≤ 1 := by
      have h := aux_sym_6440.dist_le_lem_299 (δ := 1) (θ := 0) one_pos (X.aux_decl_133 (R : ℝ≥0))
      rw [hm, Real.sqrt_one, mul_one] at h
      rw [dist_comm]
      exact h
    have e2 : dist (X.aux_decl_133 (R : ℝ≥0)) (S.aux_decl_133 (R : ℝ≥0)) ≤ dist X S := by
      have h := (aux_sym_6440.of_nnreal_lem_366 (R : ℝ≥0)).dist_le_mul X S
      simpa only [NNReal.coe_one, one_mul] using h
    have aux_sym_7858 : dist (S.aux_decl_133 (R : ℝ≥0)) S ≤ 1 := by
      have h := aux_sym_6440.dist_le_lem_299 (δ := 1) (θ := 0) one_pos (S.aux_decl_133 (R : ℝ≥0))
      rw [hm, Real.sqrt_one, mul_one] at h
      have h' : (S.aux_decl_133 (R : ℝ≥0)).aux_decl_82 1 0 one_pos = S := h_step_38964
      rw [h'] at h
      exact h
    have aux_sym_755 : dist X S ≤ ∑ α ∈ s, dist (t • a α) (aux_sym_10033.aux_decl_664 R' (t • a α)) := by
      rw [hX, aux_sym_670]
      exact dist_sum_le_of_finset_lem_2 s _ _
    have aux_sym_6595 : ∑ α ∈ s, dist (t • a α) (aux_sym_10033.aux_decl_664 R' (t • a α)) ≤ s.card * (2 * (t * o) + 1) := by
      calc _ ≤ ∑ _α ∈ s, (2 * ((t : ℝ) * o) + 1) :=
            Finset.sum_le_sum fun α _ => dist_le_of_nnreal_lem_56 ht (hu α) (hd α)
        _ = s.card * (2 * (t * o) + 1) := by rw [Finset.sum_const, nsmul_eq_mul]
    have hc : (1 : ℝ) ≤ s.card := by exact_mod_cast hs.card_pos
    have := dist_triangle4 (aux_sym_10033.aux_decl_664 R X) (X.aux_decl_133 (R : ℝ≥0)) (S.aux_decl_133 (R : ℝ≥0)) S
    nlinarith

theorem of_list_lem_12 {σ : Type} (l : List σ) {u : σ → w.A.M.F} {R : ℕ} (hu : ∀ α, aux_sym_10033.AuxNs2652 (u α) R) :
    aux_sym_10033.AuxNs2652 ((l.map u).foldr (· ⊞₂ ·) 0) (l.length * R) := by
  induction l with
  | nil => simpa using aux_sym_10033.AuxNs2652.aux_sym_256
  | cons a l ih =>
    simp only [List.map_cons, List.foldr_cons, List.length_cons]
    have := (hu a).box ih
    convert this using 1
    ring

theorem of_list_lem_55 {σ Γ : Type} (Z : aux_sym_1797 → Γ) (l : List σ) {u : σ → w.A.M.F} (hu : ∀ α ∈ l, aux_sym_34 Z (u α)) :
    aux_sym_34 Z ((l.map u).foldr (· ⊞₂ ·) 0) := by
  induction l with
  | nil => exact (aux_lem_5172 Z).1.zero
  | cons a l ih =>
    simp only [List.map_cons, List.foldr_cons]
    exact (aux_lem_5172 Z).1.box _ (hu a List.mem_cons_self) _ (ih fun α hα => hu α (List.mem_cons_of_mem a hα))

theorem dist_le_of_list_lem_2 {k : ℕ} {ν : Fin k → ℤ} (hν : Function.Injective ν) {pt : ℤ × ℤ} (aux_sym_2202 : auxDef_4804 ν pt)
    {σ : Type} [Fintype σ] [DecidableEq σ] {Γ' : σ → Type} [∀ α, Fintype (Γ' α)] {X : aux_sym_1797 → ∀ α, Γ' α}
    (hX : AuxNs2909 X) {aux_sym_5829 : Fin k → σ → w.A.M.F} {R' : ℕ} (aux_sym_9320 : ∀ v α, aux_sym_10033.AuxNs2652 (aux_sym_5829 v α) R')
    (hfix : ∀ v α, aux_sym_34 (fun o => X o α) (aux_sym_5829 v α)) (l : List σ) (hl : l.Nodup) (aux_sym_3505 : ℕ)
    (hR : ∀ v, aux_sym_10033.AuxNs2652 ((l.map (aux_sym_5829 v)).foldr (· ⊞₂ ·) 0) aux_sym_3505) :
    dist ((matrixDetDef_15 (fun v => aux_sym_439 (ν v)) (fun v => det_lem_46 (ν v)) (aux_lem_11125 hν)
          (fun v => (l.map (aux_sym_5829 v)).foldr (· ⊞₂ ·) 0) aux_sym_3505 hR).aux_sym_228.aux_sym_347 ((pt.1 : ℚ), (pt.2 : ℚ)))
      ((l.map fun α => (matrixDetDef_15 (fun v => aux_sym_439 (ν v)) (fun v => det_lem_46 (ν v)) (aux_lem_11125 hν)
          (fun v => aux_sym_5829 v α) R' (fun v => aux_sym_9320 v α)).aux_sym_228.aux_sym_347 ((pt.1 : ℚ), (pt.2 : ℚ))).foldr (· ⊞₂ ·) 0) ≤
      10 * k * l.length := by
  have aux_sym_2439 : (((pt.1 : ℚ), (pt.2 : ℚ)) : ℚ × ℚ) ≠ 0 := by
    intro h
    have hg := aux_sym_2202.1
    have h1 : (pt.1 : ℚ) = 0 := congrArg Prod.fst h
    have h2 : (pt.2 : ℚ) = 0 := congrArg Prod.snd h
    have e1 : pt.1 = 0 := by exact_mod_cast h1
    have e2 : pt.2 = 0 := by exact_mod_cast h2
    rw [e1, e2] at hg
    norm_num at hg
  induction l generalizing aux_sym_3505 with
  | nil =>
    have h0 := eq_zero_of_matrix_det_lem_13 (w := w) (fun v => det_lem_46 (ν v)) (aux_lem_11125 hν) aux_sym_3505 hR aux_sym_2439
    simp only [List.map_nil, List.foldr_nil, List.length_nil, Nat.cast_zero, mul_zero]
    rw [h0, dist_self]
  | cons a l ih =>
    obtain ⟨aux_sym_8854, hl'⟩ := List.nodup_cons.1 hl
    have hy' : ∀ v, aux_sym_10033.AuxNs2652 ((l.map (aux_sym_5829 v)).foldr (· ⊞₂ ·) 0) (l.length * R') :=
      fun v => of_list_lem_12 l (aux_sym_9320 v)
    have hs : ∀ v, aux_sym_10033.AuxNs2652 (aux_sym_5829 v a ⊞₂ (l.map (aux_sym_5829 v)).foldr (· ⊞₂ ·) 0) (R' + l.length * R') :=
      fun v => (aux_sym_9320 v a).box (hy' v)
    have h_step_34477 : AuxNs2909 (aux_sym_352 (fun o => X o a) fun o => fun j : {j // j ≠ a} => X o j) := by
      have := aux_lem_24513 (AuxNs207.aux_lem_18682 (Equiv.piSplitAt a Γ')) X hX
      exact this
    have hX' : ∀ v, aux_sym_34 (fun o => fun j : {j // j ≠ a} => X o j) ((l.map (aux_sym_5829 v)).foldr (· ⊞₂ ·) 0) := by
      intro v
      refine of_list_lem_55 _ l fun β hβ => (hfix v β).mono ?_
      have h_step_29591 : β ≠ a := fun h => aux_sym_8854 (h ▸ hβ)
      intro o o' h
      exact congrFun h ⟨β, h_step_29591⟩
    have aux_sym_1264 := dist_le_lem_98 hν aux_sym_2202 h_step_34477 (fun v => aux_sym_9320 v a) hy' hs (fun v => hfix v a) hX'
    set q : ℚ × ℚ := ((pt.1 : ℚ), (pt.2 : ℚ)) with hq
    set F : σ → w.A.M.F := fun α => (matrixDetDef_15 (fun v => aux_sym_439 (ν v)) (fun v => det_lem_46 (ν v))
      (aux_lem_11125 hν) (fun v => aux_sym_5829 v α) R' (fun v => aux_sym_9320 v α)).aux_sym_228.aux_sym_347 q with hF
    set D1 := matrixDetDef_15 (fun v => aux_sym_439 (ν v)) (fun v => det_lem_46 (ν v)) (aux_lem_11125 hν)
      (fun v => ((a :: l).map (aux_sym_5829 v)).foldr (· ⊞₂ ·) 0) aux_sym_3505 hR with hD1
    set D2 := matrixDetDef_15 (fun v => aux_sym_439 (ν v)) (fun v => det_lem_46 (ν v)) (aux_lem_11125 hν)
      (fun v => aux_sym_5829 v a ⊞₂ (l.map (aux_sym_5829 v)).foldr (· ⊞₂ ·) 0) (R' + l.length * R') hs with aux_sym_8433
    set aux_sym_753 := matrixDetDef_15 (fun v => aux_sym_439 (ν v)) (fun v => det_lem_46 (ν v)) (aux_lem_11125 hν)
      (fun v => (l.map (aux_sym_5829 v)).foldr (· ⊞₂ ·) 0) (l.length * R') hy' with aux_sym_5308
    have h_step_9453 : D1.g = D2.g := by rw [hD1, aux_sym_8433]; rfl
    have h_step_50675 : ∀ v, D1.z v = D2.z v := fun v => by rw [hD1, aux_sym_8433]; rfl
    have e0 : dist (D1.aux_sym_228.aux_sym_347 q) (D2.aux_sym_228.aux_sym_347 q) ≤ 0 := by
      refine (aux_sym_10033.dist_sum_le_lem_20 D1 D2 h_step_9453 q aux_sym_2439).trans (le_of_eq ?_)
      simp only [h_step_50675, dist_self, Finset.sum_const_zero]
    have e1 : dist (aux_sym_753.aux_sym_228.aux_sym_347 q) ((l.map F).foldr (· ⊞₂ ·) 0) ≤ 10 * k * l.length := ih hl' (l.length * R') hy'
    have e2 := aux_sym_10020.dist_lem_19 (F a) (aux_sym_753.aux_sym_228.aux_sym_347 q) (F a) ((l.map F).foldr (· ⊞₂ ·) 0)
    rw [dist_self, zero_add] at e2
    have h_step_10283 : dist (D2.aux_sym_228.aux_sym_347 q) (F a ⊞₂ aux_sym_753.aux_sym_228.aux_sym_347 q) ≤ 10 * k := aux_sym_1264
    show dist (D1.aux_sym_228.aux_sym_347 q) (((a :: l).map F).foldr (· ⊞₂ ·) 0) ≤ 10 * k * ((a :: l).length : ℕ)
    simp only [List.map_cons, List.foldr_cons, List.length_cons]
    have := (dist_triangle4 (D1.aux_sym_228.aux_sym_347 q) (D2.aux_sym_228.aux_sym_347 q) (F a ⊞₂ aux_sym_753.aux_sym_228.aux_sym_347 q)
      (F a ⊞₂ (l.map F).foldr (· ⊞₂ ·) 0)).trans (add_le_add (add_le_add e0 h_step_10283) (e2.trans e1))
    refine this.trans (le_of_eq ?_)
    push_cast
    ring

end aux_sym_10207.AuxNs1306.MeasureMatrixNs26
