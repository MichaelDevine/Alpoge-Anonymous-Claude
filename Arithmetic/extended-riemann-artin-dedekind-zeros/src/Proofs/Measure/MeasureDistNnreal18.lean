module

public import Proofs.Measure.MeasureDistNnreal16
import Proofs.Measure.MeasureMatrixDet24
import Proofs.Measure.MeasureIntegrableIntegralLe35
import Proofs.Measure.MeasurePolyMatrixNeZero2
import Proofs.Measure.MeasureIntegralFilter9
import Proofs.Measure.MeasureFilterDistEqZero4
import Proofs.Measure.MeasurableMeasureIntegrableEq41
import Proofs.Measure.MeasurableMeasureIntegrableEq50
import Proofs.Measure.MeasureFilterEnnrealLe7
import Proofs.Measure.MeasureFilterContinuousEq3
import Proofs.Measure.MeasureFilterDist32
import Proofs.Measure.MeasurableMeasureIntegralIff3

@[expose] public section

open MeasureTheory
open scoped NNReal BigOperators

noncomputable section

namespace aux_sym_10207.MeasureDistNs27

open aux_sym_9833 aux_sym_4249 aux_sym_4249.aux_sym_1256 aux_sym_10020 aux_sym_10207.AuxNs207

variable {w : aux_sym_9833.AuxNs1686}

namespace AuxNs6324

theorem of_nnreal_lem_221 {Γ : Type} {Z : aux_sym_1797 → Γ} {y : w.A.M.F} (h : aux_sym_34 Z y) (A : ℕ) (c : ℝ≥0) :
    aux_sym_34 Z (aux_sym_10033.aux_decl_664 A (c • y)) := by
  intro g hg
  have e : g • y = y := h g hg
  rw [AuxStruct53.aux_eq_lem_22] at e ⊢
  have e2 : w.A.toAuxStruct53.aux_sym_192 g (c • y) = c • y := by rw [AuxStruct53.eq_of_nnreal_lem_290, e]
  calc w.A.toAuxStruct53.aux_sym_192 g (aux_sym_10033.aux_decl_664 A (c • y))
      = aux_sym_10033.aux_decl_664 A (w.A.toAuxStruct53.aux_sym_192 g (c • y)) := AuxNs1811.aux_eq_lem_7620 _ _ A _
    _ = aux_sym_10033.aux_decl_664 A (c • y) := by rw [e2]

theorem dist_le_lem_78 {x p : w.A.M.F} {A : ℕ} (hp : aux_sym_740 p (A : ℝ)) {e : ℝ}
    (h : dist x p ≤ e) : dist (aux_sym_10033.aux_decl_664 A x) p ≤ e + 1 := by
  have hm : aux_sym_127 (w.A.M.Sub Unit) = 1 := aux_eq_lem_4943 w.A
  have h1 : dist (x.aux_decl_133 (A : ℝ≥0)) (aux_sym_10033.aux_decl_664 A x) ≤ 1 := by
    have h1 := aux_sym_6440.dist_le_lem_299 (δ := 1) (θ := 0) one_pos (x.aux_decl_133 (A : ℝ≥0))
    rw [hm, Real.sqrt_one, mul_one] at h1
    exact h1
  have hp' : aux_sym_740 p ((A : ℝ≥0) : ℝ) := by simpa using hp
  have hc : p.aux_decl_133 (A : ℝ≥0) = p := aux_sym_740.aux_eq_lem_10710 hp'
  have h2 : dist (x.aux_decl_133 (A : ℝ≥0)) p ≤ dist x p := by
    calc dist (x.aux_decl_133 (A : ℝ≥0)) p = dist (x.aux_decl_133 (A : ℝ≥0)) (p.aux_decl_133 (A : ℝ≥0)) := by rw [hc]
      _ ≤ dist x p := by simpa using (aux_sym_6440.of_nnreal_lem_366 (A : ℝ≥0)).dist_le_mul x p
  calc dist (aux_sym_10033.aux_decl_664 A x) p ≤ dist (aux_sym_10033.aux_decl_664 A x) (x.aux_decl_133 (A : ℝ≥0)) + dist (x.aux_decl_133 (A : ℝ≥0)) p :=
        dist_triangle _ _ _
    _ ≤ e + 1 := by rw [dist_comm (aux_sym_10033.aux_decl_664 A x)]; linarith

theorem aux_eq_lem_4237 (x y : w.A.M.F) : (x ⊞₂ y).aux_sym_2728 = x.aux_sym_2728 ⊞₂ y.aux_sym_2728 := by
  show (x ⊞₂ y).aux_sym_366 (-(x ⊞₂ y).aux_sym_181) = x.aux_sym_366 (-x.aux_sym_181) ⊞₂ y.aux_sym_366 (-y.aux_sym_181)
  rw [aux_sym_6440.aux_eq_lem_14433, aux_sym_10020.aux_sym_7494 x (y.aux_sym_366 _), aux_sym_6440.aux_eq_lem_14433, aux_sym_10020.aux_sym_7494 y x,
    aux_sym_6440.aux_eq_lem_752, aux_sym_6440.aux_eq_lem_2289]
  congr 1
  ring

end AuxNs6324

theorem dist_le_of_nnreal_lem_10 {Γ Δ : Type} [Fintype Γ] [Fintype Δ] {k : ℕ} {ν : Fin k → ℤ}
    (hν : Function.Injective ν) {pt : ℤ × ℤ} (aux_sym_2202 : auxDef_4804 ν pt) (hk : 0 < k) {t : ℝ≥0} (ht : 0 < t)
    {R R' : ℕ} {ξ : Fin k → AuxStruct302 w Γ} {y : Fin k → AuxStruct302 w Δ} {o : ℝ} (hξ : ∀ v, AuxNs5581 (ξ v) (R / t) o)
    (hy : ∀ v, AuxNs5581 (y v) (R' / t) o) {B : aux_sym_1797 → Γ} {X : aux_sym_1797 → Δ} (hBX : AuxNs2909 (aux_sym_352 B X)) :
    dist ((aux_sym_5632 hν pt t R ξ).Y B ⊞₂ (aux_sym_5632 hν pt t R' y).Y X)
      ((aux_sym_5632 hν pt t (R + R') fun v =>
        add (aux_sym_254 Prod.fst aux_lem_22755 (ξ v)) (aux_sym_254 Prod.snd aux_lem_22134 (y v))).Y (aux_sym_352 B X)) ≤
      4 * o + 44 / t := by
  classical
  have hm : aux_sym_127 (w.A.M.Sub Unit) = 1 := aux_eq_lem_4943 w.A
  have aux_sym_9449 : (0 : ℝ) < t := by exact_mod_cast ht
  have h_step_47576 : (t : ℝ) ≠ 0 := aux_sym_9449.ne'
  have aux_sym_6142 : (0 : ℝ) < k := by exact_mod_cast hk
  have h_step_2061 : (k : ℝ) ≠ 0 := aux_sym_6142.ne'
  have aux_sym_7550 : (0 : ℝ) < k * t := mul_pos aux_sym_6142 aux_sym_9449
  have hB : AuxNs2909 B := AuxNs2909.comp hBX (aux_lem_22755 (Γ := Γ) (Φ := Δ))
  have hX : AuxNs2909 X := AuxNs2909.comp hBX (aux_lem_22134 (Φ := Γ) (Γ := Δ))
  choose u hu hud using fun v => hξ v B hB
  choose u' hu' h_step_9097 using fun v => hy v X hX
  have e1 : ∀ A : ℕ, (t : ℝ) * ((A : ℝ) / t) = A := fun A => by field_simp
  have hp : ∀ v, aux_sym_740 (t • u v) (R : ℝ) := fun v => by
    have h := (hu v).smul t
    rwa [e1] at h
  have hp' : ∀ v, aux_sym_740 (t • u' v) (R' : ℝ) := fun v => by
    have h := (hu' v).smul t
    rwa [e1] at h
  have hpp : ∀ v, aux_sym_740 (t • u v ⊞₂ t • u' v) ((R + R' : ℕ) : ℝ) := fun v => by
    push_cast
    exact (hp v).box (hp' v)
  have hx : ∀ v, dist (t • (ξ v).Y B) (t • u v) ≤ t * o := fun v => by
    rw [aux_sym_10020.dist_eq_of_nnreal_lem, dist_comm]
    exact mul_le_mul_of_nonneg_left (hud v) t.2
  have hx' : ∀ v, dist (t • (y v).Y X) (t • u' v) ≤ t * o := fun v => by
    rw [aux_sym_10020.dist_eq_of_nnreal_lem, dist_comm]
    exact mul_le_mul_of_nonneg_left (h_step_9097 v) t.2
  have ha : ∀ v, dist (aux_sym_10033.aux_decl_664 R (t • (ξ v).Y B)) (t • u v) ≤ t * o + 1 := fun v =>
    AuxNs6324.dist_le_lem_78 (hp v) (hx v)
  have hb : ∀ v, dist (aux_sym_10033.aux_decl_664 R' (t • (y v).Y X)) (t • u' v) ≤ t * o + 1 := fun v =>
    AuxNs6324.dist_le_lem_78 (hp' v) (hx' v)
  have hc : ∀ v, dist (aux_sym_10033.aux_decl_664 (R + R') (t • ((ξ v).Y B ⊞₂ (y v).Y X))) (t • u v ⊞₂ t • u' v) ≤
      2 * (t * o) + 1 := fun v => by
    apply AuxNs6324.dist_le_lem_78 (hpp v)
    rw [aux_sym_10020.aux_sym_7451]
    calc _ ≤ dist (t • (ξ v).Y B) (t • u v) + dist (t • (y v).Y X) (t • u' v) := aux_sym_10020.dist_lem_19 _ _ _ _
      _ ≤ 2 * (t * o) := by linarith [hx v, hx' v]
  have aux_sym_9320 : ∀ v, dist (aux_sym_10033.aux_decl_664 R (t • (ξ v).Y B) ⊞₂ aux_sym_10033.aux_decl_664 R' (t • (y v).Y X))
      (aux_sym_10033.aux_decl_664 (R + R') (t • ((ξ v).Y B ⊞₂ (y v).Y X))) ≤ 4 * (t * o) + 3 := fun v => by
    have h1 := aux_sym_10020.dist_lem_19 (aux_sym_10033.aux_decl_664 R (t • (ξ v).Y B)) (aux_sym_10033.aux_decl_664 R' (t • (y v).Y X))
      (t • u v) (t • u' v)
    have h2 := dist_triangle (aux_sym_10033.aux_decl_664 R (t • (ξ v).Y B) ⊞₂ aux_sym_10033.aux_decl_664 R' (t • (y v).Y X))
      (t • u v ⊞₂ t • u' v) (aux_sym_10033.aux_decl_664 (R + R') (t • ((ξ v).Y B ⊞₂ (y v).Y X)))
    rw [dist_comm (t • u v ⊞₂ t • u' v)] at h2
    linarith [ha v, hb v, hc v]
  have hA : ∀ v, aux_sym_34 B (aux_sym_10033.aux_decl_664 R (t • (ξ v).Y B)) := fun v =>
    AuxNs6324.of_nnreal_lem_221 ((ξ v).fix B hB) R t
  have h_step_35875 : ∀ v, aux_sym_34 X (aux_sym_10033.aux_decl_664 R' (t • (y v).Y X)) := fun v =>
    AuxNs6324.of_nnreal_lem_221 ((y v).fix X hX) R' t
  have hs : ∀ v, aux_sym_10033.AuxNs2652 (aux_sym_10033.aux_decl_664 R (t • (ξ v).Y B) ⊞₂ aux_sym_10033.aux_decl_664 R' (t • (y v).Y X)) (R + R') :=
    fun v => aux_sym_10033.AuxNs2652.aux_lem_26659 (aux_sym_10033.aux_lem_6400 R _) (aux_sym_10033.aux_lem_6400 R' _)
  have aux_sym_2439 : (((pt.1 : ℚ), (pt.2 : ℚ)) : ℚ × ℚ) ≠ 0 := by
    intro h
    have h1 : (pt.1 : ℚ) = 0 := congrArg Prod.fst h
    have h2 : (pt.2 : ℚ) = 0 := congrArg Prod.snd h
    have f1 : pt.1 = 0 := by exact_mod_cast h1
    have f2 : pt.2 = 0 := by exact_mod_cast h2
    have hg := aux_sym_2202.1
    rw [f1, f2] at hg
    simp at hg
  set aux_sym_9445 : Fin k → AuxStruct302 w (Γ × Δ) := fun v =>
    add (aux_sym_254 Prod.fst aux_lem_22755 (ξ v)) (aux_sym_254 Prod.snd aux_lem_22134 (y v))
  have h_step_42554 : dist ((matrixDetDef_15 (fun v => aux_sym_439 (ν v)) (fun v => det_lem_46 (ν v)) (aux_lem_11125 hν)
        (fun v => aux_sym_10033.aux_decl_664 R (t • (ξ v).Y B) ⊞₂ aux_sym_10033.aux_decl_664 R' (t • (y v).Y X)) (R + R') hs).aux_sym_228.aux_sym_347
          ((pt.1 : ℚ), (pt.2 : ℚ)))
      ((nnrealDef_29 hν t R ξ B).aux_sym_228.aux_sym_347 ((pt.1 : ℚ), (pt.2 : ℚ)) ⊞₂
        (nnrealDef_29 hν t R' y X).aux_sym_228.aux_sym_347 ((pt.1 : ℚ), (pt.2 : ℚ))) ≤ 10 * k :=
    AuxNs207.dist_le_lem_100 hν aux_sym_2202 hBX (fun v => aux_sym_10033.aux_lem_6400 R _) (fun v => aux_sym_10033.aux_lem_6400 R' _) hs
      hA h_step_35875
  have aux_sym_1538 := aux_sym_10033.dist_sum_le_lem_20 (matrixDetDef_15 (fun v => aux_sym_439 (ν v)) (fun v => det_lem_46 (ν v))
    (aux_lem_11125 hν) (fun v => aux_sym_10033.aux_decl_664 R (t • (ξ v).Y B) ⊞₂ aux_sym_10033.aux_decl_664 R' (t • (y v).Y X)) (R + R') hs)
    (nnrealDef_29 hν t (R + R') aux_sym_9445 (aux_sym_352 B X)) rfl ((pt.1 : ℚ), (pt.2 : ℚ)) aux_sym_2439
  have hz : ∀ v, (nnrealDef_29 hν t (R + R') aux_sym_9445 (aux_sym_352 B X)).z v =
      aux_sym_10033.aux_decl_664 (R + R') (t • ((ξ v).Y B ⊞₂ (y v).Y X)) := fun v => rfl
  have h_step_18726 : ∀ v, (matrixDetDef_15 (fun v => aux_sym_439 (ν v)) (fun v => det_lem_46 (ν v)) (aux_lem_11125 hν)
      (fun v => aux_sym_10033.aux_decl_664 R (t • (ξ v).Y B) ⊞₂ aux_sym_10033.aux_decl_664 R' (t • (y v).Y X)) (R + R') hs).z v =
      aux_sym_10033.aux_decl_664 R (t • (ξ v).Y B) ⊞₂ aux_sym_10033.aux_decl_664 R' (t • (y v).Y X) := fun v => rfl
  simp only [hz, h_step_18726] at aux_sym_1538
  have aux_sym_5488 : ∑ v, dist (aux_sym_10033.aux_decl_664 R (t • (ξ v).Y B) ⊞₂ aux_sym_10033.aux_decl_664 R' (t • (y v).Y X))
      (aux_sym_10033.aux_decl_664 (R + R') (t • ((ξ v).Y B ⊞₂ (y v).Y X))) ≤ k * (4 * (t * o) + 3) := by
    calc _ ≤ ∑ _v : Fin k, (4 * ((t : ℝ) * o) + 3) := Finset.sum_le_sum fun v _ => aux_sym_9320 v
      _ = k * (4 * (t * o) + 3) := by
        rw [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
  set aux_sym_5369 := (nnrealDef_29 hν t R ξ B).aux_sym_228.aux_sym_347 ((pt.1 : ℚ), (pt.2 : ℚ))
  set aux_sym_4354 := (nnrealDef_29 hν t R' y X).aux_sym_228.aux_sym_347 ((pt.1 : ℚ), (pt.2 : ℚ))
  set aux_sym_10335 := (nnrealDef_29 hν t (R + R') aux_sym_9445 (aux_sym_352 B X)).aux_sym_228.aux_sym_347 ((pt.1 : ℚ), (pt.2 : ℚ))
  set h_step_27682 := (matrixDetDef_15 (fun v => aux_sym_439 (ν v)) (fun v => det_lem_46 (ν v)) (aux_lem_11125 hν)
    (fun v => aux_sym_10033.aux_decl_664 R (t • (ξ v).Y B) ⊞₂ aux_sym_10033.aux_decl_664 R' (t • (y v).Y X)) (R + R') hs).aux_sym_228.aux_sym_347
      ((pt.1 : ℚ), (pt.2 : ℚ))
  have h_step_56180 := aux_sym_6440.dist_le_lem_184 hm (aux_sym_5369 ⊞₂ aux_sym_4354) aux_sym_10335
  have h_step_35581 := dist_triangle (aux_sym_5369 ⊞₂ aux_sym_4354) h_step_27682 aux_sym_10335
  rw [dist_comm (aux_sym_5369 ⊞₂ aux_sym_4354) h_step_27682] at h_step_35581
  have h_step_25190 : dist (aux_sym_5369 ⊞₂ aux_sym_4354).aux_sym_2728 aux_sym_10335.aux_sym_2728 ≤ 10 * k + k * (4 * (t * o) + 3) := by linarith
  set s : ℝ≥0 := ((k : ℝ≥0) * t)⁻¹ with hs'
  have hsr : (s : ℝ) = ((k : ℝ) * t)⁻¹ := by
    rw [hs']
    push_cast
    ring
  show dist (s • aux_sym_5369.aux_sym_2728 ⊞₂ s • aux_sym_4354.aux_sym_2728) (s • aux_sym_10335.aux_sym_2728) ≤ 4 * o + 44 / t
  rw [← aux_sym_10020.aux_sym_7451, aux_sym_10020.dist_eq_of_nnreal_lem, ← AuxNs6324.aux_eq_lem_4237, hsr]
  have h5 : ((k : ℝ) * t)⁻¹ * (10 * k + k * (4 * (t * o) + 3)) = 4 * o + 13 / t := by
    field_simp
    ring
  have aux_sym_10106 : (13 : ℝ) / t ≤ 44 / t := div_le_div_of_nonneg_right (by norm_num) aux_sym_9449.le
  calc ((k : ℝ) * t)⁻¹ * dist (aux_sym_5369 ⊞₂ aux_sym_4354).aux_sym_2728 aux_sym_10335.aux_sym_2728 ≤ ((k : ℝ) * t)⁻¹ * (10 * k + k * (4 * (t * o) + 3)) :=
        mul_le_mul_of_nonneg_left h_step_25190 (inv_nonneg.mpr aux_sym_7550.le)
    _ ≤ 4 * o + 44 / t := by rw [h5]; linarith

end aux_sym_10207.MeasureDistNs27
