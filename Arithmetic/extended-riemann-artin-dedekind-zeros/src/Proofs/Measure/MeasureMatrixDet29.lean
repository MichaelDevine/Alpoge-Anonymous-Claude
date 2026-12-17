module

public import Proofs.Measure.MeasureDistNnrealLe2
import Proofs.Measure.MeasureDistNnrealLe4
import Proofs.Matrix.MatrixNnreal
import Proofs.Measure.MeasureDistNnreal16
import Proofs.Measure.MeasureMatrixDetEq15
import Proofs.Measure.MeasureIntegrableIntegralLe35
import Proofs.Measure.MeasurePolyMatrixNeZero2
import Proofs.Measure.MeasureFilterDistEqZero4
import Proofs.Measure.MeasurableMeasureIntegrableEq43
import Proofs.Measure.MeasurableMeasureIntegrableEq41
import Proofs.Measure.MeasurableMeasureIntegrableEq50
import Proofs.Measure.MeasureFilterContinuousEq3
import Proofs.Measure.MeasureFilterDist32
import Proofs.Measure.MeasureFilterDistEqZero3
import Proofs.Measure.MeasureMatrixRingHom4
import Proofs.Measure.MeasureZmodPrimeEq51
import Proofs.Finset.LogNnrealFinsetEq2
import Proofs.Matrix.MatrixDetZmod17
import Proofs.Measure.MeasureIntegralFilter9
import Proofs.Measure.MeasureFilterEnnrealLe7
import Proofs.Measure.MeasurableMeasureIntegralIff3
import Proofs.Measure.MeasureMatrixDetLe9

@[expose] public section

open MeasureTheory
open scoped NNReal BigOperators

noncomputable section

namespace aux_sym_10207.AuxNs124.MeasureMatrixNs22

open aux_sym_9833 aux_sym_4249 aux_sym_4249.aux_sym_1256 aux_sym_10020 aux_sym_10207.aux_sym_5838 aux_sym_10207.AuxNs124

namespace MeasureMatrixNs62

open aux_sym_10207.AuxNs5031

theorem of_matrix_det_lem_35 {w : aux_sym_9833.AuxNs1686} {K : ℕ} (aux_sym_9587 : Fin K → Matrix (Fin 2) (Fin 2) ℤ) (aux_sym_6395 : ∀ v, (aux_sym_9587 v).det = 1)
    (hap : Pairwise fun v v' => aux_sym_9587 v 0 0 * aux_sym_9587 v' 0 1 - aux_sym_9587 v 0 1 * aux_sym_9587 v' 0 0 ≠ 0) {Γ : Type}
    {Z : aux_sym_1797 → Γ} (y : Fin K → w.A.M.F) (R : ℕ) (hy : ∀ u, aux_sym_10033.AuxNs2652 (y u) R) (aux_sym_5944 : ∀ u, aux_sym_34 Z (y u))
    {p : ℚ × ℚ} (hp : p ≠ 0) : aux_sym_34 Z ((matrixDetDef_15 aux_sym_9587 aux_sym_6395 hap y R hy).aux_sym_228.aux_sym_347 p) := by
  intro g hg
  have e : (fun u => g • y u) = y := funext fun u => aux_sym_5944 u g hg
  have hgy : ∀ u, aux_sym_10033.AuxNs2652 (g • y u) R := fun u => by rw [aux_sym_5944 u g hg]; exact hy u
  have h := aux_sym_10207.MeasureMatrixNs45.eq_of_matrix_det_lem_2 aux_sym_9587 aux_sym_6395 hap g y R hy hgy hp
  have key : ∀ (y' : Fin K → w.A.M.F) (h' : ∀ u, aux_sym_10033.AuxNs2652 (y' u) R), y' = y →
      (matrixDetDef_15 aux_sym_9587 aux_sym_6395 hap y' R h').aux_sym_228.aux_sym_347 p = (matrixDetDef_15 aux_sym_9587 aux_sym_6395 hap y R hy).aux_sym_228.aux_sym_347 p := by
    rintro y' h' rfl
    rfl
  rw [key _ hgy e] at h
  exact h.symm

theorem sum_le_of_matrix_det_lem_5 {w : aux_sym_9833.AuxNs1686} {K : ℕ} (aux_sym_9587 : Fin K → Matrix (Fin 2) (Fin 2) ℤ)
    (aux_sym_6395 : ∀ v, (aux_sym_9587 v).det = 1) (hap : Pairwise fun v v' => aux_sym_9587 v 0 0 * aux_sym_9587 v' 0 1 - aux_sym_9587 v 0 1 * aux_sym_9587 v' 0 0 ≠ 0)
    {s : ℤ} (hoff : ∀ v, aux_sym_9587 v 0 0 * s + aux_sym_9587 v 0 1 * 1 ≠ 0) {Γ Δ : Type} [Fintype Γ] [Fintype Δ] {B : aux_sym_1797 → Γ}
    {Z : aux_sym_1797 → Δ} (h_step_10233 : AuxNs2909 (aux_sym_352 B Z))
    (D D₁ : aux_sym_10033.AuxStruct29 w.A.M K) (h_step_5815 : ∀ u, D.g u = aux_sym_9362 ℚ (aux_sym_9587 u)) (h_step_11832 : ∀ u, D₁.g u = aux_sym_9362 ℚ (aux_sym_9587 u))
    (P Q : Fin K → w.A.M.F) (hP : ∀ u, aux_sym_34 Z (P u)) (hQ : ∀ u, aux_sym_34 B (Q u)) {δ₀ : ℝ} {δ₁ : Fin K → ℝ}
    (h0 : ∀ u, dist (D.z u) (P u) ≤ δ₀) (h1 : ∀ u, dist (D₁.z u) (P u ⊞₂ Q u) ≤ δ₁ u)
    (x c : w.A.M.F) (h_step_12891 : aux_sym_34 Z c) (hc0 : c.aux_sym_181 = 0) {ε : ℝ}
    (hε : dist (x ⊞₂ aux_sym_9505 w.A.toAuxStruct53 B) (c ⊞₂ aux_sym_9505 w.A.toAuxStruct53 B) ≤ ε) :
    aux_sym_6129 (D₁.aux_sym_228.aux_sym_347 ((s : ℚ), 1)) x ≤ aux_sym_6129 (D.aux_sym_228.aux_sym_347 ((s : ℚ), 1)) c +
      aux_sym_2804 x * ((∑ u, δ₁ u + 14 * (K : ℝ))) + aux_sym_2804 c * ((K : ℝ) * (δ₀ + 2)) +
      (aux_sym_2804 (D₁.aux_sym_228.aux_sym_347 ((s : ℚ), 1)) + ((∑ u, δ₁ u + 14 * (K : ℝ)))) * ε := by
  classical
  have hm : aux_sym_127 (w.A.M.Sub Unit) = 1 := aux_eq_lem_4943 w.A
  have hε0 : 0 ≤ ε := le_trans dist_nonneg hε
  have hB : AuxNs2909 B := AuxNs2909.comp h_step_10233 (AuxNs207.aux_lem_22755 (Γ := Γ) (Φ := Δ))
  have hind : Indep B Z := AuxNs2909.aux_lem_150 h_step_10233
  choose aux_sym_6612 hr0 using fun u => AuxNs3147.dist_le_lem_341 w (P u)
  choose r1 hr1 using fun u => AuxNs3147.dist_le_lem_341 w (Q u)
  set R₀ : ℕ := Finset.univ.sup aux_sym_6612 with hR₀
  set R₁ : ℕ := Finset.univ.sup r1 with hR₁
  have ha : ∀ u, dist (P u) (aux_sym_10033.aux_decl_664 R₀ (P u)) ≤ 2 := fun u =>
    hr0 u R₀ (Finset.le_sup (Finset.mem_univ u))
  have hb : ∀ u, dist (Q u) (aux_sym_10033.aux_decl_664 R₁ (Q u)) ≤ 2 := fun u =>
    hr1 u R₁ (Finset.le_sup (Finset.mem_univ u))
  set a : Fin K → w.A.M.F := fun u => aux_sym_10033.aux_decl_664 R₀ (P u) with h_step_39045
  set b : Fin K → w.A.M.F := fun u => aux_sym_10033.aux_decl_664 R₁ (Q u) with h_step_48490
  have hia : ∀ u, aux_sym_10033.AuxNs2652 (a u) R₀ := fun u => aux_sym_10033.aux_lem_6400 R₀ _
  have hib : ∀ u, aux_sym_10033.AuxNs2652 (b u) R₁ := fun u => aux_sym_10033.aux_lem_6400 R₁ _
  have h_step_44237 : ∀ u, aux_sym_10033.AuxNs2652 (b u ⊞₂ a u) (R₁ + R₀) := fun u => aux_sym_10033.AuxNs2652.box (hib u) (hia u)
  have aux_sym_8343 : ∀ u, aux_sym_34 Z (a u) := fun u => aux_lem_6663 (hP u) R₀
  have hfb : ∀ u, aux_sym_34 B (b u) := fun u => aux_lem_6663 (hQ u) R₁
  have hp0 : ((s : ℚ), (1 : ℚ)) ≠ 0 := fun h => one_ne_zero (congrArg Prod.snd h)
  have aux_sym_1264 : dist ((matrixDetDef_15 aux_sym_9587 aux_sym_6395 hap (fun u => b u ⊞₂ a u) (R₁ + R₀) h_step_44237).aux_sym_228.aux_sym_347 ((s : ℚ), 1))
      ((matrixDetDef_15 aux_sym_9587 aux_sym_6395 hap b R₁ hib).aux_sym_228.aux_sym_347 ((s : ℚ), 1) ⊞₂ (matrixDetDef_15 aux_sym_9587 aux_sym_6395 hap a R₀ hia).aux_sym_228.aux_sym_347 ((s : ℚ), 1)) ≤
        10 * K := by
    simpa using AuxNs207.dist_le_of_matrix_det_lem_5 aux_sym_9587 aux_sym_6395 hap (pt := (s, 1)) ⟨by simp, hoff⟩ h_step_10233 hib hia h_step_44237 hfb aux_sym_8343
  set F₁ := D₁.aux_sym_228.aux_sym_347 ((s : ℚ), 1) with hF₁
  set F := D.aux_sym_228.aux_sym_347 ((s : ℚ), 1) with hF
  set F₂ := (matrixDetDef_15 aux_sym_9587 aux_sym_6395 hap (fun u => b u ⊞₂ a u) (R₁ + R₀) h_step_44237).aux_sym_228.aux_sym_347 ((s : ℚ), 1) with hF₂
  set F' := (matrixDetDef_15 aux_sym_9587 aux_sym_6395 hap b R₁ hib).aux_sym_228.aux_sym_347 ((s : ℚ), 1) with hF'
  set F₀ := (matrixDetDef_15 aux_sym_9587 aux_sym_6395 hap a R₀ hia).aux_sym_228.aux_sym_347 ((s : ℚ), 1) with hF₀
  set y := aux_sym_9505 w.A.toAuxStruct53 B with hy
  have h12 : dist F₁ F₂ ≤ ∑ u, δ₁ u + 4 * K := by
    have hd := aux_sym_10033.dist_sum_le_lem_20 D₁ (matrixDetDef_15 aux_sym_9587 aux_sym_6395 hap (fun u => b u ⊞₂ a u) (R₁ + R₀) h_step_44237)
      (by funext u; exact h_step_11832 u) ((s : ℚ), 1) hp0
    have hl : ∀ u, dist (D₁.z u) ((matrixDetDef_15 aux_sym_9587 aux_sym_6395 hap (fun u => b u ⊞₂ a u) (R₁ + R₀) h_step_44237).z u) ≤ δ₁ u + 4 := by
      intro u
      show dist (D₁.z u) (b u ⊞₂ a u) ≤ δ₁ u + 4
      have e1 := dist_triangle (D₁.z u) (P u ⊞₂ Q u) (b u ⊞₂ a u)
      have e2 := aux_sym_10020.dist_lem_19 (P u) (Q u) (a u) (b u)
      rw [aux_sym_10020.aux_sym_7494 (b u) (a u)] at e1 ⊢
      linarith [h1 u, ha u, hb u]
    calc dist F₁ F₂ ≤ _ := hd
      _ ≤ ∑ u : Fin K, (δ₁ u + 4) := Finset.sum_le_sum fun u _ => hl u
      _ = ∑ u, δ₁ u + 4 * K := by
          rw [Finset.sum_add_distrib, Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]; ring
  have h_step_2019 : dist F₀ F ≤ K * (δ₀ + 2) := by
    have hd := aux_sym_10033.dist_sum_le_lem_20 (matrixDetDef_15 aux_sym_9587 aux_sym_6395 hap a R₀ hia) D
      (by funext u; exact (h_step_5815 u).symm) ((s : ℚ), 1) hp0
    have hl : ∀ u, dist ((matrixDetDef_15 aux_sym_9587 aux_sym_6395 hap a R₀ hia).z u) (D.z u) ≤ δ₀ + 2 := by
      intro u
      show dist (a u) (D.z u) ≤ δ₀ + 2
      have e1 := dist_triangle (a u) (P u) (D.z u)
      have e2 := dist_comm (a u) (P u)
      have aux_sym_7858 := dist_comm (P u) (D.z u)
      linarith [h0 u, ha u]
    calc dist F₀ F ≤ _ := hd
      _ ≤ ∑ _u : Fin K, (δ₀ + 2) := Finset.sum_le_sum fun u _ => hl u
      _ = K * (δ₀ + 2) := by rw [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
  set z₂ := F' ⊞₂ F₀ with hz₂
  have hz : dist F₁ z₂ ≤ (∑ u, δ₁ u + 14 * K) := by
    linarith [dist_triangle F₁ F₂ z₂]
  have h_step_21454 : aux_sym_34 B F' := of_matrix_det_lem_35 aux_sym_9587 aux_sym_6395 hap b R₁ hib hfb hp0
  have h_step_44141 : aux_sym_34 Z F₀ := of_matrix_det_lem_35 aux_sym_9587 aux_sym_6395 hap a R₀ hia aux_sym_8343 hp0
  have hy0 : y.aux_sym_181 = 0 := by simpa using aux_sym_10207.AuxStruct302.eq_zero_of_nnreal_lem_8 (w := w) 1 B hB
  have hfy : aux_sym_34 B y := by simpa using aux_sym_10207.AuxStruct302.of_nnreal_lem_370 (w := w) 1 B hB
  have hN := dist_eq_lem_155 (W := w.A.toAuxStruct53) hind (x := F'.aux_sym_2728) (x' := y) (y := F₀.aux_sym_2728) (y' := c)
    (aux_lem_17726 (aux_sym_6440.aux_eq_zero_lem_991 hm F')) (aux_lem_17726 hy0)
    (aux_lem_17726 (by rw [aux_sym_6440.aux_eq_lem_2289, aux_sym_6440.aux_eq_zero_lem_991 hm, hy0]; ring)) (aux_lem_24645 h_step_21454) hfy (aux_lem_24645 h_step_44141) h_step_12891
  have h_step_46732 : (F' ⊞₂ F₀).aux_sym_2728 = F'.aux_sym_2728 ⊞₂ F₀.aux_sym_2728 := by
    show (F' ⊞₂ F₀).aux_sym_366 (-(F' ⊞₂ F₀).aux_sym_181) = F'.aux_sym_366 (-F'.aux_sym_181) ⊞₂ F₀.aux_sym_366 (-F₀.aux_sym_181)
    rw [aux_sym_6440.aux_eq_lem_14433, aux_sym_10020.aux_sym_7494 F' (F₀.aux_sym_366 _), aux_sym_6440.aux_eq_lem_14433, aux_sym_10020.aux_sym_7494 F₀ F',
      aux_sym_6440.aux_eq_lem_752, aux_sym_6440.aux_eq_lem_2289]
    congr 1
    ring
  have h_step_52221 : (y ⊞₂ c).aux_sym_181 = 0 := by rw [aux_sym_6440.aux_eq_lem_2289, hy0, hc0]; ring
  have h4 : aux_sym_6129 z₂ (c ⊞₂ y) = aux_sym_6129 F₀ c + aux_sym_6129 F' y := by
    have e1 : aux_sym_6129 z₂ (c ⊞₂ y) = aux_sym_6129 z₂.aux_sym_2728 (y ⊞₂ c) := by
      rw [aux_sym_10020.aux_sym_7494 c y]
      show aux_sym_6129 z₂ (y ⊞₂ c) = aux_sym_6129 (z₂.aux_sym_366 (-z₂.aux_sym_181)) (y ⊞₂ c)
      rw [aux_sym_6440.aux_eq_lem_2540, h_step_52221]; ring
    have e2 : aux_sym_6129 F'.aux_sym_2728 y = aux_sym_6129 F' y := by
      show aux_sym_6129 (F'.aux_sym_366 (-F'.aux_sym_181)) y = aux_sym_6129 F' y
      rw [aux_sym_6440.aux_eq_lem_2540, hy0]; ring
    have aux_sym_7858 : aux_sym_6129 F₀.aux_sym_2728 c = aux_sym_6129 F₀ c := by
      show aux_sym_6129 (F₀.aux_sym_366 (-F₀.aux_sym_181)) c = aux_sym_6129 F₀ c
      rw [aux_sym_6440.aux_eq_lem_2540, hc0]; ring
    rw [e1, hz₂, h_step_46732, hN.2.1, e2, aux_sym_7858]; ring
  have h5 : aux_sym_6129 F' y + aux_sym_6129 F₀ y ≤ aux_sym_6129 z₂ y := by
    have e := aux_sym_10020.aux_lem_27896 y F' F₀
    rw [aux_sym_10020.aux_sym_876 y F', aux_sym_10020.aux_sym_876 y F₀, aux_sym_10020.aux_sym_876 y] at e
    exact e
  have aux_sym_10106 : aux_sym_6129 F₀ y = 0 := (aux_eq_zero_lem_205 (W := w.A.toAuxStruct53) hind.symm h_step_44141).2
  have h2 := aux_sym_10020.aux_lem_27896 z₂ x y
  have h3 : aux_sym_6129 z₂ (x ⊞₂ y) ≤ aux_sym_6129 z₂ (c ⊞₂ y) + aux_sym_2804 z₂ * ε := by
    have e := aux_sym_10020.aux_le_lem_3977 z₂ (x ⊞₂ y) (c ⊞₂ y)
    have e' := mul_le_mul_of_nonneg_left hε (aux_sym_6881 z₂)
    linarith [le_abs_self (aux_sym_6129 z₂ (x ⊞₂ y) - aux_sym_6129 z₂ (c ⊞₂ y))]
  have h_step_48525 : aux_sym_6129 F₁ x ≤ aux_sym_6129 z₂ x + aux_sym_2804 x * ((∑ u, δ₁ u + 14 * K)) := by
    have e := aux_sym_10020.aux_le_lem_3977 x F₁ z₂
    rw [aux_sym_10020.aux_sym_876 x F₁, aux_sym_10020.aux_sym_876 x z₂] at e
    have e' := mul_le_mul_of_nonneg_left hz (aux_sym_6881 x)
    linarith [le_abs_self (aux_sym_6129 F₁ x - aux_sym_6129 z₂ x)]
  have h7 : aux_sym_6129 F₀ c ≤ aux_sym_6129 F c + aux_sym_2804 c * (K * (δ₀ + 2)) := by
    have e := aux_sym_10020.aux_le_lem_3977 c F₀ F
    rw [aux_sym_10020.aux_sym_876 c F₀, aux_sym_10020.aux_sym_876 c F] at e
    have e' := mul_le_mul_of_nonneg_left h_step_2019 (aux_sym_6881 c)
    linarith [le_abs_self (aux_sym_6129 F₀ c - aux_sym_6129 F c)]
  have h_step_21241 : aux_sym_2804 z₂ ≤ aux_sym_2804 F₁ + ((∑ u, δ₁ u + 14 * K)) := by
    have e := AuxNs423.dist_le_lem_234 z₂ F₁
    rw [dist_comm] at e
    linarith
  have h_step_256 := mul_le_mul_of_nonneg_right h_step_21241 hε0
  linarith

end MeasureMatrixNs62

open MeasureMatrixNs62

theorem sum_le_of_dist_lem_3 {w : aux_sym_9833.AuxNs1686} {k : ℕ} {ν : Fin k → ℤ} (hν : Function.Injective ν) {s : ℤ}
    (hs : ∀ u, s ≠ ν u) {Γ Δ : Type} [Fintype Γ] [Fintype Δ] {B : aux_sym_1797 → Γ} {Z : aux_sym_1797 → Δ} (h_step_10233 : AuxNs2909 (aux_sym_352 B Z))
    (D D₁ : aux_sym_10033.AuxStruct29 w.A.M (k + 1)) (h_step_5815 : ∀ u : Fin k, D.g u.castSucc = aux_sym_3825 (ν u))
    (h_step_11832 : ∀ u : Fin k, D₁.g u.castSucc = aux_sym_3825 (ν u)) (h_step_44293 : D.g (Fin.last k) = aux_sym_10033.aux_sym_439 OnePoint.infty)
    (h_step_11033 : D₁.g (Fin.last k) = aux_sym_10033.aux_sym_439 OnePoint.infty)
    (P Q : Fin (k + 1) → w.A.M.F) (hP : ∀ u, aux_sym_34 Z (P u)) (hQ : ∀ u, aux_sym_34 B (Q u)) {δ₀ : ℝ}
    {δ₁ : Fin (k + 1) → ℝ} (h0 : ∀ u, dist (D.z u) (P u) ≤ δ₀) (h1 : ∀ u, dist (D₁.z u) (P u ⊞₂ Q u) ≤ δ₁ u)
    (x c : w.A.M.F) (h_step_12891 : aux_sym_34 Z c) (hc0 : c.aux_sym_181 = 0) {ε : ℝ}
    (hε : dist (x ⊞₂ aux_sym_9505 w.A.toAuxStruct53 B) (c ⊞₂ aux_sym_9505 w.A.toAuxStruct53 B) ≤ ε) :
    aux_sym_6129 (D₁.aux_sym_228.aux_sym_347 ((s : ℚ), 1)) x ≤ aux_sym_6129 (D.aux_sym_228.aux_sym_347 ((s : ℚ), 1)) c +
      aux_sym_2804 x * (∑ u, δ₁ u + 14 * ((k + 1 : ℕ) : ℝ)) + aux_sym_2804 c * (((k + 1 : ℕ) : ℝ) * (δ₀ + 2)) +
      (aux_sym_2804 (D₁.aux_sym_228.aux_sym_347 ((s : ℚ), 1)) + (∑ u, δ₁ u + 14 * ((k + 1 : ℕ) : ℝ))) * ε := by
  classical
  set aux_sym_9587 : Fin (k + 1) → Matrix (Fin 2) (Fin 2) ℤ :=
    Fin.lastCases !![0, 1; -1, 0] (fun u => AuxNs207.aux_sym_439 (ν u)) with h_step_5611
  have aux_sym_6395 : ∀ v, (aux_sym_9587 v).det = 1 := by
    intro v
    induction v using Fin.lastCases with
    | last => simp [h_step_5611, Matrix.det_fin_two_of]
    | cast u => simpa [h_step_5611] using AuxNs207.det_lem_46 (ν u)
  have hap : Pairwise fun v v' => aux_sym_9587 v 0 0 * aux_sym_9587 v' 0 1 - aux_sym_9587 v 0 1 * aux_sym_9587 v' 0 0 ≠ 0 := by
    intro v v' hvv'
    induction v using Fin.lastCases with
    | last =>
      induction v' using Fin.lastCases with
      | last => exact absurd rfl hvv'
      | cast u' => simp [h_step_5611, AuxNs207.aux_sym_439]
    | cast u =>
      induction v' using Fin.lastCases with
      | last => simp [h_step_5611, AuxNs207.aux_sym_439]
      | cast u' =>
        have h := AuxNs207.aux_lem_11125 hν (fun h : u = u' => hvv' (by rw [h]))
        simpa [h_step_5611] using h
  have hoff : ∀ v, aux_sym_9587 v 0 0 * s + aux_sym_9587 v 0 1 * 1 ≠ 0 := by
    intro v
    induction v using Fin.lastCases with
    | last => simp [h_step_5611]
    | cast u =>
      have := hs u
      simp [h_step_5611, AuxNs207.aux_sym_439]
      omega
  have hg : ∀ (E : aux_sym_10033.AuxStruct29 w.A.M (k + 1)), (∀ u : Fin k, E.g u.castSucc = aux_sym_3825 (ν u)) →
      E.g (Fin.last k) = aux_sym_10033.aux_sym_439 OnePoint.infty → ∀ u, E.g u = aux_sym_9362 ℚ (aux_sym_9587 u) := by
    intro E hE h_step_4305 u
    induction u using Fin.lastCases with
    | last =>
      rw [h_step_4305]
      ext i j
      fin_cases i <;> fin_cases j <;> simp [h_step_5611, aux_sym_10033.aux_sym_439, aux_sym_9362]
    | cast u =>
      rw [hE u]
      ext i j
      fin_cases i <;> fin_cases j <;> simp [h_step_5611, AuxNs207.aux_sym_439, aux_sym_3825, aux_sym_9362]
  exact sum_le_of_matrix_det_lem_5 aux_sym_9587 aux_sym_6395 hap hoff h_step_10233 D D₁ (hg D h_step_5815 h_step_44293) (hg D₁ h_step_11832 h_step_11033) P Q hP hQ h0 h1 x c h_step_12891 hc0 hε

end aux_sym_10207.AuxNs124.MeasureMatrixNs22
