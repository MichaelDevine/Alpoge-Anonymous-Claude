module
public import Proofs.Measure.MeasureDistNnrealLe4
public import Proofs.Measure.MeasureDetDist
public import Proofs.Matrix.MatrixNnreal
public import Proofs.Measure.MeasureDistNnreal16
public import Proofs.Measure.MeasureMatrixDetEq15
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

@[expose] public section

open MeasureTheory
open scoped NNReal BigOperators

noncomputable section

namespace aux_sym_10207.AuxNs124.MeasureDistNs21

open aux_sym_9833 aux_sym_4249 aux_sym_4249.aux_sym_1256 aux_sym_10020 aux_sym_10207.aux_sym_5838 aux_sym_10207.AuxNs124 aux_sym_10207.AuxNs5031

theorem sum_le_of_dist_lem {w : aux_sym_9833.AuxNs1686} {K : ℕ} {ν : Fin K → ℤ} (hν : Function.Injective ν) {s : ℤ}
    (hs : ∀ u, s ≠ ν u) {Γ Δ : Type} [Fintype Γ] [Fintype Δ] {B : aux_sym_1797 → Γ} {Z : aux_sym_1797 → Δ} (h_step_10233 : AuxNs2909 (aux_sym_352 B Z))
    (D D₁ : aux_sym_10033.AuxStruct29 w.A.M K) (h_step_5815 : ∀ u, D.g u = aux_sym_3825 (ν u)) (h_step_11832 : ∀ u, D₁.g u = aux_sym_3825 (ν u))
    (P Q : Fin K → w.A.M.F) (hP : ∀ u, aux_sym_34 Z (P u)) (hQ : ∀ u, aux_sym_34 B (Q u)) {δ₀ : ℝ} {δ₁ : Fin K → ℝ}
    (h0 : ∀ u, dist (D.z u) (P u) ≤ δ₀) (h1 : ∀ u, dist (D₁.z u) (P u ⊞₂ Q u) ≤ δ₁ u)
    (x c : w.A.M.F) (h_step_12891 : aux_sym_34 Z c) (hc0 : c.aux_sym_181 = 0) {ε : ℝ}
    (hε : dist (x ⊞₂ aux_sym_9505 w.A.toAuxStruct53 B) (c ⊞₂ aux_sym_9505 w.A.toAuxStruct53 B) ≤ ε) :
    aux_sym_6129 (D₁.aux_sym_228.aux_sym_347 ((s : ℚ), 1)) x ≤ aux_sym_6129 (D.aux_sym_228.aux_sym_347 ((s : ℚ), 1)) c +
      aux_sym_2804 x * ((∑ u, δ₁ u + 14 * K)) + aux_sym_2804 c * (K * (δ₀ + 2)) +
      (aux_sym_2804 (D₁.aux_sym_228.aux_sym_347 ((s : ℚ), 1)) + ((∑ u, δ₁ u + 14 * K))) * ε := by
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
  have aux_sym_2202 : AuxNs207.auxDef_4804 ν (s, 1) := ⟨by simp, fun v => by simpa using sub_ne_zero.2 (hs v)⟩
  have hp0 : ((s : ℚ), (1 : ℚ)) ≠ 0 := fun h => one_ne_zero (congrArg Prod.snd h)
  have aux_sym_1264 : dist ((AuxNs207.auxDef_7061 hν (fun u => b u ⊞₂ a u) (R₁ + R₀) h_step_44237).aux_sym_228.aux_sym_347 ((s : ℚ), 1))
      ((AuxNs207.auxDef_7061 hν b R₁ hib).aux_sym_228.aux_sym_347 ((s : ℚ), 1) ⊞₂ (AuxNs207.auxDef_7061 hν a R₀ hia).aux_sym_228.aux_sym_347 ((s : ℚ), 1)) ≤
        10 * K := by
    simpa using AuxNs207.dist_le_lem_100 hν aux_sym_2202 h_step_10233 hib hia h_step_44237 hfb aux_sym_8343
  set F₁ := D₁.aux_sym_228.aux_sym_347 ((s : ℚ), 1) with hF₁
  set F := D.aux_sym_228.aux_sym_347 ((s : ℚ), 1) with hF
  set F₂ := (AuxNs207.auxDef_7061 hν (fun u => b u ⊞₂ a u) (R₁ + R₀) h_step_44237).aux_sym_228.aux_sym_347 ((s : ℚ), 1) with hF₂
  set F' := (AuxNs207.auxDef_7061 hν b R₁ hib).aux_sym_228.aux_sym_347 ((s : ℚ), 1) with hF'
  set F₀ := (AuxNs207.auxDef_7061 hν a R₀ hia).aux_sym_228.aux_sym_347 ((s : ℚ), 1) with hF₀
  set y := aux_sym_9505 w.A.toAuxStruct53 B with hy
  have h12 : dist F₁ F₂ ≤ ∑ u, δ₁ u + 4 * K := by
    have hd := aux_sym_10033.dist_sum_le_lem_20 D₁ (AuxNs207.auxDef_7061 hν (fun u => b u ⊞₂ a u) (R₁ + R₀) h_step_44237)
      (by rw [aux_eq_lem_2199]; funext u; exact h_step_11832 u) ((s : ℚ), 1) hp0
    have hl : ∀ u, dist (D₁.z u) ((AuxNs207.auxDef_7061 hν (fun u => b u ⊞₂ a u) (R₁ + R₀) h_step_44237).z u) ≤ δ₁ u + 4 := by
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
    have hd := aux_sym_10033.dist_sum_le_lem_20 (AuxNs207.auxDef_7061 hν a R₀ hia) D
      (by rw [aux_eq_lem_2199]; funext u; exact (h_step_5815 u).symm) ((s : ℚ), 1) hp0
    have hl : ∀ u, dist ((AuxNs207.auxDef_7061 hν a R₀ hia).z u) (D.z u) ≤ δ₀ + 2 := by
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
  have h_step_21454 : aux_sym_34 B F' := aux_lem_28694 hν b R₁ hib hfb hp0
  have h_step_44141 : aux_sym_34 Z F₀ := aux_lem_28694 hν a R₀ hia aux_sym_8343 hp0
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


theorem aux_le_lem_3896 {k K a ε σ' T e₀ M Θ c aux_sym_8270 h_step_46425 S sM D : ℝ}
    (hk : 1 ≤ k) (hK0 : 0 ≤ K) (hK : K ≤ k + 1) (ha0 : 0 ≤ a) (h_step_22780 : a ≤ T) (ha : a ≤ 2 * (sM * Θ))
    (hA1 : sM * Θ ≤ M * Θ ^ 2) (hA2 : sM * Θ ≤ sM * Θ ^ 2) (h_step_50085 : 0 ≤ M * Θ ^ 2) (h_step_51023 : 0 ≤ sM * Θ ^ 2)
    (hc : 200 ≤ c) (hε0 : 0 ≤ ε) (aux_sym_3785 : ε ≤ 1) (hσ : 1 ≤ σ') (hT : 100 ≤ T) (he₀ : 0 ≤ e₀)
    (hD0 : 0 ≤ D) (aux_sym_1621 : D ≤ 5) (h_step_55042 : 0 ≤ aux_sym_8270) (hnx : aux_sym_8270 ≤ a + ε) (hS : S ≤ K + D * k * σ' * ε)
    (h_step_27243 : h_step_46425 ≤ S + 3 * k * σ' * T) :
    aux_sym_8270 * (S + 14 * K) + a * (K * (e₀ + 2)) + (h_step_46425 + (S + 14 * K)) * ε ≤
      c * Θ ^ 2 * (M * k + (k + 1) * e₀ * sM) / 2 + k * σ' * (3 * T ^ 2 * ε) := by
  have aux_sym_6142 : 0 ≤ k := by linarith
  have h_step_41279 : 0 ≤ σ' := by linarith
  have aux_sym_4786 : 0 ≤ T := by linarith
  have hP : 0 ≤ k * σ' * ε := by positivity
  have hK2 : K ≤ 2 * k := by linarith
  have h_step_10873 : aux_sym_8270 * (S + 14 * K) ≤ aux_sym_8270 * (15 * K + D * (k * σ' * ε)) :=
    mul_le_mul_of_nonneg_left (by linarith) h_step_55042
  have h_step_39516 : aux_sym_8270 * (15 * K + D * (k * σ' * ε)) ≤ (a + ε) * (15 * K + D * (k * σ' * ε)) :=
    mul_le_mul_of_nonneg_right hnx (by positivity)
  have f1 : D * (k * σ' * ε) * a ≤ 5 * (k * σ' * ε) * T :=
    mul_le_mul (mul_le_mul_of_nonneg_right aux_sym_1621 hP) h_step_22780 ha0 (by positivity)
  have f2 : D * (k * σ' * ε) * ε ≤ 5 * (k * σ' * ε) * 1 :=
    mul_le_mul (mul_le_mul_of_nonneg_right aux_sym_1621 hP) aux_sym_3785 hε0 (by positivity)
  have aux_sym_2616 : K * ε ≤ 2 * k * σ' * ε := by
    have h1 : K * ε ≤ 2 * k * ε := mul_le_mul_of_nonneg_right hK2 hε0
    have h2 : 2 * k * ε * 1 ≤ 2 * k * ε * σ' := mul_le_mul_of_nonneg_left hσ (by positivity)
    linarith
  have aux_sym_9157 : K * a ≤ 2 * k * (2 * (sM * Θ)) := mul_le_mul hK2 ha ha0 (by positivity)
  have aux_sym_3991 : K * e₀ * a ≤ (k + 1) * e₀ * (2 * (sM * Θ)) :=
    mul_le_mul (mul_le_mul_of_nonneg_right hK he₀) ha ha0 (by positivity)
  have aux_sym_2362 : k * (sM * Θ) ≤ k * (M * Θ ^ 2) := mul_le_mul_of_nonneg_left hA1 aux_sym_6142
  have aux_sym_6272 : (k + 1) * e₀ * (sM * Θ) ≤ (k + 1) * e₀ * (sM * Θ ^ 2) :=
    mul_le_mul_of_nonneg_left hA2 (by positivity)
  have aux_sym_1203 : 200 * (k * (M * Θ ^ 2)) ≤ c * (k * (M * Θ ^ 2)) :=
    mul_le_mul_of_nonneg_right hc (by positivity)
  have aux_sym_8625 : 200 * ((k + 1) * e₀ * (sM * Θ ^ 2)) ≤ c * ((k + 1) * e₀ * (sM * Θ ^ 2)) :=
    mul_le_mul_of_nonneg_right hc (by positivity)
  have aux_sym_3508 : k * σ' * ε * (8 * T + 77) ≤ k * σ' * ε * T ^ 2 :=
    mul_le_mul_of_nonneg_left (by nlinarith) hP
  have h_step_31304 : h_step_46425 * ε ≤ (S + 3 * k * σ' * T) * ε := mul_le_mul_of_nonneg_right h_step_27243 hε0
  have h_step_49911 : S * ε ≤ (K + D * k * σ' * ε) * ε := mul_le_mul_of_nonneg_right hS hε0
  have hX1 : 0 ≤ k * (M * Θ ^ 2) := mul_nonneg aux_sym_6142 h_step_50085
  have hX2 : 0 ≤ (k + 1) * e₀ * (sM * Θ ^ 2) := by positivity
  have h_step_31342 : 0 ≤ k * σ' * ε * T ^ 2 := by positivity
  linarith [h_step_10873, h_step_39516, f1, f2, aux_sym_2616, aux_sym_9157, aux_sym_3991, aux_sym_2362, aux_sym_6272, aux_sym_1203, aux_sym_8625, aux_sym_3508, h_step_31304, h_step_49911]

end aux_sym_10207.AuxNs124.MeasureDistNs21
