module
public import Proofs.Measure.MeasureDistNnrealLe4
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

namespace aux_sym_10207.AuxNs5031

open aux_sym_9833 aux_sym_4249 aux_sym_4249.aux_sym_1256 aux_sym_10020 aux_sym_10207.aux_sym_5838 aux_sym_10207.AuxNs124

theorem aux_lem_6663 {w : aux_sym_9833.AuxNs1686} {Γ : Type} {Z : aux_sym_1797 → Γ} {y : w.A.M.F} (h : aux_sym_34 Z y) (A : ℕ) :
    aux_sym_34 Z (aux_sym_10033.aux_decl_664 A y) := by
  intro g hg
  have e : g • y = y := h g hg
  rw [AuxStruct53.aux_eq_lem_22] at e ⊢
  calc w.A.toAuxStruct53.aux_sym_192 g (aux_sym_10033.aux_decl_664 A y) = aux_sym_10033.aux_decl_664 A (w.A.toAuxStruct53.aux_sym_192 g y) :=
        AuxNs1811.aux_eq_lem_7620 _ _ A _
    _ = aux_sym_10033.aux_decl_664 A y := by rw [e]

theorem aux_lem_24645 {w : aux_sym_9833.AuxNs1686} {Γ : Type} {Z : aux_sym_1797 → Γ} {y : w.A.M.F} (h : aux_sym_34 Z y) : aux_sym_34 Z y.aux_sym_2728 := by
  intro g hg
  have e : g • y = y := h g hg
  rw [AuxStruct53.aux_eq_lem_22] at e ⊢
  show w.A.toAuxStruct53.aux_sym_192 g (y.aux_sym_366 (-y.aux_sym_181)) = y.aux_sym_366 (-y.aux_sym_181)
  rw [AuxStruct53.aux_eq_lem_2644, e]

theorem aux_eq_lem_2199 {w : aux_sym_9833.AuxNs1686} {K : ℕ} {ν : Fin K → ℤ} (hν : Function.Injective ν)
    (y : Fin K → w.A.M.F) (R : ℕ) (hy : ∀ u, aux_sym_10033.AuxNs2652 (y u) R) :
    (AuxNs207.auxDef_7061 hν y R hy).g = fun u => aux_sym_3825 (ν u) := by
  funext u
  ext i j
  fin_cases i <;> fin_cases j <;> simp [AuxNs207.auxDef_7061, matrixDetDef_15, AuxNs207.aux_sym_439, aux_sym_3825, aux_sym_9362]

theorem aux_lem_28694 {w : aux_sym_9833.AuxNs1686} {K : ℕ} {ν : Fin K → ℤ} (hν : Function.Injective ν) {Γ : Type}
    {Z : aux_sym_1797 → Γ} (y : Fin K → w.A.M.F) (R : ℕ) (hy : ∀ u, aux_sym_10033.AuxNs2652 (y u) R) (aux_sym_5944 : ∀ u, aux_sym_34 Z (y u))
    {p : ℚ × ℚ} (hp : p ≠ 0) : aux_sym_34 Z ((AuxNs207.auxDef_7061 hν y R hy).aux_sym_228.aux_sym_347 p) := by
  intro g hg
  have e : (fun u => g • y u) = y := funext fun u => aux_sym_5944 u g hg
  have hgy : ∀ u, aux_sym_10033.AuxNs2652 (g • y u) R := fun u => by rw [aux_sym_5944 u g hg]; exact hy u
  have h := aux_sym_10207.MeasureMatrixNs45.eq_of_matrix_det_lem_2 (fun u => AuxNs207.aux_sym_439 (ν u)) (fun u => AuxNs207.det_lem_46 (ν u))
    (AuxNs207.aux_lem_11125 hν) g y R hy hgy hp
  have key : ∀ (y' : Fin K → w.A.M.F) (h' : ∀ u, aux_sym_10033.AuxNs2652 (y' u) R), y' = y →
      (matrixDetDef_15 (fun u => AuxNs207.aux_sym_439 (ν u)) (fun u => AuxNs207.det_lem_46 (ν u)) (AuxNs207.aux_lem_11125 hν) y' R h').aux_sym_228.aux_sym_347 p =
        (matrixDetDef_15 (fun u => AuxNs207.aux_sym_439 (ν u)) (fun u => AuxNs207.det_lem_46 (ν u)) (AuxNs207.aux_lem_11125 hν) y R hy).aux_sym_228.aux_sym_347 p := by
    rintro y' h' rfl
    rfl
  rw [key _ hgy e] at h
  exact h.symm

theorem aux_le_lem_5766 {w : aux_sym_9833.AuxNs1686} {K : ℕ} {ν : Fin K → ℤ} (hν : Function.Injective ν) {s : ℤ}
    (hs : ∀ u, s ≠ ν u) {Γ Δ : Type} [Fintype Γ] [Fintype Δ] {B : aux_sym_1797 → Γ} {Z : aux_sym_1797 → Δ} (h_step_10233 : AuxNs2909 (aux_sym_352 B Z))
    (D D₁ : aux_sym_10033.AuxStruct29 w.A.M K) (h_step_5815 : ∀ u, D.g u = aux_sym_3825 (ν u)) (h_step_11832 : ∀ u, D₁.g u = aux_sym_3825 (ν u))
    (P Q : Fin K → w.A.M.F) (hP : ∀ u, aux_sym_34 Z (P u)) (hQ : ∀ u, aux_sym_34 B (Q u)) {δ₀ δ₁ : ℝ}
    (h0 : ∀ u, dist (D.z u) (P u) ≤ δ₀) (h1 : ∀ u, dist (D₁.z u) (P u ⊞₂ Q u) ≤ δ₁)
    (x c : w.A.M.F) (h_step_12891 : aux_sym_34 Z c) (hc0 : c.aux_sym_181 = 0) {ε : ℝ}
    (hε : dist (x ⊞₂ aux_sym_9505 w.A.toAuxStruct53 B) (c ⊞₂ aux_sym_9505 w.A.toAuxStruct53 B) ≤ ε) :
    aux_sym_6129 (D₁.aux_sym_228.aux_sym_347 ((s : ℚ), 1)) x ≤ aux_sym_6129 (D.aux_sym_228.aux_sym_347 ((s : ℚ), 1)) c +
      aux_sym_2804 x * (K * (δ₁ + 4) + 10 * K) + aux_sym_2804 c * (K * (δ₀ + 2)) +
      (aux_sym_2804 (D₁.aux_sym_228.aux_sym_347 ((s : ℚ), 1)) + (K * (δ₁ + 4) + 10 * K)) * ε := by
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
  have h12 : dist F₁ F₂ ≤ K * (δ₁ + 4) := by
    have hd := aux_sym_10033.dist_sum_le_lem_20 D₁ (AuxNs207.auxDef_7061 hν (fun u => b u ⊞₂ a u) (R₁ + R₀) h_step_44237)
      (by rw [aux_eq_lem_2199]; funext u; exact h_step_11832 u) ((s : ℚ), 1) hp0
    have hl : ∀ u, dist (D₁.z u) ((AuxNs207.auxDef_7061 hν (fun u => b u ⊞₂ a u) (R₁ + R₀) h_step_44237).z u) ≤ δ₁ + 4 := by
      intro u
      show dist (D₁.z u) (b u ⊞₂ a u) ≤ δ₁ + 4
      have e1 := dist_triangle (D₁.z u) (P u ⊞₂ Q u) (b u ⊞₂ a u)
      have e2 := aux_sym_10020.dist_lem_19 (P u) (Q u) (a u) (b u)
      rw [aux_sym_10020.aux_sym_7494 (b u) (a u)] at e1 ⊢
      linarith [h1 u, ha u, hb u]
    calc dist F₁ F₂ ≤ _ := hd
      _ ≤ ∑ _u : Fin K, (δ₁ + 4) := Finset.sum_le_sum fun u _ => hl u
      _ = K * (δ₁ + 4) := by rw [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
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
  have hz : dist F₁ z₂ ≤ K * (δ₁ + 4) + 10 * K := by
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
  have h_step_48525 : aux_sym_6129 F₁ x ≤ aux_sym_6129 z₂ x + aux_sym_2804 x * (K * (δ₁ + 4) + 10 * K) := by
    have e := aux_sym_10020.aux_le_lem_3977 x F₁ z₂
    rw [aux_sym_10020.aux_sym_876 x F₁, aux_sym_10020.aux_sym_876 x z₂] at e
    have e' := mul_le_mul_of_nonneg_left hz (aux_sym_6881 x)
    linarith [le_abs_self (aux_sym_6129 F₁ x - aux_sym_6129 z₂ x)]
  have h7 : aux_sym_6129 F₀ c ≤ aux_sym_6129 F c + aux_sym_2804 c * (K * (δ₀ + 2)) := by
    have e := aux_sym_10020.aux_le_lem_3977 c F₀ F
    rw [aux_sym_10020.aux_sym_876 c F₀, aux_sym_10020.aux_sym_876 c F] at e
    have e' := mul_le_mul_of_nonneg_left h_step_2019 (aux_sym_6881 c)
    linarith [le_abs_self (aux_sym_6129 F₀ c - aux_sym_6129 F c)]
  have h_step_21241 : aux_sym_2804 z₂ ≤ aux_sym_2804 F₁ + (K * (δ₁ + 4) + 10 * K) := by
    have e := AuxNs423.dist_le_lem_234 z₂ F₁
    rw [dist_comm] at e
    linarith
  have h_step_256 := mul_le_mul_of_nonneg_right h_step_21241 hε0
  linarith

theorem sum_le_lem_31 {A : aux_sym_279} {k : ℕ} (D : aux_sym_10033.AuxStruct29 A.M k) {p : ℚ × ℚ} (hp : p ≠ 0) :
    aux_sym_2804 (D.aux_sym_228.aux_sym_347 p) ≤ ∑ v, aux_sym_2804 (D.z v) := by
  let D' : aux_sym_10033.AuxStruct29 A.M k :=
    { g := D.g, det := D.det, aux_sym_6434 := D.aux_sym_6434, z := fun _ => 0, R := fun _ => 0,
      int := fun _ => aux_sym_1256.AuxNs6519.aux_lem_8914 }
  have h_step_10213 : D'.aux_sym_5734 = 0 := by simp [aux_sym_10033.AuxStruct29.aux_sym_5734, D']
  have hm : aux_sym_127 (A.M.Sub Unit) = 1 := aux_sym_1256.aux_eq_lem_4943 A
  have h_step_46732 : aux_sym_2804 (D'.aux_sym_228.aux_sym_347 p).aux_sym_2728 ≤ 0 := by
    have h := AuxNs4796.aux_le_lem_2853 (D'.aux_lem_3719 hp)
    rwa [h_step_10213, Nat.cast_zero] at h
  have h_step_47938 : (D'.aux_sym_228.aux_sym_347 p).aux_sym_181 = 0 := by
    rw [D'.sum_eq_lem_765 hp]
    simp [D', aux_sym_6440.aux_sym_8397]
  have hsq := aux_sym_6440.aux_eq_lem_10909 hm (D'.aux_sym_228.aux_sym_347 p)
  have h0 : aux_sym_2804 (D'.aux_sym_228.aux_sym_347 p) = 0 := by
    have hc0 : aux_sym_2804 (D'.aux_sym_228.aux_sym_347 p).aux_sym_2728 = 0 := le_antisymm h_step_46732 (aux_sym_6881 _)
    rw [hc0, h_step_47938] at hsq
    have h2 : aux_sym_2804 (D'.aux_sym_228.aux_sym_347 p) ^ 2 = 0 := by linarith only [hsq]
    exact pow_eq_zero_iff (n := 2) (by norm_num) |>.1 h2
  have hd := aux_sym_10033.dist_sum_le_lem_20 D D' rfl p hp
  calc aux_sym_2804 (D.aux_sym_228.aux_sym_347 p) ≤ dist (D.aux_sym_228.aux_sym_347 p) (D'.aux_sym_228.aux_sym_347 p) + aux_sym_2804 (D'.aux_sym_228.aux_sym_347 p) := aux_sym_1256.AuxNs4126.dist_le_lem_343 _ _
    _ ≤ ∑ v, dist (D.z v) (D'.z v) := by rw [h0]; linarith only [hd]
    _ = ∑ v, aux_sym_2804 (D.z v) := rfl

theorem aux_le_lem_1798 {w : aux_sym_9833.AuxNs1686} (a b : w.A.M.F) : aux_sym_2804 (a ⊞₂ b) ≤ aux_sym_2804 a + aux_sym_2804 b := by
  have h := aux_sym_10020.dist_lem_19 a b 0 0
  rw [aux_sym_10020.aux_sym_4274] at h
  exact h

theorem dist_le_lem_333 {w : aux_sym_9833.AuxNs1686} (x c y : w.A.M.F) : aux_sym_2804 x ≤ aux_sym_2804 c + dist (x ⊞₂ y) (c ⊞₂ y) := by
  have h1 : aux_sym_2804 x = dist y (x ⊞₂ y) := by rw [aux_sym_10020.aux_sym_7494 x y, aux_sym_10020.dist_eq_lem_127]
  have h2 : aux_sym_2804 c = dist y (c ⊞₂ y) := by rw [aux_sym_10020.aux_sym_7494 c y, aux_sym_10020.dist_eq_lem_127]
  have h3 := dist_triangle y (c ⊞₂ y) (x ⊞₂ y)
  rw [dist_comm (c ⊞₂ y)] at h3
  linarith

theorem dist_le_lem_276 {w : aux_sym_9833.AuxNs1686} {x p : w.A.M.F} {A : ℕ} (hp : aux_sym_740 p (A : ℝ)) {e : ℝ}
    (h : dist x p ≤ e) : dist (aux_sym_10033.aux_decl_664 A x) x ≤ 2 * e + 1 := by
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
  have h3 := dist_triangle (aux_sym_10033.aux_decl_664 A x) (x.aux_decl_133 (A : ℝ≥0)) p
  have h4 := dist_triangle (aux_sym_10033.aux_decl_664 A x) p x
  rw [dist_comm (aux_sym_10033.aux_decl_664 A x) (x.aux_decl_133 _)] at h3
  rw [dist_comm p x] at h4
  linarith

end aux_sym_10207.AuxNs5031
