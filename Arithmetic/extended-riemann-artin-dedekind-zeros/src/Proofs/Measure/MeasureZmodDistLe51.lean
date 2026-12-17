module

public import Proofs.Measure.MeasureZmodPrime83
public import Proofs.Measure.MeasureZmodDistLe62
public import Proofs.Measure.MeasureZmodPrimeNeZero6
public import Proofs.Measure.MeasureZmodLogLe2
public import Proofs.Measure.MeasureZmodDist45

@[expose] public section

open MeasureTheory
open scoped NNReal BigOperators

noncomputable section

namespace aux_sym_10207.AuxNs4430

open aux_sym_9833 aux_sym_4249 aux_sym_4249.aux_sym_1256 aux_sym_10020

private theorem aux_le_lem_1798 {Y : Type*} [MetricSpace Y] [aux_sym_10020 Y] [AuxNs355 Y] (x y : Y) :
    aux_sym_2804 (x ⊞₂ y) ≤ aux_sym_2804 x + aux_sym_2804 y := by
  have h1 := dist_triangle (x ⊞₂ y) x 0
  have h2 : dist (x ⊞₂ y) x = aux_sym_2804 y := by rw [dist_comm, dist_eq_lem_127]
  have h3 : aux_sym_2804 (x ⊞₂ y) = dist (x ⊞₂ y) 0 := rfl
  have h4 : aux_sym_2804 x = dist x 0 := rfl
  linarith

private theorem le_of_dist_lem_30 {Y : Type*} [MetricSpace Y] [aux_sym_10020 Y] {a b : Y} {δ : ℝ}
    (h : dist a b ≤ δ) : |aux_sym_2804 a ^ 2 - aux_sym_2804 b ^ 2| ≤ δ * (2 * aux_sym_2804 a + δ) := by
  have h1 : |aux_sym_2804 a - aux_sym_2804 b| ≤ δ := (abs_dist_sub_le a b 0).trans h
  have ha := aux_sym_6881 a
  have hb := aux_sym_6881 b
  have hδ : 0 ≤ δ := (abs_nonneg _).trans h1
  rw [show aux_sym_2804 a ^ 2 - aux_sym_2804 b ^ 2 = (aux_sym_2804 a - aux_sym_2804 b) * (aux_sym_2804 a + aux_sym_2804 b) by ring, abs_mul,
    abs_of_nonneg (by positivity : 0 ≤ aux_sym_2804 a + aux_sym_2804 b)]
  have h2 : aux_sym_2804 a + aux_sym_2804 b ≤ 2 * aux_sym_2804 a + δ := by linarith [(abs_le.1 h1).1]
  exact mul_le_mul h1 h2 (by positivity) hδ

private theorem aux_lem_26498 {T e δ ε : ℝ} (hT : 100 ≤ T) (he : e ≤ (T ^ 4)⁻¹) (aux_sym_6035 : 0 ≤ δ)
    (hδ : δ ≤ (T ^ 4)⁻¹) (hε : ε ≤ (T ^ 4)⁻¹) :
    100 * e * T + 2 * (ε + 100 * e * T) + δ * (6 * √T + δ) ≤ 1 / T ∧ 200 * e * T + √T * δ ≤ 1 / T := by
  have aux_sym_4786 : 0 < T := by linarith
  set y := (T ^ 4)⁻¹ with hy
  have hy0 : 0 < y := by positivity
  have hyT : y * T = (T ^ 3)⁻¹ := by
    rw [hy, show T ^ 4 = T ^ 3 * T by ring, mul_inv, mul_assoc, inv_mul_cancel₀ aux_sym_4786.ne', mul_one]
  have h_step_2030 : 309 * (T ^ 3)⁻¹ ≤ 1 / T := by
    rw [one_div, ← div_eq_mul_inv, div_le_iff₀ (by positivity), show T⁻¹ * T ^ 3 = T ^ 2 by
      field_simp]
    nlinarith
  have h_step_53037 : √T ≤ T := by
    rw [Real.sqrt_le_left (by linarith)]
    nlinarith
  have h_step_13103 := Real.sqrt_nonneg T
  have h1 : e * T ≤ y * T := mul_le_mul_of_nonneg_right he aux_sym_4786.le
  have hy1 : y ≤ y * T := le_mul_of_one_le_right hy0.le (by linarith)
  have h_step_17688 : y * y ≤ y * T := mul_le_mul_of_nonneg_left (by
    have : y ≤ 1 := by rw [hy]; exact inv_le_one_of_one_le₀ (one_le_pow₀ (by linarith))
    linarith) hy0.le
  have h3 : δ * (6 * √T + δ) ≤ y * (6 * T + y) :=
    mul_le_mul hδ (by linarith) (by positivity) hy0.le
  have h4 : √T * δ ≤ T * y := mul_le_mul h_step_53037 hδ aux_sym_6035 aux_sym_4786.le
  constructor <;> nlinarith

private theorem le_of_zmod_dist_lem_5 {w : aux_sym_9833.AuxNs1686} {s : AuxStruct286} {Q₀ q : ℕ} [NeZero Q₀] [NeZero q] {a : ℕ → ℝ → ℝ≥0}
    (J₀ : w.AuxNs3805 s Q₀ a) (B₀ : aux_sym_1797 → ZMod Q₀) (X : aux_sym_1797 → ZMod q) (hBX : AuxNs2909 (aux_sym_352 B₀ X))
    (h_step_3981 : (q : ℝ) ≤ Q₀) (aux_sym_5417 : Real.log Q₀ ≤ s.T / 2) {δ ε : ℝ}
    (hd : dist (J₀.Y (aux_sym_76 B₀ (aux_sym_1850 X)) ⊞₂ aux_sym_9505 w.A.toAuxStruct53 B₀)
      (aux_decl_921 X (J₀.Y (aux_sym_76 B₀ (aux_sym_1850 X)) ⊞₂ aux_sym_9505 w.A.toAuxStruct53 B₀) ⊞₂ aux_sym_9505 w.A.toAuxStruct53 B₀) ≤ δ)
    (h_step_19489 : aux_sym_6129 (J₀.Y (aux_sym_76 B₀ (aux_sym_1850 X))) (aux_sym_9505 w.A.toAuxStruct53 B₀) ≤ ε) (hε : 0 ≤ ε) :
    |aux_sym_2804 (aux_decl_921 X (J₀.Y (aux_sym_76 B₀ (aux_sym_1850 X)) ⊞₂ aux_sym_9505 w.A.toAuxStruct53 B₀)) ^ 2 - integralNnrealFinsetDef s.n a a| ≤
        100 * s.e * s.T + 2 * (ε + 100 * s.e * s.T) + δ * (6 * √s.T + δ) ∧
      integralNnrealFinsetDef_3 s.n a - 200 * s.e * s.T - √s.T * δ ≤
        aux_sym_6129 (aux_decl_921 X (J₀.Y (aux_sym_76 B₀ (aux_sym_1850 X)) ⊞₂ aux_sym_9505 w.A.toAuxStruct53 B₀)) (aux_sym_9505 w.A.toAuxStruct53 X) ∧
      aux_sym_6129 (aux_decl_921 X (J₀.Y (aux_sym_76 B₀ (aux_sym_1850 X)) ⊞₂ aux_sym_9505 w.A.toAuxStruct53 B₀)) (aux_sym_9505 w.A.toAuxStruct53 X) ≤
        aux_sym_6129 (J₀.Y (aux_sym_76 B₀ (aux_sym_1850 X)) ⊞₂ aux_sym_9505 w.A.toAuxStruct53 B₀) (aux_sym_9505 w.A.toAuxStruct53 X) + √s.T * δ := by
  obtain ⟨hB, hX, hi⟩ := aux_sym_3104.1 hBX
  obtain ⟨hV, h_step_39105⟩ : AuxNs2909 (aux_sym_76 B₀ (aux_sym_1850 X)) ∧ Indep (aux_sym_76 B₀ (aux_sym_1850 X)) X :=
    Indep.aux_sym_4519 hB hi fun c => Equiv.addRight (((c.val : ℕ) : ℤ) : ZMod Q₀)
  set V := aux_sym_76 B₀ (aux_sym_1850 X) with h_step_49860
  set u := J₀.Y V ⊞₂ aux_sym_9505 w.A.toAuxStruct53 B₀ with hu
  set ζ := aux_decl_921 X u with hζ
  have hT := s.aux_sym_5686
  have aux_sym_4786 : 0 < s.T := by linarith
  have h_step_53037 := Real.sqrt_nonneg s.T
  have hsq : √s.T ^ 2 = s.T := Real.sq_sqrt aux_sym_4786.le
  have he := s.aux_sym_1729
  have hδ : 0 ≤ δ := dist_nonneg.trans hd
  have h_step_14151 : H B₀ = Real.log Q₀ := by rw [AuxNs2909.H hB, ZMod.card]
  have h_step_37984 : H X = Real.log q := by rw [AuxNs2909.H hX, ZMod.card]
  have aux_sym_1386 : (1 : ℝ) ≤ q := by exact_mod_cast NeZero.one_le
  have h_step_31768 : 0 ≤ Real.log q := Real.log_nonneg aux_sym_1386
  have h_step_13779 : Real.log q ≤ Real.log Q₀ := Real.log_le_log (by linarith) h_step_3981
  have hnB : aux_sym_2804 (aux_sym_9505 w.A.toAuxStruct53 B₀) ^ 2 = Real.log Q₀ := by rw [aux_eq_lem_12804 hB.1, h_step_14151]
  have h_step_42654 : aux_sym_2804 (aux_sym_9505 w.A.toAuxStruct53 X) ^ 2 = Real.log q := by rw [aux_eq_lem_12804 hX.1, h_step_37984]
  have h_step_33648 : aux_sym_34 X ζ := (dist_le_lem_121 (aux_lem_5172 X).1 (aux_lem_5172 X).2 u).1
  have h_step_23433 : aux_sym_6129 (aux_sym_9505 w.A.toAuxStruct53 B₀) ζ = 0 := by
    have h := (dist_eq_lem_155 hi (aux_lem_13361 hB.1) aux_sym_4366.aux_sym_610 (by rw [aux_sym_4274]; exact aux_lem_13361 hB.1)
      (aux_sym_9660 hB.1) ((aux_lem_5172 B₀).1.zero) ((aux_lem_5172 X).1.zero) h_step_33648).2.1
    simpa using h
  have hcomm : ζ ⊞₂ aux_sym_9505 w.A.toAuxStruct53 B₀ = aux_sym_9505 w.A.toAuxStruct53 B₀ ⊞₂ ζ := aux_sym_7494 _ _
  have h_step_48198 : aux_sym_2804 (aux_sym_9505 w.A.toAuxStruct53 B₀ ⊞₂ ζ) ^ 2 = Real.log Q₀ + aux_sym_2804 ζ ^ 2 := by
    rw [aux_eq_lem_15214, h_step_23433, hnB]; ring
  have h_step_13830 : aux_sym_2804 u ^ 2 = aux_sym_2804 (J₀.Y V) ^ 2 + Real.log Q₀ + 2 * aux_sym_6129 (J₀.Y V) (aux_sym_9505 w.A.toAuxStruct53 B₀) := by
    rw [hu, aux_eq_lem_15214, hnB]
  have hd' : dist u (aux_sym_9505 w.A.toAuxStruct53 B₀ ⊞₂ ζ) ≤ δ := by rw [← hcomm]; exact hd
  have hr := le_of_dist_lem_30 hd'
  rw [h_step_48198] at hr
  have aux_sym_5952 := J₀.le_of_nnreal_lem_24 w hV
  have h_step_6023 := J₀.aux_sym_9458 w hV
  have aux_sym_8976 := J₀.aux_le_lem_8864 w hV hB.1 (by rw [h_step_14151]; linarith)
  have h_step_6435 : aux_sym_2804 (aux_sym_9505 w.A.toAuxStruct53 B₀) ≤ √s.T := by
    rw [← Real.sqrt_sq (aux_sym_6881 _), hnB]; exact Real.sqrt_le_sqrt (by linarith)
  have h_step_26643 : aux_sym_2804 (aux_sym_9505 w.A.toAuxStruct53 X) ≤ √s.T := by
    rw [← Real.sqrt_sq (aux_sym_6881 _), h_step_42654]; exact Real.sqrt_le_sqrt (by linarith)
  have h_step_51652 : aux_sym_2804 u ≤ 3 * √s.T := by
    have := aux_le_lem_1798 (J₀.Y V) (aux_sym_9505 w.A.toAuxStruct53 B₀)
    rw [← hu] at this
    linarith
  have hr' : |aux_sym_2804 u ^ 2 - (Real.log Q₀ + aux_sym_2804 ζ ^ 2)| ≤ δ * (6 * √s.T + δ) :=
    hr.trans (mul_le_mul_of_nonneg_left (by linarith) hδ)
  refine ⟨?_, ?_, ?_⟩
  · rw [abs_le] at aux_sym_5952 hr' ⊢
    constructor <;> linarith
  ·
    have hLP : Loc (aux_sym_352 B₀ X) := hBX.1
    have h_step_10666 : aux_sym_9505 w.A.toAuxStruct53 (aux_sym_352 B₀ X) = aux_sym_9505 w.A.toAuxStruct53 B₀ ⊞₂ aux_sym_9505 w.A.toAuxStruct53 X := (aux_sym_9780 hi).1
    have h_step_20162 : aux_sym_9505 w.A.toAuxStruct53 (aux_sym_352 B₀ X) = aux_sym_9505 w.A.toAuxStruct53 V ⊞₂ aux_sym_9505 w.A.toAuxStruct53 X := by
      rw [← (aux_sym_9780 h_step_39105).1]
      refine aux_eq_lem_12077 (fun ω ω' h => ?_) (fun ω ω' h => ?_)
      · simp only [aux_sym_352, Prod.mk.injEq] at h ⊢
        refine ⟨?_, h.2⟩
        have h1 := h.1
        simp only [h_step_49860, aux_sym_76, aux_sym_1850] at h1
        rw [h.2] at h1
        exact add_right_cancel h1
      · simp only [aux_sym_352, Prod.mk.injEq] at h ⊢
        refine ⟨?_, h.2⟩
        simp only [h_step_49860, aux_sym_76, aux_sym_1850]
        rw [h.1, h.2]
    have aux_sym_8200 : aux_sym_6129 (aux_sym_9505 w.A.toAuxStruct53 B₀ ⊞₂ ζ) (aux_sym_9505 w.A.toAuxStruct53 B₀ ⊞₂ aux_sym_9505 w.A.toAuxStruct53 X) = Real.log Q₀ + aux_sym_6129 ζ (aux_sym_9505 w.A.toAuxStruct53 X) := by
      have h2 : AuxNs3846 (aux_sym_9505 w.A.toAuxStruct53 B₀ ⊞₂ aux_sym_9505 w.A.toAuxStruct53 B₀) := by
        have h2' := (aux_lem_13361 (W := w.A.toAuxStruct53) hB.1).smul 2
        have e2 : (2 : ℝ≥0) • aux_sym_9505 w.A.toAuxStruct53 B₀ = aux_sym_9505 w.A.toAuxStruct53 B₀ ⊞₂ aux_sym_9505 w.A.toAuxStruct53 B₀ := by
          rw [show (2 : ℝ≥0) = 1 + 1 by norm_num, ← aux_sym_2792, one_smul]
        rwa [e2] at h2'
      have h := (dist_eq_lem_155 hi (aux_lem_13361 hB.1) (aux_lem_13361 hB.1) h2 (aux_sym_9660 hB.1) (aux_sym_9660 hB.1) h_step_33648 (aux_sym_9660 hX.1)).2.1
      rw [h, aux_sym_2604, hnB]
    have h_step_55255 : aux_sym_6129 (aux_sym_9505 w.A.toAuxStruct53 (aux_sym_352 B₀ X)) (aux_sym_9505 w.A.toAuxStruct53 B₀) = Real.log Q₀ := by
      rw [aux_eq_lem_981 hLP (fun ω ω' h => by simp only [aux_sym_352, Prod.mk.injEq] at h; exact h.1), h_step_14151]
    have hsup : aux_sym_6129 (aux_sym_9505 w.A.toAuxStruct53 (aux_sym_352 B₀ X)) (J₀.Y V) + aux_sym_6129 (aux_sym_9505 w.A.toAuxStruct53 (aux_sym_352 B₀ X)) (aux_sym_9505 w.A.toAuxStruct53 B₀) ≤
        aux_sym_6129 (aux_sym_9505 w.A.toAuxStruct53 (aux_sym_352 B₀ X)) u := aux_lem_27896 _ _ _
    have h_step_55755 := aux_lem_27896 (J₀.Y V) (aux_sym_9505 w.A.toAuxStruct53 V) (aux_sym_9505 w.A.toAuxStruct53 X)
    have eA : aux_sym_6129 (aux_sym_9505 w.A.toAuxStruct53 (aux_sym_352 B₀ X)) (J₀.Y V) = aux_sym_6129 (J₀.Y V) (aux_sym_9505 w.A.toAuxStruct53 V ⊞₂ aux_sym_9505 w.A.toAuxStruct53 X) := by rw [aux_sym_876, h_step_20162]
    have h_step_42243 := J₀.le_of_nnreal_lem_101 w hV
    have hJX := J₀.aux_le_lem_8864 w hV hX.1 (by rw [h_step_37984]; linarith)
    have h_step_38524 : aux_sym_2804 (aux_sym_9505 w.A.toAuxStruct53 (aux_sym_352 B₀ X)) ≤ √s.T := by
      rw [h_step_10666, ← Real.sqrt_sq (aux_sym_6881 _), aux_eq_lem_15214, hnB, h_step_42654, (aux_sym_9780 hi).2]
      exact Real.sqrt_le_sqrt (by linarith)
    have aux_sym_4717 := aux_le_lem_3977 (aux_sym_9505 w.A.toAuxStruct53 (aux_sym_352 B₀ X)) u (aux_sym_9505 w.A.toAuxStruct53 B₀ ⊞₂ ζ)
    have h_step_40248 : |aux_sym_6129 (aux_sym_9505 w.A.toAuxStruct53 (aux_sym_352 B₀ X)) u - aux_sym_6129 (aux_sym_9505 w.A.toAuxStruct53 (aux_sym_352 B₀ X)) (aux_sym_9505 w.A.toAuxStruct53 B₀ ⊞₂ ζ)| ≤ √s.T * δ :=
      aux_sym_4717.trans (mul_le_mul h_step_38524 hd' dist_nonneg h_step_53037)
    have aux_sym_2158 : aux_sym_6129 (aux_sym_9505 w.A.toAuxStruct53 (aux_sym_352 B₀ X)) (aux_sym_9505 w.A.toAuxStruct53 B₀ ⊞₂ ζ) = Real.log Q₀ + aux_sym_6129 ζ (aux_sym_9505 w.A.toAuxStruct53 X) := by
      rw [aux_sym_876, h_step_10666, aux_sym_8200]
    rw [abs_le] at h_step_42243 h_step_40248
    linarith [h_step_42243.1, h_step_40248.1]
  · have h_step_18435 : aux_sym_6129 (aux_sym_9505 w.A.toAuxStruct53 B₀ ⊞₂ ζ) (aux_sym_9505 w.A.toAuxStruct53 X) = aux_sym_6129 ζ (aux_sym_9505 w.A.toAuxStruct53 X) := AuxNs2796.aux_eq_lem_7479 hi (aux_lem_13361 hB.1) (aux_sym_9660 hB.1) h_step_33648 (aux_sym_9660 hX.1)
    have aux_sym_4717 := aux_le_lem_3977 (aux_sym_9505 w.A.toAuxStruct53 X) u (aux_sym_9505 w.A.toAuxStruct53 B₀ ⊞₂ ζ)
    have h_step_40248 : |aux_sym_6129 (aux_sym_9505 w.A.toAuxStruct53 X) u - aux_sym_6129 (aux_sym_9505 w.A.toAuxStruct53 X) (aux_sym_9505 w.A.toAuxStruct53 B₀ ⊞₂ ζ)| ≤ √s.T * δ :=
      aux_sym_4717.trans (mul_le_mul h_step_26643 hd' dist_nonneg h_step_53037)
    rw [aux_sym_876 (aux_sym_9505 w.A.toAuxStruct53 X) u, aux_sym_876 (aux_sym_9505 w.A.toAuxStruct53 X) (aux_sym_9505 w.A.toAuxStruct53 B₀ ⊞₂ ζ), h_step_18435] at h_step_40248
    rw [abs_le] at h_step_40248
    linarith [h_step_40248.1]

private theorem aux_le_lem_5484 {T e δ : ℝ} (hT : 100 ≤ T) (he : e ≤ (T ^ 5)⁻¹) (aux_sym_6035 : 0 ≤ δ)
    (hδ : δ ≤ (T ^ 4)⁻¹) : 100 * e * T ^ 2 + √T * δ ≤ 1 / T := by
  have aux_sym_4786 : 0 < T := by linarith
  have h_step_53037 : √T ≤ T := by
    rw [Real.sqrt_le_left (by linarith)]
    nlinarith
  have h1 : 100 * e * T ^ 2 ≤ 100 * (T ^ 5)⁻¹ * T ^ 2 := by gcongr
  have h2 : √T * δ ≤ T * (T ^ 4)⁻¹ := mul_le_mul h_step_53037 hδ aux_sym_6035 aux_sym_4786.le
  have e1 : 100 * (T ^ 5)⁻¹ * T ^ 2 = 100 / T ^ 3 := by field_simp
  have e2 : T * (T ^ 4)⁻¹ = 1 / T ^ 3 := by field_simp
  have aux_sym_7858 : 101 / T ^ 3 ≤ 1 / T := by
    rw [div_le_div_iff₀ (by positivity) aux_sym_4786]
    nlinarith
  rw [e1] at h1
  rw [e2] at h2
  have : 100 / T ^ 3 + 1 / T ^ 3 = 101 / T ^ 3 := by ring
  linarith

private theorem le_of_zmod_log_lem_14 (w : aux_sym_9833.AuxNs1686) {s : AuxStruct286} {Q₀ q : ℕ} [NeZero Q₀] [NeZero q] {a : ℕ → ℝ → ℝ≥0}
    (J₀ : w.AuxNs3805 s Q₀ a) (B₀ : aux_sym_1797 → ZMod Q₀) (X : aux_sym_1797 → ZMod q) (hBX : AuxNs2909 (aux_sym_352 B₀ X))
    (hq : Real.log q ≤ s.T ^ 2) :
    aux_sym_6129 (J₀.Y (aux_sym_76 B₀ (aux_sym_1850 X)) ⊞₂ aux_sym_9505 w.A.toAuxStruct53 B₀) (aux_sym_9505 w.A.toAuxStruct53 X) ≤
      integralNnrealFinsetDef_3 s.n a + 100 * s.e * s.T ^ 2 := by
  obtain ⟨hB, hX, hi⟩ := aux_sym_3104.1 hBX
  obtain ⟨-, -, hi'⟩ := aux_sym_3104.1 hBX.swap
  have hV : AuxNs2909 (aux_sym_76 B₀ (aux_sym_1850 X)) :=
    (Indep.aux_sym_4519 hB hi fun c => Equiv.addRight (((c.val : ℕ) : ℤ) : ZMod Q₀)).1
  obtain ⟨B, h_step_31667, hoff⟩ := AuxNs2909.aux_lem_17258 hX hi'
  have htop : B.top w.A.toAuxStruct53 = aux_sym_9505 w.A.toAuxStruct53 X := h_step_31667.top
  have h_step_14260 : aux_sym_2804 (B.top w.A.toAuxStruct53) ^ 2 ≤ s.T ^ 2 := by
    rw [htop, aux_eq_lem_12804 hX.1, AuxNs2909.H hX, ZMod.card]
    exact hq
  have h1 := J₀.aux_le_lem_4232 w hV B h_step_14260
  have h_step_19063 : B.top w.A.toAuxStruct53 ⊞₂ B.aux_sym_191 w.A.toAuxStruct53 = 0 := B.aux_sym_2786
  have h2 := aux_lem_27896 (J₀.Y (aux_sym_76 B₀ (aux_sym_1850 X)) ⊞₂ aux_sym_9505 w.A.toAuxStruct53 B₀) (B.top w.A.toAuxStruct53)
    (B.aux_sym_191 w.A.toAuxStruct53)
  rw [h_step_19063, aux_eq_zero_lem_235, htop] at h2
  have h3 := aux_lem_27896 (B.aux_sym_191 w.A.toAuxStruct53) (J₀.Y (aux_sym_76 B₀ (aux_sym_1850 X))) (aux_sym_9505 w.A.toAuxStruct53 B₀)
  have h4 : aux_sym_6129 (aux_sym_9505 w.A.toAuxStruct53 B₀) (B.aux_sym_191 w.A.toAuxStruct53) = 0 := by
    have hk : aux_sym_6440.AuxNs5301 (B.top w.A.toAuxStruct53) (B.aux_sym_191 w.A.toAuxStruct53) (aux_sym_9505 w.A.toAuxStruct53 B₀) :=
      aux_sym_788.aux_lem_1993 (aux_sym_34.aux_sym_90 (aux_sym_9660 hB.1) hoff)
    have h5 := (aux_sym_6440.aux_sym_9799.aux_sym_6701 B.aux_sym_2786 _).1 hk
    have h0 : aux_sym_6129 (aux_sym_9505 w.A.toAuxStruct53 B₀) (aux_sym_9505 w.A.toAuxStruct53 X) = 0 := (aux_sym_9780 hi).2
    rw [htop] at h5
    linarith
  rw [aux_sym_876 (B.aux_sym_191 w.A.toAuxStruct53) (J₀.Y (aux_sym_76 B₀ (aux_sym_1850 X))),
    aux_sym_876 (B.aux_sym_191 w.A.toAuxStruct53) (aux_sym_9505 w.A.toAuxStruct53 B₀), h4,
    aux_sym_876 (B.aux_sym_191 w.A.toAuxStruct53)] at h3
  linarith

theorem zmod_log_le_lem_23 (hS : expNnrealDef_4) :
    ∃ c : ℕ, ∀ (w : aux_sym_9833.AuxNs1686) (s : AuxStruct286) (g : aux_sym_6503) (q₀ l L m : ℕ) (a : ℕ → ℝ → ℝ≥0) (q : ℕ) [NeZero q],
      AuxNs1802 c s g q₀ l L m a q →
      ∀ (Q₀ : ℕ) [NeZero Q₀], (q : ℝ) * s.T ^ c ≤ Q₀ → Real.log Q₀ ≤ s.T / 2 →
      ∀ (J₀ : w.AuxNs3805 s Q₀ a) (B₀ : aux_sym_1797 → ZMod Q₀) (X : aux_sym_1797 → ZMod q), AuxNs2909 (aux_sym_352 B₀ X) →
        |aux_sym_2804 (aux_decl_921 X (J₀.Y (aux_sym_76 B₀ (aux_sym_1850 X)) ⊞₂ aux_sym_9505 w.A.toAuxStruct53 B₀)) ^ 2 - integralNnrealFinsetDef s.n a a| ≤ 1 / s.T ∧
        |aux_sym_6129 (aux_decl_921 X (J₀.Y (aux_sym_76 B₀ (aux_sym_1850 X)) ⊞₂ aux_sym_9505 w.A.toAuxStruct53 B₀)) (aux_sym_9505 w.A.toAuxStruct53 X) - integralNnrealFinsetDef_3 s.n a| ≤
          1 / s.T ∧
        w.aux_sym_49 (aux_decl_921 X (J₀.Y (aux_sym_76 B₀ (aux_sym_1850 X)) ⊞₂ aux_sym_9505 w.A.toAuxStruct53 B₀)) (s.G ^ 10) (s.G ^ 10) (1 / s.T) := by
  obtain ⟨cS, hSt⟩ := zmod_dist_le_lem_7 hS 4
  obtain ⟨cF, hFi⟩ := aux_sym_10207.AuxNs204.zmod_prime_ne_zero_lem_5 hS 4
  refine ⟨cS + cF + 20, ?_⟩
  intro w s g q₀ l L m a q _ h_step_10179 Q₀ _ hQ h_step_6634 J₀ B₀ X hBX
  have hT := s.aux_sym_5686
  have aux_sym_9572 : (1 : ℝ) ≤ s.T := by linarith
  have aux_sym_5406 : ∀ j, j ≤ cS + cF + 20 → s.T ^ j ≤ s.T ^ (cS + cF + 20) := fun j hj => pow_le_pow_right₀ aux_sym_9572 hj
  have aux_sym_2439 : (0 : ℝ) ≤ q := Nat.cast_nonneg _
  have h_step_49126 : ∀ j, j ≤ cS + cF + 20 → (q : ℝ) * s.T ^ j ≤ Q₀ := fun j hj =>
    (mul_le_mul_of_nonneg_left (aux_sym_5406 j hj) aux_sym_2439).trans hQ
  have hd := hSt w s g q₀ l L m a q (h_step_10179.mono (by omega)) Q₀ (h_step_49126 cS (by omega)) h_step_6634 J₀ B₀ X hBX
  obtain ⟨hR, hG, hq₀, h_step_26731, h_step_40477, hL, hm, hst, hle, hon, h_step_3053, hq, h_step_7959⟩ := h_step_10179
  have hβ : 1 ≤ g.β := (one_le_pow₀ aux_sym_9572).trans hR.2.2.2.1
  have h_step_45884 : 1 ≤ g.β * s.T := one_le_mul_of_one_le_of_one_le hβ aux_sym_9572
  have h_step_19489 := hFi w s g (AuxNs1240.mono (by omega) hR) ((pow_le_pow_right₀ h_step_45884 (by omega)).trans hG) q₀ hq₀ h_step_26731
    l L h_step_40477 hL a m hm hst hle hon h_step_3053 q
    ((mul_le_mul_of_nonneg_left (aux_sym_5406 cF (by omega)) (by positivity)).trans hq) Q₀ (h_step_49126 10 (by omega)) h_step_6634
    J₀ B₀ X hBX
  have he : s.e ≤ (s.T ^ (cS + cF + 20))⁻¹ := hR.1.1
  have h_step_18935 : s.e ≤ (s.T ^ 5)⁻¹ := he.trans (inv_anti₀ (by positivity) (aux_sym_5406 5 (by omega)))
  have h_step_51153 : s.e ≤ (s.T ^ 4)⁻¹ :=
    h_step_18935.trans (inv_anti₀ (by positivity) (pow_le_pow_right₀ aux_sym_9572 (by omega)))
  have h_step_3981 : (q : ℝ) ≤ Q₀ := (le_mul_of_one_le_right aux_sym_2439 (one_le_pow₀ aux_sym_9572)).trans hQ
  obtain ⟨hn, hlo, aux_sym_10764⟩ := le_of_zmod_dist_lem_5 J₀ B₀ X hBX h_step_3981 h_step_6634 hd h_step_19489 (by positivity)
  have h_step_44846 : Real.log q ≤ s.T ^ 2 := by nlinarith
  have h_step_53620 := le_of_zmod_log_lem_14 w J₀ B₀ X hBX h_step_44846
  obtain ⟨h_step_34526, h_step_20350⟩ := aux_lem_26498 hT h_step_51153 (by positivity) le_rfl le_rfl
  have h_step_9476 := aux_le_lem_5484 hT h_step_18935 (by positivity) le_rfl
  refine ⟨hn.trans h_step_34526, abs_le.2 ⟨by linarith, by linarith⟩, ?_⟩
  have h_step_44214 : s.T ^ 20 ≤ s.G :=
    (pow_le_pow_left₀ (by linarith) (le_mul_of_one_le_left (by linarith) hβ) 20).trans
      ((pow_le_pow_right₀ h_step_45884 (by omega)).trans hG)
  have aux_sym_5187 : s.e ≤ (s.T ^ 2)⁻¹ :=
    h_step_18935.trans (inv_anti₀ (by positivity) (pow_le_pow_right₀ aux_sym_9572 (by omega)))
  exact aux_sym_10207.MeasureZmodNs68.of_zmod_log_lem_4 w s h_step_44214 aux_sym_5187 h_step_6634 J₀ B₀ X hBX

end aux_sym_10207.AuxNs4430
