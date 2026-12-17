module

public import Proofs.Measure.MeasureDistLogLe14
public import Proofs.Measure.MeasureZmodNnreal15
public import Proofs.Metric.ZmodDistSqrtLe
public import Proofs.Measure.MeasureDistNnreal16
public import Proofs.Measure.MeasureZmodPrimeLe66
import Proofs.Measure.MeasureMatrixDet24
import Proofs.Metric.DistSqrtNnrealLe
import Proofs.Measure.MeasureFilterContinuousEq3
import Proofs.Measure.MeasurableMeasureIntegrableEq50
import Proofs.Measure.MeasureFilterEnnrealLe7

@[expose] public section

open MeasureTheory
open scoped NNReal BigOperators

noncomputable section

namespace aux_sym_10207.AuxNs5031

open aux_sym_9833 aux_sym_4249 aux_sym_4249.aux_sym_1256 aux_sym_10020 aux_sym_10207.AuxNs207

variable {w : aux_sym_9833.AuxNs1686} {Γ : Type} [Fintype Γ]

theorem nnreal_eq_lem_53 {u : w.A.M.F} {R : ℕ} (hu : aux_sym_740 u (R : ℝ)) :
    u.aux_decl_133 (R : ℝ≥0) = u := by
  obtain ⟨h1, h2⟩ := hu
  apply aux_sym_6440.ext
  funext a
  rw [aux_sym_6440.aux_sym_7525]
  split_ifs with c1 c2
  · symm
    apply top_unique
    rw [← h1]
    apply u.anti
    push_cast at c1
    exact c1
  · rfl
  · symm
    apply h2
    push_cast at c2
    linarith

theorem of_nnreal_lem_469 {u : w.A.M.F} {R : ℝ} (hu : aux_sym_740 u R) {t : ℝ≥0} (ht : t ≠ 0) :
    aux_sym_740 (t • u) (t * R) := by
  have aux_sym_9449 : (0 : ℝ) < t := lt_of_le_of_ne t.2 (by exact_mod_cast ht.symm)
  obtain ⟨h1, h2⟩ := hu
  refine ⟨?_, fun a ha => ?_⟩
  · rw [aux_sym_6440.aux_sym_10291 ht, neg_div, mul_div_cancel_left₀ _ aux_sym_9449.ne']
    exact h1
  · rw [aux_sym_6440.aux_sym_10291 ht]
    apply h2
    rw [gt_iff_lt, lt_div_iff₀ aux_sym_9449, mul_comm]
    exact ha

theorem dist_nnreal_le_lem_10 {u x : w.A.M.F} {R : ℕ} (hu : aux_sym_740 u (R : ℝ)) :
    dist x (x.aux_decl_133 (R : ℝ≥0)) ≤ 2 * dist x u := by
  have h := (aux_sym_6440.of_nnreal_lem_366 (R : ℝ≥0)).dist_le_mul u x
  rw [nnreal_eq_lem_53 hu] at h
  simp only [NNReal.coe_one, one_mul] at h
  linarith [dist_triangle x u (x.aux_decl_133 (R : ℝ≥0)), dist_comm x u]

theorem dist_nnreal_le_lem_24 (R : ℕ) (x : w.A.M.F) :
    dist x (aux_sym_10033.aux_decl_664 R x) ≤ dist x (x.aux_decl_133 (R : ℝ≥0)) + 1 := by
  have hm : aux_sym_127 (w.A.M.Sub Unit) = 1 := aux_eq_lem_4943 w.A
  have aux_sym_3783 : dist (x.aux_decl_133 (R : ℝ≥0)) (aux_sym_10033.aux_decl_664 R x) ≤ 1 := by
    have h1 := aux_sym_6440.dist_le_lem_299 (δ := 1) (θ := 0) one_pos (x.aux_decl_133 (R : ℝ≥0))
    rw [hm, Real.sqrt_one, mul_one] at h1
    exact h1
  linarith [dist_triangle x (x.aux_decl_133 (R : ℝ≥0)) (aux_sym_10033.aux_decl_664 R x)]

theorem dist_le_lem_372 (y : AuxStruct302 w Γ) {t : ℝ≥0} (ht : 1 ≤ t) {R : ℕ}
    (hy : AuxNs5581 y ((R : ℝ) / t) (t : ℝ)⁻¹) (X : aux_sym_1797 → Γ) (hX : AuxNs2909 X) :
    dist (t • y.Y X) (aux_sym_10033.aux_decl_664 R (t • y.Y X)) ≤ 3 := by
  obtain ⟨u, hu, hd⟩ := hy X hX
  have aux_sym_9449 : t ≠ 0 := (lt_of_lt_of_le one_pos ht).ne'
  have aux_sym_6778 : (0 : ℝ) < t := lt_of_lt_of_le one_pos (by exact_mod_cast ht)
  have hu' : aux_sym_740 (t • u) (R : ℝ) := by
    have := of_nnreal_lem_469 hu aux_sym_9449
    rwa [mul_div_cancel₀ _ aux_sym_6778.ne'] at this
  have hd' : dist (t • y.Y X) (t • u) ≤ 1 := by
    rw [aux_sym_10020.dist_eq_of_nnreal_lem, dist_comm]
    calc (t : ℝ) * dist u (y.Y X) ≤ t * (t : ℝ)⁻¹ := by gcongr
      _ = 1 := mul_inv_cancel₀ aux_sym_6778.ne'
  have h1 := dist_nnreal_le_lem_10 (x := t • y.Y X) hu'
  have h2 := dist_nnreal_le_lem_24 R (t • y.Y X)
  linarith


open aux_sym_10207.aux_sym_5838 aux_sym_10207.AuxNs124

theorem aux_eq_lem_11437 {w : aux_sym_9833.AuxNs1686} {k : ℕ} {ν : Fin k → ℤ} (hν : Function.Injective ν) (y : Fin k → w.A.M.F)
    (R : ℕ) (hy : ∀ v, aux_sym_10033.AuxNs2652 (y v) R) (D : aux_sym_10033.AuxStruct29 w.A.M k) (hD : ∀ u, D.g u = aux_sym_3825 (ν u)) :
    (AuxNs207.auxDef_7061 hν y R hy).g = D.g := by
  funext u
  rw [hD u]
  simp only [AuxNs207.auxDef_7061]
  ext i j
  fin_cases i <;> fin_cases j <;> simp [AuxNs207.aux_sym_439, aux_sym_3825, matrixDetDef_15]

theorem aux_lem_22954 {k : ℕ} {ν : Fin k → ℤ} {s : ℤ} (hs : ∀ u, s ≠ ν u) : AuxNs207.auxDef_4804 ν (s, 1) := by
  refine ⟨by simp, fun v => ?_⟩
  simpa [sub_eq_zero] using hs v

theorem dist_sum_le_lem_11 {w : aux_sym_9833.AuxNs1686} {k : ℕ} {ν : Fin k → ℤ} (hν : Function.Injective ν) {s : ℤ}
    (hs : ∀ u, s ≠ ν u) {Γ Δ : Type} [Fintype Γ] [Fintype Δ] {A : aux_sym_1797 → Γ} {X : aux_sym_1797 → Δ} (h_step_34477 : AuxNs2909 (aux_sym_352 A X))
    (D₁ : aux_sym_10033.AuxStruct29 w.A.M k) (hg : ∀ u, D₁.g u = aux_sym_3825 (ν u)) {y y' : Fin k → w.A.M.F} {R R' : ℕ}
    (hy : ∀ v, aux_sym_10033.AuxNs2652 (y v) R) (hy' : ∀ v, aux_sym_10033.AuxNs2652 (y' v) R') (hA : ∀ v, aux_sym_34 A (y v))
    (hX : ∀ v, aux_sym_34 X (y' v)) :
    dist (D₁.aux_sym_228.aux_sym_347 ((s : ℚ), 1)) ((AuxNs207.auxDef_7061 hν y R hy).aux_sym_228.aux_sym_347 ((s : ℚ), 1) ⊞₂
        (AuxNs207.auxDef_7061 hν y' R' hy').aux_sym_228.aux_sym_347 ((s : ℚ), 1)) ≤ 10 * k + ∑ u, dist (D₁.z u) (y u ⊞₂ y' u) := by
  have hs' : ∀ v, aux_sym_10033.AuxNs2652 (y v ⊞₂ y' v) (R + R') := fun v => (hy v).box (hy' v)
  have h1 := AuxNs207.dist_le_lem_100 hν (aux_lem_22954 hs) h_step_34477 hy hy' hs' hA hX
  have h2 := aux_sym_10033.dist_sum_le_lem_20 D₁ (AuxNs207.auxDef_7061 hν (fun v => y v ⊞₂ y' v) (R + R') hs')
    (aux_eq_lem_11437 hν _ _ hs' D₁ hg).symm ((s : ℚ), 1) (by simp)
  have h3 : ∑ v, dist (D₁.z v) ((AuxNs207.auxDef_7061 hν (fun v => y v ⊞₂ y' v) (R + R') hs').z v) =
      ∑ u, dist (D₁.z u) (y u ⊞₂ y' u) := rfl
  push_cast at h1
  linarith [dist_triangle (D₁.aux_sym_228.aux_sym_347 ((s : ℚ), 1))
    ((AuxNs207.auxDef_7061 hν (fun v => y v ⊞₂ y' v) (R + R') hs').aux_sym_228.aux_sym_347 ((s : ℚ), 1))
    ((AuxNs207.auxDef_7061 hν y R hy).aux_sym_228.aux_sym_347 ((s : ℚ), 1) ⊞₂ (AuxNs207.auxDef_7061 hν y' R' hy').aux_sym_228.aux_sym_347 ((s : ℚ), 1))]

theorem dist_sum_le_lem_16 {w : aux_sym_9833.AuxNs1686} {k : ℕ} {ν : Fin k → ℤ} (hν : Function.Injective ν) (s : ℤ)
    (D : aux_sym_10033.AuxStruct29 w.A.M k) (hg : ∀ u, D.g u = aux_sym_3825 (ν u)) {y : Fin k → w.A.M.F} {R : ℕ}
    (hy : ∀ v, aux_sym_10033.AuxNs2652 (y v) R) :
    dist (D.aux_sym_228.aux_sym_347 ((s : ℚ), 1)) ((AuxNs207.auxDef_7061 hν y R hy).aux_sym_228.aux_sym_347 ((s : ℚ), 1)) ≤ ∑ u, dist (D.z u) (y u) :=
  aux_sym_10033.dist_sum_le_lem_20 D (AuxNs207.auxDef_7061 hν y R hy) (aux_eq_lem_11437 hν _ _ hy D hg).symm ((s : ℚ), 1) (by simp)

theorem of_zmod_lem_58 {w : aux_sym_9833.AuxNs1686} {Pl h_step_43816 σ : Type} [Fintype Pl] [Fintype h_step_43816] [Fintype σ] [DecidableEq σ]
    (e : aux_sym_6449 Pl h_step_43816 σ) {Q N : σ → ℕ} [∀ α, NeZero (Q α)] [∀ α, NeZero (N α)] (J : ∀ α, AuxStruct302 w (ZMod (Q α)))
    (u : ℤ) (B' : aux_sym_1797 → Box Q) (Z : aux_sym_1797 → Box N) :
    (AuxNs1530.zmodDef_263 e J u N).Y (aux_sym_352 B' Z) =
      (zmodDef_145 e J u).Y (fun o => zmodDef_292 (B' o) (Z o)) ⊞₂ aux_sym_9505 w.A.toAuxStruct53 B' := by
  simp [AuxNs1530.zmodDef_263, AuxNs207.nnreal_aux, AuxNs207.aux_sym_254]
  rfl


theorem dist_le_of_zmod_nnreal_lem_10 {w : aux_sym_9833.AuxNs1686} {Pl h_step_43816 σ : Type} [Fintype Pl] [Fintype h_step_43816] [Fintype σ] [DecidableEq σ]
    (e : aux_sym_6449 Pl h_step_43816 σ) {Q N : σ → ℕ} [∀ α, NeZero (Q α)] [∀ α, NeZero (N α)] (J : ∀ α, AuxStruct302 w (ZMod (Q α)))
    (u : ℤ) {t : ℝ≥0} (ht : 1 ≤ t) {R : ℕ}
    (hR : AuxNs207.AuxNs5581 (AuxNs1530.zmodDef_263 e J u N) ((R : ℝ) / t) (t : ℝ)⁻¹)
    (B' : aux_sym_1797 → Box Q) (Z : aux_sym_1797 → Box N) (h_step_10233 : AuxNs2909 (aux_sym_352 B' Z)) (c y y' : w.A.M.F) {ε δ δ' : ℝ}
    (hε : dist ((zmodDef_145 e J u).Y (fun o => zmodDef_292 (B' o) (Z o)) ⊞₂ aux_sym_9505 w.A.toAuxStruct53 B')
      (c ⊞₂ aux_sym_9505 w.A.toAuxStruct53 B') ≤ ε) (hy : dist (t • c) y ≤ δ)
    (hy' : dist (t • aux_sym_9505 w.A.toAuxStruct53 B') y' ≤ δ') :
    dist (aux_sym_10033.aux_decl_664 R (t • (AuxNs1530.zmodDef_263 e J u N).Y (aux_sym_352 B' Z))) (y ⊞₂ y') ≤ 3 + t * ε + δ + δ' := by
  have h1 := dist_le_lem_372 (AuxNs1530.zmodDef_263 e J u N) ht hR (aux_sym_352 B' Z) h_step_10233
  rw [dist_comm] at h1
  have h2 : dist (t • (AuxNs1530.zmodDef_263 e J u N).Y (aux_sym_352 B' Z)) (t • (c ⊞₂ aux_sym_9505 w.A.toAuxStruct53 B')) ≤ t * ε := by
    rw [of_zmod_lem_58, aux_sym_10020.dist_eq_of_nnreal_lem]
    exact mul_le_mul_of_nonneg_left hε (by positivity)
  have h3 : dist (t • (c ⊞₂ aux_sym_9505 w.A.toAuxStruct53 B')) (y ⊞₂ y') ≤ δ + δ' := by
    rw [aux_sym_7451]
    exact (dist_lem_19 _ _ _ _).trans (add_le_add hy hy')
  linarith [dist_triangle (aux_sym_10033.aux_decl_664 R (t • (AuxNs1530.zmodDef_263 e J u N).Y (aux_sym_352 B' Z)))
    (t • (AuxNs1530.zmodDef_263 e J u N).Y (aux_sym_352 B' Z)) (t • (c ⊞₂ aux_sym_9505 w.A.toAuxStruct53 B')),
    dist_triangle (aux_sym_10033.aux_decl_664 R (t • (AuxNs1530.zmodDef_263 e J u N).Y (aux_sym_352 B' Z)))
    (t • (c ⊞₂ aux_sym_9505 w.A.toAuxStruct53 B')) (y ⊞₂ y')]

section AuxNs3431


open aux_sym_9833 aux_sym_4249 aux_sym_4249.aux_sym_1256 aux_sym_10020


theorem le_of_dist_lem_18 {Γ Δ : Type} {Z : aux_sym_1797 → Γ} {B : aux_sym_1797 → Δ} (hI : Indep Z B) {a b c h F : w.A.M.F}
    (ha0 : a.aux_sym_181 = 0) (hc0 : c.aux_sym_181 = 0) (ha : aux_sym_34 Z a) (hc : aux_sym_34 Z c) (hb : aux_sym_34 B b) (hF : aux_sym_34 B F) {ε : ℝ}
    (hε : dist (h ⊞₂ F) (c ⊞₂ F) ≤ ε) : aux_sym_6129 (a ⊞₂ b) h ≤ aux_sym_6129 a c + aux_sym_2804 (a ⊞₂ b) * ε := by
  have hN : AuxNs3846 a := aux_lem_25551 w.A.prod ha0
  have h_step_16341 : AuxNs3846 c := aux_lem_25551 w.A.prod hc0
  have h_step_55249 : AuxNs3846 (a ⊞₂ c) := aux_lem_25551 w.A.prod (by rw [aux_sym_6440.aux_eq_lem_2289, ha0, hc0, add_zero])
  have h1 := aux_lem_27896 (a ⊞₂ b) h F
  have h2 := aux_le_lem_3977 (a ⊞₂ b) (h ⊞₂ F) (c ⊞₂ F)
  have h3 := (dist_eq_lem_155 (W := w.A.toAuxStruct53) hI hN h_step_16341 h_step_55249 ha hc hb hF).2.1
  have h4 := aux_lem_27896 F a b
  have h7 := aux_eq_zero_lem_338 (W := w.A.toAuxStruct53) hI hN ha hF
  rw [aux_sym_876 F a, aux_sym_876 F b, aux_sym_876 F (a ⊞₂ b), h7] at h4
  have h5 := mul_le_mul_of_nonneg_left hε (aux_sym_6881 (a ⊞₂ b))
  have aux_sym_10106 := (abs_le.mp h2).2
  linarith

theorem le_of_dist_lem_29 {Γ Δ : Type} {Z : aux_sym_1797 → Γ} {B : aux_sym_1797 → Δ} (hI : Indep Z B) {a b c h F : w.A.M.F}
    (hc0 : c.aux_sym_181 = 0) (ha : aux_sym_34 Z a.aux_sym_2728) (hc : aux_sym_34 Z c) (hb : aux_sym_34 B b) (hF : aux_sym_34 B F) {ε : ℝ}
    (hε : dist (h ⊞₂ F) (c ⊞₂ F) ≤ ε) :
    aux_sym_6129 (a ⊞₂ b) h ≤ aux_sym_6129 a c + aux_sym_2804 (a.aux_sym_2728 ⊞₂ b) * ε + (aux_sym_2804 h + aux_sym_2804 c) * |a.aux_sym_181| := by
  have h0 := le_of_dist_lem_18 hI (aux_sym_6440.aux_eq_zero_lem_991 (aux_eq_lem_4943 w.A) a) hc0 ha hc hb hF hε
  have hd : dist a.aux_sym_2728 a = |a.aux_sym_181| := aux_sym_1256.AuxNs284.dist_eq_lem_154 (aux_eq_lem_4943 w.A) a
  have aux_sym_903 : dist (a ⊞₂ b) (a.aux_sym_2728 ⊞₂ b) ≤ |a.aux_sym_181| := by
    have := dist_lem_19 a b a.aux_sym_2728 b
    rw [dist_self, add_zero, dist_comm a a.aux_sym_2728, hd] at this
    exact this
  have h1 := aux_le_lem_3977 h (a ⊞₂ b) (a.aux_sym_2728 ⊞₂ b)
  have h2 := aux_le_lem_3977 c a.aux_sym_2728 a
  rw [aux_sym_876 h (a ⊞₂ b), aux_sym_876 h (a.aux_sym_2728 ⊞₂ b)] at h1
  rw [aux_sym_876 c a.aux_sym_2728, aux_sym_876 c a, hd] at h2
  have h3 := mul_le_mul_of_nonneg_left aux_sym_903 (aux_sym_6881 h)
  have h4 := (abs_le.mp h1).2
  have h5 := (abs_le.mp h2).2
  linarith

theorem aux_lem_32807 {Γ Δ : Type} [Fintype Γ] [Fintype Δ] {B : aux_sym_1797 → Γ} {Z : aux_sym_1797 → Δ} (h : AuxNs2909 (aux_sym_352 B Z)) :
    Indep Z B :=
  (AuxNs2909.aux_lem_150 h).symm


end AuxNs3431

end aux_sym_10207.AuxNs5031
