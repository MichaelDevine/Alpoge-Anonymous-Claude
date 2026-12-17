module

public import Proofs.Measure.MeasureZmodDist39
import Proofs.Measure.MeasureMatrixDet24
import Proofs.Measure.MeasureIntegrableIntegralLe35
import Proofs.Measure.MeasureFilterDistEqZero4
import Proofs.Measure.MeasurableMeasureIntegrableEq50
import Proofs.Measure.MeasureFilterEnnrealLe7
import Proofs.Measure.MeasureFilterContinuousEq3
import Proofs.Measure.MeasureFilterDist32

@[expose] public section

open MeasureTheory
open scoped NNReal BigOperators

noncomputable section

namespace aux_sym_10207.AuxNs1306

open aux_sym_9833 aux_sym_4249 aux_sym_4249.aux_sym_1256 aux_sym_10020
open AuxNs207

variable {w : aux_sym_9833.AuxNs1686}

theorem nnreal_eq_lem_15 {u : w.A.M.F} {t : ℝ≥0} (ht : 0 < t) {R A : ℕ} (hA : R ≤ A)
    (hu : aux_sym_740 u (R / t)) : (t • u).aux_decl_133 (A : ℝ≥0) = t • u := by
  have aux_sym_9449 : (0 : ℝ) < t := by exact_mod_cast ht
  have hRA : (R : ℝ) ≤ A := by exact_mod_cast hA
  obtain ⟨h1, h2⟩ := hu
  apply aux_sym_6440.ext
  funext a
  rw [aux_sym_6440.aux_sym_7525, aux_sym_6440.aux_sym_10291 (ne_of_gt ht)]
  split_ifs with c1 c2
  · symm
    apply top_unique
    rw [← h1]
    apply u.anti
    push_cast at c1
    rw [div_le_iff₀ aux_sym_9449, neg_mul, div_mul_cancel₀ _ aux_sym_9449.ne']
    linarith
  · rfl
  · symm
    apply h2
    push_cast at c2
    exact div_lt_div_of_pos_right (by linarith) aux_sym_9449

theorem dist_le_of_nnreal_lem_69 {y u : w.A.M.F} {t : ℝ≥0} (ht : 0 < t) {R R' : ℕ} (h_step_10213 : R ≤ R') {o : ℝ}
    (hu : aux_sym_740 u (R / t)) (hud : dist u y ≤ o) :
    dist (aux_sym_10033.aux_decl_664 R (t • y)) (aux_sym_10033.aux_decl_664 R' (t • y)) ≤ 2 * (t * o) + 2 := by
  have hm : aux_sym_127 (w.A.M.Sub Unit) = 1 := aux_eq_lem_4943 w.A
  have hxu : dist (t • y) (t • u) ≤ t * o := by
    rw [aux_sym_4249.aux_sym_10020.dist_eq_of_nnreal_lem, dist_comm]
    exact mul_le_mul_of_nonneg_left hud t.2
  have aux_sym_3783 : dist ((t • y).aux_decl_133 (R : ℝ≥0)) (aux_sym_10033.aux_decl_664 R (t • y)) ≤ 1 := by
    have h1 := aux_sym_6440.dist_le_lem_299 (δ := 1) (θ := 0) one_pos ((t • y).aux_decl_133 (R : ℝ≥0))
    rw [hm, Real.sqrt_one, mul_one] at h1
    exact h1
  have h_step_15675 : dist ((t • y).aux_decl_133 (R' : ℝ≥0)) (aux_sym_10033.aux_decl_664 R' (t • y)) ≤ 1 := by
    have h1 := aux_sym_6440.dist_le_lem_299 (δ := 1) (θ := 0) one_pos ((t • y).aux_decl_133 (R' : ℝ≥0))
    rw [hm, Real.sqrt_one, mul_one] at h1
    exact h1
  have c1 : dist ((t • y).aux_decl_133 (R : ℝ≥0)) (t • u) ≤ t * o := by
    have h := (aux_sym_6440.of_nnreal_lem_366 (R : ℝ≥0)).dist_le_mul (t • y) (t • u)
    rw [nnreal_eq_lem_15 ht le_rfl hu] at h
    simp only [NNReal.coe_one, one_mul] at h
    exact h.trans hxu
  have c2 : dist ((t • y).aux_decl_133 (R' : ℝ≥0)) (t • u) ≤ t * o := by
    have h := (aux_sym_6440.of_nnreal_lem_366 (R' : ℝ≥0)).dist_le_mul (t • y) (t • u)
    rw [nnreal_eq_lem_15 ht h_step_10213 hu] at h
    simp only [NNReal.coe_one, one_mul] at h
    exact h.trans hxu
  have cc : dist ((t • y).aux_decl_133 (R : ℝ≥0)) ((t • y).aux_decl_133 (R' : ℝ≥0)) ≤ 2 * (t * o) := by
    have := dist_triangle ((t • y).aux_decl_133 (R : ℝ≥0)) (t • u) ((t • y).aux_decl_133 (R' : ℝ≥0))
    rw [dist_comm (t • u)] at this
    linarith
  have h4 := dist_triangle4 (aux_sym_10033.aux_decl_664 R (t • y)) ((t • y).aux_decl_133 (R : ℝ≥0)) ((t • y).aux_decl_133 (R' : ℝ≥0))
    (aux_sym_10033.aux_decl_664 R' (t • y))
  linarith [dist_comm (aux_sym_10033.aux_decl_664 R (t • y)) ((t • y).aux_decl_133 (R : ℝ≥0))]

theorem of_nnreal_lem_102 {Γ : Type} [Fintype Γ] {k : ℕ} {ν : Fin k → ℤ} (hν : Function.Injective ν)
    {pt : ℤ × ℤ} (aux_sym_2202 : auxDef_4804 ν pt) (hk : 0 < k) {t : ℝ≥0} (ht : 0 < t) {R R' : ℕ} (h_step_10213 : R ≤ R')
    (z : Fin k → AuxStruct302 w Γ) {o : ℝ} (hz : ∀ v, AuxNs5581 (z v) (R / t) o) :
    aux_sym_7087 (aux_sym_5632 hν pt t R z) (aux_sym_5632 hν pt t R' z) (4 * o + 4 / t) := by
  classical
  intro X hX
  have hm : aux_sym_127 (w.A.M.Sub Unit) = 1 := aux_eq_lem_4943 w.A
  have aux_sym_9449 : (0 : ℝ) < t := by exact_mod_cast ht
  have aux_sym_6142 : (0 : ℝ) < k := by exact_mod_cast hk
  have aux_sym_7550 : (0 : ℝ) < k * t := mul_pos aux_sym_6142 aux_sym_9449
  have hu0 : ∀ v, ∃ u : w.A.M.F, aux_sym_740 u (R / t) ∧ dist u ((z v).Y X) ≤ o := fun v => hz v X hX
  choose u hu hud using hu0
  have ho : 0 ≤ o := le_trans dist_nonneg (hud ⟨0, hk⟩)
  have aux_sym_9320 : ∀ v, dist (aux_sym_10033.aux_decl_664 R (t • (z v).Y X)) (aux_sym_10033.aux_decl_664 R' (t • (z v).Y X)) ≤
      2 * (t * o) + 2 := fun v => dist_le_of_nnreal_lem_69 ht h_step_10213 (hu v) (hud v)
  obtain ⟨hg, -⟩ := aux_sym_2202
  have aux_sym_2439 : (((pt.1 : ℚ), (pt.2 : ℚ)) : ℚ × ℚ) ≠ 0 := by
    intro h
    have h1 : (pt.1 : ℚ) = 0 := congrArg Prod.fst h
    have h2 : (pt.2 : ℚ) = 0 := congrArg Prod.snd h
    have e1 : pt.1 = 0 := by exact_mod_cast h1
    have e2 : pt.2 = 0 := by exact_mod_cast h2
    rw [e1, e2] at hg
    norm_num at hg
  obtain ⟨D, hD⟩ : ∃ D, D = nnrealDef_29 hν t R z X := ⟨_, rfl⟩
  obtain ⟨D', hD'⟩ : ∃ D', D' = nnrealDef_29 hν t R' z X := ⟨_, rfl⟩
  have hgg : D.g = D'.g := by rw [hD, hD']; rfl
  have h_step_11302 : ∀ v, D.z v = aux_sym_10033.aux_decl_664 R (t • (z v).Y X) := fun v => by rw [hD]; rfl
  have h_step_41584 : ∀ v, D'.z v = aux_sym_10033.aux_decl_664 R' (t • (z v).Y X) := fun v => by rw [hD']; rfl
  have aux_sym_1538 := aux_sym_10033.dist_sum_le_lem_20 D D' hgg _ aux_sym_2439
  have aux_sym_5488 : ∑ v, dist (D.z v) (D'.z v) ≤ k * (2 * (t * o) + 2) := by
    calc _ ≤ ∑ _v : Fin k, (2 * ((t : ℝ) * o) + 2) :=
          Finset.sum_le_sum fun v _ => by rw [h_step_11302, h_step_41584]; exact aux_sym_9320 v
      _ = k * (2 * (t * o) + 2) := by rw [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
  have h_step_56180 := aux_sym_6440.dist_le_lem_184 hm (D.aux_sym_228.aux_sym_347 ((pt.1 : ℚ), (pt.2 : ℚ))) (D'.aux_sym_228.aux_sym_347 ((pt.1 : ℚ), (pt.2 : ℚ)))
  have hY : ∀ (Rx : ℕ) (aux_sym_2727 : aux_sym_10033.AuxStruct29 w.A.M k), aux_sym_2727 = nnrealDef_29 hν t Rx z X →
      (aux_sym_5632 hν pt t Rx z).Y X = ((k : ℝ≥0) * t)⁻¹ • (aux_sym_2727.aux_sym_228.aux_sym_347 ((pt.1 : ℚ), (pt.2 : ℚ))).aux_sym_2728 := by
    intro Rx aux_sym_2727 h
    rw [h]
    rfl
  rw [hY R D hD, hY R' D' hD', aux_sym_4249.aux_sym_10020.dist_eq_of_nnreal_lem]
  have h_step_32563 : ((((k : ℝ≥0) * t)⁻¹ : ℝ≥0) : ℝ) = ((k : ℝ) * t)⁻¹ := by
    push_cast
    ring
  have h5 : ((k : ℝ) * t)⁻¹ * (k * (2 * (t * o) + 2)) = 2 * o + 2 / t := by
    field_simp
  have aux_sym_10106 : (2 : ℝ) / t ≤ 4 / t := div_le_div_of_nonneg_right (by norm_num) aux_sym_9449.le
  rw [h_step_32563]
  calc ((k : ℝ) * t)⁻¹ * dist _ _ ≤ ((k : ℝ) * t)⁻¹ * (k * (2 * (t * o) + 2)) :=
        mul_le_mul_of_nonneg_left (h_step_56180.trans (aux_sym_1538.trans aux_sym_5488)) (inv_nonneg.mpr aux_sym_7550.le)
    _ ≤ 4 * o + 4 / t := by rw [h5]; linarith

end aux_sym_10207.AuxNs1306
