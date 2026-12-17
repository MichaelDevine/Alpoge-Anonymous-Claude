module

public import Proofs.Measure.MeasureDistNnreal16
public import Proofs.General.NnrealEq7
import Proofs.Measure.MeasurePolyMatrixEq16
import Proofs.Measure.MeasureIntegrableIntegralLe35
import Proofs.Measure.MeasurePolySubmodule2
import Proofs.Measure.MeasureFilterDistEqZero4
import Proofs.Measure.MeasurableMeasureIntegrableEq41
import Proofs.Measure.MeasurableMeasureIntegrableEq50
import Proofs.Measure.MeasureIntegralFilterEq11
import Proofs.Measure.MeasureFilterContinuousEq3
import Proofs.Measure.MeasureIntegralFilterIff2
import Proofs.Measure.MeasureFilterDist32

@[expose] public section

open MeasureTheory
open scoped NNReal BigOperators

noncomputable section

namespace aux_sym_10207.MeasureDistNs10

open aux_sym_9833 aux_sym_4249 aux_sym_4249.aux_sym_1256 aux_sym_10020 aux_sym_10207.AuxNs207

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

theorem dist_le_lem_372 {y u : w.A.M.F} {t : ℝ≥0} (ht : 0 < t) {R : ℕ} {o : ℝ}
    (hu : aux_sym_740 u (R / t)) (hud : dist u y ≤ o) :
    dist (aux_sym_10033.aux_decl_664 R (t • y)) (t • y) ≤ 2 * (t * o) + 1 := by
  have hm : aux_sym_127 (w.A.M.Sub Unit) = 1 := aux_eq_lem_4943 w.A
  have hxu : dist (t • y) (t • u) ≤ t * o := by
    rw [aux_sym_4249.aux_sym_10020.dist_eq_of_nnreal_lem, dist_comm]
    exact mul_le_mul_of_nonneg_left hud t.2
  have aux_sym_3783 : dist ((t • y).aux_decl_133 (R : ℝ≥0)) (aux_sym_10033.aux_decl_664 R (t • y)) ≤ 1 := by
    have h1 := aux_sym_6440.dist_le_lem_299 (δ := 1) (θ := 0) one_pos ((t • y).aux_decl_133 (R : ℝ≥0))
    rw [hm, Real.sqrt_one, mul_one] at h1
    exact h1
  have c1 : dist ((t • y).aux_decl_133 (R : ℝ≥0)) (t • u) ≤ t * o := by
    have h := (aux_sym_6440.of_nnreal_lem_366 (R : ℝ≥0)).dist_le_mul (t • y) (t • u)
    rw [nnreal_eq_lem_15 ht le_rfl hu] at h
    simp only [NNReal.coe_one, one_mul] at h
    exact h.trans hxu
  have h4 := dist_triangle4 (aux_sym_10033.aux_decl_664 R (t • y)) ((t • y).aux_decl_133 (R : ℝ≥0)) (t • u) (t • y)
  linarith [dist_comm (aux_sym_10033.aux_decl_664 R (t • y)) ((t • y).aux_decl_133 (R : ℝ≥0)), dist_comm (t • u) (t • y)]

theorem aux_eq_lem_2806 {x y : w.A.M.F} (hy : y.aux_sym_181 = 0) : (x ⊞₂ y).aux_sym_2728 = x.aux_sym_2728 ⊞₂ y := by
  unfold aux_sym_6440.aux_sym_2728
  rw [aux_sym_6440.aux_eq_lem_14433, aux_sym_6440.aux_eq_lem_2289, hy, add_zero]

end aux_sym_10207.MeasureDistNs10

namespace aux_sym_10207.aux_sym_86

open aux_sym_9833 aux_sym_4249 aux_sym_4249.aux_sym_1256 aux_sym_10020 aux_sym_10207.AuxNs207 aux_sym_10207.MeasureDistNs10

variable {w : aux_sym_9833.AuxNs1686}

variable {Γ : Type} [Fintype Γ] {k : ℕ}

theorem nnreal_sum_lem_6 {ν : Fin k → ℤ} (hν : Function.Injective ν) {pt : ℤ × ℤ} (aux_sym_2202 : auxDef_4804 ν pt)
    (hk : 0 < k) {t : ℝ≥0} (ht : 0 < t) {R R₀ : ℕ} (ρ : Fin k → ℕ) (z : Fin k → AuxStruct302 w Γ) {o : ℝ}
    (hz : ∀ v, AuxNs5581 (z v) (R / t) o) (h_step_10735 : ∀ v, AuxNs5581 (nnreal_aux (ρ v : ℝ≥0) id (z v)) (R / t) o)
    (hF : AuxNs5581 (AuxStruct302.aux_sym_8746 (w := w) (Γ := Γ) 1) (R₀ / t) o) :
    aux_sym_7087 (aux_sym_5632 hν pt t R fun v => nnreal_aux (ρ v : ℝ≥0) id (z v))
      (nnreal_aux (((∑ v, ρ v : ℕ) : ℝ≥0) / k) id (aux_sym_5632 hν pt t R z))
      (10 * (1 + ∑ v, (ρ v : ℝ)) * o + 100 * (1 + ∑ v, (ρ v : ℝ)) / t) := by
  classical
  intro X hX
  have hm : aux_sym_127 (w.A.M.Sub Unit) = 1 := aux_eq_lem_4943 w.A
  have aux_sym_9449 : (0 : ℝ) < t := by exact_mod_cast ht
  have aux_sym_6142 : (0 : ℝ) < k := by exact_mod_cast hk
  have aux_sym_6640 : (1 : ℝ) ≤ k := by exact_mod_cast hk
  have aux_sym_7550 : (0 : ℝ) < k * t := mul_pos aux_sym_6142 aux_sym_9449
  set F : w.A.M.F := aux_sym_9505 w.A.toAuxStruct53 X with h_step_29193
  set S : ℝ := ∑ v, (ρ v : ℝ) with h_step_38171
  set aux_sym_1595 : ℝ≥0 := ((∑ v, ρ v : ℕ) : ℝ≥0) with h_step_46184
  have hS : 0 ≤ S := Finset.sum_nonneg fun v _ => Nat.cast_nonneg _
  have hSn : (aux_sym_1595 : ℝ) = S := by rw [h_step_46184, h_step_38171]; push_cast; rfl
  have hρ : ∀ v, ((ρ v : ℝ≥0) : ℝ) = (ρ v : ℝ) := fun v => NNReal.coe_natCast _
  choose u hu hud using fun v => hz v X hX
  choose u' hu' h_step_9097 using fun v => h_step_10735 v X hX
  obtain ⟨u₀, h_step_22970, h_step_35878⟩ := hF X hX
  have ho : 0 ≤ o := le_trans dist_nonneg (hud ⟨0, hk⟩)
  have h_step_40983 : (AuxStruct302.aux_sym_8746 (w := w) (Γ := Γ) 1).Y X = F := by
    rw [show (AuxStruct302.aux_sym_8746 (w := w) (Γ := Γ) 1).Y X = (1 : ℝ≥0) • aux_sym_9505 w.A.toAuxStruct53 X from rfl, one_smul]
  have h_step_6924 : ∀ v, (nnreal_aux (ρ v : ℝ≥0) id (z v)).Y X = (z v).Y X ⊞₂ (ρ v : ℝ≥0) • F := fun v => rfl
  have aux_sym_1617 : F.aux_sym_181 = 0 := by
    have h := AuxStruct302.eq_zero_of_nnreal_lem_8 (w := w) (Γ := Γ) 1 X hX
    rwa [one_smul] at h
  have aux_sym_7858 : dist (aux_sym_10033.aux_decl_664 R₀ (t • F)) (t • F) ≤ 2 * (t * o) + 1 := by
    have h := dist_le_lem_372 ht h_step_22970 h_step_35878
    rwa [h_step_40983] at h
  obtain ⟨c, hcz, h_step_54076⟩ := aux_sym_10207.NnrealNs5.eq_of_nnreal_lem_347 (w := w) X hX ht R₀
  obtain ⟨D, hD⟩ : ∃ D, D = nnrealDef_29 hν t R z X := ⟨_, rfl⟩
  obtain ⟨D'', h_step_24322⟩ : ∃ D, D = nnrealDef_29 hν t R (fun v => nnreal_aux (ρ v : ℝ≥0) id (z v)) X := ⟨_, rfl⟩
  have h_step_11302 : ∀ v, D.z v = aux_sym_10033.aux_decl_664 R (t • (z v).Y X) := fun v => by rw [hD]; rfl
  have h_step_22367 : ∀ v, D''.z v = aux_sym_10033.aux_decl_664 R (t • ((z v).Y X ⊞₂ (ρ v : ℝ≥0) • F)) := fun v => by
    rw [h_step_24322]; rfl
  have h_step_55590 : D''.g = D.g := by rw [hD, h_step_24322]; rfl
  have hint : ∀ v, aux_sym_10033.AuxNs2652 (D.z v ⊞₂ (ρ v : ℝ≥0) • c.z) (D.R v + ρ v * c.R) := by
    intro v
    have h1 := (aux_iff_lem_984).2 (D.int v)
    have h2 := (aux_iff_lem_984).2 (c.int.smul (ρ v))
    have h3 := AuxNs3783.box one_pos h1 h2
    rw [← Nat.cast_add] at h3
    exact (aux_iff_lem_984).1 h3
  let D' : aux_sym_10033.AuxStruct29 w.A.M k :=
    { D with z := fun v => D.z v ⊞₂ (ρ v : ℝ≥0) • c.z, R := fun v => D.R v + ρ v * c.R, int := hint }
  have h_step_1592 : ∀ v, aux_sym_6440.AuxNs5301 c.z c.z' (D.z v) := fun v => by
    rw [h_step_11302]; exact h_step_54076 _ ((z v).fix X hX) R
  have aux_sym_9320 : ∀ v, dist (D''.z v) (D'.z v) ≤ (2 + (ρ v : ℝ)) * (2 * (t * o) + 1) := by
    intro v
    have e1 := dist_le_lem_372 ht (hu' v) (h_step_9097 v)
    have e2 := dist_le_lem_372 ht (hu v) (hud v)
    rw [h_step_6924 v] at e1
    have hs : t • ((z v).Y X ⊞₂ (ρ v : ℝ≥0) • F) = t • (z v).Y X ⊞₂ (ρ v : ℝ≥0) • (t • F) := by
      rw [aux_sym_4249.aux_sym_10020.aux_sym_7451, smul_smul, smul_smul, mul_comm]
    have aux_sym_755 : dist (t • (z v).Y X ⊞₂ (ρ v : ℝ≥0) • (t • F)) (D'.z v) ≤
        (2 * (t * o) + 1) + (ρ v : ℝ) * (2 * (t * o) + 1) := by
      show dist _ (D.z v ⊞₂ (ρ v : ℝ≥0) • c.z) ≤ _
      rw [h_step_11302, hcz]
      refine (aux_sym_4249.aux_sym_10020.dist_lem_19 _ _ _ _).trans (add_le_add ?_ ?_)
      · rw [dist_comm]; exact e2
      · rw [aux_sym_4249.aux_sym_10020.dist_eq_of_nnreal_lem, dist_comm, hρ]
        exact mul_le_mul_of_nonneg_left aux_sym_7858 (Nat.cast_nonneg _)
    rw [h_step_22367]
    calc _ ≤ dist (aux_sym_10033.aux_decl_664 R (t • ((z v).Y X ⊞₂ (ρ v : ℝ≥0) • F))) (t • ((z v).Y X ⊞₂ (ρ v : ℝ≥0) • F)) +
          dist (t • ((z v).Y X ⊞₂ (ρ v : ℝ≥0) • F)) (D'.z v) := dist_triangle _ _ _
      _ ≤ (2 * (t * o) + 1) + ((2 * (t * o) + 1) + (ρ v : ℝ) * (2 * (t * o) + 1)) :=
          add_le_add e1 (by rw [hs]; exact aux_sym_755)
      _ = (2 + (ρ v : ℝ)) * (2 * (t * o) + 1) := by ring
  have hsum : ∑ v, dist (D''.z v) (D'.z v) ≤ (2 * k + S) * (2 * (t * o) + 1) := by
    calc _ ≤ ∑ v, (2 + (ρ v : ℝ)) * (2 * (t * o) + 1) := Finset.sum_le_sum fun v _ => aux_sym_9320 v
      _ = (2 * k + S) * (2 * (t * o) + 1) := by
        rw [← Finset.sum_mul, Finset.sum_add_distrib]
        simp only [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
        ring
  obtain ⟨hgcd, -⟩ := aux_sym_2202
  have aux_sym_2439 : (((pt.1 : ℚ), (pt.2 : ℚ)) : ℚ × ℚ) ≠ 0 := by
    intro h
    have h1 : (pt.1 : ℚ) = 0 := congrArg Prod.fst h
    have h2 : (pt.2 : ℚ) = 0 := congrArg Prod.snd h
    have e1 : pt.1 = 0 := by exact_mod_cast h1
    have e2 : pt.2 = 0 := by exact_mod_cast h2
    rw [e1, e2] at hgcd
    norm_num at hgcd
  have aux_sym_1538 := aux_sym_10033.dist_sum_le_lem_20 D'' D' h_step_55590 _ aux_sym_2439
  have aux_sym_903 := aux_sym_10033.nnreal_sum_eq_lem_3 c D D' rfl h_step_1592 ρ (fun v => rfl) _ aux_sym_2439
  have hA : dist (D''.aux_sym_228.aux_sym_347 ((pt.1 : ℚ), (pt.2 : ℚ))) (D.aux_sym_228.aux_sym_347 ((pt.1 : ℚ), (pt.2 : ℚ)) ⊞₂ aux_sym_1595 • (t • F)) ≤
      (2 * k + 2 * S) * (2 * (t * o) + 1) := by
    have e2 : dist (D'.aux_sym_228.aux_sym_347 ((pt.1 : ℚ), (pt.2 : ℚ))) (D.aux_sym_228.aux_sym_347 ((pt.1 : ℚ), (pt.2 : ℚ)) ⊞₂ aux_sym_1595 • (t • F)) ≤
        S * (2 * (t * o) + 1) := by
      rw [aux_sym_903]
      refine (aux_sym_4249.aux_sym_10020.dist_lem_19 _ _ _ _).trans ?_
      rw [dist_self, zero_add, aux_sym_4249.aux_sym_10020.dist_eq_of_nnreal_lem, hcz, hSn]
      exact mul_le_mul_of_nonneg_left aux_sym_7858 hS
    have aux_sym_6595 := dist_triangle (D''.aux_sym_228.aux_sym_347 ((pt.1 : ℚ), (pt.2 : ℚ))) (D'.aux_sym_228.aux_sym_347 ((pt.1 : ℚ), (pt.2 : ℚ)))
      (D.aux_sym_228.aux_sym_347 ((pt.1 : ℚ), (pt.2 : ℚ)) ⊞₂ aux_sym_1595 • (t • F))
    nlinarith [aux_sym_1538.trans hsum]
  have h_step_47938 : (aux_sym_1595 • (t • F)).aux_sym_181 = 0 := by rw [aux_sym_6440.aux_sym_1080, aux_sym_6440.aux_sym_1080, aux_sym_1617, mul_zero, mul_zero]
  have aux_sym_9897 : (aux_sym_1595 / k) • F = ((k : ℝ≥0) * t)⁻¹ • (aux_sym_1595 • (t • F)) := by
    rw [smul_smul, smul_smul]
    congr 1
    have aux_sym_1982 : (t : ℝ≥0) ≠ 0 := ht.ne'
    have aux_sym_11025 : (k : ℝ≥0) ≠ 0 := by exact_mod_cast hk.ne'
    field_simp
  have hL : (aux_sym_5632 hν pt t R fun v => nnreal_aux (ρ v : ℝ≥0) id (z v)).Y X =
      ((k : ℝ≥0) * t)⁻¹ • (D''.aux_sym_228.aux_sym_347 ((pt.1 : ℚ), (pt.2 : ℚ))).aux_sym_2728 := by rw [h_step_24322]; rfl
  have hR : (nnreal_aux (aux_sym_1595 / k) id (aux_sym_5632 hν pt t R z)).Y X =
      ((k : ℝ≥0) * t)⁻¹ • (D.aux_sym_228.aux_sym_347 ((pt.1 : ℚ), (pt.2 : ℚ))).aux_sym_2728 ⊞₂ (aux_sym_1595 / k) • F := by rw [hD]; rfl
  rw [hL, hR, aux_sym_9897, ← aux_sym_4249.aux_sym_10020.aux_sym_7451, ← aux_eq_lem_2806 h_step_47938, aux_sym_4249.aux_sym_10020.dist_eq_of_nnreal_lem]
  have hξ : ((((k : ℝ≥0) * t)⁻¹ : ℝ≥0) : ℝ) = ((k : ℝ) * t)⁻¹ := by push_cast; ring
  rw [hξ]
  have key : ((k : ℝ) * t)⁻¹ * ((2 * k + 2 * S) * (2 * (t * o) + 1)) ≤
      10 * (1 + S) * o + 100 * (1 + S) / t := by
    rw [inv_mul_le_iff₀ aux_sym_7550]
    have hx : (k : ℝ) * t * (10 * (1 + S) * o + 100 * (1 + S) / t) =
        10 * k * t * (1 + S) * o + 100 * k * (1 + S) := by field_simp
    rw [hx]
    have aux_sym_1323 : 0 ≤ (t : ℝ) * o := mul_nonneg aux_sym_9449.le ho
    have aux_sym_1492 : 0 ≤ S * ((t : ℝ) * o) := mul_nonneg hS aux_sym_1323
    nlinarith [mul_nonneg (sub_nonneg.2 aux_sym_6640) aux_sym_1492, mul_nonneg (sub_nonneg.2 aux_sym_6640) aux_sym_1323,
      mul_nonneg (sub_nonneg.2 aux_sym_6640) hS, mul_nonneg aux_sym_6142.le aux_sym_1323]
  calc ((k : ℝ) * t)⁻¹ * dist _ _ ≤ ((k : ℝ) * t)⁻¹ * ((2 * k + 2 * S) * (2 * (t * o) + 1)) :=
        mul_le_mul_of_nonneg_left ((aux_sym_6440.dist_le_lem_184 hm _ _).trans hA) (inv_nonneg.2 aux_sym_7550.le)
    _ ≤ _ := key

end aux_sym_10207.aux_sym_86
