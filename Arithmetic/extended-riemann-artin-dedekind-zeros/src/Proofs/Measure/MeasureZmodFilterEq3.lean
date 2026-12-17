module

public import Proofs.Measure.MeasureZmodFilterDefs3
import Proofs.Measure.MeasureFilterDistLe20
import Proofs.Measure.MeasureFilterLogLe7
import Proofs.Measure.MeasureLogNnrealEqZero
import Proofs.Measure.MeasureIntegrableIntegralLe35
import Proofs.Measure.MeasureFilterContinuousEq3
import Proofs.Measure.MeasurableMeasureIntegrableEq50
import Proofs.Measure.MeasureFilterEnnrealLe7
import Proofs.Measure.MeasureFilterDistExists3
import Proofs.Measure.MeasureLogFinsetEq2

@[expose] public section

open MeasureTheory
open scoped NNReal BigOperators

noncomputable section

namespace aux_sym_10207.Filter.MeasureZmodNs101

open aux_sym_9833 aux_sym_4249 aux_sym_4249.aux_sym_1256 aux_sym_10020 aux_sym_10207.AuxNs829 aux_sym_10207.Filter

private theorem nnreal_eq_lem_15 {w : aux_sym_9833.AuxNs1686} {u : w.A.M.F} {t : ℝ≥0} (ht : 0 < t) {R : ℕ}
    (hu : aux_sym_740 u (R / t)) : (t • u).aux_decl_133 (R : ℝ≥0) = t • u := by
  have aux_sym_9449 : (0 : ℝ) < t := by exact_mod_cast ht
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

private theorem dist_le_lem_252 {w : aux_sym_9833.AuxNs1686} {x u : w.A.M.F} {t : ℝ≥0} (ht : 0 < t) {R : ℕ} {o : ℝ}
    (hu : aux_sym_740 u (R / t)) (hud : dist u x ≤ o) :
    dist (aux_sym_10033.aux_decl_664 R (t • x)) (t • x) ≤ 2 * (t * o) + 1 := by
  have hm : aux_sym_127 (w.A.M.Sub Unit) = 1 := aux_eq_lem_4943 w.A
  have hxu : dist (t • x) (t • u) ≤ t * o := by
    rw [aux_sym_4249.aux_sym_10020.dist_eq_of_nnreal_lem, dist_comm]
    exact mul_le_mul_of_nonneg_left hud t.2
  have aux_sym_3783 : dist ((t • x).aux_decl_133 (R : ℝ≥0)) (aux_sym_10033.aux_decl_664 R (t • x)) ≤ 1 := by
    have h1 := aux_sym_6440.dist_le_lem_299 (δ := 1) (θ := 0) one_pos ((t • x).aux_decl_133 (R : ℝ≥0))
    rw [hm, Real.sqrt_one, mul_one] at h1
    exact h1
  have c1 : dist ((t • x).aux_decl_133 (R : ℝ≥0)) (t • u) ≤ t * o := by
    have h := (aux_sym_6440.of_nnreal_lem_366 (R : ℝ≥0)).dist_le_mul (t • x) (t • u)
    rw [nnreal_eq_lem_15 ht hu] at h
    simp only [NNReal.coe_one, one_mul] at h
    exact h.trans hxu
  have h3 := dist_triangle4 (aux_sym_10033.aux_decl_664 R (t • x)) ((t • x).aux_decl_133 (R : ℝ≥0)) (t • u) (t • x)
  linarith [dist_comm (aux_sym_10033.aux_decl_664 R (t • x)) ((t • x).aux_decl_133 (R : ℝ≥0)), dist_comm (t • u) (t • x)]

private theorem injective_of_finset_lem_6 {κ m N : ℕ} [NeZero N] (𝓔 : Finset (AuxStruct196 κ m → ℤ)) :
    Function.Injective (finsetDef_400 𝓔 N) := by
  intro x y hxy
  have h : ∀ α, (N : ℤ) * x.1.1 α + ((x.2 α).val : ℤ) = (N : ℤ) * y.1.1 α + ((y.2 α).val : ℤ) :=
    fun α => congrFun hxy α
  have hξ : ∀ α, x.2 α = y.2 α := by
    intro α
    have h' := congrArg (fun z : ℤ => (z : ZMod N)) (h α)
    simpa using h'
  have he : ∀ α, x.1.1 α = y.1.1 α := by
    intro α
    have h' := h α
    rw [hξ α] at h'
    have hN : (N : ℤ) ≠ 0 := by exact_mod_cast NeZero.ne N
    exact mul_left_cancel₀ hN (by linarith)
  exact Prod.ext (Subtype.ext (funext he)) (funext hξ)

private theorem le_of_finset_lem_2 {κ m N : ℕ} [NeZero N] {E : Finset (Fin κ → Fin (m + 1) → ℤ)} {b : ℝ}
    (aux_sym_7917 : ∀ y ∈ E, ∀ k l, |((y k l : ℤ) : ℝ)| ≤ b) (x : aux_sym_8954 (finsetDef_78 E) N) (α : AuxStruct196 κ m) :
    |((finsetDef_400 (finsetDef_78 E) N x α : ℤ) : ℝ)| ≤ N * (b + 1) := by
  have hz : |((x.1.1 α : ℤ) : ℝ)| ≤ b := by
    have hx := x.1.2
    simp only [finsetDef_78, Finset.mem_map] at hx
    obtain ⟨a, ha, hxa⟩ := hx
    rw [← hxa]
    exact aux_sym_7917 a ha α.1 α.2
  have aux_sym_10642 : (0 : ℝ) ≤ ((x.2 α).val : ℝ) := Nat.cast_nonneg _
  have aux_sym_6589 : ((x.2 α).val : ℝ) ≤ N := by exact_mod_cast (ZMod.val_lt (x.2 α)).le
  have aux_sym_6804 : (0 : ℝ) ≤ N := Nat.cast_nonneg N
  unfold finsetDef_400
  push_cast
  calc |(N : ℝ) * ((x.1.1 α : ℤ) : ℝ) + ((x.2 α).val : ℝ)|
      ≤ |(N : ℝ) * ((x.1.1 α : ℤ) : ℝ)| + |((x.2 α).val : ℝ)| := abs_add_le _ _
    _ = N * |((x.1.1 α : ℤ) : ℝ)| + (x.2 α).val := by rw [abs_mul, abs_of_nonneg aux_sym_6804, abs_of_nonneg aux_sym_10642]
    _ ≤ N * b + N := add_le_add (mul_le_mul_of_nonneg_left hz aux_sym_6804) aux_sym_6589
    _ = N * (b + 1) := by ring

private theorem aux_le_lem_46 {Θ m c ϖ R : ℝ} (hΘ : 100 ≤ Θ) (hm0 : 0 ≤ m) (h_step_22233 : m ≤ Θ) (hc : c ≤ 4)
    (hϖ : 0 < ϖ) (hR : ϖ * Θ ^ 10 ≤ R) :
    c * (m * (20 * (2 * Θ ^ 2) * (1 + Real.log ((2 * Θ ^ 2) / (1 / (32 * Θ ^ 2)))))) ≤ R / ϖ := by
  have h_step_23845 : (0 : ℝ) < Θ := by linarith
  have aux_sym_4289 : (2 * Θ ^ 2) / (1 / (32 * Θ ^ 2)) = 64 * Θ ^ 4 := by field_simp; ring
  rw [aux_sym_4289]
  have h_step_504 : (1 : ℝ) ≤ 64 * Θ ^ 4 := by
    have : (1 : ℝ) ≤ Θ ^ 4 := one_le_pow₀ (by linarith)
    linarith
  have aux_sym_5417 : 1 + Real.log (64 * Θ ^ 4) ≤ 64 * Θ ^ 4 := by
    have := Real.log_le_sub_one_of_pos (show (0 : ℝ) < 64 * Θ ^ 4 by positivity)
    linarith
  have h_step_37854 : 0 ≤ 1 + Real.log (64 * Θ ^ 4) := by
    have := Real.log_nonneg h_step_504
    linarith
  have aux_sym_5336 : 20 * (2 * Θ ^ 2) * (1 + Real.log (64 * Θ ^ 4)) ≤ 20 * (2 * Θ ^ 2) * (64 * Θ ^ 4) :=
    mul_le_mul_of_nonneg_left aux_sym_5417 (by positivity)
  have aux_sym_5555 : m * (20 * (2 * Θ ^ 2) * (1 + Real.log (64 * Θ ^ 4))) ≤ Θ * (20 * (2 * Θ ^ 2) * (64 * Θ ^ 4)) :=
    mul_le_mul h_step_22233 aux_sym_5336 (by positivity) (by positivity)
  have aux_sym_3657 : c * (m * (20 * (2 * Θ ^ 2) * (1 + Real.log (64 * Θ ^ 4)))) ≤
      4 * (Θ * (20 * (2 * Θ ^ 2) * (64 * Θ ^ 4))) :=
    mul_le_mul hc aux_sym_5555 (by positivity) (by norm_num)
  have aux_sym_9236 : 4 * (Θ * (20 * (2 * Θ ^ 2) * (64 * Θ ^ 4))) = 10240 * Θ ^ 7 := by ring
  have h3 : (10240 : ℝ) ≤ Θ ^ 3 := by
    have h := pow_le_pow_left₀ (show (0 : ℝ) ≤ 100 by norm_num) hΘ 3
    norm_num at h
    linarith
  have aux_sym_4183 : 10240 * Θ ^ 7 ≤ Θ ^ 10 := by
    have h7 : (0 : ℝ) ≤ Θ ^ 7 := by positivity
    calc 10240 * Θ ^ 7 ≤ Θ ^ 3 * Θ ^ 7 := mul_le_mul_of_nonneg_right h3 h7
      _ = Θ ^ 10 := by ring
  have aux_sym_7150 : Θ ^ 10 ≤ R / ϖ := by
    rw [le_div_iff₀ hϖ, mul_comm]
    exact hR
  linarith

private theorem aux_le_lem_10198 {Θ m ϖ n d : ℝ} (hΘ : 100 ≤ Θ) (hm : 1 ≤ m) (hϖ : 40 * Θ ^ 2 ≤ ϖ)
    (hn : n ≤ 2 * Θ ^ 2) (aux_sym_6653 : 0 ≤ d) (hd : d ≤ ϖ * m / (4 * Θ ^ 2) + 1) : n * d ≤ ϖ * m := by
  have h_step_23845 : (0 : ℝ) < Θ := by linarith
  have s1 : n * d ≤ 2 * Θ ^ 2 * (ϖ * m / (4 * Θ ^ 2) + 1) := mul_le_mul hn hd aux_sym_6653 (by positivity)
  have s2 : 2 * Θ ^ 2 * (ϖ * m / (4 * Θ ^ 2) + 1) = ϖ * m / 2 + 2 * Θ ^ 2 := by field_simp; ring
  have aux_sym_7098 : 2 * Θ ^ 2 ≤ ϖ * m / 2 := by
    have : ϖ ≤ ϖ * m := le_mul_of_one_le_right (by nlinarith [sq_nonneg Θ]) hm
    nlinarith [sq_nonneg Θ]
  linarith

set_option maxHeartbeats 800000 in
theorem exp_nnreal_le_lem : ∃ C c : ℕ, ∀ (w : aux_sym_9833.AuxNs1686) (sc : AuxStruct286) (g : aux_sym_6503), aux_sym_6649 c sc g →
    ∀ (ε Θ : ℝ) (r κ m N : ℕ) [NeZero N] (ϖ : ℝ≥0) (i₀ kl aux_sym_2565 : ℕ),
      AuxNs6858 C c sc g ε Θ r κ m N ϖ i₀ kl aux_sym_2565 →
    ∀ E : Finset (Fin κ → Fin (m + 1) → ℤ),
    (∀ y ∈ E, ∀ k l, |((y k l : ℤ) : ℝ)| ≤ Real.exp (Θ ^ 2)) →
    ∀ R : ℕ, (ϖ : ℝ) * Θ ^ C ≤ R → (R : ℝ) ≤ ϖ * sc.T →
    ∀ X : aux_sym_1797 → aux_sym_8954 (finsetDef_78 E) N, AuxNs2909 X → ∀ B : aux_sym_788, B.Is X → ∀ i : Fin 3,
      (ϖ : ℝ) * aux_sym_6129 ((AuxStruct302.smul (aux_sym_4323 (aux_sym_1160 i)) (auxDef_66 (w := w) m (aux_sym_1160 i) (finsetDef_400 (finsetDef_78 E) N))).Y X)
          (aux_sym_788.aux_sym_191 w.A.toAuxStruct53 B) - ϖ * (m + aux_sym_7357.aux_decl_302 sc 5 / 3) ≤
        aux_sym_6129 (aux_sym_10033.aux_decl_664 R (ϖ • (AuxStruct302.smul (aux_sym_4323 (aux_sym_1160 i)) (auxDef_66 (w := w) m (aux_sym_1160 i)
          (finsetDef_400 (finsetDef_78 E) N))).Y X)) (aux_sym_788.aux_sym_191 w.A.toAuxStruct53 B) := by
  refine ⟨10, 3, ?_⟩
  intro w sc g h_step_31412 ε Θ r κ m N _ ϖ i₀ kl aux_sym_2565 hS E hE R hR₁ _ X hX B hB i
  set v : AuxNs269 := aux_sym_1160 i with aux_sym_6589
  set Y : w.A.M.F := (AuxStruct302.smul (aux_sym_4323 v) (auxDef_66 (w := w) m v (finsetDef_400 (finsetDef_78 E) N))).Y X with h_step_47949
  set aux_sym_6050 : w.A.M.F := aux_sym_788.aux_sym_191 w.A.toAuxStruct53 B with hnB
  have hΘ : (100 : ℝ) ≤ Θ := hS.aux_sym_1209
  have h_step_23845 : (0 : ℝ) < Θ := by linarith
  have hm1 : (1 : ℝ) ≤ m := by exact_mod_cast hS.fld_1701
  have h_step_22233 : (m : ℝ) ≤ Θ := le_trans (by exact_mod_cast hS.fld_1062) hS.r_le
  have h_step_14765 : (κ : ℝ) ≤ Θ := hS.fld_2473
  have h_step_18868 : (0 : ℝ) ≤ κ := Nat.cast_nonneg κ
  have hN1 : (1 : ℝ) ≤ N := by exact_mod_cast Nat.one_le_iff_ne_zero.mpr (NeZero.ne N)
  have h_step_33088 : Real.log N ≤ Θ := hS.log_fld_41
  set aux_sym_2776 : ℝ := N * (Real.exp (Θ ^ 2) + 1) with h_step_33532
  have h_step_13406 : (1 : ℝ) ≤ Real.exp (Θ ^ 2) := Real.one_le_exp (by positivity)
  have h1 : 1 ≤ aux_sym_2776 := by rw [h_step_33532]; nlinarith
  have h_step_15686 : ∀ x α, |(finsetDef_400 (finsetDef_78 E) N x α : ℝ)| ≤ aux_sym_2776 := fun x α => le_of_finset_lem_2 hE x α
  have hinj : Function.Injective (finsetDef_400 (finsetDef_78 E) N) := injective_of_finset_lem_6 _
  have h_step_27671 : Real.log (3 * aux_sym_2776) ≤ Θ ^ 2 + Θ + 3 := by
    have hpos : (0 : ℝ) < Real.exp (Θ ^ 2) + 1 := by positivity
    rw [h_step_33532, ← mul_assoc, Real.log_mul (by positivity) hpos.ne',
      Real.log_mul (by norm_num) (by linarith)]
    have aux_sym_7858 : Real.log 3 ≤ 3 - 1 := Real.log_le_sub_one_of_pos (by norm_num)
    have aux_sym_2758 : Real.exp (Θ ^ 2) + 1 ≤ Real.exp (Θ ^ 2 + 1) := by
      rw [Real.exp_add]
      have : (2 : ℝ) ≤ Real.exp 1 := by linarith [Real.add_one_le_exp (1 : ℝ)]
      nlinarith
    have aux_sym_755 : Real.log (Real.exp (Θ ^ 2) + 1) ≤ Θ ^ 2 + 1 := by
      calc Real.log (Real.exp (Θ ^ 2) + 1) ≤ Real.log (Real.exp (Θ ^ 2 + 1)) := Real.log_le_log hpos aux_sym_2758
        _ = Θ ^ 2 + 1 := Real.log_exp _
    linarith
  set σ : ℝ := 2 * Θ ^ 2 with h_step_55035
  have hσ : 1 ≤ σ := by nlinarith
  have h_step_49230 : (κ : ℝ) * (m + 1) * Real.log (3 * aux_sym_2776) ≤ σ ^ 2 := by
    have h_step_17229 : 0 ≤ Real.log (3 * aux_sym_2776) := Real.log_nonneg (by linarith)
    have e1 : (κ : ℝ) * (m + 1) ≤ Θ * (Θ + 1) := mul_le_mul h_step_14765 (by linarith) (by positivity) (by positivity)
    have e2 : (κ : ℝ) * (m + 1) * Real.log (3 * aux_sym_2776) ≤ Θ * (Θ + 1) * (Θ ^ 2 + Θ + 3) :=
      mul_le_mul e1 h_step_27671 h_step_17229 (by positivity)
    have f1 : Θ * (Θ + 1) ≤ 2 * Θ ^ 2 := by nlinarith
    have f2 : Θ ^ 2 + Θ + 3 ≤ 2 * Θ ^ 2 := by nlinarith
    have aux_sym_7858 : Θ * (Θ + 1) * (Θ ^ 2 + Θ + 3) ≤ (2 * Θ ^ 2) * (2 * Θ ^ 2) :=
      mul_le_mul f1 f2 (by positivity) (by positivity)
    have aux_sym_755 : (2 * Θ ^ 2) * (2 * Θ ^ 2) = σ ^ 2 := by rw [h_step_55035]; ring
    linarith
  have h_step_37984 : H X ≤ σ ^ 2 := (aux_sym_10207.Filter.MeasureFilterNs8.log_le_of_finset_lem_2 hinj h1 h_step_15686 X hX).trans h_step_49230
  have h_step_14260 : aux_sym_2804 aux_sym_6050 = aux_sym_2804 (aux_sym_9505 w.A.toAuxStruct53 X) := by
    have hB' : Setoid.ker X = B.aux_sym_353 := hB
    rw [hnB, aux_sym_10207.AuxNs124.AuxNs3147.aux_eq_lem_2182]
    simp only [aux_sym_788.top, aux_sym_9505, hB']
  have aux_sym_1930 : 0 ≤ aux_sym_2804 aux_sym_6050 := aux_sym_6881 _
  have hn : aux_sym_2804 aux_sym_6050 ≤ σ := by
    have hsq : aux_sym_2804 aux_sym_6050 ^ 2 ≤ σ ^ 2 := by rw [h_step_14260, aux_eq_lem_12804 hX.1]; exact h_step_37984
    nlinarith
  have aux_sym_9278 : Θ ^ 3 ≤ sc.T := hS.fld_748
  have aux_sym_9572 : (1 : ℝ) ≤ sc.T := le_trans (one_le_pow₀ (by linarith)) aux_sym_9278
  have h_step_45884 : sc.T ^ 3 ≤ g.β := h_step_31412.aux_sym_7415.2.2.2.1
  have h_step_23329 : sc.T ≤ sc.T ^ 3 := le_self_pow₀ aux_sym_9572 (by norm_num)
  have aux_sym_4200 : (1 : ℝ) ≤ Real.exp (i₀ * g.η) := Real.one_le_exp (by have := g.fld_2681.le; positivity)
  have h_step_14753 : 2 / 5 * g.β ≤ (ϖ : ℝ) := by
    rw [hS.exp_fld_16]
    have := g.fld_2271
    nlinarith
  have h_step_7507 : 100 * Θ ^ 2 ≤ Θ ^ 3 := by
    have : (0 : ℝ) ≤ Θ ^ 2 := by positivity
    calc 100 * Θ ^ 2 ≤ Θ * Θ ^ 2 := mul_le_mul_of_nonneg_right hΘ this
      _ = Θ ^ 3 := by ring
  have h_step_43973 : 20 * σ ≤ (ϖ : ℝ) := by rw [h_step_55035]; linarith
  have h_step_2318 : (0 : ℝ) < ϖ := by nlinarith
  have h_step_47700 : 0 < ϖ := by exact_mod_cast h_step_2318
  set δ : ℝ := 1 / (32 * Θ ^ 2) with h_step_52427
  have hδ : 0 < δ := by positivity
  have hδ₁ : δ ≤ 1 := by
    rw [h_step_52427, div_le_one (by positivity)]; nlinarith
  have h_step_19795 : ((aux_sym_4323 v : ℝ≥0) : ℝ) ≤ 4 := by cases v <;> norm_num [aux_sym_4323]
  have h_step_55678 : (0 : ℝ) ≤ ((aux_sym_4323 v : ℝ≥0) : ℝ) := (aux_sym_4323 v).2
  have aux_sym_7472 := aux_sym_10207.AuxNs1162.log_of_nnreal_finset_lem (w := w) hinj h1 h_step_15686 v (aux_sym_4323 v) hσ h_step_49230 hδ hδ₁ X hX
  obtain ⟨u, hu, hud⟩ := aux_sym_7472
  have hrange : ((aux_sym_4323 v : ℝ≥0) : ℝ) * (m * (20 * σ * (1 + Real.log (σ / δ)))) ≤ (R : ℝ) / ϖ :=
    aux_le_lem_46 hΘ (by positivity) h_step_22233 h_step_19795 h_step_2318 (by exact_mod_cast hR₁)
  have hu' : aux_sym_740 u ((R : ℝ) / ϖ) := aux_sym_740.mono hu hrange
  have hdist := dist_le_lem_252 h_step_47700 hu' hud
  have h_step_16509 : ((aux_sym_4323 v : ℝ≥0) : ℝ) * (m * δ) ≤ m / (8 * Θ ^ 2) := by
    have : (m : ℝ) * δ = m / (32 * Θ ^ 2) := by rw [h_step_52427]; ring
    rw [this]
    have e : (m : ℝ) / (8 * Θ ^ 2) = 4 * (m / (32 * Θ ^ 2)) := by field_simp; ring
    rw [e]
    exact mul_le_mul_of_nonneg_right h_step_19795 (by positivity)
  have hD : dist (aux_sym_10033.aux_decl_664 R (ϖ • Y)) (ϖ • Y) ≤ ϖ * m / (4 * Θ ^ 2) + 1 := by
    have : 2 * ((ϖ : ℝ) * (((aux_sym_4323 v : ℝ≥0) : ℝ) * (m * δ))) ≤ 2 * (ϖ * (m / (8 * Θ ^ 2))) :=
      mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left h_step_16509 h_step_2318.le) (by norm_num)
    have e : 2 * ((ϖ : ℝ) * (m / (8 * Θ ^ 2))) = ϖ * m / (4 * Θ ^ 2) := by field_simp; ring
    linarith
  have hD0 : 0 ≤ dist (aux_sym_10033.aux_decl_664 R (ϖ • Y)) (ϖ • Y) := dist_nonneg
  have h_step_7159 : aux_sym_2804 aux_sym_6050 * dist (ϖ • Y) (aux_sym_10033.aux_decl_664 R (ϖ • Y)) ≤ ϖ * m := by
    rw [dist_comm]
    exact aux_le_lem_10198 hΘ hm1 (by rw [h_step_55035] at h_step_43973; linarith) hn hD0 hD
  have key := dist_le_lem_5 aux_sym_6050 (ϖ • Y) (aux_sym_10033.aux_decl_664 R (ϖ • Y))
  rw [eq_of_nnreal_lem_359, aux_sym_876 aux_sym_6050 Y, aux_sym_876 aux_sym_6050] at key
  have h_step_1806 : 0 ≤ aux_sym_7357.aux_decl_302 sc 5 := by unfold aux_sym_7357.aux_decl_302; positivity
  nlinarith

end aux_sym_10207.Filter.MeasureZmodNs101
