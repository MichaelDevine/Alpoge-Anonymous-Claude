module
public import Proofs.Topology.ZmodFilterFinset
public import Proofs.Measure.MeasureZmodPrime69
public import Proofs.Measure.MeasurableMeasureMatrixEq4
public import Proofs.Measure.MeasureMatrixDetEq8
public import Proofs.Polynomial.PolyZmodPrimeLe4
public import Proofs.Measure.MeasurableMeasureIntegralEqZero5
public import Proofs.ZMod.ZmodPrimeNnrealMem
public import Proofs.Measure.MeasureFilterContinuousEq3
public import Proofs.Measure.MeasureIntegralLinIndepEq2
public import Proofs.Measure.MeasureZmodPrimeEq51
public import Proofs.Measure.MeasurableMeasureFinsetLe2

@[expose] public section

open MeasureTheory
open scoped NNReal BigOperators

noncomputable section

namespace aux_sym_10207.Filter

open aux_sym_4249 aux_sym_4249.aux_sym_1256 aux_sym_4249.AuxNs4096 aux_sym_10020 aux_sym_10207.AuxNs829 aux_sym_10207.AuxNs4908

variable {p : ℕ} [Fact p.Prime] {W : zmodPrimeDef_17 p} [W.IsDense] {D : AuxNs413 W} (S : aux_sym_10109 D) {r n : ℕ}

theorem dist_log_le_of_measurable_lem_3 (hW : aux_sym_9833.auxDef_5356) (hn : 1 ≤ n) (hp : 7 ≤ p) (hrp : r < p)
    {Z : aux_sym_1797 → Fin (r + 1) → ZMod (p ^ n)} (aux_sym_5944 : AuxNs2909 Z) {aux_sym_5807 : ℝ≥0} {J : Set ℝ}
    (aux_sym_5952 : MeasurableSet J) (h_step_18954 : J ⊆ Set.Ici (2 * (aux_sym_5807 : ℝ)) ∩ aux_decl_165 p) :
    dist (aux_sym_312 p (zmodFinsetDef_21 p) (fun x => zmodDef_159 S n ((aux_sym_5807 * (aux_decl_274 (zmodDef_246 p x)).toNNReal) •
        auxDef_280 r n (J.indicator fun _ => (1 : ℝ≥0))) Z (aux_sym_115 (zmodDef_246 p x))) (AuxNs269.aux_sym_205 p (some 0)))
      (aux_sym_9833.Cone.aux_decl_413 S n (fun _ : Fin (r + 1) =>
        (aux_sym_5807 * r) • aux_sym_9833.Cone.auxDef_5939 n (J.indicator fun _ => (1 : ℝ≥0))) Z) ^ 2 ≤
      (r + 1) * r ^ 2 * n * Real.log p := by
  classical
  set I : ℝ := integralPrimeNnrealDef p (aux_sym_9833.aux_sym_23 p (J.indicator fun _ => (1 : ℝ≥0)))
    (aux_sym_9833.aux_sym_23 p (J.indicator fun _ => (1 : ℝ≥0))) with hI
  set z : OnePoint (ZMod p) → W.M.F := fun x => zmodDef_159 S n ((aux_sym_5807 * (aux_decl_274 (zmodDef_246 p x)).toNNReal) •
    auxDef_280 r n (J.indicator fun _ => (1 : ℝ≥0))) Z (aux_sym_115 (zmodDef_246 p x)) with hz
  set X := aux_sym_9833.Cone.aux_decl_413 S n (fun _ : Fin (r + 1) =>
    (aux_sym_5807 * r) • aux_sym_9833.Cone.auxDef_5939 n (J.indicator fun _ => (1 : ℝ≥0))) Z with hX
  set s := AuxNs269.aux_sym_205 p (some 0)
  have h1 := log_nnreal_le_of_measurable_lem_2 S hW hn hp aux_sym_5944 aux_sym_5952 h_step_18954 (Z' := fun _ : aux_sym_1797 => ()) (AuxNs325.aux_lem_29309 aux_sym_5944.1)
    (y := fun _ => 0) (fun _ _ => AuxNs423.aux_sym_10174 _) s
  simp only [aux_sym_10020.aux_sym_4274, AuxNs5099.aux_eq_zero_lem_2115, aux_sym_10020.aux_eq_zero_lem_2150] at h1
  have h3 : n * aux_sym_5807 ^ 2 * r * I * 2 * (r * (r + 1) / 2) ≤ aux_sym_6129 (aux_sym_312 p (zmodFinsetDef_21 p) z s) X := by
    refine le_trans (le_of_eq ?_) (sum_le_lem_237 (zmodFinsetDef_21 p) z s X)
    rw [Finset.sum_congr rfl fun x _ => nnreal_indicator_of_measurable_lem_2 S aux_sym_5952 aux_sym_5944 _ aux_sym_5807 _,
      sum_eq_lem_872 (fun k => (n : ℝ) * ((aux_sym_5807 * (aux_decl_274 k).toNNReal : ℝ≥0) : ℝ) * aux_sym_5807 * r * I * (r * (r + 1) / 2))]
    simp only [NNReal.coe_mul, fun k => Real.coe_toNNReal _ (sum_le_lem_387.1 k).1]
    simp only [mul_assoc, ← Finset.mul_sum]
    simp only [← mul_assoc, ← Finset.sum_mul, sum_le_lem_387.2]
    ring
  rw [aux_sym_10020.dist_lem, ← aux_sym_10020.aux_sym_2604 X, hX, nnreal_indicator_of_measurable_lem_5 S aux_sym_5952 aux_sym_5944 aux_sym_5807]
  push_cast at h1 h3 ⊢
  nlinarith

private theorem sum_eq_lem_477 {κ : ℕ} (f : Fin κ → Fin κ → ℝ) (hf : ∀ k l, k ≠ l → f k l = 0) :
    ∑ k, ∑ l, f k l = ∑ k, f k k :=
  Finset.sum_congr rfl fun k _ =>
    Finset.sum_eq_single k (fun l _ hl => hf k l (Ne.symm hl)) (by simp)

theorem dist_log_le_of_measurable_lem (hW : aux_sym_9833.auxDef_5356) (hn : 1 ≤ n) (hp : 7 ≤ p) (hrp : r < p)
    {κ : ℕ} {Z : aux_sym_1797 → Fin κ → Fin (r + 1) → ZMod (p ^ n)} (aux_sym_5944 : AuxNs2909 Z) {aux_sym_5807 : ℝ≥0} {J : Set ℝ}
    (aux_sym_5952 : MeasurableSet J) (h_step_18954 : J ⊆ Set.Ici (2 * (aux_sym_5807 : ℝ)) ∩ aux_decl_165 p) :
    dist (aux_sym_312 p (zmodFinsetDef_21 p) (fun x => aux_sym_4518 Finset.univ fun k : Fin κ =>
        zmodDef_159 S n ((aux_sym_5807 * (aux_decl_274 (zmodDef_246 p x)).toNNReal) • auxDef_280 r n (J.indicator fun _ => (1 : ℝ≥0)))
          (fun ω => Z ω k) (aux_sym_115 (zmodDef_246 p x))) (AuxNs269.aux_sym_205 p (some 0)))
      (aux_sym_4518 Finset.univ fun k : Fin κ => aux_sym_9833.Cone.aux_decl_413 S n (fun _ : Fin (r + 1) =>
        (aux_sym_5807 * r) • aux_sym_9833.Cone.auxDef_5939 n (J.indicator fun _ => (1 : ℝ≥0))) fun ω => Z ω k) ^ 2 ≤
      κ * ((r + 1) * r ^ 2 * n * Real.log p) := by
  classical
  set I : ℝ := integralPrimeNnrealDef p (aux_sym_9833.aux_sym_23 p (J.indicator fun _ => (1 : ℝ≥0)))
    (aux_sym_9833.aux_sym_23 p (J.indicator fun _ => (1 : ℝ≥0))) with hI
  set c : aux_decl_584 r := fun _ => (aux_sym_5807 * r) • aux_sym_9833.Cone.auxDef_5939 n (J.indicator fun _ => (1 : ℝ≥0)) with hc
  have h_step_14040 : auxDef_3059 n c := fun _ => of_measurable_nnreal_lem_28 aux_sym_5952 _
  have h_step_45489 : ∀ k, AuxNs2909 fun ω => Z ω k := fun k => ((aux_iff_lem_1763 (E := fun k ω => Z ω k)).1 aux_sym_5944).1 k
  set L : Fin κ → OnePoint (ZMod p) → W.M.F := fun k x =>
    zmodDef_159 S n ((aux_sym_5807 * (aux_decl_274 (zmodDef_246 p x)).toNNReal) • auxDef_280 r n (J.indicator fun _ => (1 : ℝ≥0)))
      (fun ω => Z ω k) (aux_sym_115 (zmodDef_246 p x)) with hL
  set h_step_54834 : Fin κ → W.M.F := fun k => aux_sym_9833.Cone.aux_decl_413 S n c fun ω => Z ω k with h_step_6856
  set s0 := AuxNs269.aux_sym_205 p (some 0)
  choose ℒ h_step_50765 hmem h_step_6597 using fun w => eq_zero_of_zmod_lem_8 S aux_sym_5944 w
  have h_step_10031 : ∀ k w, h_step_54834 k = zmodDef_159 S n c (fun ω => Z ω k) w := fun k w =>
    (aux_eq_lem_16253 S h_step_14040 (fun _ => rfl) (h_step_45489 k) w).symm
  have h_step_18642 : ∀ k x, L k x ∈ ℒ (aux_sym_115 (zmodDef_246 p x)) := fun k x => hmem _ _ (nnreal_indicator_of_measurable_lem_3 aux_sym_5952 _) k
  have h_step_4508 : ∀ k w, h_step_54834 k ∈ ℒ w := fun k w => by rw [h_step_10031 k w]; exact hmem w c h_step_14040 k
  set B : ℝ := n * ((r + 1) * r ^ 2 * Real.log p + (r + 1) * ((r : ℝ) * aux_sym_5807) ^ 2 * I) with hB
  have hB0 : 0 ≤ B := by
    have : 0 ≤ I := by
      rw [hI, ← integral_eq_of_nnreal_lem_4]
      exact setIntegral_nonneg aux_sym_9833.Cone.measurable_lem_43 fun μ _ => mul_nonneg (NNReal.coe_nonneg _) (NNReal.coe_nonneg _)
    have : 0 ≤ Real.log p := Real.log_nonneg (by exact_mod_cast (Fact.out : p.Prime).one_lt.le)
    positivity
  have hnorm : ∀ t : Finset (Fin κ),
      aux_sym_2804 (aux_sym_312 p (zmodFinsetDef_21 p) (fun x => aux_sym_4518 t fun k => L k x) s0) ^ 2 ≤ t.card * B := by
    intro t
    refine Finset.induction_on t ?_ ?_
    · simp only [aux_sym_8059, AuxNs5099.aux_eq_zero_lem_2115, aux_sym_10020.aux_eq_zero_lem_2150, Finset.card_empty]
      simp
    · intro a t ha ih
      have hsplit : (fun x => aux_sym_4518 (insert a t) fun k => L k x) =
          fun x => L a x ⊞₂ aux_sym_4518 t fun k => L k x := by
        funext x
        exact eq_of_finset_lem_289 (h_step_50765 (aux_sym_115 (zmodDef_246 p x))) ha fun k _ => h_step_18642 k x
      have hind : Indep (fun ω => Z ω a) fun ω (k : t) => Z ω k :=
        AuxNs2909.aux_lem_20109 (E := fun k ω => Z ω k) aux_sym_5944 (i := Subtype.val) fun k h => ha (h ▸ k.2)
      have hfix : ∀ v ∈ zmodFinsetDef_21 p, aux_sym_34 (fun ω (k : t) => Z ω k) (aux_sym_4518 t fun k => L k v) := by
        intro v _ g hg
        rw [eq_of_finset_lem_52]
        refine aux_eq_lem_11186 fun k hk => ?_
        refine aux_sym_34.mono (aux_lem_4526 S (nnreal_indicator_of_measurable_lem_3 aux_sym_5952 _) (h_step_45489 k) _) (fun ω ω' h => ?_) g hg
        exact congrFun h ⟨k, hk⟩
      have h := log_nnreal_le_of_measurable_lem_2 S hW hn hp (h_step_45489 a) aux_sym_5952 h_step_18954 hind hfix s0
      rw [hsplit, Finset.card_insert_of_notMem ha]
      calc aux_sym_2804 (aux_sym_312 p (zmodFinsetDef_21 p) (fun x => L a x ⊞₂ aux_sym_4518 t fun k => L k x) s0) ^ 2
          ≤ B + aux_sym_2804 (aux_sym_312 p (zmodFinsetDef_21 p) (fun x => aux_sym_4518 t fun k => L k x) s0) ^ 2 := h
        _ ≤ ((t.card + 1 : ℕ) : ℝ) * B := by push_cast; nlinarith [ih]
  have hX2 : aux_sym_6129 (aux_sym_4518 Finset.univ h_step_54834) (aux_sym_4518 Finset.univ h_step_54834) =
      κ * ((r + 1) * (n * (((r : ℝ) * aux_sym_5807) ^ 2 * I))) := by
    rw [(h_step_50765 (aux_sym_115 0)).sum_eq_lem_423 (fun k _ => h_step_4508 k _) (fun k _ => h_step_4508 k _),
      sum_eq_lem_477 _ fun k l aux_sym_8910 => by rw [h_step_10031 k (aux_sym_115 0), h_step_10031 l (aux_sym_115 0)]; exact h_step_6597 _ c c h_step_14040 h_step_14040 k l aux_sym_8910]
    simp only [h_step_6856, hc, nnreal_indicator_of_measurable_lem_5 S aux_sym_5952 (h_step_45489 _) aux_sym_5807, Finset.sum_const, Finset.card_univ,
      Fintype.card_fin, nsmul_eq_mul, hI]
  have h_step_44339 : ∀ x, aux_sym_6129 (aux_sym_4518 Finset.univ fun k => L k x) (aux_sym_4518 Finset.univ h_step_54834) =
      κ * (n * (aux_sym_5807 * (aux_decl_274 (zmodDef_246 p x)).toNNReal : ℝ≥0) * aux_sym_5807 * r * I * (r * (r + 1) / 2)) := fun x => by
    rw [(h_step_50765 (aux_sym_115 (zmodDef_246 p x))).sum_eq_lem_423 (fun k _ => h_step_18642 k x) (fun k _ => h_step_4508 k _),
      sum_eq_lem_477 _ fun k l aux_sym_8910 => by
        rw [h_step_10031 l (aux_sym_115 (zmodDef_246 p x))]; exact h_step_6597 _ _ c (nnreal_indicator_of_measurable_lem_3 aux_sym_5952 _) h_step_14040 k l aux_sym_8910]
    simp only [hL, h_step_6856, hc, nnreal_indicator_of_measurable_lem_2 S aux_sym_5952 (h_step_45489 _), Finset.sum_const, Finset.card_univ,
      Fintype.card_fin, nsmul_eq_mul, hI]
  have h3 : κ * (n * aux_sym_5807 ^ 2 * r * I * 2 * (r * (r + 1) / 2)) ≤
      aux_sym_6129 (aux_sym_312 p (zmodFinsetDef_21 p) (fun x => aux_sym_4518 Finset.univ fun k => L k x) s0) (aux_sym_4518 Finset.univ h_step_54834) := by
    refine le_trans (le_of_eq ?_) (sum_le_lem_237 (zmodFinsetDef_21 p) _ s0 _)
    rw [Finset.sum_congr rfl fun x _ => h_step_44339 x, sum_eq_lem_872 (fun k => (κ : ℝ) *
      (n * ((aux_sym_5807 * (aux_decl_274 k).toNNReal : ℝ≥0) : ℝ) * aux_sym_5807 * r * I * (r * (r + 1) / 2)))]
    simp only [NNReal.coe_mul, fun k => Real.coe_toNNReal _ (sum_le_lem_387.1 k).1]
    simp only [mul_assoc, ← Finset.mul_sum]
    simp only [← mul_assoc, ← Finset.sum_mul, sum_le_lem_387.2]
    ring
  have h1 := hnorm Finset.univ
  rw [Finset.card_univ, Fintype.card_fin] at h1
  rw [aux_sym_10020.dist_lem, ← aux_sym_10020.aux_sym_2604 (aux_sym_4518 Finset.univ h_step_54834), hX2]
  push_cast at h1 h3 ⊢
  nlinarith

end aux_sym_10207.Filter
