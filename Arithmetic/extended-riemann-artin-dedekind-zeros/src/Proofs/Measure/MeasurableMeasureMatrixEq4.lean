module
public import Proofs.Measure.MeasurableMeasureIntegrableInjective
public import Proofs.Measure.MeasureMatrixDetEq8
public import Proofs.Measure.MeasurableMeasureIntegralEqZero5
public import Proofs.ZMod.ZmodPrimeNnrealMem
public import Proofs.Measure.MeasureFilterContinuousEq3
public import Proofs.Measure.MeasureIntegralLinIndepEq2

@[expose] public section

open MeasureTheory
open scoped NNReal BigOperators

noncomputable section

namespace aux_sym_10207.AuxNs4908

open aux_sym_4249 aux_sym_4249.aux_sym_1256 aux_sym_4249.AuxNs4096 aux_sym_10020 aux_sym_10207.AuxNs829 aux_sym_10207.Filter

variable {p : ℕ} [Fact p.Prime] {W : zmodPrimeDef_17 p} [W.IsDense] {D : AuxNs413 W} (S : aux_sym_10109 D) {r n : ℕ}


theorem eq_of_nnreal_lem_414 (t : ℝ≥0) (γ : ℝ → ℝ≥0) :
    t • auxDef_280 r n γ = nnrealDef_190 r (t • aux_sym_9833.Cone.auxDef_5939 n γ) 0 := by
  funext i j μ
  simp only [auxDef_280, nnrealDef_190, Pi.smul_apply, Pi.zero_apply, add_zero, smul_eq_mul, nsmul_eq_mul, Pi.mul_apply,
    Pi.natCast_apply]
  ring

theorem nnreal_eq_lem_80 (t : ℝ≥0) (γ : ℝ → ℝ≥0) (i : Fin (r + 1)) :
    (t • auxDef_280 r n γ) i = (t * ((r - (i : ℕ) : ℕ) : ℝ≥0)) • aux_sym_9833.Cone.auxDef_5939 n γ := by
  show t • ((r - (i : ℕ)) • aux_sym_9833.Cone.auxDef_5939 n γ) = _
  rw [← Nat.cast_smul_eq_nsmul ℝ≥0, smul_smul]

theorem nnreal_indicator_of_measurable_lem_3 {J : Set ℝ} (aux_sym_5952 : MeasurableSet J) (t : ℝ≥0) :
    auxDef_3059 n (t • auxDef_280 r n (J.indicator fun _ => (1 : ℝ≥0))) := fun i => by
  rw [nnreal_eq_lem_80]; exact of_measurable_nnreal_lem_28 aux_sym_5952 _

theorem nnreal_indicator_of_measurable_lem_2 {J : Set ℝ} (aux_sym_5952 : MeasurableSet J) {Z : aux_sym_1797 → Fin (r + 1) → ZMod (p ^ n)}
    (aux_sym_5944 : AuxNs2909 Z) (t aux_sym_5807 : ℝ≥0) (w : AuxNs269) :
    aux_sym_6129 (zmodDef_159 S n (t • auxDef_280 r n (J.indicator fun _ => (1 : ℝ≥0))) Z w)
      (aux_sym_9833.Cone.aux_decl_413 S n (fun _ : Fin (r + 1) =>
        (aux_sym_5807 * r) • aux_sym_9833.Cone.auxDef_5939 n (J.indicator fun _ => (1 : ℝ≥0))) Z) =
      n * t * aux_sym_5807 * r * integralPrimeNnrealDef p (aux_sym_9833.aux_sym_23 p (J.indicator fun _ => (1 : ℝ≥0)))
        (aux_sym_9833.aux_sym_23 p (J.indicator fun _ => (1 : ℝ≥0))) * (r * (r + 1) / 2) := by
  have h_step_14040 : auxDef_3059 n (fun _ : Fin (r + 1) =>
      (aux_sym_5807 * r) • aux_sym_9833.Cone.auxDef_5939 n (J.indicator fun _ => (1 : ℝ≥0))) := fun _ => of_measurable_nnreal_lem_28 aux_sym_5952 _
  rw [← aux_eq_lem_16253 S h_step_14040 (fun _ => rfl) aux_sym_5944 w, aux_eq_lem_2989 S (nnreal_indicator_of_measurable_lem_3 aux_sym_5952 t) h_step_14040 aux_sym_5944]
  unfold primeSumDef
  simp only [nnreal_eq_lem_80, of_nnreal_lem_468, NNReal.coe_mul, NNReal.coe_natCast]
  rw [← sum_eq_lem_278 r, Finset.mul_sum]
  refine Finset.sum_congr rfl fun i _ => ?_
  ring

theorem nnreal_indicator_of_measurable_lem_5 {J : Set ℝ} (aux_sym_5952 : MeasurableSet J) {Z : aux_sym_1797 → Fin (r + 1) → ZMod (p ^ n)}
    (aux_sym_5944 : AuxNs2909 Z) (aux_sym_5807 : ℝ≥0) :
    aux_sym_6129 (aux_sym_9833.Cone.aux_decl_413 S n (fun _ : Fin (r + 1) =>
             (aux_sym_5807 * r) • aux_sym_9833.Cone.auxDef_5939 n (J.indicator fun _ => (1 : ℝ≥0))) Z)
      (aux_sym_9833.Cone.aux_decl_413 S n (fun _ : Fin (r + 1) =>
        (aux_sym_5807 * r) • aux_sym_9833.Cone.auxDef_5939 n (J.indicator fun _ => (1 : ℝ≥0))) Z) =
      (r + 1) * (n * (((r : ℝ) * aux_sym_5807) ^ 2 * integralPrimeNnrealDef p (aux_sym_9833.aux_sym_23 p (J.indicator fun _ => (1 : ℝ≥0)))
        (aux_sym_9833.aux_sym_23 p (J.indicator fun _ => (1 : ℝ≥0))))) := by
  rw [aux_sym_9833.Cone.sum_eq_lem_225 S (fun _ => of_measurable_nnreal_lem_28 aux_sym_5952 _) (fun _ => of_measurable_nnreal_lem_28 aux_sym_5952 _) aux_sym_5944]
  simp only [of_nnreal_lem_468, Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
  push_cast
  ring

theorem log_nnreal_le_of_measurable_lem_2 (hW : aux_sym_9833.auxDef_5356) (hn : 1 ≤ n) (hp : 7 ≤ p)
    {Z : aux_sym_1797 → Fin (r + 1) → ZMod (p ^ n)} (aux_sym_5944 : AuxNs2909 Z) {aux_sym_5807 : ℝ≥0} {J : Set ℝ}
    (aux_sym_5952 : MeasurableSet J) (h_step_18954 : J ⊆ Set.Ici (2 * (aux_sym_5807 : ℝ)) ∩ aux_decl_165 p) {Δ : Type} {Z' : aux_sym_1797 → Δ}
    (h_step_29191 : Indep Z Z') {y : OnePoint (ZMod p) → W.M.F} (hy : ∀ v ∈ zmodFinsetDef_21 p, aux_sym_34 Z' (y v))
    (s : OnePoint (ZMod p)) :
    aux_sym_2804 (aux_sym_312 p (zmodFinsetDef_21 p) (fun x => zmodDef_159 S n ((aux_sym_5807 * (aux_decl_274 (zmodDef_246 p x)).toNNReal) •
            auxDef_280 r n (J.indicator fun _ => (1 : ℝ≥0))) Z (aux_sym_115 (zmodDef_246 p x)) ⊞₂ y x) s) ^ 2 ≤
      n * ((r + 1) * r ^ 2 * Real.log p + (r + 1) * ((r : ℝ) * aux_sym_5807) ^ 2 *
        integralPrimeNnrealDef p (aux_sym_9833.aux_sym_23 p (J.indicator fun _ => (1 : ℝ≥0))) (aux_sym_9833.aux_sym_23 p (J.indicator fun _ => (1 : ℝ≥0)))) +
      aux_sym_2804 (aux_sym_312 p (zmodFinsetDef_21 p) y s) ^ 2 := by
  classical
  have h := finset_sum_le_of_zmod_lem_3 S hW hn aux_sym_5944 h_step_29191 (zmodFinsetDef_21 p)
    (fun x => (aux_sym_5807 * (aux_decl_274 (zmodDef_246 p x)).toNNReal) • aux_sym_9833.Cone.auxDef_5939 n (J.indicator fun _ => (1 : ℝ≥0)))
    (fun _ => 0) (fun _ => of_measurable_nnreal_lem_28 aux_sym_5952 _) (fun _ => nnreal_lem) (auxDef_10989 p) eq_of_zmod_lem_61 hy s
  have h_step_12015 : aux_sym_312 p (zmodFinsetDef_21 p) (fun x => zmodDef_159 S n ((aux_sym_5807 * (aux_decl_274 (zmodDef_246 p x)).toNNReal) •
        auxDef_280 r n (J.indicator fun _ => (1 : ℝ≥0))) Z (aux_sym_115 (zmodDef_246 p x)) ⊞₂ y x) s =
      aux_sym_312 p (zmodFinsetDef_21 p) (fun v => zmodDef_159 S n (nnrealDef_190 r ((aux_sym_5807 * (aux_decl_274 (zmodDef_246 p v)).toNNReal) •
        aux_sym_9833.Cone.auxDef_5939 n (J.indicator fun _ => (1 : ℝ≥0))) 0) Z (auxDef_10989 p v) ⊞₂ y v) s := by
    refine aux_eq_lem_16612 (fun x hx => ?_) _
    rw [auxDef_10989, if_pos hx, ← eq_of_nnreal_lem_414]
  rw [h_step_12015]
  refine le_trans h (add_le_add_left ?_ _)
  refine le_trans (Finset.sum_le_sum fun j hj =>
    log_nnreal_le_of_measurable_lem (r := r) (n := n) hW hp aux_sym_5952 h_step_18954 (Finset.mem_range.1 hj)) ?_
  rw [Finset.sum_const, Finset.card_range, nsmul_eq_mul]

theorem eq_zero_of_zmod_lem_13 {κ : ℕ} {Z : aux_sym_1797 → Fin κ → Fin (r + 1) → ZMod (p ^ n)} (aux_sym_5944 : AuxNs2909 Z)
    (e : (Fin (r + 1) → ZMod (p ^ n)) ≃ (Fin (r + 1) → ZMod (p ^ n))) :
    ∃ ℒ : Set W.M.F, AuxNs938 ℒ ∧
      (∀ a : aux_decl_584 r, auxDef_3059 n a → ∀ k, aux_sym_9833.Cone.aux_decl_413 S n a (fun ω => e (Z ω k)) ∈ ℒ) ∧
      (∀ a b : aux_decl_584 r, auxDef_3059 n a → auxDef_3059 n b → ∀ k l, k ≠ l →
        aux_sym_6129 (aux_sym_9833.Cone.aux_decl_413 S n a (fun ω => e (Z ω k))) (aux_sym_9833.Cone.aux_decl_413 S n b (fun ω => e (Z ω l))) = 0) := by
  classical
  let Φ : (Fin κ → Fin (r + 1) → ZMod (p ^ n)) ≃ (Fin κ × Fin (r + 1) → ZMod (p ^ n)) :=
    (Equiv.piCongrRight fun _ => e).trans (Equiv.curry (Fin κ) (Fin (r + 1)) (ZMod (p ^ n))).symm
  have hΦ : AuxNs2909 (Φ ∘ Z) := aux_sym_5944.comp (aux_lem_18682 Φ)
  obtain ⟨ℒ, h_step_50765, hmem, -, h_step_6597⟩ := S.eq_zero_of_zmod_lem_25 (E := fun α ω => Φ (Z ω) α) hΦ
  have aux_sym_2202 : ∀ (a : aux_decl_584 r) (k : Fin κ), aux_sym_9833.Cone.aux_decl_413 S n a (fun ω => e (Z ω k)) =
      aux_sym_4518 Finset.univ fun i => aux_sym_9833.zmodPrimeNnrealDef_6 S n (a i) (fun ω => Φ (Z ω) (k, i)) := fun a k => rfl
  refine ⟨ℒ, h_step_50765, fun a ha k => ?_, fun a b ha hb k l aux_sym_8910 => ?_⟩
  · rw [aux_sym_2202 a k]
    exact h_step_50765.aux_mem_lem_868 fun i _ => hmem (k, i) _ (aux_sym_9833.Cone.aux_sym_6999 S (ha i))
  · rw [aux_sym_2202 a k, aux_sym_2202 b l, h_step_50765.sum_eq_lem_423 (fun i _ => hmem (k, i) _ (aux_sym_9833.Cone.aux_sym_6999 S (ha i)))
      (fun i _ => hmem (l, i) _ (aux_sym_9833.Cone.aux_sym_6999 S (hb i)))]
    refine Finset.sum_eq_zero fun i _ => Finset.sum_eq_zero fun j _ => ?_
    exact h_step_6597 (k, i) (l, j) _ _ (fun h => aux_sym_8910 (congrArg Prod.fst h)) (aux_sym_9833.Cone.aux_sym_6999 S (ha i))
      (aux_sym_9833.Cone.aux_sym_6999 S (hb j))

theorem eq_zero_of_zmod_lem_8 {κ : ℕ} {Z : aux_sym_1797 → Fin κ → Fin (r + 1) → ZMod (p ^ n)} (aux_sym_5944 : AuxNs2909 Z)
    (w : AuxNs269) :
    ∃ ℒ : Set W.M.F, AuxNs938 ℒ ∧
      (∀ a : aux_decl_584 r, auxDef_3059 n a → ∀ k, zmodDef_159 S n a (fun ω => Z ω k) w ∈ ℒ) ∧
      (∀ a b : aux_decl_584 r, auxDef_3059 n a → auxDef_3059 n b → ∀ k l, k ≠ l →
        aux_sym_6129 (zmodDef_159 S n a (fun ω => Z ω k) w) (zmodDef_159 S n b (fun ω => Z ω l) w) = 0) := by
  classical
  cases w with
  | none =>
    obtain ⟨ℒ, h_step_50765, hmem, h_step_6597⟩ := eq_zero_of_zmod_lem_13 S aux_sym_5944 (Equiv.refl _)
    exact ⟨ℒ, h_step_50765, fun a ha k => hmem (a ∘ Fin.rev) (fun i => ha _) k,
      fun a b ha hb k l aux_sym_8910 => h_step_6597 _ _ (fun i => ha _) (fun i => hb _) k l aux_sym_8910⟩
  | some v =>
    let C := matrixDef_314 r ((v : ℤ) : ZMod (p ^ n))
    have hC : IsUnit C.det := by rw [det_eq_lem_36]; exact isUnit_one
    let e : (Fin (r + 1) → ZMod (p ^ n)) ≃ (Fin (r + 1) → ZMod (p ^ n)) :=
      { toFun := fun x => Matrix.mulVec C x
        invFun := fun x => Matrix.mulVec C⁻¹ x
        left_inv := fun x => by simp [Matrix.mulVec_mulVec, Matrix.nonsing_inv_mul _ hC]
        right_inv := fun x => by simp [Matrix.mulVec_mulVec, Matrix.mul_nonsing_inv _ hC] }
    obtain ⟨ℒ, h_step_50765, hmem, h_step_6597⟩ := eq_zero_of_zmod_lem_13 S aux_sym_5944 e
    exact ⟨ℒ, h_step_50765, fun a ha k => hmem a ha k, fun a b ha hb k l aux_sym_8910 => h_step_6597 a b ha hb k l aux_sym_8910⟩

end aux_sym_10207.AuxNs4908
