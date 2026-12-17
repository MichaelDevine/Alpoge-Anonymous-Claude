module
public import Proofs.Measure.MeasureZmodFilter43
public import Proofs.Measure.MeasurableMeasureZmodLe14
public import Proofs.Measure.MeasureMatrixDetEq8

@[expose] public section

open MeasureTheory
open scoped NNReal BigOperators

noncomputable section

namespace aux_sym_10207.Filter.AuxNs4733

open aux_sym_9833 aux_sym_4249 aux_sym_4249.aux_sym_1256 aux_sym_10020 aux_sym_10207.AuxNs829 aux_sym_10207.Filter

variable {p : ℕ} [Fact p.Prime] {W : zmodPrimeDef_17 p} {D : AuxNs413 W}

private theorem eq_of_zmod_nnreal_lem_29 (S : aux_sym_4249.AuxNs4096.aux_sym_10109 D) (n : ℕ) {a a' : ℕ → ℝ → ℝ≥0}
    (h : ∀ j, ∀ μ ∈ aux_sym_4249.AuxNs4096.aux_decl_165 p, a j μ = a' j μ) (E : aux_sym_1797 → ZMod (p ^ n)) :
    aux_sym_9833.zmodPrimeNnrealDef_6 S n a E = aux_sym_9833.zmodPrimeNnrealDef_6 S n a' E := by
  unfold aux_sym_9833.zmodPrimeNnrealDef_6
  refine aux_eq_lem_11186 fun j _ => ?_
  congr 1
  funext μ
  by_cases hμ : μ ∈ aux_sym_4249.AuxNs4096.aux_decl_165 p
  · simp [aux_sym_9833.aux_sym_23, Set.indicator_of_mem hμ, h j μ hμ, h (j + 1) μ hμ]
  · simp [aux_sym_9833.aux_sym_23, Set.indicator_of_notMem hμ]

private theorem eq_of_zmod_nnreal_lem_32 (S : aux_sym_4249.AuxNs4096.aux_sym_10109 D) (n : ℕ) {σ : Type} [Fintype σ] {a a' : σ → ℕ → ℝ → ℝ≥0}
    (h : ∀ α j, ∀ μ ∈ aux_sym_4249.AuxNs4096.aux_decl_165 p, a α j μ = a' α j μ) (E : aux_sym_1797 → σ → ZMod (p ^ n)) :
    aux_sym_9833.Cone.aux_decl_413 S n a E = aux_sym_9833.Cone.aux_decl_413 S n a' E := by
  unfold aux_sym_9833.Cone.aux_decl_413
  exact aux_eq_lem_11186 fun α _ => eq_of_zmod_nnreal_lem_29 S n (h α) _

private theorem eq_of_zmod_lem_244 (S : aux_sym_4249.AuxNs4096.aux_sym_10109 D) (n : ℕ) {r : ℕ} {a a' : aux_decl_584 r}
    (h : ∀ i j, ∀ μ ∈ aux_sym_4249.AuxNs4096.aux_decl_165 p, a i j μ = a' i j μ) (Z : aux_sym_1797 → Fin (r + 1) → ZMod (p ^ n)) (v : AuxNs269) :
    zmodDef_159 S n a Z v = zmodDef_159 S n a' Z v := by
  cases v with
  | none => exact eq_of_zmod_nnreal_lem_32 S n (fun i => h (Fin.rev i)) Z
  | some t => exact eq_of_zmod_nnreal_lem_32 S n h _

private theorem eq_of_nnreal_lem_39 (ϖ : ℝ≥0) (v : Fin 3) : ϖ * aux_sym_4323 (aux_sym_115 v) = 5 * ϖ * (aux_decl_274 v).toNNReal := by
  apply NNReal.eq
  fin_cases v <;> simp [aux_sym_4323, aux_sym_115, aux_decl_274, A] <;> norm_num <;> ring

theorem dist_log_le_of_measurable_lem_2 (w : aux_sym_9833.AuxNs1686) (sc : AuxStruct286) {P : Nat.Primes} (h7 : 7 ≤ (P : ℕ)) {κ m : ℕ}
    (h_step_44034 : m < (P : ℕ)) {ϖ : ℝ≥0} (hϖ : 1 ≤ ϖ) {𝒥 : Set ℝ} (h_step_6528 : MeasurableSet 𝒥)
    (h_step_15586 : 𝒥 ⊆ Set.Ici (10 * (ϖ : ℝ))) (E : AuxStruct196 κ m → aux_sym_1797 → ZMod ((P : ℕ) ^ sc.n))
    (hE : AuxNs2909 fun o α => E α o) :
    dist ((w.core P).aux_decl_62 (ϖ⁻¹ • aux_sym_312 (P : ℕ) (zmodFinsetDef_21 P) (fun x => (ϖ * aux_sym_4323 (aux_sym_115 (zmodDef_246 P x))) •
        aux_sym_4518 Finset.univ fun k : Fin κ =>
          zmodDef_159 (w.sys P h7) sc.n (fun i : Fin (m + 1) => ((m : ℕ) - (i : ℕ)) •
            aux_sym_9833.Cone.auxDef_5939 sc.n (𝒥.indicator fun _ => (1 : ℝ≥0)))
            (fun o i => E (k, i) o) (aux_sym_115 (zmodDef_246 P x))) (AuxNs269.aux_sym_205 P (some 0))))
      ((w.core P).aux_decl_62 (((5 * m : ℕ) : ℝ≥0) • aux_sym_4518 Finset.univ fun k : Fin κ =>
        aux_sym_9833.Cone.aux_decl_413 (w.sys P h7) sc.n
          (fun _ : Fin (m + 1) => aux_sym_9833.Cone.auxDef_5939 sc.n (𝒥.indicator fun _ => (1 : ℝ≥0)))
          (fun o i => E (k, i) o))) ≤
      Real.sqrt (κ * ((m + 1) * m ^ 2 * sc.n * Real.log P)) / ϖ := by
  have h_step_41930 : aux_sym_4249.AuxNs4096.aux_decl_165 (P : ℕ) = Set.Ioo 1 ((P : ℕ) : ℝ) := w.aux_sym_545.1 P
  have h_step_47700 : ϖ ≠ 0 := (lt_of_lt_of_le one_pos hϖ).ne'
  set γ : ℝ → ℝ≥0 := 𝒥.indicator fun _ => (1 : ℝ≥0) with h_step_12806
  set J' : Set ℝ := 𝒥 ∩ aux_sym_4249.AuxNs4096.aux_decl_165 (P : ℕ) with hJ'
  set γ' : ℝ → ℝ≥0 := J'.indicator fun _ => (1 : ℝ≥0) with h_step_14228
  have hγ : ∀ μ ∈ aux_sym_4249.AuxNs4096.aux_decl_165 (P : ℕ), γ μ = γ' μ := by
    intro μ hμ
    by_cases h : μ ∈ 𝒥
    · rw [h_step_12806, h_step_14228, Set.indicator_of_mem h, Set.indicator_of_mem (show μ ∈ J' from ⟨h, hμ⟩)]
    · rw [h_step_12806, h_step_14228, Set.indicator_of_notMem h,
        Set.indicator_of_notMem (show μ ∉ J' from fun h' => h h'.1)]
  have h_step_26231 : ∀ j, ∀ μ ∈ aux_sym_4249.AuxNs4096.aux_decl_165 (P : ℕ),
      aux_sym_9833.Cone.auxDef_5939 sc.n γ j μ = aux_sym_9833.Cone.auxDef_5939 sc.n γ' j μ := by
    intro j μ hμ
    unfold aux_sym_9833.Cone.auxDef_5939
    split_ifs
    · exact hγ μ hμ
    · rfl
  have h_step_54700 : MeasurableSet J' := h_step_6528.inter (h_step_41930 ▸ measurableSet_Ioo)
  have hmeas : Measurable γ' := measurable_const.indicator h_step_54700
  have aux_sym_7917 : ∃ B : ℝ≥0, ∀ μ, γ' μ ≤ B := ⟨1, fun μ => by
    rw [h_step_14228]; unfold Set.indicator; split_ifs <;> simp⟩
  have hst : aux_sym_9833.AuxNs5949 sc.n (aux_sym_9833.Cone.auxDef_5939 sc.n γ') := aux_sym_9833.Cone.aux_lem_15404 hmeas aux_sym_7917 le_rfl
  have hUT : auxDef_3059 sc.n (auxDef_280 m sc.n γ') := fun i => by
    unfold auxDef_280
    rw [← Nat.cast_smul_eq_nsmul ℝ≥0]
    obtain ⟨h1, ⟨B, h2⟩, h3, h4⟩ := hst
    refine ⟨fun j => by rw [Pi.smul_apply]; exact (h1 j).const_smul _, ⟨((m - (i : ℕ) : ℕ) : ℝ≥0) * B, fun j μ => ?_⟩,
      fun j μ => ?_, fun j hj => ?_⟩
    · simp only [Pi.smul_apply, smul_eq_mul]
      exact mul_le_mul_of_nonneg_left (h2 j μ) (by positivity)
    · simp only [Pi.smul_apply, smul_eq_mul]
      exact mul_le_mul_of_nonneg_left (h3 j μ) (by positivity)
    · rw [Pi.smul_apply, h4 j hj, _root_.smul_zero]
  set Z : aux_sym_1797 → Fin κ → Fin (m + 1) → ZMod ((P : ℕ) ^ sc.n) := fun ω k i => E (k, i) ω with h_step_28647
  have aux_sym_5944 : AuxNs2909 Z := aux_sym_4249.aux_sym_1256.aux_sym_1069.aux_lem_17925 hE (Equiv.curry _ _ _)
  have h_step_45489 : ∀ k, AuxNs2909 fun ω => Z ω k := AuxNs2909.aux_sym_62 (E := fun k ω => Z ω k) aux_sym_5944
  have h_step_18954 : J' ⊆ Set.Ici (2 * (((5 : ℝ≥0) * ϖ : ℝ≥0) : ℝ)) ∩ aux_sym_4249.AuxNs4096.aux_decl_165 (P : ℕ) := by
    intro μ hμ
    refine ⟨?_, hμ.2⟩
    have := h_step_15586 hμ.1
    simp only [Set.mem_Ici] at this ⊢
    push_cast
    linarith
  have key := dist_log_le_of_measurable_lem (w.sys P h7) w.aux_sym_545 sc.aux_sym_1418 h7 h_step_44034 aux_sym_5944 h_step_54700 h_step_18954
  have hL : (fun x => (ϖ * aux_sym_4323 (aux_sym_115 (zmodDef_246 P x))) • aux_sym_4518 Finset.univ fun k : Fin κ =>
      zmodDef_159 (w.sys P h7) sc.n (fun i : Fin (m + 1) => ((m : ℕ) - (i : ℕ)) • aux_sym_9833.Cone.auxDef_5939 sc.n γ)
        (fun o i => E (k, i) o) (aux_sym_115 (zmodDef_246 P x))) =
      fun x => aux_sym_4518 Finset.univ fun k : Fin κ =>
        zmodDef_159 (w.sys P h7) sc.n (((5 : ℝ≥0) * ϖ * (aux_decl_274 (zmodDef_246 P x)).toNNReal) • auxDef_280 m sc.n γ')
          (fun ω => Z ω k) (aux_sym_115 (zmodDef_246 P x)) := by
    funext x
    rw [eq_of_nnreal_lem_39, aux_sym_670]
    refine aux_eq_lem_11186 fun k _ => ?_
    rw [eq_of_nnreal_lem_439 (w.sys P h7) hUT _ (h_step_45489 k)]
    congr 1
    refine eq_of_zmod_lem_244 (w.sys P h7) sc.n (fun i j μ hμ => ?_) _ _
    simp only [auxDef_280, Pi.smul_apply]
    rw [h_step_26231 j μ hμ]
  have h_step_43714 : (aux_sym_4518 Finset.univ fun k : Fin κ => aux_sym_9833.Cone.aux_decl_413 (w.sys P h7) sc.n
      (fun _ : Fin (m + 1) => aux_sym_9833.Cone.auxDef_5939 sc.n γ) (fun o i => E (k, i) o)) =
      aux_sym_4518 Finset.univ fun k : Fin κ => aux_sym_9833.Cone.aux_decl_413 (w.sys P h7) sc.n
        (fun _ : Fin (m + 1) => aux_sym_9833.Cone.auxDef_5939 sc.n γ') fun ω => Z ω k :=
    aux_eq_lem_11186 fun k _ => eq_of_zmod_nnreal_lem_32 (w.sys P h7) sc.n (fun _ j μ hμ => h_step_26231 j μ hμ) _
  have h_step_51115 : (aux_sym_4518 Finset.univ fun k : Fin κ => aux_sym_9833.Cone.aux_decl_413 (w.sys P h7) sc.n
      (fun _ : Fin (m + 1) => ((5 : ℝ≥0) * ϖ * (m : ℝ≥0)) • aux_sym_9833.Cone.auxDef_5939 sc.n γ') fun ω => Z ω k) =
      ((5 : ℝ≥0) * ϖ * (m : ℝ≥0)) • aux_sym_4518 Finset.univ fun k : Fin κ => aux_sym_9833.Cone.aux_decl_413 (w.sys P h7) sc.n
        (fun _ : Fin (m + 1) => aux_sym_9833.Cone.auxDef_5939 sc.n γ') fun ω => Z ω k := by
    rw [aux_sym_670]
    exact aux_eq_lem_11186 fun k _ => aux_sym_9833.Cone.eq_of_nnreal_lem_142 (w.sys P h7) (fun _ => hst) _ (h_step_45489 k)
  have hc : ((5 * m : ℕ) : ℝ≥0) = ϖ⁻¹ * ((5 : ℝ≥0) * ϖ * (m : ℝ≥0)) := by
    field_simp
    push_cast
    ring
  rw [hL, h_step_43714, hc, ← smul_smul, ← h_step_51115, (w.core P).aux_lem_6748.dist_eq, aux_sym_10020.dist_eq_of_nnreal_lem,
    div_eq_inv_mul, NNReal.coe_inv]
  refine mul_le_mul_of_nonneg_left ?_ (by positivity)
  exact (le_abs_self _).trans (Real.abs_le_sqrt key)

end aux_sym_10207.Filter.AuxNs4733
