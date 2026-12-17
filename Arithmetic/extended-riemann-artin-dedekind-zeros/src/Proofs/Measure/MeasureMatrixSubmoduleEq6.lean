module
public import Proofs.Measure.MeasureZmodPrime76

@[expose] public section

open MeasureTheory
open scoped NNReal BigOperators
noncomputable section
namespace aux_sym_10207.AuxNs829.MeasureMatrixNs24
open aux_sym_4249 aux_sym_4249.aux_sym_1256 aux_sym_4249.AuxNs4096 aux_sym_10020 AuxNs355 aux_sym_10033 aux_sym_10207.AuxNs829.AuxNs1876

variable {p : ℕ} [Fact p.Prime] {W : zmodPrimeDef_17 p} [W.IsDense] {D : AuxNs413 W} (S : aux_sym_10109 D) {r : ℕ}
  {U : Set ℝ} {lam : ℝ≥0} {ι : ℕ ↪ ℕ}

private theorem nnreal_eq_of_zmod_lem {γ : ℝ → ℝ≥0} (hγ : aux_sym_8188 p γ) (k : ℕ) {E : aux_sym_1797 → ZMod (p ^ 1)} (hE : AuxNs2909 E) :
    aux_sym_9833.zmodPrimeNnrealDef_6 S 1 (k • aux_sym_9833.Cone.auxDef_5939 1 γ) E = (k : ℝ≥0) • S.G γ 1 1 E := by
  unfold aux_sym_9833.zmodPrimeNnrealDef_6
  rw [Finset.range_one, aux_eq_lem_1467]
  have h1 : (k • aux_sym_9833.Cone.auxDef_5939 1 γ) 0 - (k • aux_sym_9833.Cone.auxDef_5939 1 γ) (0 + 1) = (k : ℝ≥0) • γ := by
    funext μ
    simp [aux_sym_9833.Cone.auxDef_5939, nsmul_eq_mul]
  have h2 : aux_sym_9833.aux_sym_23 p ((k : ℝ≥0) • γ) = (k : ℝ≥0) • γ := by
    funext μ
    by_cases hμ : μ ∈ aux_decl_165 p
    · simp [aux_sym_9833.aux_sym_23, hμ]
    · simp [aux_sym_9833.aux_sym_23, hμ, hγ.2 μ hμ]
  rw [h1, h2]
  exact S.aux_eq_lem_8545 hγ _ le_rfl hE

omit [Fact p.Prime] in
private theorem aux_le_lem_5589 {a : aux_sym_7019 p 0} {d : ℕ} (ha : a ∈ aux_sym_4249.AuxNs4096.low p 0 d) :
    aux_sym_4249.AuxNs4096.aux_decl_292 a 1 ≤ aux_sym_4249.AuxNs4096.low p 0 d := by
  unfold aux_sym_4249.AuxNs4096.aux_decl_292
  rw [Submodule.span_le, Set.singleton_subset_iff]
  exact Submodule.smul_mem _ _ ha

omit [Fact p.Prime] in
private theorem aux_mem_lem_384 {l d : ℕ} (h : l < d) : (aux_sym_253 l : aux_sym_7019 p 0) ∈ aux_sym_4249.AuxNs4096.low p 0 d :=
  Finsupp.single_mem_supported _ _ h

private theorem nnreal_finset_of_zmod_lem_4 {γ : ℝ → ℝ≥0} (hγ : aux_sym_8188 p γ) (k : Fin (r + 1) → ℕ) (A : Fin (r + 1) → aux_sym_7019 p 0)
    (hA : ∀ α, auxDef_11798 (A α)) (E : aux_sym_1797 → Fin (r + 1) → ZMod (p ^ 1))
    (hE : ∀ α, (fun ω => E ω α) = aux_sym_4243 ι (A α)) :
    aux_sym_9833.Cone.aux_decl_413 S 1 (fun α => k α • aux_sym_9833.Cone.auxDef_5939 1 γ) E =
      aux_sym_4518 Finset.univ fun α => (k α : ℝ≥0) • S.aux_sym_10777 γ ι (aux_sym_4249.AuxNs4096.aux_decl_292 (A α) 1) := by
  unfold aux_sym_9833.Cone.aux_decl_413
  congr 1
  funext α
  have h_step_23314 : AuxNs2909 fun ω => E ω α := by
    rw [hE α]
    exact aux_lem_10788 (hA α)
  rw [nnreal_eq_of_zmod_lem S hγ _ h_step_23314, S.aux_eq_lem_15536 hγ (hA α) le_rfl, hE α]

private theorem aux_lem_29658 (l : ℕ) : auxDef_11798 (aux_sym_253 l : aux_sym_7019 p 0) := by
  rw [aux_iff_lem_491]
  intro h
  have h1 := congrArg (fun b => b l) h
  simp [zmodDef_53, aux_sym_1611] at h1

private def zmodSumDef_8 (r : ℕ) (v : ℤ) (α : Fin (r + 1)) : aux_sym_7019 p 0 :=
  ∑ l : Fin (r + 1), (matrixDef_314 r (v : ZMod (p ^ (0 + 1))) α l) • (aux_sym_253 (l : ℕ) : aux_sym_7019 p 0)

omit [Fact p.Prime] in
private theorem aux_eq_lem_11603 (r : ℕ) (v : ℤ) (α : Fin (r + 1)) : (zmodSumDef_8 (p := p) r v α) (α : ℕ) = 1 := by
  unfold zmodSumDef_8
  rw [Finsupp.finsetSum_apply, Finset.sum_eq_single α]
  · simp [matrixDef_314]
  · intro l _ hl
    have : (l : ℕ) ≠ α := fun h => hl (Fin.ext h)
    simp [this]
  · simp

private theorem aux_lem_30604 (r : ℕ) (v : ℤ) (α : Fin (r + 1)) : auxDef_11798 (zmodSumDef_8 (p := p) r v α) := by
  rw [aux_iff_lem_491]
  intro h
  have h1 := congrArg (fun b => b (α : ℕ)) h
  simp only [zmodDef_53, Finsupp.mapRange_apply, aux_eq_lem_11603, Finsupp.coe_zero, Pi.zero_apply] at h1
  simp [aux_sym_1611] at h1

omit [Fact p.Prime] in
private theorem aux_mem_lem_876 (r : ℕ) (v : ℤ) (α : Fin (r + 1)) :
    zmodSumDef_8 (p := p) r v α ∈ aux_sym_4249.AuxNs4096.low p 0 (r + 1) := by
  unfold zmodSumDef_8
  exact Submodule.sum_mem _ fun l _ => Submodule.smul_mem _ _ (aux_mem_lem_384 l.2)

omit [Fact p.Prime] in
private theorem zmod_eq_lem_83 (v : ℤ) (α : Fin (r + 1)) :
    (fun ω => aux_sym_8814 (v : ZMod (p ^ 1)) (aux_sym_225 ι r ω) α) = aux_sym_4243 ι (zmodSumDef_8 (p := p) r v α) := by
  funext ω
  unfold zmodSumDef_8 aux_sym_4243
  rw [aux_sym_7945.aux_lem_17585]
  simp [aux_sym_378, aux_sym_8814, Matrix.mulVec, dotProduct, AuxNs1876.aux_sym_225]

theorem nnreal_finset_le_lem (hW : aux_sym_9833.auxDef_5356) (hUo : IsOpen U) (hUI : U ⊆ aux_decl_165 p) (h_step_6258 : AuxNs149 p (aux_sym_9676 U) lam) (v : AuxNs269) :
    ∃ (c : Fin (r + 1) → ℝ≥0) (N : Fin (r + 1) → aux_sym_10453 p 0), (∀ i, N i ≤ low p 0 (r + 1)) ∧
      zmodDef_159 S 1 (auxDef_280 r 1 (aux_sym_9676 U)) (aux_sym_225 ι r) v = aux_sym_4518 Finset.univ fun i => c i • S.aux_sym_10777 (aux_sym_9676 U) ι (N i) := by
  have hγ : aux_sym_8188 p (aux_sym_9676 U) := of_measurable_lem_2 hUo.measurableSet hUI
  cases v with
  | none =>
    refine ⟨fun α => ((r - (Fin.rev α : ℕ) : ℕ) : ℝ≥0), fun α => aux_sym_4249.AuxNs4096.aux_decl_292 (aux_sym_253 (α : ℕ)) 1,
      fun α => aux_le_lem_5589 (aux_mem_lem_384 α.2), ?_⟩
    exact nnreal_finset_of_zmod_lem_4 S hγ (fun α => r - (Fin.rev α : ℕ)) (fun α => aux_sym_253 (α : ℕ))
      (fun α => aux_lem_29658 α) (aux_sym_225 ι r) (fun α => rfl)
  | some v =>
    refine ⟨fun α => ((r - (α : ℕ) : ℕ) : ℝ≥0), fun α => aux_sym_4249.AuxNs4096.aux_decl_292 (zmodSumDef_8 r v α) 1,
      fun α => aux_le_lem_5589 (aux_mem_lem_876 r v α), ?_⟩
    exact nnreal_finset_of_zmod_lem_4 S hγ (fun α => r - (α : ℕ)) (zmodSumDef_8 r v) (aux_lem_30604 r v) _ (zmod_eq_lem_83 v)

end aux_sym_10207.AuxNs829.MeasureMatrixNs24
