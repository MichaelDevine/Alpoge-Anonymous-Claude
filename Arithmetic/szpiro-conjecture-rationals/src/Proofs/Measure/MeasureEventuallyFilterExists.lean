module

public import Proofs.Measure.MeasureFilterDist
public import Proofs.Measure.MeasurableMeasureTendstoLe2
import Proofs.Measure.MeasurableMeasureEventually2
import Proofs.Measure.MeasureEventuallyFilterLe19

@[expose] public section

open Filter Topology Asymptotics MeasureTheory
open scoped NNReal BigOperators

namespace aux_sym_4249.AuxNs1028

namespace AuxNs6363
variable {R : AuxNs6363} {σ : Type} [Fintype σ] [DecidableEq σ]

theorem finset_exists_of_eventually_filter_lem {Z Z₂ : σ → auxDef_6683} {z} (h : R.AuxNs212 Z z) (h₂ : R.AuxNs212 Z₂ z) (Q : σ → ℕ → ℕ)
    (hQ : ∀ α, ∀ᶠ i in (R.U : Filter ℕ), 1 ≤ Q α i ∧ R.J i * Q α i ≤ Real.exp (z α i))
    (hc : ∀ α, R.aux_decl_141 (Q α) (Z α) (Z₂ α)) :
    ∃ Z₃ : σ → auxDef_6683, (∀ α, R.aux_decl_141 (Q α) (Z α) (Z₃ α) ∧ R.aux_decl_141 (Q α) (Z₂ α) (Z₃ α)) ∧
      ∀ s : Finset σ, R.AuxNs212 (s.piecewise Z₃ Z) z ∧ R.AuxNs212 (s.piecewise Z₃ Z₂) z := by
  obtain ⟨C, -, aux_sym_6769, aux_sym_5944, h_step_20845⟩ := AuxNs811.subset_of_eventually_filter_lem h h₂ Q hQ hc Finset.univ
  exact ⟨C, fun α => ⟨aux_sym_6769 α, AuxNs811.aux_lem_1299 (AuxNs811.aux_lem_413 (hc α)) (aux_sym_6769 α)⟩,
    fun s => ⟨aux_sym_5944 s s.subset_univ, h_step_20845 s s.subset_univ⟩⟩

end AuxNs6363

namespace AuxStruct239
variable {R : AuxNs6363} (W : AuxStruct239 R)

theorem eventually_filter_le_lem_9 {σ : Type} [Fintype σ] (T : ℝ) {ε : ℝ} (hε : 0 < ε) : ∀ᶠ r : ℕ in atTop,
    ∀ (o : σ → Fin R.n) (k : σ → ℕ) {𝔖} {P : ℕ → ℕ} {z : σ → ℕ → ℝ} {Z Z₂ : σ → auxDef_6683}, (∀ α, (k α : ℝ) ≤ r * T) →
      (∀ᶠ i in (R.U : Filter ℕ), P i ∈ R.aux_sym_3054 i) → W.aux_sym_8606 𝔖 P → (∀ α, AuxStruct14 R 𝔖 (z α)) → R.AuxNs212 Z z →
      R.AuxNs212 Z₂ z → (∀ α, R.aux_decl_141 (fun i => P i ^ k α) (Z α) (Z₂ α)) →
      dist (W.ν (.fin P) (W.K Z (nnrealDef_68 o fun α => k α))) (W.ν (.fin P) (W.K Z₂ (nnrealDef_68 o fun α => k α))) ≤
        ε * r := by
  classical
  have hη : 0 < ε / (2 * Fintype.card σ + 1) := by positivity
  filter_upwards [AuxNs811.eventually_filter_le_lem_20 (32 * R.n * T * W.aux_sym_619) (64 * R.n ^ 2 * W.aux_sym_619)
    (Real.sqrt_nonneg (Fintype.card σ * (T ^ 2 * W.aux_sym_619))) hη] with r ⟨δ, aux_sym_6035, hδ, he⟩ o k 𝔖 P z Z Z₂ hk hP hg hz h h₂ hc
  obtain ⟨C, aux_sym_6769, hC⟩ := AuxNs6363.finset_exists_of_eventually_filter_lem h h₂ _ (fun α => AuxNs2210.eventually_filter_le_lem_111 hP (h.2.1 α) (k α)) hc
  have aux_sym_5513 : (32 * R.n * (r * T) + 64 * R.n ^ 2) * W.aux_sym_619 ≤ δ ^ 2 := hδ.trans_eq' (by ring)
  have scale : √(Fintype.card σ * ((r * T) ^ 2 * W.aux_sym_619)) = √(Fintype.card σ * (T ^ 2 * W.aux_sym_619)) * r := by
    rw [← Real.sqrt_sq (r.cast_nonneg (α := ℝ)), ← Real.sqrt_mul' _ (sq_nonneg _), Real.sqrt_sq r.cast_nonneg]
    congr 1
    ring
  rw [← scale] at he
  have left := AuxNs811.dist_card_le_of_eventually_lem W hP hg hz o k (fun s => (hC s).1) (fun α => (aux_sym_6769 α).1) hk aux_sym_6035 aux_sym_5513 (by positivity) he
  have right := AuxNs811.dist_card_le_of_eventually_lem W hP hg hz o k (fun s => (hC s).2) (fun α => (aux_sym_6769 α).2) hk aux_sym_6035 aux_sym_5513 (by positivity) he
  refine (dist_triangle_right _ _ _).trans ((add_le_add left right).trans ?_)
  calc _ = 2 * Fintype.card σ * (ε / (2 * Fintype.card σ + 1)) * r := by ring
    _ ≤ (2 * Fintype.card σ + 1) * (ε / (2 * Fintype.card σ + 1)) * r := by gcongr; linarith
    _ = ε * r := by field_simp

end AuxStruct239
end aux_sym_4249.AuxNs1028
