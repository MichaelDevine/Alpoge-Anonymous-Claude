module

public import Proofs.Measure.MeasureMatrixFilter24
public import Proofs.Measure.MeasurableMeasureTendstoLe4
import Proofs.Measure.MeasurableMeasureEventually3
import Proofs.Measure.MeasureEventuallyFilterLe60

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
  obtain ⟨C, -, hC, h1, h2⟩ := AuxNs811.subset_of_eventually_filter_lem h h₂ Q hQ hc Finset.univ
  exact ⟨C, fun α => ⟨hC α, AuxNs811.aux_lem_1299 (AuxNs811.aux_lem_413 (hc α)) (hC α)⟩,
    fun s => ⟨h1 s s.subset_univ, h2 s s.subset_univ⟩⟩

end AuxNs6363

namespace AuxStruct239
variable {R : AuxNs6363} (W : AuxStruct239 R)

theorem eventually_filter_le_lem_9 {σ : Type} [Fintype σ] (T : ℝ) {ε : ℝ} (hε : 0 < ε) :
    ∀ᶠ r : ℕ in atTop,
    ∀ (o : σ → Fin R.n) (k : σ → ℕ) {𝔖} {P : ℕ → ℕ} {z : σ → ℕ → ℝ} {Z Z₂ : σ → auxDef_6683},
      (∀ α, (k α : ℝ) ≤ r * T) →
      (∀ᶠ i in (R.U : Filter ℕ), P i ∈ R.aux_sym_3054 i) → W.aux_sym_8606 𝔖 P → (∀ α, AuxStruct14 R 𝔖 (z α)) →
      R.AuxNs212 Z z → R.AuxNs212 Z₂ z → (∀ α, R.aux_decl_141 (fun i => P i ^ k α) (Z α) (Z₂ α)) →
      dist (W.ν (.fin P) (W.K Z (nnrealDef_68 o fun α => k α)))
        (W.ν (.fin P) (W.K Z₂ (nnrealDef_68 o fun α => k α))) ≤ ε * r := by
  classical
  set N : ℝ := (Fintype.card σ : ℝ)
  have hη : 0 < ε / (2 * N + 1) := by positivity
  filter_upwards [AuxNs811.eventually_filter_le_lem_20 (32 * R.n * T * W.aux_sym_619) (64 * R.n ^ 2 * W.aux_sym_619)
    (M := √(N * (T ^ 2 * W.aux_sym_619))) (by positivity) hη] with r ⟨δ, aux_sym_6035, hδ, he⟩
  intro o k 𝔖 P z Z Z₂ hk hP hg hz h h₂ hc
  have aux_sym_5952 := (R.aux_sym_5952.eventually (eventually_ge_atTop 0)).filter_mono R.hU
  obtain ⟨Z₃, hc₃, h_step_51621⟩ := AuxNs6363.finset_exists_of_eventually_filter_lem h h₂ (fun α i => P i ^ k α) (fun α => by
    filter_upwards [AuxNs2210.eventually_filter_le_lem_111 hP (h.2.1 α) ⌊r * T⌋₊, hP, aux_sym_5952] with i hi hPi _
    have hp := (Finset.mem_filter.1 hPi).2.pos
    have := Nat.pow_le_pow_right hp (Nat.le_floor (hk α))
    exact ⟨Nat.one_le_pow _ _ hp, le_trans (by gcongr) hi.2⟩) hc
  have hs : √(N * ((r * T) ^ 2 * W.aux_sym_619)) = √(N * (T ^ 2 * W.aux_sym_619)) * r := by
    rw [show N * ((r * T) ^ 2 * W.aux_sym_619) = N * (T ^ 2 * W.aux_sym_619) * r ^ 2 by ring,
      Real.sqrt_mul' _ (by positivity), Real.sqrt_sq (by positivity)]
  have hN : 2 * N * (ε / (2 * N + 1)) ≤ ε := by
    rw [← mul_div_assoc, div_le_iff₀ (by positivity)]; nlinarith
  have := add_le_add (AuxNs811.dist_card_le_of_eventually_lem W hP hg hz o k (fun s => (h_step_51621 s).1)
    (fun α => (hc₃ α).1) hk aux_sym_6035 (by linarith) (by positivity) (hs ▸ he))
    (AuxNs811.dist_card_le_of_eventually_lem W hP hg hz o k (fun s => (h_step_51621 s).2) (fun α => (hc₃ α).2) hk aux_sym_6035
    (by linarith) (by positivity) (hs ▸ he))
  exact (dist_triangle_right _ _ _).trans
    (this.trans (by nlinarith [(Nat.cast_nonneg r : (0 : ℝ) ≤ r)]))

end AuxStruct239
end aux_sym_4249.AuxNs1028
