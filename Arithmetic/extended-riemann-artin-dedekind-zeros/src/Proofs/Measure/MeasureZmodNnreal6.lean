module
public import Proofs.Measure.MeasureZmodFilter40
public import Proofs.Measure.MeasureMatrixSubgroupMem2
public import Proofs.Measure.MeasureZmodPrime96

@[expose] public section

open MeasureTheory
open scoped NNReal BigOperators

noncomputable section

namespace aux_sym_10207.AuxNs200.MeasureZmodNs29

open aux_sym_9833 aux_sym_4249 aux_sym_4249.aux_sym_1256 aux_sym_10020 aux_sym_10207.AuxNs829 aux_sym_10207.aux_sym_86 Classical

variable {w : aux_sym_9833.AuxNs1686} {Φ : Type} [Fintype Φ] [DecidableEq Φ] {r : ℕ}

theorem of_nnreal_lem_302 {n : ℕ} {a : ℕ → ℝ → ℝ≥0} (ha : aux_sym_9833.AuxNs5949 n a) (t : ℝ≥0) : aux_sym_9833.AuxNs5949 n (t • a) := by
  obtain ⟨hm, ⟨B, hB⟩, hanti, hz⟩ := ha
  refine ⟨fun j => (hm j).const_smul t, ⟨t * B, fun j μ => ?_⟩, fun j μ => ?_, fun j hj => ?_⟩
  · simp only [Pi.smul_apply, smul_eq_mul]; exact mul_le_mul_of_nonneg_left (hB j μ) (by positivity)
  · simp only [Pi.smul_apply, smul_eq_mul]; exact mul_le_mul_of_nonneg_left (hanti j μ) (by positivity)
  · funext μ; simp [hz j hj]

theorem zmod_of_nnreal_lem_17 (P : Nat.Primes) (n : ℕ) (a' : Φ × Fin (r + 1) → ℕ → ℝ → ℝ≥0) (ha : ∀ α, AuxNs5949 n (a' α))
    (c : ℝ≥0) (v : AuxNs269) :
    Eqv fun E : aux_sym_1797 → Φ × Fin (r + 1) → ZMod ((P : ℕ) ^ n) => c • aux_sym_8110 (w := w) P n (fun φ l => a' (φ, l)) E v := by
  intro γ E hE
  dsimp only
  rw [smul_comm γ c]
  congr 1
  by_cases h7 : 7 ≤ (P : ℕ)
  · exact MeasureMatrixNs7.eq_of_zmod_lem_331 P n h7 (fun φ l => a' (φ, l)) (fun φ i => ha (φ, i)) v hE γ
  · unfold aux_sym_8110
    simp only [h7, ↓reduceDIte]
    exact aux_sym_4249.aux_sym_1256.aux_sym_9332 γ

theorem zmod_finset_of_nnreal_lem_2 (P : Nat.Primes) (n : ℕ) {k : ℕ} (ν : Fin k → ℤ) (nd : Fin k → AuxNs269) (t : ℝ≥0)
    (c ρ₀ : Fin k → ℝ≥0) (g : Fin k → Φ × Fin (r + 1) → ℕ → ℝ → ℝ≥0) (hst : ∀ i α, AuxNs5949 n (g i α))
    (C : ℝ≥0) (pt : ℤ × ℤ) :
    Eqv fun E : aux_sym_1797 → Φ × Fin (r + 1) → ZMod ((P : ℕ) ^ n) =>
      C • aux_sym_312 (P : ℕ) (Finset.univ.image fun i => AuxNs269.aux_sym_205 (P : ℕ) (some (ν i))) (zmodNnrealDef_27 (w := w) P n ν nd t c ρ₀ g E)
        (zmodDef_273 (P : ℕ) pt) := by
  intro γ E hE
  dsimp only
  rw [smul_comm γ C, eq_of_zmod_lem_330]
  congr 2
  funext u
  unfold zmodNnrealDef_27
  split_ifs with h
  · exact zmod_of_nnreal_lem_17 P n (fun α => (((r - (α.2 : ℕ) : ℕ) : ℝ≥0) + ρ₀ h.choose) • g h.choose α)
      (fun α => of_nnreal_lem_302 (hst _ α) _) (t * c h.choose) (nd h.choose) γ E hE
  · exact aux_sym_4249.aux_sym_1256.aux_sym_9332 γ

end aux_sym_10207.AuxNs200.MeasureZmodNs29
