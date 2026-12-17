import Proofs.Measure.MeasureMvpolyPoly12

noncomputable section

open MeasureTheory Metric Set Filter Topology
open scoped ENNReal NNReal

namespace aux_sym_5167.aux_sym_7962.AuxNs362
open AuxNs5459 (AuxStruct22 aux_sym_1914)

namespace AuxNs6265

variable {X : Type} [TopologicalSpace X] {n : ℕ} {U : aux_sym_2191 X n}

private def AuxNs1239 (U : aux_sym_2191 X n) (a : ℕ) (φ : X → ℝ) : Prop := ∃ c > (0 : ℝ), ∃ M : ℝ,
  ∀ ξ r σ, U.auxDef_2664 (ball ξ r) σ → r ≤ c * aux_sym_177 U.Δ ξ ^ a → ∀ ζ ∈ ball ξ r, |φ (σ ζ) - φ (σ ξ)| ≤ M

private theorem AuxNs1239.mono {a b : ℕ} {φ : X → ℝ} (h : AuxNs1239 U a φ) (hab : a ≤ b) : AuxNs1239 U b φ := by
  obtain ⟨c, hc, M, h⟩ := h
  obtain ⟨K, hK, hle⟩ := aux_le_lem_6205 U.Δ hab
  have hK0 : 0 < K := one_pos.trans_le hK
  refine ⟨c / K, by positivity, M, fun ξ r σ hσ hr => h ξ r σ hσ (hr.trans ?_)⟩
  calc c / K * aux_sym_177 U.Δ ξ ^ b ≤ c / K * (K * aux_sym_177 U.Δ ξ ^ a) := by
        gcongr
        exact hle ξ
    _ = _ := by field_simp

private theorem aux_lem_9401 (a : ℕ) : AuxNs1239 U a 0 := ⟨1, one_pos, 0, fun _ _ _ _ _ _ _ => by simp⟩

private theorem AuxNs1239.add {a : ℕ} {φ ψ : X → ℝ} (h : AuxNs1239 U a φ) (h' : AuxNs1239 U a ψ) :
    AuxNs1239 U a (φ + ψ) := by
  obtain ⟨c, hc, M, h⟩ := h
  obtain ⟨c', hc', M', h'⟩ := h'
  refine ⟨min c c', lt_min hc hc', M + M', fun ξ r σ hσ hr ζ hζ => ?_⟩
  have h0 : 0 ≤ aux_sym_177 U.Δ ξ ^ a := pow_nonneg (aux_le_lem_6781 _ _) _
  have h1 := h ξ r σ hσ (hr.trans (mul_le_mul_of_nonneg_right (min_le_left _ _) h0)) ζ hζ
  have h2 := h' ξ r σ hσ (hr.trans (mul_le_mul_of_nonneg_right (min_le_right _ _) h0)) ζ hζ
  rw [Pi.add_apply, Pi.add_apply, add_sub_add_comm]
  exact (abs_add_le _ _).trans (add_le_add h1 h2)

private theorem AuxNs1239.smul {a : ℕ} {φ : X → ℝ} (h : AuxNs1239 U a φ) (t : ℝ) : AuxNs1239 U a (t • φ) := by
  obtain ⟨c, hc, M, h⟩ := h
  refine ⟨c, hc, |t| * M, fun ξ r σ hσ hr ζ hζ => ?_⟩
  rw [Pi.smul_apply, Pi.smul_apply, smul_eq_mul, smul_eq_mul, ← mul_sub, abs_mul]
  exact mul_le_mul_of_nonneg_left (h ξ r σ hσ hr ζ hζ) (abs_nonneg t)

theorem submodule_dist_le_lem (h_step_2333 : mvpolyDistNormDef) (hU : U.mvpolyEvalDef_9) {ι : Type} [Finite ι] {B : ι → X → ℝ}
    (hB : ∀ i, U.AuxNs627 (B i)) : ∃ a : ℕ, 1 ≤ a ∧ ∀ φ ∈ Submodule.span ℝ (range B), ∃ c > (0 : ℝ), ∃ M : ℝ,
      ∀ ξ r σ, U.auxDef_2664 (ball ξ r) σ → r ≤ c * aux_sym_177 U.Δ ξ ^ a → ∀ ζ ∈ ball ξ r, |φ (σ ζ) - φ (σ ξ)| ≤ M := by
  have h1 : ∀ i, ∃ a, AuxNs1239 U a (B i) := fun i => by
    refine Submodule.span_induction (p := fun φ _ => ∃ a, AuxNs1239 U a φ) ?_ ⟨0, aux_lem_9401 0⟩ ?_ ?_ (hB i)
    · intro φ hφ
      obtain ⟨a, c, hc, h⟩ := h_step_2333 n X U φ hU hφ
      exact ⟨a, c, hc, 1, h⟩
    · rintro φ ψ - - ⟨a, ha⟩ ⟨b, hb⟩
      exact ⟨max a b, (ha.mono (le_max_left _ _)).add (hb.mono (le_max_right _ _))⟩
    · rintro t φ - ⟨a, ha⟩
      exact ⟨a, ha.smul t⟩
  choose a ha using h1
  obtain ⟨b, hb⟩ := Finite.bddAbove_range a
  refine ⟨b + 1, Nat.le_add_left _ _, fun φ hφ => ?_⟩
  refine Submodule.span_induction (p := fun φ _ => AuxNs1239 U (b + 1) φ) ?_ (aux_lem_9401 _)
    (fun _ _ _ _ => AuxNs1239.add) (fun t _ _ h => h.smul t) hφ
  rintro _ ⟨i, rfl⟩
  exact (ha i).mono ((hb (mem_range_self i)).trans (Nat.le_succ _))

end AuxNs6265

end aux_sym_5167.aux_sym_7962.AuxNs362
