module

public import Proofs.Measure.MeasureZmodPrimeDefs24

@[expose] public section

open Filter Topology MeasureTheory Set
open scoped NNReal BigOperators
noncomputable section
namespace aux_sym_4249.aux_sym_1256.AuxNs4545
open aux_sym_10020 AuxNs355 AuxNs112
variable {K : Type} [Field K] {p : ℕ} [Fact p.Prime] {M : aux_sym_3844.{0} K} {a : AuxStruct247 (AuxNs6406 p) M}

theorem aux_lem_14127 {X Y Y' Z : AuxNs112 a} (h : AuxNs3724 X Y Z) (h' : AuxNs3724 X Y' Z) : Eqv Y Y' :=
  ⟨h.aux_lem_28.1.trans h'.aux_lem_28.1.symm, h.aux_lem_28.2.trans h'.aux_lem_28.2.symm⟩

variable [Infinite K] [CharP K p] [PerfectRing K p] [Algebra (ZMod p) K] [IsAlgClosed K]
  (hM : M.aux_sym_127 = 1)
include hM
theorem eq_of_nnreal_lem_441 {P R R' V V' : AuxNs112 a} (hP : P.AuxNs5483) (hR : R.AuxNs5483) (hV : AuxNs3724 P V R)
    (hV' : AuxNs3724 P V' R') (h : Le R R') (h' : Le R' ((p : ℝ≥0) • P)) : aux_sym_1324 V V' = aux_sym_1324 V V := by
  obtain ⟨⟨W, hW⟩, ⟨U, hU⟩⟩ := And.intro h h'
  have hVW := aux_lem_4954 hV hV' hW
  have aux_sym_6461 := (aux_lem_10587 hV).symm
  have h_step_24197 := hVW.1.symm
  have h_step_46831 := hW.aux_sym_258 (aux_lem_23503 hV) h_step_24197
  have h_step_40207 := hU.aux_lem_25335 h_step_46831 (of_nnreal_lem_451 hV.1 _)
  have e := eq_of_nnreal_lem_153 (p : ℝ≥0) P V
  have r := aux_le_lem_6200 hM hP hR aux_sym_6461
  rw [aux_eq_lem_15095 P R, hV.aux_sym_1324 (aux_sym_9629 P) hV.1.symm, aux_eq_lem_15095 V P] at r
  push_cast at e
  linarith [hW.aux_sym_1324 (aux_lem_23503 hV) h_step_24197, hU.aux_sym_1324 h_step_46831 h_step_40207, hV.aux_sym_1324 hV.1 (aux_sym_9629 V),
    hV.aux_sym_1324 aux_sym_6461 (aux_lem_23503 hV).symm, hV.aux_sym_1324 (aux_sym_9629 P) hV.1.symm,
    hVW.aux_sym_1324 (aux_sym_9629 V) h_step_24197, h_step_24197.aux_le_lem_2133, h_step_40207.aux_le_lem_2133,
    aux_eq_lem_15095 P R, aux_eq_lem_15095 V P, aux_eq_lem_15095 V R, aux_eq_lem_15095 V V']

theorem aux_lem_8555 {X P₀ : AuxNs112 a} {lo : ℝ} {D : Set ℝ} (Q : ℝ → AuxNs112 a) (hP : P₀.AuxNs5483)
    (aux_sym_4771 : AuxNs415 P₀ X) (base : ∀ t ∈ D, AuxNs415 (Q t) X)
    (compat : ∀ s ∈ D, ∀ t ∈ D, AuxNs415 (Q s) (Q t)) (aux_sym_4357 : ∀ t ∈ D, (Q t).AuxNs5483)
    (ge : ∀ t ∈ D, Le P₀ (Q t)) (le : ∀ t ∈ D, Le (Q t) ((p : ℝ≥0) • P₀))
    (mono : ∀ s ∈ D, ∀ t ∈ D, s ≤ t → Le (Q s) (Q t)) (bot : ∀ t ∈ D, t < lo → Q t = P₀)
    (top : ∀ t ∈ D, p * lo ≤ t → Q t = (p : ℝ≥0) • P₀)
    (lower : ∀ t ∈ D, Le ((min t (p * lo)).toNNReal • X) (Q t))
    (upper : ∀ t ∈ D, lo ≤ t → Le (Q t) ((p * t).toNNReal • X)) : Nonempty (AuxNs451 X P₀ lo D) := by
  have hp : (1 : ℝ≥0) < p := by exact_mod_cast (Fact.out : p.Prime).one_lt
  set c : ℝ≥0 := (p : ℝ≥0) - 1 with hc
  have hc₀ : c ≠ 0 := (tsub_pos_of_lt hp).ne'
  have cc : ∀ Y : AuxNs112 a, c • c⁻¹ • Y = Y := fun Y => by
    rw [AuxNs112.eq_of_nnreal_lem_3, mul_inv_cancel₀ hc₀, AuxNs112.nnreal_eq_lem]
  have hex : ∀ t, ∃ Y, t ∈ D → AuxNs3724 P₀ Y (Q t) := fun t => by
    by_cases ht : t ∈ D
    · exact (ge t ht).imp fun _ h _ => h
    · exact ⟨P₀, fun h => (ht h).elim⟩
  choose Y hY using hex
  have aux_sym_2906 : ∀ t ∈ D, ∀ W, AuxNs415 P₀ W → AuxNs415 (Q t) W → AuxNs415 (Y t) W :=
    fun t ht _ h₀ h => (hY t ht).aux_lem_25335 h₀ h
  refine ⟨⟨fun t => c⁻¹ • Y t, Q, aux_sym_4771,
    fun t ht => of_nnreal_lem_451 (aux_sym_2906 t ht X aux_sym_4771 (base t ht)) _,
    fun t ht => of_nnreal_lem_451 (aux_sym_2906 t ht P₀ (aux_sym_9629 P₀) (ge t ht).aux_sym_258.symm) _,
    fun s hs t ht =>
      (aux_sym_2906 s hs _ (hY t ht).1 (aux_sym_2906 t ht _ (ge s hs).aux_sym_258 (compat t ht s hs)).symm).smul _ _,
    fun s hs t ht hst => ?_, fun s hs t ht hst => ?_, fun t ht hlt => ?_, fun t ht hle => ?_,
    fun t ht => (cc (Y t)).symm ▸ hY t ht, lower, upper⟩⟩
  · obtain ⟨W, hW⟩ := mono s hs t ht hst
    exact Le.smul ⟨W, aux_lem_4954 (hY s hs) (hY t ht) hW⟩ _
  · simp only [eq_of_nnreal_lem_153, eq_of_nnreal_lem_357,
      eq_of_nnreal_lem_441 hM hP (aux_sym_4357 s hs) (hY s hs) (hY t ht) (mono s hs t ht hst) (le t ht)]
  · have e := aux_lem_14127 (bot t ht hlt ▸ hY t ht) (nnreal_lem_39 (aux_sym_9629 P₀))
    simp [eq_of_nnreal_lem_153, eq_of_nnreal_lem_357, aux_eq_lem_14813 e e]
  · have h₂ : AuxNs3724 P₀ (c • P₀) ((p : ℝ≥0) • P₀) := by
      simpa only [AuxNs112.nnreal_eq_lem, hc, add_tsub_cancel_of_le hp.le] using of_nnreal_lem_29 P₀ 1 c
    have e := of_nnreal_lem_157 (aux_lem_14127 (top t ht hle ▸ hY t ht) h₂) c⁻¹
    rwa [AuxNs112.eq_of_nnreal_lem_3, inv_mul_cancel₀ hc₀, AuxNs112.nnreal_eq_lem] at e

end aux_sym_4249.aux_sym_1256.AuxNs4545
