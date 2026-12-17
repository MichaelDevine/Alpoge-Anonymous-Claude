module

public import Proofs.Measure.MeasureZmodPrimeDefs10

@[expose] public section

open Filter Topology MeasureTheory Set
open scoped NNReal BigOperators
noncomputable section
namespace aux_sym_4249.aux_sym_1256.AuxNs4545
open aux_sym_10020 AuxNs355 AuxNs112
variable {K : Type} [Field K] {p : ℕ} [Fact p.Prime] {M : aux_sym_3844.{0} K} {a : AuxStruct247 (AuxNs6406 p) M}

theorem aux_lem_14127 {X Y Y' Z : AuxNs112 a} (h : AuxNs3724 X Y Z) (h' : AuxNs3724 X Y' Z) : Eqv Y Y' :=
  ⟨h.aux_lem_28.1.trans h'.aux_lem_28.1.symm, h.aux_lem_28.2.trans h'.aux_lem_28.2.symm⟩

variable [Infinite K] [CharP K p] [PerfectRing K p] [Algebra (ZMod p) K] [IsAlgClosed K] (hM : M.aux_sym_127 = 1)
include hM
theorem eq_of_nnreal_lem_441 {P R R' V V' : AuxNs112 a} (hP : P.AuxNs5483) (hR : R.AuxNs5483) (hV : AuxNs3724 P V R)
    (hV' : AuxNs3724 P V' R') (h : Le R R') (h' : Le R' ((p : ℝ≥0) • P)) : aux_sym_1324 V V' = aux_sym_1324 V V := by
  have aux_sym_6461 := (aux_lem_10587 hV).symm
  have h_step_28620 := aux_lem_23503 hV
  have h_step_46831 : AuxNs415 R' V := (hV.aux_lem_25335 (aux_lem_10587 hV').symm h.aux_sym_258).symm
  have h₁ := h.aux_le_lem_823 h_step_28620 h_step_46831
  have h₂ := h'.aux_le_lem_823 h_step_46831 (of_nnreal_lem_451 hV.1 _)
  have h₃ := aux_le_lem_6200 hM hP hR aux_sym_6461
  have h₄ := aux_eq_lem_4069 hV (aux_sym_9629 P) hV.1.symm
  have h₅ := hV.aux_sym_1324 aux_sym_6461 h_step_28620.symm
  have h₆ := hV.aux_sym_1324 hV.1 (aux_sym_9629 V)
  have h₇ := hV'.aux_sym_1324 hV.1 (hV'.aux_lem_25335 hV.1 h_step_46831)
  rw [eq_of_nnreal_lem_153, NNReal.coe_natCast] at h₂
  rw [aux_eq_lem_15095 V R] at h₅
  rw [aux_eq_lem_15095 V V']
  rw [h₅, h₄] at h₃
  linarith

theorem aux_lem_8555 {X P₀ : AuxNs112 a} {lo : ℝ} {D : Set ℝ} (Q : ℝ → AuxNs112 a) (hP : P₀.AuxNs5483)
    (aux_sym_4771 : AuxNs415 P₀ X) (base : ∀ t ∈ D, AuxNs415 (Q t) X) (compat : ∀ s ∈ D, ∀ t ∈ D, AuxNs415 (Q s) (Q t))
    (aux_sym_4357 : ∀ t ∈ D, (Q t).AuxNs5483) (ge : ∀ t ∈ D, Le P₀ (Q t)) (le : ∀ t ∈ D, Le (Q t) ((p : ℝ≥0) • P₀))
    (mono : ∀ s ∈ D, ∀ t ∈ D, s ≤ t → Le (Q s) (Q t)) (bot : ∀ t ∈ D, t < lo → Q t = P₀)
    (top : ∀ t ∈ D, p * lo ≤ t → Q t = (p : ℝ≥0) • P₀)
    (lower : ∀ t ∈ D, Le ((min t (p * lo)).toNNReal • X) (Q t))
    (upper : ∀ t ∈ D, lo ≤ t → Le (Q t) ((p * t).toNNReal • X)) : Nonempty (AuxNs451 X P₀ lo D) := by
  have hex : ∀ t, ∃ V, t ∈ D → AuxNs3724 P₀ V (Q t) := fun t => by
    by_cases h : t ∈ D
    · exact (ge t h).imp fun V hV _ => hV
    · exact ⟨P₀, fun h' => absurd h' h⟩
  choose V hV using hex
  have hp : (1 : ℝ≥0) < p := by exact_mod_cast (Fact.out : p.Prime).one_lt
  have hc : (p : ℝ≥0) - 1 ≠ 0 := (tsub_pos_of_lt hp).ne'
  have h_step_45663 : ∀ s ∈ D, ∀ t ∈ D, AuxNs415 (V s) (Q t) := fun s hs t ht =>
    (hV s hs).aux_lem_25335 (ge t ht).aux_sym_258 (compat s hs t ht)
  exact ⟨{
    E := fun t => ((p : ℝ≥0) - 1)⁻¹ • V t
    Q := Q
    aux_sym_4771 := aux_sym_4771
    base := fun t ht => of_nnreal_lem_451 ((hV t ht).aux_lem_25335 aux_sym_4771 (base t ht)) _
    fld_1988 := fun t ht => of_nnreal_lem_451 (hV t ht).1.symm _
    compat := fun s hs t ht => ((hV t ht).aux_lem_25335 (hV s hs).1 (h_step_45663 s hs t ht).symm).symm.smul _ _
    mono := fun s hs t ht h => by
      obtain ⟨W, hW⟩ := mono s hs t ht h
      exact Le.smul ⟨W, aux_lem_4954 (hV s hs) (hV t ht) hW⟩ _
    aux_sym_8686 := fun s hs t ht h => by
      simp only [eq_of_nnreal_lem_153, eq_of_nnreal_lem_357]
      rw [eq_of_nnreal_lem_441 hM hP (aux_sym_4357 s hs) (hV s hs) (hV t ht) (mono s hs t ht h) (le t ht)]
    bot := fun t ht h => by
      have h₁ := aux_lem_14127 (bot t ht h ▸ hV t ht) (nnreal_lem_39 (aux_sym_9629 P₀))
      simp [eq_of_nnreal_lem_153, eq_of_nnreal_lem_357, aux_eq_lem_14813 h₁ h₁]
    top := fun t ht h => by
      have h₀ := of_nnreal_lem_29 P₀ 1 ((p : ℝ≥0) - 1)
      rw [AuxNs112.nnreal_eq_lem, add_tsub_cancel_of_le hp.le] at h₀
      have h₁ := of_nnreal_lem_157 (aux_lem_14127 (top t ht h ▸ hV t ht) h₀) ((p : ℝ≥0) - 1)⁻¹
      rwa [AuxNs112.eq_of_nnreal_lem_3, inv_mul_cancel₀ hc, AuxNs112.nnreal_eq_lem] at h₁
    sum := fun t ht => by
      rw [AuxNs112.eq_of_nnreal_lem_3, mul_inv_cancel₀ hc, AuxNs112.nnreal_eq_lem]
      exact hV t ht
    lower := lower
    upper := upper }⟩

end aux_sym_4249.aux_sym_1256.AuxNs4545
