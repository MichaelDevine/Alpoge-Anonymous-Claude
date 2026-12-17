module
public import Proofs.Measure.MeasureMatrixZmod11
public import Proofs.Measure.MeasureSubmoduleLinearMap17
public import Proofs.Measure.MeasureSubmoduleLinearMap11

@[expose] public section

open MeasureTheory Filter Topology
open scoped NNReal BigOperators

noncomputable section

namespace aux_sym_10207.AuxNs829.MeasurePrimeNs2

open aux_sym_4249 aux_sym_4249.aux_sym_1256 aux_sym_4249.AuxNs4096 aux_sym_10020

variable {p m : ℕ} [Fact p.Prime] {Ω : aux_sym_3844.{0} (aux_sym_7932 p)} {κ : ℝ} (X : AuxNs2134 m Ω κ)

theorem aux_lem_28518 (N : AuxNs5727 Ω) : N.AuxNs5301 0 := (N.aux_sym_2786.aux_sym_6701 0).2 (by simp)

theorem of_nnreal_lem_40 {N : AuxNs5727 Ω} {D : ℕ} {c : ℝ} {y : Ω.F} (h : N.aux_sym_122 p D c y) (hc : 0 ≤ c) (a : ℝ≥0) :
    N.aux_sym_122 p D (a * c) (a • y) := by
  rcases eq_or_ne a 0 with rfl | ha
  · simpa using AuxNs5727.aux_sym_122.aux_lem_19617 (N := N) (p := p) (D := D) (aux_lem_28518 N)
  · intro f hf hper b
    have h1 := h f hf hper (b / a)
    have ha' : (a : ℝ) ≠ 0 := by exact_mod_cast ha
    have e : (b - (a : ℝ) * c / (p : ℝ) ^ D) / a = b / a - c / (p : ℝ) ^ D := by
      field_simp
    rw [aux_sym_6440.aux_sym_10291 ha, aux_sym_6440.aux_sym_10291 ha, e]
    exact h1

theorem of_nnreal_lem_466 {N : AuxNs5727 Ω} {ι : Type} {y : ℕ → ι → Ω.F} (h : AuxNs3780 N p y) (a : ℝ≥0) :
    AuxNs3780 N p fun D i => a • y D i := by
  obtain ⟨c, hc⟩ := h
  exact ⟨a * max c 0, hc.mono fun D hD i => of_nnreal_lem_40 ((hD i).mono (le_max_left _ _)) (le_max_right _ _) a⟩

theorem finset_of_nnreal_lem (k : ℕ →₀ ℤ) {ι : Type} [Fintype ι] (w : ι → aux_sym_7019 p m) (j : ι → ℕ) (a : ι → ℝ≥0) :
    AuxNs3780 (X.aux_decl_439 k) p fun _ (_ : Unit) => aux_sym_4518 Finset.univ fun i => a i • X.ζ (aux_decl_292 (w i) (j i)) := by
  have hi : ∀ i, AuxNs3780 (X.aux_decl_439 k) p fun _ (_ : Unit) => a i • X.ζ (aux_decl_292 (w i) (j i)) := fun i =>
    of_nnreal_lem_466 (MeasureSubmoduleNs4.aux_lem_20425 X k (w i) (j i)) (a i)
  unfold aux_sym_4518
  generalize (Finset.univ : Finset ι).toList = l
  induction l with
  | nil => exact AuxNs3780.aux_lem_19617 fun _ _ => aux_lem_28518 _
  | cons i l ih =>
    simp only [List.map_cons, List.foldr_cons]
    exact (hi i).box ih

end aux_sym_10207.AuxNs829.MeasurePrimeNs2
