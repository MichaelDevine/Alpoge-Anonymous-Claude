module
public import Proofs.NumberField.NumberFieldMvpolyPoly91
import Proofs.NumberField.NumberFieldPlaceFinrankLt5
import Proofs.General.AuxLemmas1167

@[expose] public section

noncomputable section

namespace AuxNs3019.AuxNs1893

open NumberField IsDedekindDomain aux_sym_4157 AuxNs5658

variable {F : Type} [Field F] [NumberField F]

private lemma aux_sym_7880 {a : WithZero (Multiplicative ℤ)} (h0 : a ≠ 0)
    (h : a < 1) : a ≤ WithZero.exp (-1) := by
  rw [← WithZero.exp_log h0] at h ⊢
  rw [WithZero.exp_lt_one_iff] at h
  rw [WithZero.exp_le_exp]
  omega

open Classical in
private def aux_sym_8609 (β : F) (x : Fin 2 → F) : Finset (HeightOneSpectrum (𝓞 F)) :=
  if x 1 ≠ 0 ∧ x 0 ≠ β * x 1 then
    (finsetDef_122 (aux_sym_172 x - β)).filter fun v ↦ v.valuation F (aux_sym_172 x - β) < 1
  else ∅

private lemma aux_le_lem_4490 (x : Fin 2 → F) : 0 ≤ finrankDef_38 x :=
  div_nonneg (Height.logHeight_nonneg x) (Nat.cast_nonneg _)

private lemma aux_le_lem_8330 (β : F) (x : Fin 2 → F) :
    aux_decl_841 (aux_sym_8609 β x) ≤ finrankDef_38 x + (ht β + 1) := by
  classical
  unfold aux_sym_8609
  split_ifs with h
  · obtain ⟨h1, h0⟩ := h
    have hy : aux_sym_172 x - β ≠ 0 := by
      rw [aux_sym_172, sub_ne_zero, Ne, div_eq_iff h1]
      exact h0
    have hT := le_of_exp_finset_lem hy
      ((finsetDef_122 (aux_sym_172 x - β)).filter fun v ↦ v.valuation F (aux_sym_172 x - β) < 1) 1
      fun v aux_sym_6589 ↦ aux_sym_7880 (by simpa using hy) (Finset.mem_filter.mp aux_sym_6589).2
    have hsub := log_le_lem_657 (aux_sym_172 x) β
    rw [aux_lem_14880 F x h1] at hsub
    have aux_sym_5417 : Real.log 2 ≤ 1 := by
      have := Real.log_two_lt_d9
      norm_num at this
      linarith
    push_cast at hT
    linarith
  · simp only [aux_decl_841, Finset.sum_empty, zero_div]
    have := aux_le_lem_4490 x
    have := aux_sym_6339 β
    linarith

private lemma aux_mem_lem_2210 {β : F} {x : Fin 2 → F} {v : HeightOneSpectrum (𝓞 F)}
    (h0 : x 0 ≠ β * x 1) (aux_sym_6589 : AuxNs3584 v β x) : v ∈ aux_sym_8609 β x := by
  classical
  have h1 : x 1 ≠ 0 := by
    rintro h
    rw [AuxNs3584, h, map_zero] at aux_sym_6589
    exact not_lt_zero aux_sym_6589
  have hy : aux_sym_172 x - β = (x 0 - β * x 1) / x 1 := by
    rw [aux_sym_172]
    field_simp
  have hlt : v.valuation F (aux_sym_172 x - β) < 1 := by
    rw [hy, map_div₀, div_lt_one₀ ((Valuation.pos_iff _).mpr h1)]
    exact aux_sym_6589
  have aux_sym_8036 : aux_sym_172 x - β ≠ 0 := by
    rw [hy]
    exact div_ne_zero (sub_ne_zero.mpr h0) h1
  simp only [aux_sym_8609, ne_eq, h1, h0, not_false_eq_true, and_self, ↓reduceIte,
    Finset.mem_filter, aux_iff_lem_416 aux_sym_8036]
  exact ⟨hlt.ne, hlt⟩

theorem aux_lem_15520 : numberFieldFinsetSumDef_5 := by
  intro F _ _ x β N
  classical
  refine ⟨(Finset.range N).biUnion fun m ↦ aux_sym_8609 β (x m), ?_, ?_⟩
  · induction N with
    | zero => simp [aux_decl_841]
    | succ N ih =>
      rw [Finset.sum_range_succ, Finset.range_add_one, Finset.biUnion_insert]
      have hu := le_of_finset_lem_10 (aux_sym_8609 β (x N))
        ((Finset.range N).biUnion fun m ↦ aux_sym_8609 β (x m))
      have hN := aux_le_lem_8330 β (x N)
      push_cast
      linarith
  · intro v aux_sym_6589 m hm h0 h_step_31735
    exact aux_sym_6589 (Finset.mem_biUnion.mpr ⟨m, Finset.mem_range.mpr hm, aux_mem_lem_2210 h0 h_step_31735⟩)

end AuxNs3019.AuxNs1893
