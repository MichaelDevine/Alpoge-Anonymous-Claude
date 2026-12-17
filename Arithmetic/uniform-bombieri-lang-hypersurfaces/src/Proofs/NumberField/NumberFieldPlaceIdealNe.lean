import Proofs.General.AuxLemmas639

noncomputable section

open NumberField

namespace aux_sym_5167.AuxNs5216.AuxNs5170

open Classical in
theorem place_ideal_ne_of_number_field_lem {F B ι : Type} [Field F] [NumberField F] [Finite B] [Finite ι] (J : B → F)
    (U : B → ι → F) (aux_sym_5952 : ∀ β, J β ≠ 0) (hU : ∀ β i, U β i ≠ 0) (b : FinitePlace F → B) :
    (fun w : FinitePlace F => Real.log (w (J (b w))) -
      if ∃ i, w (U (b w) i) ≠ 1 then Real.log (Ideal.absNorm w.maximalIdeal.asIdeal) else 0).support.Finite := by
  classical
  have hfin : (⋃ β, ((fun w : FinitePlace F => w (J β)).mulSupport ∪
      ⋃ i, (fun w : FinitePlace F => w (U β i)).mulSupport)).Finite :=
    Set.finite_iUnion fun β => Set.Finite.union (FinitePlace.hasFiniteMulSupport (aux_sym_5952 β))
      (Set.finite_iUnion fun i => FinitePlace.hasFiniteMulSupport (hU β i))
  refine hfin.subset fun w hw => ?_
  by_contra hns
  apply hw
  simp only [Set.mem_iUnion, Set.mem_union, Function.mem_mulSupport, not_exists, not_or, not_not] at hns
  obtain ⟨h1, h2⟩ := hns (b w)
  simp [h1, h2]

theorem log_i_sup_le_lem {F : Type} [Field F] (w : AbsoluteValue F ℝ) {n : ℕ} (aux_sym_6865 : Fin (n + 1) → F) (hf : aux_sym_6865 0 ≠ 0)
    {a C J : ℝ} (ha : 0 < a) (hC : 0 < C) (aux_sym_5952 : 0 < J) (m : ℕ) (h : ∀ i, a * w (aux_sym_6865 i) ≤ C * J ^ m) :
    Real.log (⨆ i, w (aux_sym_6865 i)) ≤ Real.log C + m * Real.log J - Real.log a := by
  have hbdd : BddAbove (Set.range fun i => w (aux_sym_6865 i)) := (Set.finite_range _).bddAbove
  have hpos : 0 < ⨆ i, w (aux_sym_6865 i) := lt_of_lt_of_le (w.pos hf) (le_ciSup hbdd 0)
  have hle : ⨆ i, w (aux_sym_6865 i) ≤ C * J ^ m / a :=
    ciSup_le fun i => (le_div_iff₀ ha).2 (by rw [mul_comm]; exact h i)
  calc Real.log (⨆ i, w (aux_sym_6865 i)) ≤ Real.log (C * J ^ m / a) := Real.log_le_log hpos hle
    _ = Real.log C + m * Real.log J - Real.log a := by
      rw [Real.log_div (by positivity) ha.ne', Real.log_mul hC.ne' (by positivity), Real.log_pow]

end aux_sym_5167.AuxNs5216.AuxNs5170
