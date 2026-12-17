module
public import Proofs.IntermediateField.IntermediateFieldNumberFieldPoly70

@[expose] public section

noncomputable section
namespace aux_sym_5167.AuxNs191.AuxNs380

private theorem aux_le_lem_3898 (N M : ℕ) :
    {p : (Fin N → ℤ) × (Fin N → ℤ) | (∀ i, |p.1 i| ≤ M) ∧ ∀ i, |p.2 i| ≤ M}.Finite := by
  have hI : (Set.pi Set.univ fun _ : Fin N => Set.Icc (-(M : ℤ)) M).Finite :=
    Set.Finite.pi fun _ => Set.finite_Icc _ _
  refine (hI.prod hI).subset ?_
  rintro ⟨c, u⟩ ⟨hc, hu⟩
  exact ⟨fun i _ => abs_le.mp (hc i), fun i _ => abs_le.mp (hu i)⟩

open Classical in
private def auxDef_4363 (N : ℕ) (p : (Fin N → ℤ) × (Fin N → ℤ)) : ℕ :=
  if h : ∃ k, recSeq_2 N p.1 p.2 k = 0 then Nat.find h else 0

private def auxDef_9344 (N M : ℕ) : ℕ :=
  Classical.choose ((aux_le_lem_3898 N M).image (auxDef_4363 N)).bddAbove

private theorem aux_le_lem_6213 (N M : ℕ) (c u0 : Fin N → ℤ)
    (hc : ∀ i, |c i| ≤ M) (hu : ∀ i, |u0 i| ≤ M) :
    auxDef_4363 N (c, u0) ≤ auxDef_9344 N M :=
  Classical.choose_spec ((aux_le_lem_3898 N M).image (auxDef_4363 N)).bddAbove
    ⟨(c, u0), ⟨hc, hu⟩, rfl⟩

theorem aux_lem_27030 : auxDef_7549 := by
  refine ⟨auxDef_9344, fun N M c u0 hc hu h => ⟨auxDef_4363 N (c, u0), ?_, ?_⟩⟩
  · exact aux_le_lem_6213 N M c u0 hc hu
  · simp only [auxDef_4363, h, ↓reduceDIte]
    exact Nat.find_spec h

end aux_sym_5167.AuxNs191.AuxNs380
