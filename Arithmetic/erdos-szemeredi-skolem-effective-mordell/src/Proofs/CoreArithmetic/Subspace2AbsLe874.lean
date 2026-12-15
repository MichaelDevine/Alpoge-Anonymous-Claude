module
public import Proofs.ArtinGalois.Subspace2SkolemZerosPeriodic

@[expose] public section

noncomputable section
namespace Arithmetic2.Roth.Subspace2

private theorem abs_le_lem_874 (N M : ℕ) :
    {p : (Fin N → ℤ) × (Fin N → ℤ) | (∀ i, |p.1 i| ≤ M) ∧ ∀ i, |p.2 i| ≤ M}.Finite := by
  have hI : (Set.pi Set.univ fun _ : Fin N => Set.Icc (-(M : ℤ)) M).Finite :=
    Set.Finite.pi fun _ => Set.finite_Icc _ _
  refine (hI.prod hI).subset ?_
  rintro ⟨c, u⟩ ⟨hc, hu⟩
  exact ⟨fun i _ => abs_le.mp (hc i), fun i _ => abs_le.mp (hu i)⟩

open Classical in
private def IsCoreArithmeticExistsPred164 (N : ℕ) (p : (Fin N → ℤ) × (Fin N → ℤ)) : ℕ :=
  if h : ∃ k, recSeq N p.1 p.2 k = 0 then Nat.find h else 0

private def IsAbsLePred130 (N M : ℕ) : ℕ :=
  Classical.choose ((abs_le_lem_874 N M).image (IsCoreArithmeticExistsPred164 N)).bddAbove

private theorem core_arithmetic_le_of_abs_lem_42 (N M : ℕ) (c u0 : Fin N → ℤ)
    (hc : ∀ i, |c i| ≤ M) (hu : ∀ i, |u0 i| ≤ M) :
    IsCoreArithmeticExistsPred164 N (c, u0) ≤ IsAbsLePred130 N M :=
  Classical.choose_spec ((abs_le_lem_874 N M).image (IsCoreArithmeticExistsPred164 N)).bddAbove
    ⟨(c, u0), ⟨hc, hu⟩, rfl⟩

theorem core_arithmetic_eq_lem_20902 : IsArtinGaloisExistsPred276 := by
  refine ⟨IsAbsLePred130, fun N M c u0 hc hu h => ⟨IsCoreArithmeticExistsPred164 N (c, u0), ?_, ?_⟩⟩
  · exact core_arithmetic_le_of_abs_lem_42 N M c u0 hc hu
  · simp only [IsCoreArithmeticExistsPred164, h, ↓reduceDIte]
    exact Nat.find_spec h

end Arithmetic2.Roth.Subspace2
