module
public import Proofs.WittSubspace.CorollariesWittSubspaceExistsPart2

@[expose] public section

namespace Corollaries

open UpperHalfPlane CongruenceSubgroup
open scoped MatrixGroups ModularForm

private lemma core_arithmetic_prop_lem_2582 {M : ℕ} (hM : 1 ≤ M) {Γ : Subgroup SL(2, ℤ)}
    {c : OnePoint ℝ} (hc : IsCusp c Γ) : IsCusp c (Gamma0 M) := by
  have : NeZero M := ⟨by omega⟩
  have val_fld_5846 : IsCusp c 𝒮ℒ := hc.mono (by
    rintro _ ⟨g, -, rfl⟩
    exact ⟨g, rfl⟩)
  exact val_fld_5846.of_isFiniteRelIndex

private noncomputable def coreArithmeticDef_168 {M N : ℕ} (hM : 1 ≤ M)
    (f : CuspForm (Gamma0 M) 2)
    (hinv : ∀ γ ∈ Gamma0 N, (f : ℍ → ℂ) ∣[(2 : ℤ)] γ = f) : CuspForm (Gamma0 N) 2 where
  toFun := f
  slash_action_eq' := by
    rintro _ ⟨g, hg, rfl⟩
    have h := hinv g hg
    rw [ModularForm.SL_slash] at h
    exact h
  holo' := f.holo'
  zero_at_cusps' hc := f.zero_at_cusps' (core_arithmetic_prop_lem_2582 hM hc)

theorem core_arithmetic_eq_lem_19434 : IsWittSubspaceLePred40 := by
  intro M N f a hM _ hf hinv
  exact ⟨coreArithmeticDef_168 hM f hinv, hf⟩

end Corollaries
