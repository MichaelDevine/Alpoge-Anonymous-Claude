module
public import Proofs.Weierstrass.WeierstrassMvpolyLinIndep

@[expose] public section

namespace AuxNs3019

open UpperHalfPlane CongruenceSubgroup
open scoped MatrixGroups ModularForm

private lemma of_subgroup_lem_21 {M : ℕ} (hM : 1 ≤ M) {Γ : Subgroup SL(2, ℤ)}
    {c : OnePoint ℝ} (hc : IsCusp c Γ) : IsCusp c (Gamma0 M) := by
  have : NeZero M := ⟨by omega⟩
  have aux_sym_9614 : IsCusp c 𝒮ℒ := hc.mono (by
    rintro _ ⟨g, -, rfl⟩
    exact ⟨g, rfl⟩)
  exact aux_sym_9614.of_isFiniteRelIndex

private noncomputable def complexDef_27 {M N : ℕ} (hM : 1 ≤ M)
    (f : CuspForm (Gamma0 M) 2)
    (hinv : ∀ γ ∈ Gamma0 N, (f : ℍ → ℂ) ∣[(2 : ℤ)] γ = f) : CuspForm (Gamma0 N) 2 where
  toFun := f
  slash_action_eq' := by
    rintro _ ⟨g, hg, rfl⟩
    have h := hinv g hg
    rw [ModularForm.SL_slash] at h
    exact h
  holo' := f.holo'
  zero_at_cusps' hc := f.zero_at_cusps' (of_subgroup_lem_21 hM hc)

theorem aux_lem_25247 : complexDef_119 := by
  intro M N f a hM _ hf hinv
  exact ⟨complexDef_27 hM f hinv, hf⟩

end AuxNs3019
