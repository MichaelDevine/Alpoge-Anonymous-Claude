module
public import Proofs.CombinatoricsGraph.CorollariesMatrixZmod32Part3
public import Proofs.MatrixLinear.ModularFormSubmodule208

@[expose] public section

namespace Corollaries

open UpperHalfPlane Matrix Real Function.Periodic
open scoped MatrixGroups Manifold

variable {p : ℕ} [Fact p.Prime] {t : ZMod p} {N₀ m₀ : ℕ} {c : primeDef_196 p}
  {F : matrixZmodDef_32 p → matrixZmodDef_32 p → ℍ → ℂ} {ψ : matrixZmodDef_32 p}

theorem submodule_finite_of_zmod_lem {ι : Type}
    (f : ι → ℍ → ℂ) (A : ℕ)
    (hf : ∀ i (g : SL(2, ℤ)), ∃ φ : ℕ → ℂ, PolynomialRingsNs2194 p A (fun τ => f i (g • τ)) φ)
    (h_step_hyp_24042 : ∀ i (g : SL(2, ℤ)), g.1.map ((↑) : ℤ → ZMod p) = 1 → ∀ τ, f i (g • τ) = f i τ) :
    FiniteDimensional ℂ (Submodule.span ℂ (Set.range f)) := by
  classical
  have hp : 0 < p := (Fact.out : p.Prime).pos
  have hle : Submodule.span ℂ (Set.range f) ≤ ModularForm.submoduleDef_208 p A := by
    rw [Submodule.span_le]
    rintro _ ⟨i, rfl⟩
    refine ⟨fun γ hγ τ => h_step_hyp_24042 i γ ?_ τ, fun γ => ?_⟩
    · have h1 := congrArg Subtype.val (CongruenceSubgroup.Gamma_mem'.mp hγ)
      simpa using h1
    · obtain ⟨φ, -, hφ⟩ := hf i γ
      exact ⟨φ, fun τ => by simpa using hφ τ⟩
  have hfin : FiniteDimensional ℂ (ModularForm.submoduleDef_208 p A) := by
    rw [FiniteDimensional, ← Module.rank_lt_aleph0_iff]
    exact (ModularForm.matrix_linear_le_lem_422 hp A).trans_lt
      (by exact_mod_cast Cardinal.natCast_lt_aleph0)
  exact Submodule.finiteDimensional_of_le hle

end Corollaries
