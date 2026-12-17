import Proofs.MvPolynomial.MvpolySubmodulePrime6

open scoped NNReal BigOperators
noncomputable section
namespace aux_sym_5167.aux_sym_10514
open aux_sym_4249 aux_sym_4249.AuxNs4096.aux_sym_9450 MvPolynomial
open aux_sym_4249.AuxNs4096 (aux_sym_7815 finrankSubmoduleDef_10)

section
variable {ι V : Type} [Fintype ι] [DecidableEq ι] (p : ℕ) [Fact p.Prime] (dep : ι → ℕ) (N : ℝ) (y : V → ι → ℤ)
def finrankSubmoduleDef_5 (x x' : aux_sym_7815 (AuxNs4792 ι V)) : ℝ :=
  ((Module.finrank (aux_sym_1256.aux_sym_7932 p) (aux_sym_5434 p dep N y x') : ℝ) -
    Module.finrank (aux_sym_1256.aux_sym_7932 p) (aux_sym_5434 p dep N y x ⊓ aux_sym_5434 p dep N y x' : Submodule _ _)) /
    Module.finrank (aux_sym_1256.aux_sym_7932 p) (aux_sym_5392 p dep (aux_sym_1256.aux_sym_7932 p) N)
end

def AuxNs335 : Prop := ∀ {ι V : Type} [Fintype ι] [DecidableEq ι] (p : ℕ) [Fact p.Prime] (dep : ι → ℕ) (N : ℝ)
    (y : V → ι → ℤ) (x x' x'' : aux_sym_7815 (AuxNs4792 ι V)),
  x.eval (auxDef_2058 p dep N y) = (aux_sym_5434 p dep N y x).dualAnnihilator ∧
  aux_sym_8177 p dep N y x x' = finrankSubmoduleDef_5 p dep N y x x' ∧
  0 ≤ aux_sym_8177 p dep N y x x' ∧ aux_sym_8177 p dep N y x x' ≤ 1 ∧
  (aux_sym_5434 p dep N y x' ≤ aux_sym_5434 p dep N y x → aux_sym_8177 p dep N y x x' = 0) ∧
  aux_sym_8177 p dep N y x x'' ≤ aux_sym_8177 p dep N y x x' + aux_sym_8177 p dep N y x' x'' ∧
  aux_sym_8177 p dep N y x (x' ⊓ x'') ≤ aux_sym_8177 p dep N y x x' + aux_sym_8177 p dep N y x x'' ∧
  aux_sym_8177 p dep N y (x ⊔ x') x'' ≤ aux_sym_8177 p dep N y x x'' + aux_sym_8177 p dep N y x' x''

def finrankPrimeFinsetDef : Prop := ∀ {ι V : Type} [Fintype ι] [DecidableEq ι] (p : ℕ) [Fact p.Prime] (dep : ι → ℕ) (N : ℝ)
    (y : V → ι → ℤ) (v : V) (θ : ℝ) (x' : aux_sym_7815 (AuxNs4792 ι V)) (F : AuxStruct4 (aux_sym_1256.aux_sym_7932 p) dep),
  ev (aux_sym_1256.aux_sym_7932 p) dep (wittDef_21 p (aux_sym_1256.aux_sym_7932 p) (y v)) F ≠ 0 → 0 < θ →
  (∀ G ∈ submoduleDef_41 p dep (aux_sym_1256.aux_sym_7932 p) 1 (θ * N), ∃ h : F * G ∈ aux_sym_8139 p dep (aux_sym_1256.aux_sym_7932 p) N,
      (⟨F * G, h⟩ : aux_sym_8139 p dep (aux_sym_1256.aux_sym_7932 p) N) ∈ aux_sym_5434 p dep N y x') →
  (Module.finrank (aux_sym_1256.aux_sym_7932 p) (submoduleDef_41 p dep (aux_sym_1256.aux_sym_7932 p) 1 (θ * N)) : ℝ) /
      Module.finrank (aux_sym_1256.aux_sym_7932 p) (aux_sym_5392 p dep (aux_sym_1256.aux_sym_7932 p) N) ≤
    aux_sym_8177 p dep N y (.atom (.t v Finset.univ θ)) x'

end aux_sym_5167.aux_sym_10514
