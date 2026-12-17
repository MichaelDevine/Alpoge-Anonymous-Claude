import Proofs.WittVector.WittNumberFieldMvpoly

open scoped NNReal BigOperators
noncomputable section
namespace aux_sym_5167.aux_sym_10058.AuxStruct12
open aux_sym_4249 aux_sym_4249.AuxNs4096.aux_sym_9450 MvPolynomial NumberField aux_sym_10514
open aux_sym_4249.AuxNs4096 (aux_sym_7815 finrankSubmoduleDef_10)

def AuxNs5972 : Prop := ∀ {ι V : Type} [Fintype ι] [DecidableEq ι] (p : ℕ) [Fact p.Prime] (dep : ι → ℕ) (N : ℝ)
    (y : V → ι → AuxNs265 p) (x x' x'' : aux_sym_7815 (AuxNs4792 ι V)),
  x.eval (submoduleDef_4 p dep N y) = (submoduleDef_144 p dep N y x).dualAnnihilator ∧
  auxDef_13695 p dep N y x x' = finrankSubmoduleDef_11 p dep N y x x' ∧
  0 ≤ auxDef_13695 p dep N y x x' ∧ auxDef_13695 p dep N y x x' ≤ 1 ∧
  (submoduleDef_144 p dep N y x' ≤ submoduleDef_144 p dep N y x → auxDef_13695 p dep N y x x' = 0) ∧
  auxDef_13695 p dep N y x x'' ≤ auxDef_13695 p dep N y x x' + auxDef_13695 p dep N y x' x'' ∧
  auxDef_13695 p dep N y x (x' ⊓ x'') ≤ auxDef_13695 p dep N y x x' + auxDef_13695 p dep N y x x'' ∧
  auxDef_13695 p dep N y (x ⊔ x') x'' ≤ auxDef_13695 p dep N y x x'' + auxDef_13695 p dep N y x' x''

def AuxNs5497 : Prop := ∀ {ι V : Type} [Fintype ι] [DecidableEq ι] (p : ℕ) [Fact p.Prime] (dep : ι → ℕ) (N : ℝ)
    (y : V → ι → AuxNs265 p) (v : V) (θ : ℝ) (x' : aux_sym_7815 (AuxNs4792 ι V)) (F : AuxStruct4 (aux_sym_1256.aux_sym_7932 p) dep),
  ev (aux_sym_1256.aux_sym_7932 p) dep (y v) F ≠ 0 → 0 < θ →
  (∀ G ∈ submoduleDef_41 p dep (aux_sym_1256.aux_sym_7932 p) 1 (θ * N), ∃ h : F * G ∈ aux_sym_8139 p dep (aux_sym_1256.aux_sym_7932 p) N,
      (⟨F * G, h⟩ : aux_sym_8139 p dep (aux_sym_1256.aux_sym_7932 p) N) ∈ submoduleDef_144 p dep N y x') →
  (Module.finrank (aux_sym_1256.aux_sym_7932 p) (submoduleDef_41 p dep (aux_sym_1256.aux_sym_7932 p) 1 (θ * N)) : ℝ) /
      Module.finrank (aux_sym_1256.aux_sym_7932 p) (aux_sym_5392 p dep (aux_sym_1256.aux_sym_7932 p) N) ≤
    auxDef_13695 p dep N y (.atom (.t v Finset.univ θ)) x'

def AuxNs4403 : Prop := ∀ {ι : Type} [Fintype ι] [DecidableEq ι] (p : ℕ) [Fact p.Prime] (dep : ι → ℕ)
    (y y' : ι → AuxNs265 p) (T T' : Finset ι) (θ : ℝ), (∀ l ∈ T, ∀ i < dep l, (y l).coeff i = (y' l).coeff i) → T ⊆ T' →
  submoduleComapDef dep (aux_sym_1256.aux_sym_7932 p) y (aux_sym_5845 T) θ ≤ submoduleComapDef dep (aux_sym_1256.aux_sym_7932 p) y' (aux_sym_5845 T') θ

end aux_sym_5167.aux_sym_10058.AuxStruct12
