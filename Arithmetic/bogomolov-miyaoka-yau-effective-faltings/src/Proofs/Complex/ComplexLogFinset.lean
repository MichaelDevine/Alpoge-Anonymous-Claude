import Proofs.LaurentSeries.LaurentRingHomAlgHom

noncomputable section

namespace aux_sym_5167.aux_sym_7962.AuxNs3968

variable {X : Type} {n g : ℕ}

def auxDef_6808 (C : X → AuxStruct209 ℂ g) (P : Finset (ℕ × ℕ)) (W : ℕ) (x : X) : ℝ :=
  Real.log (aux_sym_273 (fun (p : P) x => (C x).c p.1.1 p.1.2 ^ (W / p.1.2)) x)

structure ComplexFinsetStruct [TopologicalSpace X] (U : aux_sym_2191 X n) (C : X → AuxStruct209 ℂ g) (G : Finset ℕ) (ψ : X → ℝ) :
    Prop where
  pos : 0 < g
  fibre : ∀ x, (C x).AuxNs91 ∧ (C x).AuxNs124 ∧ (C x).AuxNs285 ∧ (C x).aux_sym_7455 = G ∧ IsIntegrallyClosed (C x).ring
  aux_sym_11016 : ∀ j w, U.AuxNs3221 fun x => (C x).c j w
  aux_sym_939 : U.AuxNs627 ψ
  model : ∀ σ, U.auxDef_9398 σ → ∃ N e C', AuxNs6188 (C ∘ σ) N e C' ∧ complexEventuallyNhdsDef_13 σ ψ (-e / N)

def complexFinsetDef_17 (U : aux_sym_2191 X n) (C : X → AuxStruct209 ℂ g) (P : Finset (ℕ × ℕ)) (W : ℕ) : Prop :=
  0 < W ∧ (∀ p ∈ P, p.2 ∣ W) ∧ ∀ x ∈ U.Ω, ∃ p ∈ P, (C x).c p.1 p.2 ≠ 0

def complexFinsetSumDef_10 : Prop := ∀ (n g W : ℕ) (X : Type) [TopologicalSpace X] (U : aux_sym_2191 X (n + 1)) (C : X → AuxStruct209 ℂ g)
  (G : Finset ℕ) (ψ : X → ℝ) (P : Finset (ℕ × ℕ)), U.auxDef_10289 → ComplexFinsetStruct U C G ψ → complexFinsetDef_17 U C P W →
    ∀ ε > (0 : ℝ), U.aux_sym_7037 (((W * (1 + ∑ i ∈ G, i) : ℕ) : ℝ) • ψ - auxDef_6808 C P W + ε • U.α)

def complexFinsetDef_13 : Prop := ∀ (g : ℕ) (X : Type) [TopologicalSpace X] (U : aux_sym_2191 X 1) (C : X → AuxStruct209 ℂ g) (G : Finset ℕ)
  (ψ : X → ℝ), U.auxDef_10289 → ComplexFinsetStruct U C G ψ → U.Le ψ 0 → ∀ x ∈ U.Ω, ∀ x' ∈ U.Ω, C x = C x'

end aux_sym_5167.aux_sym_7962.AuxNs3968
