module
public import Proofs.WittVector.WittNumberFieldMvpoly22

@[expose] public section

noncomputable section
namespace aux_sym_5167.AuxNs477.aux_sym_9507
open aux_sym_4249 aux_sym_4249.AuxNs4096.aux_sym_9450 MvPolynomial aux_sym_5167.aux_sym_349 aux_sym_5167.AuxNs477

abbrev auxDef_994 (r m : ℕ) : AuxNs4792 r → ℕ := fun _ => m + 1

def aux_decl_96 (p : ℕ) [Fact p.Prime] (K : Type) [Field K] [CharP K p] (m : ℕ) : WittVector p K →+* K :=
  (iterateFrobenius K p m).comp (WittVector.constantCoeff)

section
variable (p : ℕ) [Fact p.Prime] (K : Type) [Field K] (d r m : ℕ)

def auxDef_7047 (ρ : Fin 5 → MvPolynomial (AuxNs4792 r) (WittVector p K)) : aux_sym_3628 p (Fin 5) (AuxStruct4 K (auxDef_994 r m)) :=
  fun j => eval₂ (WittVector.map (C : K →+* AuxStruct4 K (auxDef_994 r m))) (aux_sym_3790 p (auxDef_994 r m) K) (ρ j)

def submoduleDef_98 (k : ℕ) (ρ : Fin 5 → MvPolynomial (AuxNs4792 r) (WittVector p K)) : Submodule K (AuxStruct4 K (auxDef_994 r m)) :=
  aux_sym_8787 p K (m + 1) k (auxDef_7047 p K r m ρ)

def submoduleDef_59 (k : ℕ) (ρ : Fin d → Fin 5 → MvPolynomial (AuxNs4792 r) (WittVector p K)) :
    Submodule K (AuxStruct4 K (auxDef_654 d r m)) :=
  aux_sym_8787 p K (m + 1) k (wittMvpolyRingHomDef_3 p K d r m ρ)

def auxDef_2077 (i : Fin d) : AuxStruct4 K (auxDef_994 r m) →ₐ[K] AuxStruct4 K (auxDef_654 d r m) :=
  ev (p := p) K (auxDef_994 r m) (fun y => aux_sym_3790 p (auxDef_654 d r m) K (y, i))

def auxDef_8307 (y : AuxNs4792 r) : AuxStruct4 K (auxDef_994 r m) := aux_sym_2528 p (auxDef_994 r m) K (X y)

def auxDef_6697 : aux_sym_3628 p (Fin 2) (AuxStruct4 K (auxDef_994 r m)) :=
  ![aux_sym_3790 p (auxDef_994 r m) K AuxNs4792.aux_sym_1845, aux_sym_3790 p (auxDef_994 r m) K AuxNs4792.aux_decl_84]

end

section AuxNs5246
variable (K : Type) [Field K] (d r : ℕ)

def aux_sym_4367 (h : Fin d → MvPolynomial (Fin 2) K) (i : Fin d) : MvPolynomial (AuxNs4792 r × Fin d) K :=
  aeval ![X (AuxNs4792.aux_sym_1845, i), X (AuxNs4792.aux_decl_84, i)] (h i)

def mvpolyDef_316 (aux_sym_1474 : ℕ) (h : Fin d → MvPolynomial (Fin 2) K) (i : Fin d) : MvPolynomial (AuxNs4792 r × Fin d) K :=
  X (AuxNs4792.aux_sym_1845, i) ^ aux_sym_1474 * aux_sym_4367 K d r h i

def auxDef_666 (aux_sym_1474 E : ℕ) (δ : Fin d → ℕ) (i : Fin d) : MvPolynomial (AuxNs4792 r × Fin d) K :=
  X (AuxNs4792.aux_sym_1845, i) ^ (aux_sym_1474 + δ i) * (∏ i' ∈ Finset.univ.erase i, X (AuxNs4792.aux_sym_1845, i')) ^ E

def mvpolyProdDef_7 (aux_sym_1474 : ℕ) (E : ℕ → ℕ) (h : Fin d → MvPolynomial (Fin 2) K) (δ : Fin d → ℕ) (j : ℕ) :
    MvPolynomial (AuxNs4792 r × Fin d) K :=
  (∏ i ∈ Finset.univ.filter (fun i : Fin d => j ≤ (i : ℕ)), mvpolyDef_316 K d r aux_sym_1474 h i) *
    ∏ i ∈ Finset.univ.filter (fun i : Fin d => (i : ℕ) < j), auxDef_666 K d r aux_sym_1474 (E ((i : ℕ) + 1)) δ i

def finsetSumDef_119 (aux_sym_1474 : ℕ) (E : ℕ → ℕ) (δ : Fin d → ℕ) (i : Fin d) : ℕ :=
  aux_sym_1474 + δ i + ∑ i' ∈ Finset.univ.erase i, E ((i' : ℕ) + 1)

def mvpolyDef_27 (c : K) (i : Fin d) : MvPolynomial (AuxNs4792 r × Fin d) K :=
  X (AuxNs4792.aux_sym_1180, i) * X (AuxNs4792.aux_sym_1845, i) + X (AuxNs4792.aux_sym_2686, i) * X (AuxNs4792.aux_decl_84, i) - C c

end AuxNs5246

end aux_sym_5167.AuxNs477.aux_sym_9507
