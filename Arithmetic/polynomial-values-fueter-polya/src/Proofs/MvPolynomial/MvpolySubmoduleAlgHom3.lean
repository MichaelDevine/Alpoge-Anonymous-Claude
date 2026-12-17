import Proofs.NumberField.NumberFieldMvpolyFinrank62

noncomputable section
namespace aux_sym_5167.A
open aux_sym_4249.AuxNs4096.aux_sym_9450 MvPolynomial aux_sym_5167.aux_sym_349

abbrev auxDef_994 (r m : ℕ) : AuxStruct24 r → ℕ := fun _ => m + 1
abbrev auxDef_3531 (d r m : ℕ) : AuxStruct24 r × Fin d → ℕ := fun _ => m + 1

section
variable (p : ℕ) [Fact p.Prime] (K : Type) [Field K] (d r m : ℕ)

def auxDef_7047 : aux_sym_3628 p (Fin 7) (AuxStruct4 K (auxDef_994 r m)) := fun j => aeval (aux_sym_3790 p (auxDef_994 r m) K) (rel r j)
def aevalDef_32 : aux_sym_3628 p (Fin 7 × Fin d) (AuxStruct4 K (auxDef_3531 d r m)) :=
  fun x => aeval (fun y => aux_sym_3790 p (auxDef_3531 d r m) K (y, x.2)) (rel r x.1)
def submoduleDef_98 (k : ℕ) : Submodule K (AuxStruct4 K (auxDef_994 r m)) := aux_sym_8787 p K (m + 1) k (auxDef_7047 p K r m)
def submoduleDef_59 (k : ℕ) : Submodule K (AuxStruct4 K (auxDef_3531 d r m)) := aux_sym_8787 p K (m + 1) k (aevalDef_32 p K d r m)
def auxDef_2077 (i : Fin d) : AuxStruct4 K (auxDef_994 r m) →ₐ[K] AuxStruct4 K (auxDef_3531 d r m) :=
  ev (p := p) K (auxDef_994 r m) (fun y => aux_sym_3790 p (auxDef_3531 d r m) K (y, i))
def auxDef_6950 : aux_sym_3628 p (Fin 2) (AuxStruct4 K (auxDef_994 r m)) :=
  ![aux_sym_3790 p (auxDef_994 r m) K AuxStruct24.aux_decl_274 ^ r * aux_sym_3790 p (auxDef_994 r m) K AuxStruct24.aux_decl_275, aux_sym_3790 p (auxDef_994 r m) K AuxStruct24.aux_sym_246 ^ r * aux_sym_3790 p (auxDef_994 r m) K AuxStruct24.aux_sym_3389]
def auxDef_8307 (y : AuxStruct24 r) : AuxStruct4 K (auxDef_994 r m) := aux_sym_2528 p (auxDef_994 r m) K (X y)
end

section
variable (K : Type) [Field K] (d r : ℕ)
def aux_sym_4367 (h : MvPolynomial (Fin 2) K) (i : Fin d) : MvPolynomial (AuxStruct24 r × Fin d) K :=
  aeval ![X (AuxStruct24.a, i), X (AuxStruct24.c, i) - X (AuxStruct24.a, i)] h
def auxDef_9664 (κ : ℕ) (i : Fin d) : ℕ := aux_sym_4202 d κ ((i : ℕ) + 1)
def auxDef_666 (κ δ : ℕ) (i : Fin d) : MvPolynomial (AuxStruct24 r × Fin d) K :=
  X (AuxStruct24.c, i) ^ δ * X (AuxStruct24.m, i) ^ auxDef_9664 d κ i * (∏ i' ∈ Finset.univ.erase i, X (AuxStruct24.c, i')) ^ auxDef_9664 d κ i
def mvpolyProdDef_7 (h : MvPolynomial (Fin 2) K) (κ δ j : ℕ) : MvPolynomial (AuxStruct24 r × Fin d) K :=
  (∏ i ∈ Finset.univ.filter (fun i : Fin d => j ≤ (i : ℕ)), aux_sym_4367 K d r h i) *
    ∏ i ∈ Finset.univ.filter (fun i : Fin d => (i : ℕ) < j), auxDef_666 K d r κ δ i
def mvpolyDef_315 (j : Fin 7) (i : Fin d) : MvPolynomial (AuxStruct24 r × Fin d) K :=
  rename (fun y => (y, i)) (map (Int.castRingHom K) (rel r j))
end

def auxDef_3050 (r s l m : ℕ) : ℕ := aux_sym_4230 m * ((r - 1) * l - s * r)
def auxDef_13374 (r s l m : ℕ) : ℕ := 3 * (6 * r ^ 4) * (2 * aux_sym_4230 m * (l + s))
def finsetSumDef_72 (d κ δ : ℕ) (i : Fin d) : ℕ := δ + ∑ i' ∈ Finset.univ.erase i, auxDef_9664 d κ i'
def auxDef_1882 (d κ : ℕ) (i : Fin d) : ℕ := auxDef_9664 d κ i

end aux_sym_5167.A
