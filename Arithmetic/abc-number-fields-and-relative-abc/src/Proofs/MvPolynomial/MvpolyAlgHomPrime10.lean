import Proofs.MvPolynomial.MvpolySubmodulePrime23

open scoped NNReal BigOperators
noncomputable section
namespace aux_sym_5167.aux_sym_10514
open aux_sym_4249 aux_sym_4249.AuxNs4096.aux_sym_9450 MvPolynomial
open aux_sym_4249.AuxNs4096 (aux_sym_7815 finrankSubmoduleDef_10)

section
variable {ι κ φ : Type} [Fintype ι] [Fintype κ] [Fintype φ] {n s k : ℕ} (p : ℕ)
  [Fact p.Prime] (N : ℝ)

variable (n) in
def auxDef_4858 (i : Fin s) (v : aux_sym_384 (fun _ : ι => n)) : aux_sym_384 (aux_sym_2524 ι κ φ n s) :=
  ⟨(.inr (.inr (.inr (.inl (i, v.1.1)))), v.1.2), v.2⟩
def algHomDef_113 (i : Fin s) : AuxStruct4 (aux_sym_1256.aux_sym_7932 p) (fun _ : ι => n) →ₐ[aux_sym_1256.aux_sym_7932 p] AuxStruct4 (aux_sym_1256.aux_sym_7932 p)
    (aux_sym_2524 ι κ φ n s) :=
  rename (auxDef_4858 (κ := κ) (φ := φ) n i)
def auxDef_9561 : aux_sym_3628 p (aux_sym_6157 ι κ φ s) (AuxStruct4 (aux_sym_1256.aux_sym_7932 p) (aux_sym_2524 ι κ φ n s)) :=
  aux_sym_3790 p (aux_sym_2524 ι κ φ n s) (aux_sym_1256.aux_sym_7932 p)
def aux_decl_923 (i : Fin s) : aux_sym_3628 p ι (AuxStruct4 (aux_sym_1256.aux_sym_7932 p) (aux_sym_2524 ι κ φ n s)) :=
  fun l => auxDef_9561 (κ := κ) (φ := φ) (n := n) p (.inl l) - auxDef_9561 (κ := κ) (φ := φ) (n := n) p
      (.inr (.inr (.inr (.inl (i, l)))))
end

end aux_sym_5167.aux_sym_10514
